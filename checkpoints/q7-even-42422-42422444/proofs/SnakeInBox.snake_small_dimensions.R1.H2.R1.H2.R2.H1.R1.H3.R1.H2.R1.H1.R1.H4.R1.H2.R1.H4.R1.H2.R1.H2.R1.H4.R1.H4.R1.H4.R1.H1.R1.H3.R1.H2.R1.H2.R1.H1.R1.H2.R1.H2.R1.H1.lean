import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s29223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 7453250307880231714852) (lf 57349)) (node (lf 100617059360931) (lf 112158642372648) (lf 100617059360931) (lf 100617059360931)) (node (lf 7969930299079227113608) (lf 8265096218100487585864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13208400242012121219142) (lf 7969624018563054534664) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 221195) (lf 963870381587218443) (lf 8191237171017337569328) (lf 221195)) (node (lf 16040468655) (lf 864785693971841068) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 9150566961834990714964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 7674674271766769500168) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1026943869403299936) (lf 1812127763) (lf 1812127763)) (node (lf 3825655849) (lf 1026932871938015284) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571270) (lf 123152819372128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162383) (lf 7969822179145682452492) (lf 3162383) (lf 3162383))) (node (node (lf 14832345243) (lf 1116978477548830748) (lf 14832345243) (lf 14832345243)) (node (lf 97926681115941660810297348) (lf 954863183674900534) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690034775) (lf 1103478676735262756) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 8191291199919214952470) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 9060122664) (lf 8781541981979301953572) (lf 1204359)) (node (lf 31339370061833) (lf 1026940568519524392) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 1008916274808094792) (lf 44535388872717) (lf 44535388872717)) (node (lf 136354878750920) (lf 6789095448238279049224) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 95118293049477) (lf 918844284475113544) (lf 8781532985775163473976) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 8412679162496524402732) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 8265123247394833252438) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 8191246156226359771144) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702723204) (lf 125353654730852) (lf 116558702723204) (lf 116558702723204)) (node (lf 12819194011) (lf 1035945568885194804) (lf 12819194011) (lf 12819194011)) (node (lf 53332287332425) (lf 126452293828710) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 855766396733489174) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 1116987273641295912) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 981884782781349942) (lf 1630279) (lf 1630279)) (node (lf 1008928926708973726) (lf 1103500667102363686) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3473749) (lf 828752495148040224) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630814725) (lf 7516520459) (lf 7969822193439333613606) (lf 4630814725)) (node (lf 26941055082509) (lf 126451354222632) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 8043744298613848326220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929895) (lf 6493992579054663139336) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302673) (lf 981896874993221643) (lf 7453376426261984362564) (lf 1302673)) (node (lf 169328549208114) (lf 1035922479812231212) (lf 169328549208114) (lf 169328549208114)) (node (lf 1531272257522516036) (lf 1026938371241181270) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1941725) (lf 6125012663782550487052) (lf 1941725) (lf 1941725))) (node (node (lf 2214780937) (lf 774704900767809564) (lf 2214780937) (lf 2214780937)) (node (lf 864796144030826654) (lf 1035953265466703924) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709622493385) (lf 1103496267042521096) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375405) (lf 8781388851895389683734) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 918834384642424872) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1116992771602710582) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890961617) (lf 1103512762401538096) (lf 123709890961617) (lf 123709890961617)) (node (lf 3318163) (lf 1071947978161569824) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 116553870114827) (lf 7305739408983605051434) (lf 1122439)) (node (lf 1062944631225090188) (lf 1116987273641361452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448519) (lf 1035940072937799756) (lf 14027448519) (lf 14027448519)) (node (lf 7584211025) (lf 8781397851398063046664) (lf 7584211025) (lf 7584211025))) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 7969930299621600002122) (lf 3288473613)) (node (lf 101717107859607) (lf 1008911876090232884) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 9150612001129799385178) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195139) (lf 6789149493632830849036) (lf 3195139) (lf 3195139))) (node (node (lf 10404098780955983101962) (lf 8412580074508629049372) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 122610245001371) (lf 1103490770423824406) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 8191183113528157863958) (lf 3359031) (lf 3359031))) (node (node (lf 55528894275589) (lf 1116998268757737512) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490512069) (lf 1008911878103760960) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 1103496271203270726) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 999906875724562464) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548869) (lf 126452897726475) (lf 8781442902787499622436) (lf 548869)) (node (lf 1035927981061849222) (lf 1026937269984591912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 954873080621727816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007335) (lf 6124994647185017716744) (lf 15504007335) (lf 15504007335))) (node (node (lf 1269899) (lf 1026920779659116598) (lf 7969930285327948841008) (lf 1269899)) (node (lf 12819226791) (lf 900814490990870572) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573325) (lf 1008922872280514644) (lf 123709085573325) (lf 123709085573325)) (node (lf 1108019663920054450) (lf 7231979435594699227144) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1728659) (lf 123154631360608) (lf 1728659) (lf 1728659)) (node (lf 66524279119913) (lf 963886874261880884) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061472918) (lf 1117015861346893920) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293455) (lf 7969885229540465754124) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 819749693805658152) (lf 2214846491) (lf 2214846491)) (node (lf 117111747322053) (lf 8043744286519220420662) (lf 117111747322053) (lf 117111747322053)) (node (lf 105784551419033653416149022) (lf 1103490771363348516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375437) (lf 738675003700281370) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335435) (lf 105562176487464) (lf 8191327236412815376420) (lf 1335435)) (node (lf 10920724719606218129416) (lf 119855223881768) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1495237412451287052) (lf 1026930673720262728) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16644882632) (lf 792708304429383688) (lf 16644882632) (lf 16644882632))) (node (node (lf 7526974222789667537028) (lf 963880280480464968) (lf 8191246182614638837816) (lf 7526974222789667537028)) (node (lf 105564995961004) (lf 9150548925446248644652) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698586323) (lf 9150566962934502342742) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 7969930263337716285448) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691241495) (lf 1117019160485757030) (lf 3691241495) (lf 3691241495)) (node (lf 12752076954) (lf 117656200593460) (lf 12752076954) (lf 12752076954)) (node (lf 5973385289) (lf 136347898544234) (lf 5973385289) (lf 5973385289)) (node (lf 3195173) (lf 972859988789952534) (lf 3195173) (lf 3195173))) (node (node (lf 2214846493) (lf 109955995041832) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 1008906379606097974) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 1103489672254357546) (lf 1843297) (lf 1843297)) (node (lf 3408215) (lf 909817289648668704) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 918828887084204043) (lf 7674728331454972461094) (lf 13221568645)) (node (lf 1351106279510409228) (lf 136347495825448) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 7674584199774221926408) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1433739) (lf 112157702848523) (lf 7674755369545411149892) (lf 1433739)) (node (lf 1499191) (lf 1116987273641852972) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 117655261233238) (lf 14832804051) (lf 14832804051)) (node (lf 1040505) (lf 738667307118886924) (lf 1040505) (lf 1040505))) (node (node (lf 5972877321) (lf 1026906483658653724) (lf 5972877321) (lf 5972877321)) (node (lf 106115624272048) (lf 126451354222644) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008925627905638600) (lf 1103473177566429196) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3506477) (lf 7969741119849947774998) (lf 3506477) (lf 3506477))) (node (node (lf 15235080355) (lf 1008906378532012072) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 900825487046672448) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958062288) (lf 1103500668310323256) (lf 123709958062288) (lf 123709958062288)) (node (lf 3375461) (lf 855785088431357984) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 119852807651339) (lf 8191291210914331230250) (lf 1122313)) (node (lf 3288719399) (lf 7896026213243641315372) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1117004866230616140) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7969759126551875895304) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 1008923970718318603) (lf 8781650092559614853200) (lf 5435957257)) (node (lf 135802505322647) (lf 105561572507700) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 1117012562409242714) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 6789167508031340363788) (lf 3178761) (lf 3178761))) (node (node (lf 10537361555) (lf 864776898818342940) (lf 10537361555) (lf 10537361555)) (node (lf 14161600707) (lf 9150485880549023481910) (lf 14161600707) (lf 14161600707)) (node (lf 990912328639266970) (lf 134701180551200) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3547567) (lf 7453367393773962166294) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565637) (lf 981894675969933352) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 1035933475868033088) (lf 14564270279) (lf 14564270279)) (node (lf 1603336999258325028) (lf 1103496271471706186) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309935) (lf 999907975236206624) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548899) (lf 918820090991050763) (lf 7674674287159932289060) (lf 548899)) (node (lf 31338833174565) (lf 1117009263874179112) (lf 31338833174565) (lf 31338833174565)) (node (lf 927853687049044106) (lf 963880278936961096) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781959) (lf 7231799291609604079624) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 100064618856502) (lf 7231979461982978293816) (lf 42334217805837)) (node (lf 35737416622125) (lf 8043735273822407524396) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085524113) (lf 9150611997831264501844) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 7453367386077380771848) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 123153758814219) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 1035944469373550644) (lf 8120639529) (lf 8120639529)) (node (lf 48934106603593) (lf 1117018059967381604) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424537) (lf 8191264172823892541452) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 954857684640038952) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 963870382929657910) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025195727) (lf 1103503965503078436) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178833) (lf 6789149501329412243482) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 116557292929064) (lf 6789194543922755797030) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1117015860944044072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1035937873914544200) (lf 112713566560397) (lf 112713566560397)) (node (lf 1630363545429098538) (lf 891787497707929608) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139275) (lf 1035937874518523976) (lf 8191291218610912624696) (lf 139275)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1008923971389489238) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 8781623031379431981064) (lf 2039929) (lf 2039929))) (node (node (lf 100615985488019) (lf 8456585227) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251527134608588390430) (lf 119854284357684) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8120967257) (lf 1103472077786349576) (lf 8120967257) (lf 8120967257)) (node (lf 3227943) (lf 6493992586751244533782) (lf 3227943) (lf 3227943))) (node (node (lf 6510092321) (lf 119852807651368) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 1026920778115612726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338129) (lf 1103512761998884906) (lf 6510338129) (lf 6510338129)) (node (lf 3359067) (lf 1071946878649925664) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1351813) (lf 94565113888779) (lf 7969885243834116915238) (lf 1351813)) (node (lf 130303739125901) (lf 864785690750517292) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 8412724216084984234060) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 6272640657369000624136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695879) (lf 963886877550231636) (lf 8191327254005001420868) (lf 1695879)) (node (lf 93696104730989123407855654) (lf 963870381587218484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368581) (lf 1117010363788755030) (lf 14564368581) (lf 14564368581)) (node (lf 991345) (lf 891789696731185164) (lf 991345) (lf 991345))) (node (node (lf 5973155873) (lf 8412490002516081475612) (lf 5973155873) (lf 5973155873)) (node (lf 12953518256) (lf 136347495825460) (lf 12953518256) (lf 12953518256)) (node (lf 52232909840411) (lf 1103490769752735756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 7305703369191469744150) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 100063074762792) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 963875880890449984) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181475939) (lf 1103496270666399806) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 936849882931986464) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605864921497911300) (lf 7516618763) (lf 7453313364872084783152) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 819749697295401004) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 963886875604074580) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7305703361494888349704) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 1035945571368353878) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 1008916274136809524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 1117012562812010586) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293449) (lf 7674611223571009454092) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 9150503880653881835548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8265060179407863906358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832853149) (lf 134702925594656) (lf 14832853149) (lf 14832853149)) (node (lf 3342661) (lf 8781532967083465801750) (lf 3342661) (lf 3342661))) (node (node (lf 125355399856260) (lf 954875276826345512) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455598217) (lf 105561572900928) (lf 114912455598217) (lf 114912455598217)) (node (lf 125909316706469) (lf 1103512764549021776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506547) (lf 999917870841004064) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 1008892084880637963) (lf 7969876235535350530084) (lf 1204357)) (node (lf 31338833174537) (lf 117655261069352) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 981894677446475848) (lf 1679437) (lf 1679437)) (node (lf 16711999717) (lf 8191029983444245594120) (lf 16711999717) (lf 16711999717))) (node (node (lf 81000834017453136398098442) (lf 105562176880704) (lf 7453367412465659838520) (lf 81000834017453136398098442)) (node (lf 62126769446957) (lf 9150539918246993887276) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322190992) (lf 116556689129556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 8781532959386884407304) (lf 8523800679) (lf 8523800679))) (node (node (lf 10470178948) (lf 125353386180708) (lf 10470178948) (lf 10470178948)) (node (lf 16644513974) (lf 116556688949300) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769431) (lf 1117018060370149476) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195163) (lf 6125012669280108625942) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 1026915279751708712) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 8265123229802647207990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610245099727) (lf 1103489671985922086) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342673) (lf 7305739400187512029210) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 125351036780555) (lf 7231952430489609371686) (lf 2483101701)) (node (lf 1417261) (lf 125351842578472) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 109959619412040) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 999873890375434248) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 1117002667811340360) (lf 8781650079365475319864) (lf 647215)) (node (lf 12282388627) (lf 1008900882987483180) (lf 12282388627) (lf 12282388627)) (node (lf 8043744303020015894674) (lf 8486529212276024311894) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16711884985) (lf 7674521151578461880332) (lf 16711884985) (lf 16711884985))) (node (node (lf 963857191810515078) (lf 8456634379) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691372719) (lf 123152416636980) (lf 106115691372719) (lf 106115691372719)) (node (lf 136903762043093) (lf 1103486371437723656) (lf 136903762043093) (lf 136903762043093)) (node (lf 3408169) (lf 7453223278585886048278) (lf 3408169) (lf 3408169))) (node (node (lf 2885984291) (lf 7516618792) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 1116992771199942710) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986944728738332016672) (lf 1103490772168654896) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3539291) (lf 891803990382395424) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73735) (lf 105562176487476) (lf 8781623047872106397734) (lf 73735)) (node (lf 130303739076749) (lf 981879282806980652) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 1008918475173527628) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 7305658325498614562824) (lf 16040902830) (lf 16040902830))) (node (node (lf 7600842271574581133446) (lf 1026937272333533268) (lf 7969930297422576746566) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 100063074762804) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 1008926170815397978) (lf 48934106587207) (lf 48934106587207)) (node (lf 925761) (lf 999876089398689804) (lf 925761) (lf 925761))) (node (node (lf 1261056277933719560) (lf 85769423585308) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 5033746499) (lf 8412580088802280210486) (lf 5033746499) (lf 5033746499)) (node (lf 1558297154224209946) (lf 1103472078725873686) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424565) (lf 7231952421693516349462) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 1008911876090232872) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 8412724209487914467392) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789603) (lf 1103496271069052996) (lf 15369789603) (lf 15369789603)) (node (lf 3424615) (lf 972881979022753824) (lf 3424615) (lf 3424615)))) (node (node (node (lf 109960357789828) (lf 900819985864507403) (lf 8781478938181588418608) (lf 109960357789828)) (node (lf 7449600047) (lf 7896071249239915102252) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 8265123246295321624660) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 7010591485112017682440) (lf 2007251) (lf 2007251))) (node (node (lf 14026940553) (lf 117656804900950) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558581) (lf 1117002666804314164) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 1026943868799320160) (lf 135804250415255) (lf 135804250415255)) (node (lf 3244301) (lf 7231952416195958210572) (lf 3244301) (lf 3244301))) (node (node (lf 156132798865434) (lf 8486511165991677591580) (lf 156132798865434) (lf 156132798865434)) (node (lf 55531042054213) (lf 9150503894947532996662) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 134704670638112) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 7674755344256643710998) (lf 3293511) (lf 3293511))) (node (node (lf 56628540153895) (lf 1035940071326973992) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564335817) (lf 8265060189303468556360) (lf 14564335817) (lf 14564335817)) (node (lf 9003074083391570215076) (lf 6789032397843495747592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3449251) (lf 7305658340891777351716) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90117) (lf 3416479) (lf 6789194542823244169252) (lf 90117)) (node (lf 127005875298467) (lf 963886874261880872) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 954873079279550536) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 8190984947447971807240) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 352267) (lf 981884780365135883) (lf 7969885249331675054128) (lf 352267)) (node (lf 11745452199) (lf 9150449846254446313516) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 981901275455766612) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7969822176946659196936) (lf 1859795) (lf 1859795))) (node (node (lf 1237139) (lf 1035951068658057312) (lf 1237139) (lf 1237139)) (node (lf 8120639543) (lf 1035940071326974004) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 123153758896224) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211535) (lf 7453340366678639755276) (lf 3211535) (lf 3211535))) (node (node (lf 14832345229) (lf 85770363600924) (lf 14832345229) (lf 14832345229)) (node (lf 117111478853827) (lf 954863184077553718) (lf 117111478853827) (lf 117111478853827)) (node (lf 69825498701915) (lf 1103483074781839396) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 8191327228716233981974) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 3489988619) (lf 7969930278730879074340) (lf 1335431)) (node (lf 10920724719606218145828) (lf 1035947767908483112) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1495239061920104516) (lf 1008916275210747976) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16644882660) (lf 7674539163777948139528) (lf 16644882660) (lf 16644882660))) (node (node (lf 112710479093893) (lf 954873081225707592) (lf 7453376419664914595896) (lf 112710479093893)) (node (lf 106114751783085) (lf 8486466138791496826924) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 8412697199984778100822) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 7674755336560062316552) (lf 7986667575) (lf 7986667575))) (node (node (lf 14228357252) (lf 126452897759334) (lf 14228357252) (lf 14228357252)) (node (lf 12013887643) (lf 117654858416180) (lf 12013887643) (lf 12013887643)) (node (lf 66526963769429) (lf 1117019159881777254) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178785) (lf 882787994900365334) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 94566456066088) (lf 12819095703) (lf 12819095703)) (node (lf 47834058006599) (lf 8412724203990356328502) (lf 47834058006599) (lf 47834058006599)) (node (lf 1008928926708908190) (lf 1103503965637296166) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490133) (lf 855774093314916384) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 9329049640) (lf 8191183122324250886182) (lf 9463472261)) (node (lf 1351106279510458404) (lf 126452293746728) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8707854109071898132620) (lf 8265105227498765598796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574827) (lf 6789140484234552836104) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433745) (lf 1026932874287022156) (lf 7674737355146901635140) (lf 1433745)) (node (lf 1387139475112869924) (lf 1035922480751755308) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 186922681647172) (lf 1035945569153761366) (lf 186922681647172) (lf 186922681647172)) (node (lf 16376496348) (lf 7305604284502109274124) (lf 16376496348) (lf 16376496348))) (node (node (lf 3825475607) (lf 85765396955164) (lf 3825475607) (lf 3825475607)) (node (lf 1581121) (lf 125351842578484) (lf 1581121) (lf 1581121)) (node (lf 136904298930389) (lf 1103500665089097736) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391789) (lf 6494001593950499291158) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 954863182198259752) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 7527172407557188288576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976714764496) (lf 1103489673193881656) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342687) (lf 999892582073188384) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1237127) (lf 117656804573236) (lf 7969876238833885413418) (lf 1237127)) (node (lf 1062946280693858444) (lf 94566456131628) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966989007) (lf 1117004865827848268) (lf 14966989007) (lf 14966989007)) (node (lf 7584210993) (lf 6789167505832317108232) (lf 7584210993) (lf 7584210993))) (node (node (lf 5435957261) (lf 116556688949259) (lf 8191291228506517274698) (lf 5435957261)) (node (lf 135802102669479) (lf 1026926274868150324) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 1026940570264436826) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7453232280287582666764) (lf 3318163) (lf 3318163))) (node (node (lf 85232590831888008332066826) (lf 8486367050803601473564) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 8486403093894271664182) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253867210) (lf 1103496267982045206) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408183) (lf 8781478923887937257494) (lf 3408183) (lf 3408183))) (node (node (lf 88253503491431971867082756) (lf 105561572507688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 1026926275673751616) (lf 110514274869385) (lf 110514274869385)) (node (lf 195719848542276) (lf 1103500669249847366) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506539) (lf 1071964470836232224) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548875) (lf 774704900767711243) (lf 7010591500505180471332) (lf 548875)) (node (lf 1035927981531652230) (lf 1035944469373550632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410416455883) (lf 8043744296414825070664) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577847527) (lf 6493929528659879837704) (lf 16577847527) (lf 16577847527))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 8191291214212866113584) (lf 1400971)) (node (lf 16040452263) (lf 900814491930394668) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 9150593983432754987092) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 7305766411889671651336) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 981901273039798324) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 1035953266137808996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3326223) (lf 8191246158425383026700) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 864785690750451752) (lf 2214846487) (lf 2214846487)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 105785658228184424664121374) (lf 1103492970386636836) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440973) (lf 747682203089240090) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597579) (lf 109960223064104) (lf 8781623046772594769956) (lf 1597579)) (node (lf 1400875) (lf 1026943867054456872) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1026930674659786824) (lf 114912724082885) (lf 114912724082885)) (node (lf 16644866248) (lf 828737101985218568) (lf 16644866248) (lf 16644866248))) (node (node (lf 7527046280383705464964) (lf 981894675969933323) (lf 8781541992974418231352) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 963864886713696300) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 981902374967394390) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 8191291192222633558024) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838725143) (lf 126452897923174) (lf 5838725143) (lf 5838725143)) (node (lf 11946770586) (lf 1008926169741606964) (lf 11946770586) (lf 11946770586)) (node (lf 8120901717) (lf 136347898544240) (lf 8120901717) (lf 8120901717)) (node (lf 3309861) (lf 999881586956828694) (lf 3309861) (lf 3309861))) (node (node (lf 4362346525) (lf 112155286732840) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018385) (lf 1103490771766001706) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424599) (lf 936838887815544864) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155205) (lf 963864887317676076) (lf 7969876236634862157862) (lf 1155205)) (node (lf 97318390292621) (lf 8456634408) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 8265123241897275113548) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574767) (lf 7969732104954111623176) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695883) (lf 1117004866834595916) (lf 7969903274725300846660) (lf 1695883)) (node (lf 30239992635415) (lf 94566456623148) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916741) (lf 1117010363385987158) (lf 14295916741) (lf 14295916741)) (node (lf 1040497) (lf 747674506507845644) (lf 1040497) (lf 1040497))) (node (node (lf 5973155863) (lf 85769423487004) (lf 5973155863) (lf 5973155863)) (node (lf 12953567416) (lf 126452293746740) (lf 12953567416) (lf 12953567416)) (node (lf 1117015867454570696) (lf 1103478675124649996) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3522861) (lf 7969759134248457289750) (lf 3522861) (lf 3522861))) (node (node (lf 12013887651) (lf 1026920777309929512) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709823844560) (lf 1103503966845255736) (lf 123709823844560) (lf 123709823844560)) (node (lf 3391845) (lf 882806686598234144) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2751602697) (lf 123154362794036) (lf 7010591507102250238000) (lf 2751602697)) (node (lf 4228259887) (lf 8043600165833586163756) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 8043744303011894837332) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 8191120055436793167880) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 1026938371845161046) (lf 8781650096957661364312) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 918844280247222324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 119855224012890) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3211529) (lf 7231889365801174908940) (lf 3211529) (lf 3211529))) (node (node (lf 120407060603027) (lf 8412634117704157593628) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 900819989488533558) (lf 15235342531) (lf 15235342531)) (node (lf 15101305051) (lf 134701314785312) (lf 15101305051) (lf 15101305051)) (node (lf 3178821) (lf 7674728322658879438870) (lf 3178821) (lf 3178821))) (node (node (lf 94569074278532) (lf 1026930672914726952) (lf 94569074278532) (lf 94569074278532)) (node (lf 119310502125705) (lf 105560633327680) (lf 119310502125705) (lf 119310502125705)) (node (lf 195719848296484) (lf 1103500669518282826) (lf 195719848296484) (lf 195719848296484)) (node (lf 3482023) (lf 972888576092618784) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888546885643) (lf 7969822192339821985828) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 116556688949288) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300426) (lf 963880279876485192) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 900825487650652224) (lf 7305766438277950718008) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 8412670155297269645356) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322191048) (lf 1035944470044786772) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147495) (lf 7674728314962298044424) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 123154631475296) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 116555346772020) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 125352782151780) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 7969930265536739541004) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 963864884028997672) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 963870383332311094) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025195679) (lf 1103512761596231716) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211601) (lf 7969741122048971030554) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573224) (lf 7305703377987562766374) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 123153758814248) (lf 11611234467) (lf 11611234467)) (node (lf 130305886871693) (lf 109958679838792) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630363545428901930) (lf 909801896485847048) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647185) (lf 109960223342664) (lf 8781587028970692018232) (lf 647185)) (node (lf 3691421747) (lf 1008900881645305900) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1008923971792142422) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264353848) (lf 675616912067182604) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 118209782145171) (lf 136348502524016) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 1117012562409111604) (lf 12953575607) (lf 12953575607)) (node (lf 8120901705) (lf 1103473177297993736) (lf 8120901705) (lf 8120901705)) (node (lf 3309863) (lf 6789140491931134230550) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 123151745187880) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118211393167559) (lf 1026920779055136822) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332689952801) (lf 1103483075587145776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440987) (lf 792724797103849504) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1613957) (lf 94565516541963) (lf 7969930279830390702118) (lf 1613957)) (node (lf 97318390243469) (lf 900814488306352172) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8486511192379956658252) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 6494001586253917896712) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433759) (lf 963886874261880843) (lf 7674755370644922777670) (lf 1433759)) (node (lf 93696104730989123407855638) (lf 981884780365135924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804037) (lf 8412724223781565628506) (lf 14832804037) (lf 14832804037)) (node (lf 991329) (lf 909804095509102604) (lf 991329) (lf 991329))) (node (node (lf 5973155849) (lf 900805692213329948) (lf 5973155849) (lf 5973155849)) (node (lf 1597507) (lf 8456634420) (lf 1597507) (lf 1597507)) (node (lf 50033349713947) (lf 1103496267310956556) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326257) (lf 7969786155846221561878) (lf 3326257) (lf 3326257))) (node (node (lf 29140078338083) (lf 100064014286888) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933703852101) (lf 963875881829974080) (lf 48933703852101) (lf 48933703852101)) (node (lf 7181492323) (lf 1103500668712976446) (lf 7181492323) (lf 7181492323)) (node (lf 3539301) (lf 972878680487821344) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79174032212100) (lf 9060728884) (lf 7674674293757002055728) (lf 79174032212100)) (node (lf 7449468971) (lf 819749697698054188) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 963886876006727764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1666396739890462770) (lf 7674638242969750470664) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 117655261069319) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 1026930672914726964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653084887) (lf 8486529217773582450784) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326217) (lf 6789194529629104635916) (lf 3326217) (lf 3326217))) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8412634131997808754742) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 134703328296992) (lf 15101305045) (lf 15101305045)) (node (lf 3162439) (lf 7674737329858134196246) (lf 3162439) (lf 3162439))) (node (node (lf 1026915284114751620) (lf 981896874993221672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270277) (lf 1116998269160849472) (lf 14564270277) (lf 14564270277)) (node (lf 15906676933) (lf 1103512765085892696) (lf 15906676933) (lf 15906676933)) (node (lf 3252619) (lf 1071975465952673824) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 85769423388683) (lf 8781532974780047196196) (lf 1335429)) (node (lf 31339370061861) (lf 1117010363385823272) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921925) (lf 9150566955237920948296) (lf 44535388921925) (lf 44535388921925)) (node (lf 15504023753) (lf 8781325793804024987656) (lf 15504023753) (lf 15504023753))) (node (node (lf 95118293082253) (lf 105560632983563) (lf 7674728341350577111096) (lf 95118293082253)) (node (lf 62126769446953) (lf 954857687458938924) (lf 62126769446953) (lf 62126769446953)) (node (lf 1008921229322158224) (lf 1117009263874408532) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800663) (lf 7453376393276635529224) (lf 8523800663) (lf 8523800663))) (node (node (lf 116558702723204) (lf 125351842578443) (lf 116558702723204) (lf 116558702723204)) (node (lf 136352328261814) (lf 981902372551442484) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288983) (lf 126451354255462) (lf 6510288983) (lf 6510288983)) (node (lf 3440925) (lf 738672804677025814) (lf 3440925) (lf 3440925))) (node (node (lf 6375858207) (lf 1035922479140667432) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 8412697182392592056374) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122610245099679) (lf 1103490771497566246) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375445) (lf 7674674281662374150170) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 126452897726504) (lf 7305739406784581795878) (lf 4630585349)) (node (lf 26941055131685) (lf 1117018059967332392) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 1117002667207360584) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 1071931485487104008) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 109960223506504) (lf 7305793463174249873470) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 1026915280557473836) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 1026938369899003990) (lf 1744981) (lf 1744981)) (node (lf 1121531563521802424) (lf 7969669056758351577100) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963870385950048390) (lf 9329164400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691372703) (lf 123152819290164) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709622509769) (lf 1103489669972656136) (lf 123709622509769) (lf 123709622509769)) (node (lf 3457321) (lf 7674584207470803320854) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 136347495333928) (lf 2886000675) (lf 2886000675)) (node (lf 7896134315035445444742) (lf 100064014712886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025212121) (lf 1103492971191943216) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162463) (lf 909818389160312864) (lf 3162463) (lf 3162463)))) (node (node (node (lf 188423) (lf 109955995041803) (lf 6789194546121779052586) (lf 188423)) (node (lf 792728653582860428) (lf 1008900880973856812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 1026932872743518284) (lf 7449731143) (lf 7449731143)) (node (lf 16040706222) (lf 7674593206973476683784) (lf 16040706222) (lf 16040706222))) (node (node (lf 1187857) (lf 1026937269984591883) (lf 8191291226307494019142) (lf 1187857)) (node (lf 101717107957911) (lf 100064014286900) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 9150593986731289870426) (lf 52232775721031) (lf 52232775721031)) (node (lf 794689) (lf 6789140486433576091660) (lf 794689) (lf 794689))) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 864791191529979958) (lf 5570617411) (lf 5570617411)) (node (lf 1558295504352788506) (lf 1103478675795738646) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473717) (lf 7305739397988488773654) (lf 3473717) (lf 3473717))) (node (node (lf 55528357437477) (lf 1026926274868150312) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101460473106039095364) (lf 8486511185782886891584) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15504007363) (lf 1103500669115629636) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 891820483057057824) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109960827576454) (lf 954863185621057590) (lf 7305793455477668479024) (lf 109960827576454)) (node (lf 11879702699) (lf 8043645201829859950636) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 8412697198885266473044) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007219) (lf 7231952413996934955016) (lf 2007219) (lf 2007219))) (node (node (lf 14027202705) (lf 117656200593419) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813353) (lf 109959619084340) (lf 31339772813353) (lf 31339772813353)) (node (lf 122609976631495) (lf 1035951066711900256) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 7305739392490930634764) (lf 3260685) (lf 3260685))) (node (node (lf 156132597514252) (lf 1008892085954936860) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042086981) (lf 918834387998048310) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 134705073340448) (lf 14832803997) (lf 14832803997)) (node (lf 3342663) (lf 7969903249436533407766) (lf 3342663) (lf 3342663))) (node (node (lf 88858040197222780681601030) (lf 112157300195368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013001) (lf 918844282663174216) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455)) (node (lf 3506553) (lf 7969741127546529169444) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7305703376888051138596) (lf 155653)) (node (lf 819750800901554310) (lf 981901273039798312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 954873079682203720) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400238163494748198) (lf 675614713043927048) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 614411) (lf 1008906381149601846) (lf 8191246178216592326704) (lf 614411)) (node (lf 12819226795) (lf 864785694911365164) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 8412724220483030745172) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 8191183105831576469512) (lf 1859763) (lf 1859763))) (node (node (lf 1269907) (lf 123154362925152) (lf 1269907) (lf 1269907)) (node (lf 4362543157) (lf 112157702848564) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 1117015860944175200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244303) (lf 7969876222341210996748) (lf 3244303) (lf 3244303))) (node (node (lf 120956816408716) (lf 1116978477951549468) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289283) (lf 9150539923744552026166) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701911) (lf 1103486373316771876) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244363) (lf 8781623039076013375510) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 100064618266664) (lf 8191291207615796346916) (lf 1597575)) (node (lf 10920724715757726105608) (lf 119853881704488) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12248998395249496195084) (lf 9150593976835685220424) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15436906696) (lf 738665108095631368) (lf 15436906696) (lf 15436906696))) (node (node (lf 112711552966797) (lf 954873077803057163) (lf 7674737348549831868472) (lf 112711552966797)) (node (lf 106114751766673) (lf 963864885371519020) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 8486484176279750525014) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 7969903241739952013320) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 126452897808486) (lf 1237015) (lf 1237015)) (node (lf 12752142506) (lf 117655261069364) (lf 12752142506) (lf 12752142506)) (node (lf 6510288981) (lf 136347495825514) (lf 6510288981) (lf 6510288981)) (node (lf 3277089) (lf 891795194289324054) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 100059182432296) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 1008928926440472734) (lf 1103512761730449446) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3539285) (lf 882795691481792544) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122437) (lf 136348502523944) (lf 8781478932684030279718) (lf 1122437)) (node (lf 1351106279510458380) (lf 7517061160) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707854107422429315212) (lf 8486466156383682871372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574823) (lf 7231862342004387381256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695889) (lf 1026932871938015243) (lf 7969885260326791331908) (lf 1695889)) (node (lf 169328347856932) (lf 1116987273641803820) (lf 169328347856932) (lf 169328347856932)) (node (lf 186922882998340) (lf 1035945569556414550) (lf 186922882998340) (lf 186922882998340)) (node (lf 8523604031) (lf 7453178237092054122508) (lf 8523604031) (lf 8523604031))) (node (node (lf 5972959255) (lf 864776894657396764) (lf 5972959255) (lf 5972959255)) (node (lf 35738356162593) (lf 1117018059967332404) (lf 35738356162593) (lf 35738356162593)) (node (lf 136903762026697) (lf 1103503963624030216) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440941) (lf 6789149499130388987926) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 963870381587218472) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 8043681241621995257920) (lf 1646665) (lf 1646665)) (node (lf 123709958095064) (lf 1103490772705525816) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440993) (lf 828759092217905184) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 117653515960331) (lf 7969903260431649685546) (lf 1368199)) (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 1117004865827897420) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7231889363602151653384) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731785) (lf 981902372551442443) (lf 8191327257303536304202) (lf 2214731785)) (node (lf 105015642841239) (lf 105560632983604) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 1035947768579670106) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 7969741114352389636108) (lf 3350935) (lf 3350935))) (node (node (lf 10671595675) (lf 864776897878818844) (lf 10671595675) (lf 10671595675)) (node (lf 15235326147) (lf 900819988146356278) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253867162) (lf 1103500666028621846) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162431) (lf 7969849206241004863510) (lf 3162431) (lf 3162431))) (node (node (lf 88255274378863047984037892) (lf 918844280247222312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013063) (lf 1026926276613275712) (lf 119311039013063) (lf 119311039013063)) (node (lf 195719848542244) (lf 1103503967784779846) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539307) (lf 936857579513495584) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 286739) (lf 819740897712504843) (lf 7231952429390097743908) (lf 286739)) (node (lf 8486322024707295297670) (lf 116555346772008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8265105225299742343240) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911047) (lf 6789077433839769534472) (lf 16040911047) (lf 16040911047))) (node (node (lf 1663115) (lf 100064618741814) (lf 8191327243009885143088) (lf 1663115)) (node (lf 16040583343) (lf 7896125292435443646508) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556937) (lf 1008922873220038740) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007269) (lf 7969849198544423469064) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 1117015860944044043) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 1008922871206674484) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 1035953267077333092) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 8781541968785162420236) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 900814488306286632) (lf 4228128799) (lf 4228128799)) (node (lf 125908377215173) (lf 8412679167994082541622) (lf 125908377215173) (lf 125908377215173)) (node (lf 105785658228184424395685918) (lf 1103496268921569316) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3457357) (lf 828746997589868570) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 112159246352424) (lf 8781650068370359042084) (lf 1335443)) (node (lf 58826892337187) (lf 1035951066443415592) (lf 58826892337187) (lf 58826892337187)) (node (lf 130306155323595) (lf 1035937872572366920) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076604459) (lf 855758700152094728) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 1008916274136809479) (lf 7674755362948341383224) (lf 7527046286980976582794)) (node (lf 105564995960976) (lf 8265123224305089069100) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916691) (lf 8412724221582542372950) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 8781587002582412951560) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 126452293746699) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 1026940568519524404) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 1103464381204840456) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 1071939182068498454) (lf 3162407) (lf 3162407))) (node (node (lf 6509830173) (lf 116553870114856) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 1008906380545622070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338137) (lf 1103492970789290026) (lf 6510338137) (lf 6510338137)) (node (lf 3473751) (lf 972867685371379744) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074117765) (lf 963864884028997643) (lf 8191237165519779430438) (lf 11074117765)) (node (lf 130304007577771) (lf 136347898544168) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 981896876469731404) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 8191093033839028895752) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302663) (lf 112159246762060) (lf 7969930296323065118788) (lf 1302663)) (node (lf 34638307581975) (lf 1116987274044571692) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 1117010363386036310) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040481) (lf 828739301008474124) (lf 1040481) (lf 1040481))) (node (node (lf 3825475593) (lf 85770363011100) (lf 3825475593) (lf 3825475593)) (node (lf 12953567408) (lf 7517061172) (lf 12953567408) (lf 12953567408)) (node (lf 1117015867454554312) (lf 1103483073171226636) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211569) (lf 8781415873493153955862) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 1035927976698888232) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 954868681635692608) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859683) (lf 1103489673596534846) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 891813885987192864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899086345) (lf 126452897726516) (lf 7231952435987167510576) (lf 4899086345)) (node (lf 7449485359) (lf 8264961094718503436332) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8265105231896812109908) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 6789194527430081380360) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 1026938369496236043) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 954873077803057204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110882003) (lf 1117012562409291866) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227913) (lf 7305676342096147333132) (lf 3227913) (lf 3227913))) (node (node (lf 14698127515) (lf 8486421093999130017820) (lf 14698127515) (lf 14698127515)) (node (lf 14161633475) (lf 7822338321638029361206) (lf 14161633475) (lf 14161633475)) (node (lf 14832853205) (lf 134701985955872) (lf 14832853205) (lf 14832853205)) (node (lf 3195205) (lf 7969876227838769135638) (lf 3195205) (lf 3195205))) (node (node (lf 125355869642914) (lf 109958679560232) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512009) (lf 105561572851776) (lf 13490512009) (lf 13490512009)) (node (lf 15369789637) (lf 1103512764146368586) (lf 15369789637) (lf 15369789637)) (node (lf 3359091) (lf 999910174259494944) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 963856087935844363) (lf 8191183121224739258404) (lf 1106053)) (node (lf 31339370061863) (lf 981902372551442472) (lf 31339370061863) (lf 31339370061863)) (node (lf 981896882577490058) (lf 8265123239698251857992) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15503777959) (lf 7674521149379438624776) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 918839882200645639) (lf 7674701319752812838968) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 954857686116761644) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 1035944470984310868) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147479) (lf 7969876220142187741192) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295474323) (lf 1035953267681312868) (lf 14295474323) (lf 14295474323)) (node (lf 12886417590) (lf 116555749425204) (lf 12886417590) (lf 12886417590)) (node (lf 5973401685) (lf 1117018059967430756) (lf 5973401685) (lf 5973401685)) (node (lf 3522841) (lf 8191327223218675843084) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 981879282806915112) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 9150548930943806783542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025162959) (lf 1103478676869480486) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244369) (lf 6789194537325686030362) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 123154362794024) (lf 7969786164642314584102) (lf 1089541)) (node (lf 11745452195) (lf 1035953265466703912) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 109959619362888) (lf 121510062301381) (lf 121510062301381)) (node (lf 1630361895557480490) (lf 936823494652723208) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 385035) (lf 109960223391816) (lf 8191327247407931654200) (lf 385035)) (node (lf 1499315) (lf 1008900882047959084) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 9150593984532266614870) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 7231799293808627335180) (lf 16712130777) (lf 16712130777))) (node (node (lf 118209782210711) (lf 136347495825419) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 119855223881780) (lf 12953575599) (lf 12953575599)) (node (lf 123709622509781) (lf 1103478674856214536) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326247) (lf 7231862349700968775702) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 125351036878888) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 1035927977370370102) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510288977) (lf 1103486374122078256) (lf 6510288977) (lf 6510288977)) (node (lf 3473755) (lf 828753594659684384) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 94566456066059) (lf 8191291208715307974694) (lf 13221798021)) (node (lf 130304007577765) (lf 954857684640104492) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989323) (lf 1008918473831350348) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 6789149491433807593480) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695903) (lf 981901273039798283) (lf 8191264204709729747014) (lf 1695903)) (node (lf 93696104703966975552176150) (lf 1026920777309929524) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 8486511200076538052698) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 991297) (lf 936825693675978764) (lf 991297) (lf 991297))) (node (node (lf 1261056277933719574) (lf 918820090991247388) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 4765294659) (lf 136347898544180) (lf 4765294659) (lf 4765294659)) (node (lf 1558297154224275530) (lf 1103512759985618956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375413) (lf 8191147084731138834454) (lf 3375413) (lf 3375413))) (node (node (lf 55528357404707) (lf 918839882200645672) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535120437257) (lf 981890279399964736) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023779) (lf 1103490773510832196) (lf 15504023779) (lf 15504023779)) (node (lf 3359079) (lf 999900278654697504) (lf 3359079) (lf 3359079)))) (node (node (node (lf 900799099506311300) (lf 8456142859) (lf 7969822198936891752496) (lf 900799099506311300)) (node (lf 4228243495) (lf 819749698637578284) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 9150548947436481200212) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7969786148149640167432) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 117655261069323) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 1035937872303685684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 1026943867859796064) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 8191147079233580695564) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 8486466129995403804700) (lf 18143888236557) (lf 18143888236557)) (node (lf 46734412161093) (lf 8486421108292781178934) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 134703462531104) (lf 15101305037) (lf 15101305037)) (node (lf 3211591) (lf 7969885235038023893014) (lf 3211591) (lf 3211591))) (node (node (lf 125355869642884) (lf 1008918473160097832) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502109321) (lf 7822338331533634011208) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 630578716770140168) (lf 15906676901) (lf 15906676901)) (node (lf 3375481) (lf 6494001601647080685604) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 85770362912779) (lf 7674737337554715590692) (lf 1597573)) (node (lf 26940786647049) (lf 117656200593448) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 981894678385999944) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711999689) (lf 693629111553441800) (lf 16711999689) (lf 16711999689))) (node (node (lf 112710479126669) (lf 105562176995392) (lf 7969876246530466807864) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 8043744281021662281772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229187940496) (lf 116556689178708) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 7674737322161552801800) (lf 8523800631) (lf 8523800631))) (node (node (lf 14228357266) (lf 125353654616164) (lf 14228357266) (lf 14228357266)) (node (lf 16644571321) (lf 1008923970718318644) (lf 16644571321) (lf 16644571321)) (node (lf 5973401673) (lf 1117019159479009382) (lf 5973401673) (lf 5973401673)) (node (lf 3473693) (lf 747680004065984534) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 94565113888808) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 981884781841825846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1008928926708973774) (lf 1103492970520854566) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391829) (lf 747687700647411744) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 126453166161960) (lf 7453313359374526644262) (lf 2483134469)) (node (lf 26941055131661) (lf 125352782102568) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 954875278705459276) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 6125057697579801018376) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187979) (lf 954875276826345483) (lf 7969876249829001691198) (lf 1187979)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 1531272257522516036) (lf 1026938370301657174) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 8191029985643268849676) (lf 2007277) (lf 2007277))) (node (node (lf 963870386419851398) (lf 136348502573176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 1117015860944044084) (lf 12819292335) (lf 12819292335)) (node (lf 136904298930391) (lf 1103490769484300296) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195179) (lf 7969732112650693017622) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 8456142888) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1116992771199991862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212113) (lf 1103496269726875696) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244383) (lf 972868784883023904) (lf 3244383) (lf 3244383)))) (node (node (node (lf 319495) (lf 112155286732811) (lf 7453277332776530870314) (lf 319495)) (node (lf 1062946280693907620) (lf 1026915279751774252) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449862223) (lf 9150611993433217990732) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 7969741112153366380552) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 1035944471588290644) (lf 8191327255104513048646) (lf 1140957193)) (node (lf 105015777091751) (lf 900825483422728244) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 1008926171754922074) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371))) (node (node (lf 50029859676187) (lf 7896026204447548293148) (lf 50029859676187) (lf 50029859676187)) (node (lf 6644359235) (lf 864791192469504054) (lf 6644359235) (lf 6644359235)) (node (lf 122610379350171) (lf 1103483073842315286) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506485) (lf 7674674279463350894614) (lf 3506485) (lf 3506485))) (node (node (lf 55528894308389) (lf 1035933474257109032) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039078920) (lf 1008911877164236864) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15504007331) (lf 1103503967650562116) (lf 15504007331) (lf 15504007331)) (node (lf 3359083) (lf 936856480001851424) (lf 3359083) (lf 3359083)))) (node (node (node (lf 109960827576452) (lf 954863182198259723) (lf 7674728336952530599984) (lf 109960827576452)) (node (lf 11879702695) (lf 8412580083304722071596) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 8486484175180238897236) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 7305739390291907379208) (lf 2023651) (lf 2023651))) (node (node (lf 936845489248239752) (lf 1008926169741606923) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3825655861) (lf 954875276826345524) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 1035951067114553440) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 7453313345080875483148) (lf 3293453) (lf 3293453))) (node (node (lf 156132798865420) (lf 9150593952646429409308) (lf 156132798865420) (lf 156132798865420)) (node (lf 97926090784102505085681668) (lf 8043735279319965663286) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 134706147213344) (lf 14832738461) (lf 14832738461)) (node (lf 3408201) (lf 8191264178321450680342) (lf 3408201) (lf 3408201))) (node (node (lf 88859811084653856798556166) (lf 112157702848552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399305) (lf 918844283602698312) (lf 14027399305) (lf 14027399305)) (node (lf 56631493189671) (lf 7453115184498247565320) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539321) (lf 8191102056431446442020) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 286725) (lf 85770966892555) (lf 7969786163542802956324) (lf 286725)) (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15504007367) (lf 6051207670890045292552) (lf 15504007367) (lf 15504007367))) (node (node (lf 1155211) (lf 1008906378532012043) (lf 8781541988576371720240) (lf 1155211)) (node (lf 16040452267) (lf 8043681230626878980140) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 1008922871877861460) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1728691) (lf 8781478916191355863048) (lf 1728691) (lf 1728691))) (node (node (lf 1466515) (lf 123152819290123) (lf 1466515) (lf 1466515)) (node (lf 3825639465) (lf 1117004865827602484) (lf 3825639465) (lf 3825639465)) (node (lf 9076770979996205891734) (lf 123153758945376) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260687) (lf 8781532961585907662860) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 94561490010152) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 954863185017077814) (lf 125908377182403) (lf 125908377182403)) (node (lf 69825364451415) (lf 1103489671851704356) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 8781650060673777647638) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1204363) (lf 100064886702120) (lf 8781587017975575740452) (lf 1204363)) (node (lf 10920724719606218145800) (lf 119854284357672) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1495239061920104460) (lf 1008916276150272072) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136354878750920) (lf 747672307484590088) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 6346382602072256233604) (lf 963880277192015879) (lf 7969885253729721565240) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 963864885774172204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 981902374027870294) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 8191264170624869285896) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 126451354222603) (lf 3691175955) (lf 3691175955)) (node (lf 12752142490) (lf 1117010363385823284) (lf 12752142490) (lf 12752142490)) (node (lf 66526426865737) (lf 8456634474) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326241) (lf 936831191234117654) (lf 3326241) (lf 3326241))) (node (node (lf 14966841503) (lf 105557411659816) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1008906379203444790) (lf 56630687899719) (lf 56630687899719)) (node (lf 1004422578034032798) (lf 1103478677137915946) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3359063) (lf 891802890870751264) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 8456044555) (lf 7305793449980110340134) (lf 11074084997)) (node (lf 1351104630041640972) (lf 8456585256) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8707854109071898083468) (lf 963882477960216652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856897071) (lf 7305649318299359805448) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302667) (lf 112157300195339) (lf 8191246189211708604484) (lf 1302667)) (node (lf 169328549208100) (lf 94566456573996) (lf 169328549208100) (lf 169328549208100)) (node (lf 14564368595) (lf 1035945570495938646) (lf 14564368595) (lf 14564368595)) (node (lf 69826438225983) (lf 8781343810401557757964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3825393673) (lf 1008892084880736284) (lf 3825393673) (lf 3825393673)) (node (lf 106115691389105) (lf 125352782102580) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904298930377) (lf 1103512759717183496) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457325) (lf 7305658333195195957270) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 981884780365135912) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 900825486107148352) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709958095056) (lf 1103496270263746616) (lf 123709958095056) (lf 123709958095056)) (node (lf 3514795) (lf 972874282441244704) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 117657073008692) (lf 8191264189316566958122) (lf 1630343)) (node (lf 3288719403) (lf 7822239236948668891180) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 112158642667596) (lf 13893198023) (lf 13893198023)) (node (lf 7583965233) (lf 7453250292487068925960) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473609) (lf 1008923973335646294) (lf 8191327260602071187536) (lf 3288473609)) (node (lf 105015642742935) (lf 1116998268757737524) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1035947769519194202) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 8191102043237306908684) (lf 3514795) (lf 3514795))) (node (node (lf 120407194837147) (lf 9150449837458353291292) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624729795) (lf 900819988549009462) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253801626) (lf 1103512760656707606) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 954873077803057192) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 1035933474928508992) (lf 14027399367) (lf 14027399367)) (node (lf 1603336999258325028) (lf 1103512763877933126) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 972886377069330464) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 900805692213133323) (lf 7305739405685070168100) (lf 548883)) (node (lf 26940786663461) (lf 116555749425192) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 963880278534307912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911015) (lf 7010438362724686807048) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 1116992772206690358) (lf 8781623053369664536624) (lf 1155085)) (node (lf 1450033) (lf 9150503889449974857772) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1026937270790029396) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007253) (lf 7305793433487435923464) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 123154363039840) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 1026937269984591924) (lf 8120705081) (lf 8120705081)) (node (lf 53332287348821) (lf 125351842627684) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408153) (lf 7969903243938975268876) (lf 3408153) (lf 3408153))) (node (node (lf 6375612447) (lf 918828887084204072) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 8486466144289054965814) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025195735) (lf 1103500666968145956) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490125) (lf 7969732114849716273178) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 112155286634507) (lf 6789167522324991524902) (lf 1597587)) (node (lf 10994466657705893576714) (lf 123152819290152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871749) (lf 1035937872975020104) (lf 130305886871749) (lf 130305886871749)) (node (lf 1630363545429098570) (lf 882780298318970888) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980775231620) (lf 1008916276754251848) (lf 7969930289725995352120) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 9150566939844758159404) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698602707) (lf 8486511197877514797142) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 8191327221019652587528) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 7517061131) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 119853881704500) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 134699301470216) (lf 6510288969) (lf 6510288969)) (node (lf 3211559) (lf 6125057705276382412822) (lf 3211559) (lf 3211559))) (node (node (lf 6509830161) (lf 117653515960360) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 1026920777712959542) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332690018337) (lf 1103503965905731626) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490135) (lf 999889283538255904) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 7674737338654227218470) (lf 13221601413)) (node (lf 95119232770189) (lf 819749693805723692) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9150566957436944203852) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 8781388844198808289288) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433735) (lf 112158642372619) (lf 8191291225207982391364) (lf 1433735)) (node (lf 65424633159703) (lf 900819985864507444) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832836821) (lf 117656200806486) (lf 14832836821) (lf 14832836821)) (node (lf 1040449) (lf 882782497342226444) (lf 1040449) (lf 1040449))) (node (node (lf 5972959241) (lf 774704901304713244) (lf 5972959241) (lf 5972959241)) (node (lf 106115624272048) (lf 8456585268) (lf 106115624272048) (lf 106115624272048)) (node (lf 1794139) (lf 1103486371706159116) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 6789194535126662774806) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 100062672109608) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 954868682575216704) (lf 44535120453641) (lf 44535120453641)) (node (lf 6913040483) (lf 1103490773108179006) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 909828284765110304) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4899282953) (lf 126453166161972) (lf 7305739412282139934768) (lf 4899282953)) (node (lf 3154468903) (lf 8412535047308448284716) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 8412679184486756958292) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 7231916385199915925512) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1035945571099918422) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 981894675969933364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 119855224062042) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260681) (lf 7453250294686092181516) (lf 3260681) (lf 3260681))) (node (node (lf 14698111123) (lf 918820093407363100) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 8043699250522946633782) (lf 15235375299) (lf 15235375299)) (node (lf 14832853197) (lf 134702522892320) (lf 14832853197) (lf 14832853197)) (node (lf 3227973) (lf 8191237156723686408214) (lf 3227973) (lf 3227973))) (node (node (lf 1026915284114751620) (lf 109959619084328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399365) (lf 1116998268758130752) (lf 14027399365) (lf 14027399365)) (node (lf 15369789605) (lf 1103500669920936016) (lf 15369789605) (lf 15369789605)) (node (lf 3424627) (lf 972891874627551264) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1138821) (lf 981870486713761803) (lf 7969849213937586257956) (lf 1138821)) (node (lf 26940786663433) (lf 1008923970718318632) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 981894677043822664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9076870067985174806694) (lf 7969669054559328321544) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017446539126980612) (lf 1026926277485690944) (lf 7305793459875714990136) (lf 81000834017446539126980612)) (node (lf 62125695672361) (lf 954857686519414828) (lf 62125695672361) (lf 62125695672361)) (node (lf 941365585509941392) (lf 1117009263874359380) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147447) (lf 8191237149027105013768) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474309) (lf 125351439925259) (lf 14295474309) (lf 14295474309)) (node (lf 136352328261814) (lf 1117009263874179124) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 125352782200932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162395) (lf 8781650055176219508748) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 1008900880973791272) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 963870384271835190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025162911) (lf 1103483074916057126) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260753) (lf 7231952423892539605018) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 125353386082344) (lf 7010591501604692099110) (lf 872488965)) (node (lf 783720904639398026) (lf 125351439925288) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 1117002666804641864) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 972852292208558088) (lf 15906676941) (lf 15906676941))) (node (node (lf 647179) (lf 109958679560203) (lf 8781623057767711047736) (lf 647179)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1008923972731666518) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 7453160222693544607756) (lf 16712130745) (lf 16712130745))) (node (node (lf 819742003734659206) (lf 9060728944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575583) (lf 1026943867054456884) (lf 12953575583) (lf 12953575583)) (node (lf 119311441764553) (lf 1103483072902791176) (lf 119311441764553) (lf 119311441764553)) (node (lf 3375401) (lf 7305649325995941199894) (lf 3375401) (lf 3375401))) (node (node (lf 2617548835) (lf 126450682724392) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 1035927978309894198) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332287299617) (lf 1103489672657010736) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490139) (lf 882796790993436704) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 100064618266676) (lf 8191327237512327004198) (lf 1105927)) (node (lf 130304007577741) (lf 963864884029063212) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 1008918474234003532) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 7231871349203642138632) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695919) (lf 1008922873824018516) (lf 8781560015069509140550) (lf 1695919)) (node (lf 105015777091763) (lf 100062672109620) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 1008926170412744794) (lf 1761367) (lf 1761367)) (node (lf 925793) (lf 972854491231813644) (lf 925793) (lf 925793))) (node (node (lf 1261056277933637640) (lf 1026906483658752028) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 5033730115) (lf 8265006136212335362102) (lf 5033730115) (lf 5033730115)) (node (lf 1558297154224275482) (lf 134700240994326) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391797) (lf 7010591492808599076886) (lf 3391797) (lf 3391797))) (node (node (lf 55528894275619) (lf 963875879145439272) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 981890280339488832) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789635) (lf 1103492972534120516) (lf 15369789635) (lf 15369789635)) (node (lf 3408231) (lf 1071957873766367264) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900799099506311300) (lf 900819990092513334) (lf 8191183127821809025072) (lf 900799099506311300)) (node (lf 7449468967) (lf 7379562415175108132908) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 963886876946251860) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 8191147077034557440008) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 1117010364392734806) (lf 11879456905) (lf 11879456905)) (node (lf 1515577) (lf 109958679560244) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 9150612004428334268512) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195149) (lf 8781442889593360089100) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635340) (lf 8412724189696705167388) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55530505183301) (lf 918834387058524214) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304989) (lf 134704133701664) (lf 15101304989) (lf 15101304989)) (node (lf 3227975) (lf 8191246163922941165590) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 1026932871938015272) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 8043699260418551283784) (lf 13490495625) (lf 13490495625)) (node (lf 15369543845) (lf 6051162634893771505672) (lf 15369543845) (lf 15369543845)) (node (lf 3408249) (lf 6789149506826970382372) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 94560953106443) (lf 7969885242734605287460) (lf 1138823)) (node (lf 31338833158153) (lf 1008926169741606952) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 8486511190180933402696) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711983305) (lf 6051225685288554807304) (lf 16711983305) (lf 16711983305))) (node (node (lf 112711552868493) (lf 105561572507659) (lf 8191237175415384080440) (lf 112711552868493)) (node (lf 91882494582086001678942224) (lf 8265105209906579554348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1728595) (lf 1117009264277127252) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7969885227341442498568) (lf 7986798679) (lf 7986798679))) (node (node (lf 14228275332) (lf 125352782102539) (lf 14228275332) (lf 14228275332)) (node (lf 12819259547) (lf 1026938369496236084) (lf 12819259547) (lf 12819259547)) (node (lf 8120901719) (lf 1117019159479058534) (lf 8120901719) (lf 8120901719)) (node (lf 3490077) (lf 828744798566613014) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 94565516541992) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167501956) (lf 9150566945342316298294) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8265145767599913156766) (lf 1103496269055787046) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424597) (lf 792723697592205344) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 9060614184) (lf 7674674288259443916838) (lf 4630618117)) (node (lf 24741897609229) (lf 126450951569448) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 9150539935839179931724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 6272631650169745866760) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 963882476215304203) (lf 7969885257028256448574) (lf 1187975)) (node (lf 1387139475112869924) (lf 1026915281496997932) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 186922882998354) (lf 9150611998930776129622) (lf 186922882998354) (lf 186922882998354)) (node (lf 2007261) (lf 8781325796003048243212) (lf 2007261) (lf 2007261))) (node (node (lf 7896026205551422750854) (lf 136347898544139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 123153758814260) (lf 12819292319) (lf 12819292319)) (node (lf 136903762043081) (lf 1103492968507588616) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309867) (lf 8191093041535610290198) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 900819985864507432) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 100064014762038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 1103500667773452336) (lf 123710025179345) (lf 123710025179345)) (node (lf 3277151) (lf 999890383049900064) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 116557292929076) (lf 7231952432688632627242) (lf 581639)) (node (lf 1062946280693907596) (lf 94565516607532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448523) (lf 1035940071998275660) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 8191102041038283653128) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214731789) (lf 116555749425163) (lf 8781650087062056714310) (lf 2214731789)) (node (lf 105015777091735) (lf 981890277923356724) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1026940569324912730) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 8781388846397831544844) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 819740902544556060) (lf 50029725442067) (lf 50029725442067)) (node (lf 13356277955) (lf 7527172402059630149686) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066907) (lf 1103486372377247766) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522869) (lf 7969822184643240591382) (lf 3522869) (lf 3522869))) (node (node (lf 55528894341157) (lf 105560632983592) (lf 55528894341157) (lf 55528894341157)) (node (lf 119310502125765) (lf 9150593972437638709312) (lf 119310502125765) (lf 119310502125765)) (node (lf 1035953273856082082) (lf 1103512763743715396) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3441003) (lf 972885277557686304) (lf 3441003) (lf 3441003)))) (node (node (node (lf 106507) (lf 963870384875814966) (lf 7969876242132420296752) (lf 106507)) (node (lf 12819243183) (lf 8486367059599694495788) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 981901274516242516) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023635) (lf 7453313342881852227592) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 119854284357643) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 981896874993221684) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 1035951068054077536) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 7674674273965792755724) (lf 3326221) (lf 3326221))) (node (node (lf 10537361549) (lf 1008892086894460956) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 8486457137089800208438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 1103473179177041956) (lf 1826911) (lf 1826911)) (node (lf 3457353) (lf 7969930271034297679894) (lf 3457353) (lf 3457353))) (node (node (lf 88859811120682653817520134) (lf 1117004865827602472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270217) (lf 7896161336625625464904) (lf 14564270217) (lf 14564270217)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3187075) (lf 6789167521225479897124) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p29223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e3a38fc7c70e3d1f763f587e08fb71fac3ed478d8fd61e323bfc7eb0efd1f3e3f587ce8dc3201437047d5900a1f723e1c8050fa91d9e3b387c28f331d9c3cc47718ece1dc23e0c7c10fd11cae3e0872a8f7f1f9c3df47258fce1c92009c80100251db6400876c8e53200439446738fe219ca370c7ed0ce5004e37080128dbb1b7400951b380ca46ca8afc6a722bd44d60459134881f023420740af810e02ba055c087015508160328204882302342084415811a1052104c0650411081e0328206841701941054237811608da1dec067077904de0318136827b018c09e413f80c604fa03dc06100f502a604380a8814f021c05340ad810e02b209dc063027504e603181388bf31a342fc44d58d1e135203bc06100ed1aee34586ba822702240894171811205c21dfc067077d0f0603383c08777019c1dd511986ce4462883c047220d442e07c910a841b01941065211851a4682907c75b0e8f1fac3a3518d8c76097239ed18d0e790f0e03383c2a41b161c2c08baca417168c2d29209895e15a23c3c7670f0d1c5e3ff8716a40f0414019407380c201ca8f9c28b00ca47ca902c3b50a0d197e143865ea407018402380768e0f11b430b40bb8e0e02ea8bdc04300c245ea900c0fb08c203628ffc6d119dd47f607d846301b147ee3968096a3f303dc8fbc06300e501f6024807ca3eb199424151f38c1e081a8f8c7730dd147be02c80850dca47728f6c3c5093547ae3ba878390021e0a8f4c08b04f60362209c08d0825105e0468416948b2904522864d1495479e1ea8480a3cb031406b82aaa3c7118c2d351e1818a0ab28eec44b00b20d648ee51df80b247761e783aa8e0b1c1405d51db8f22120a8ecc465050e196a382c7050dda01c2385c70b0175475e268854ca3ab030406982aaa1ff16cc87f47018e0202ea0fac1f503f9474e0288118a3a30354069865aa39f01440f551cd8b66121a8e5c0c101a60ab2381c01301761c0c370473f8f821cfa8e4c1030fe7018c0d284f502711dbe3f9876ea38f06fc12f51c587e60e5a3bdc7670ef51cb639680baa2fb02ec8be8160a1ff02ec24390ff0e01470e0de9184a3831b2468b51bf8d620c628b6c10300c645b28dec4a50b02155a8ddc58119f145be032916e845f020c11751a980c246a28dcc2e1069546de3cc87670dfd46d639f87c10df92fb63658beca333021c079825323311b8e3718798a36709f410251b18eb61cee3f5873aa35f03040668072a2df09f48b751ad8eaa0b025a6c6cb169946ae1f38496a34b469469447098e1202ea3cec8030f3946a607b8072a34f1b6469351a58da2349a8d1c4650cb5468623280d8a33f11c42d1519d851a196a8cdc23101761c0c39e512b808e44aa8bcc06101f20ff403d47318fe61cc2376c7f30dd944a6031917885bf018c0d182df22f11c360308045225104be02d80bb0e1a04ba37bc8010ded45d633991750f91466602680a6a30f200439e41bb80ba06ea399c18902ea02ec04a872d8e021ffc37a46e58ef61b8e05d86e50e151b7e39687330dbe1b8c3748779230d465e38280baa30f461c038519581760eac38287778fe61dda8c9c7330f821de28c8c4690b4d06ee0dd81fca217011c8855189a31202ea8c7c093053a1bdc8c6c8010e9901ce0228072a317023422f80d88e1b1c343f98704a3131c2415087518dc61d428c3c00907554616144806505ba08128c1c1dd195945de8bb872ca3031ffc396517f80a244b238cc8010e311dce3ff8772a2fb1c64381c8010e0545ee0788072a2f3040c09b51778ffe1ba28bac8050fd9445e0469116a2e71b8c39941f58e6602ec371870883db07b400d81f487eb0fd403c517180ca0a248b7c1bd040945b60d1813680f3018403c516b803a00c40f55169a2ca45a203ac04900e945a656686cb1591459e07b82aaa2cb1b248b1c6d11595458634783890af213528afc68f0a721aea0e4c1c703921a2204ec09d088d1d5e4018756a2bb1a7c1d384e4a2b7035c2d251598d521a2c18986baa2af0704019515585362aea3b0c8050ec1454e0fc9052a2a3128c25f514f825a0b4a3f7c7ef0ce51e7e38d87138ff21e7a373c6e70e254536037851d1c2d452e3cd87b1900a1ec28a4c5770309451e3cd87a7900a1e9a8a2c32706520aec11b51438582450638d87598ff21d6289fc6cb157d44f6016802f0bbd44ee2be809d030944e6351851b226f04b42735135850608da24ec37d00261dac3ff86dc8927124c062849ca267144425084bca26300640178396a25f0c9c195808b037e0a1411b512d80c203dc039512b80c244a61ff80788a130d9c2845127811a119c1b38416a24b040c08c51238c0e1a22890c119005a07c23b2c7ff0ec9447e1de911d8c0e1844344511b8196034401941c18382070c344511980ce119c1dd511788d2105a88ac6a70b39444e33e86830a09444603080728f771ffc3dd510f8206046a886c575088d442e03083fd00ed442631d86c2a20f018407b8076a20b01841fb8076a2071204880c77321ff1ffc3c850fd85021972284c08d08ce103a281c5090cfe140a2d0c5bd0d8516762d080d50b3901d603080f907e201d287dc57d0d851f2e40187caa1f319e487bc63b21eb15d436150f3880a156a878c48b09220362089c11302e143be25584ad006508360e28283041943b62c084a50aa9) (ReplayFast.packedGroup 6 0x6749b2c4f702711e1e1aa83c907511e1606e84550aa20d5c20f84070f0a1e1c376876f0dfe01c41bf81db012d4d8e08f811926c315ec26a40b9875602e40fe5219890248643ca535580864d521fac04907e94d7e225841b080e0df43b78784a6bb446c1de535b88de0ef29acc361081d4d5e05390fb015546d613391b4a4df15bc205926ea6ab03c403b5353861a0c144dd53518a76170c96590f0a69f123c2e3534d88d60dbc208534b8fba1ed29a4c13905e94d1e3af87fd0d654d1625393438d5e1a229a0c04500f14cfe2a291608bd30de426287a10f4a1f3c3af85e9267b19bc161533b86f24bf62e885e28cd319a433592fca67315dc2e3533783ba0b0c3ad875d0f9e1e8c2f2866d097d4cd636081852667012c05553318f1e1f42997c6410ba618ba996c63b014a097a855d0a11d0e0f2c855532b9caa40e41e5903aa65317442f29327925a1f4a992c1db0bd53ae629f92ea9d6b4c9475c841b1d694c9620e841f1ed54c8e29e92eaa64312342e5531f8ce64c763d184bc888715f4221531ba5e21d7298cc54109a94c5e2f293158f9e1d6a989c2b305814c460438089229148163559204a61f19543e08708a61b14ac359530b83b64bca3fdc4bf0f461fec3595309880a18ba983c4050aa94c1604680890ada4bda8a7c6a3229d4c0e2508515097d4c062739147097d4bfe251852525fb12fc97dc2c125f31d7c3d24805810e009c00b808910094bde2548568a5eb076c95952f38ba21792978c7a3097d4826046808924114bbe043808925db1b040c252eb8d4e1aea372c6e507514ba614181c5040d4b8e13e92e293cf28244f8837713cd4b9e0e581cd0d114b9634481cd06554b8e0de8206a5c303ec24c524786be491a96fc08508aa1c0296ec0e101d637d296dc5af0b6e3aaa96cc213036e078a7f6c2e5026d3fae7f690e50b663faa7f6c5ab0b6e3fb296bd09d07aa42ba96ac46f07814b4e36486d11a414b4636886c918712fce36a8bf30d961b3c5f74bf39a561b645f946d58da21b2436a8bf0a597018c96552cf895e4a6a966c5d10bd12ebe2e785d3175d4b2e0338502a4f311341e79279075d4b262a88406a36b08f48da52c787b20f547b652c580a2047a8dac093236a08ba0b0c19102020582961c08b050a0362960c5db0d5a1a2239ec267053a1cf411752bf833a042c09f52bd88da0f021cfc467073d4aee18f9238a573095c157c0f301550aa615780c305514ade19982b506494ad61a891fd0b954ace2e785e4a563128428784bea55f1f0c3e452ad8ae61b0a091c57309a90476091801902394aae3cf817aa55312a48b052a7850a0d02952c4a909a90e7e1b383bc872b0e5400e839ea54703d4055492d8ebe0afa493c92d0d96249a950c38f0bf14a7e3218632a53b15c494dc16d0ac94a662c18558a52f0204042928709464a563d98713097d4a4e3b68792a52317642eb8032a51f12a42b1528d837e08da945c08501064a262e88634a50f128c2ad5285803207aa941c56f0ad10f7e1af83df07754a0602780a8a4ff01440f8527d8dee1dd293dc3ab24f347c403852778d1a07c293ac0e1083e00fc3f8527387960f4483f5271808602a2937c599095e158a936c63b0889157e2af8112a4d70314061865aa20b03dc0249104a4d3067409b5267895e15ac2c78562a4cb0d7c27f9228a4c7038c01f8421012d4986155925f81ae125a1fdc3fb00f5497607d82aaa4b700e403850d587f2126a869d0d5089e116486950d5a1c6113486a52598a9e169a92bc5790d1e1b0a92ac57b0d850dae1b583690d11494e21b86c2a2fb020c138917ca403095c90052518f661552927c747048549368bb81faa327464c0ff524b81f60ab2924c46d0785491e1f083bca48b113c380524384fe0aaa920c0630346036291fc0f3055948f60168118a477069409b5239a4660d02153c281054d48de14082aaa46b03ec24b5233856a0caa918c33701b147f613f81a723f948be29b84a722c148b62db8480a4570d541d452118346018c90842e985d20b943445193a3260eba914c46d0775489e2108094a44b03e4888522388c20eea910c0310731487e34586c2a3b71c048ed521d851a197290dc35f078548663768070a42f0d7c1de52158dc21d52909c3550755480621d80aaa3f71e4424051ef851a0d023d7c7af0ce5479e2d4854ca3bf03d421c80aaa39b0d941b18688832b0654380518f8ec21d52890c2590d85447e134820f1005201608f857b0309200e070803d04821fe2179c2f302712006023911086631b2c19847ff8206474a179c6af05d90bae175868105e51fe603f918e8fe301fc8fd41f580ba07d2399c0df0e651fbe033911e8fdb114c8f746df80be1b7a3f5c0e923cd1fa622791cc8fcf014489047e180ce48023ecc44d23bd01c602c807082c302040b041fb80ba07ea04bc07f012d08c6041823082c702040b143ad80be0eb21d5c05f0755024e03f80928813021420443a980be0ea21d8c05f07610ebe02f83ae83ff01740ff41fd80ba07f2203c085080d025603f8094813301fc04c47cd8ff21fba3e3c7f90fb11eae3fc87aa8e231fe438847818ff21f323a1c8030e851c063ff87008dbb1ffc36e47698ffe1e023afc7690ebd1d2e3b4874a8e431da439047158ed21c523dbc7c70f6d1ebe3e387ae8f471f1c3d1478f8f8e)) (q (ReplayFast.packedGroup 6 0x133c09380131ce61cbe08086c283f718ac31485d50bf1040606780bf0c5618e4155401380c6018470a818b00ca396c0db820f01d6004c080412780c201fc0408dff1c4606b40bf8806820309a402b870922e6049c0fd401380ca018472d826900c6385406880cd00ae02dc1d2845303fa3a8c39780130202388c422c5610b4514b643b83c50296018c29691d7108a0f2c81991efa6e205047b5473381021cca819c14b23ae3fc606880bf09363f72422c0d1017e019c422849b1fc9211606880bf00ce018c24d81411ee514b6369852d07a20f2c43b83c50296034405f80650046126c82990cd1eb2408c10988449fb33dfc0a08fee9eb317dc93f452d82963d6429686cd12793d6643b83c501a202fc033849b21b13c9e355939092331d5c163490183163e2a46ecf5902823f2a46cd0a50cd70f2c84d44e58ce219ac27248d782823f6a461c5f30d85224e31d80a5088d21de23f814b10ed22161ac840690ff077c2f548778da624ca008c7031cf9001e008800724f520c62e785e28e070f3c1ea90968297008400a814b023d138636b89368297052c35c8f2701a2033429c85450b4a4e0c2708061079e0f1c2688e96824f04a40938702905b008400a811e905749f404a4829804a00542f9839a89c3019c031806121523a840a38f76859b18e4361414b89c20b348ac814b1e4e20a49bc93a09053138443b814b002a008c0f893a104264e8a270c87f02963c9c23a806700c220d441584010c3e18741b9883f106e20ec23e85cf105a178c1c487d110621e8c26242cd82963c9c06780cd017e018c2708885104a4e844148f29055a20fc1668fc70cca3f648f78ff2910b21dc0a580cf017e018c15693a1042e3d4c0a08fc689c321dc43f814b1e4e138405f80cf002a008c9d08213042e4e8c0f8861f11260ab47e344e18d52019c0318021002a20a47948fe7273a138243bc87f0296033c05f806500c200540118eaf1cba4e247f888771c6e224c30f82ad1cea07c4725820f105121de03180611c2e008400a915910ee4e749bd4877a2b201940308e5d00c6385c00a802310ee07c4725820f1cea0d1c74682cd10ae0774444487f82963c9c9c2806700c23abc1e790dc90d7019c03183cf10bf3dd40a08fe689c311d40338061106a20cc41584e10802187c30e8373107e20dc41d847d0b9e20b42f183890fa24c74418414b829620d428d938b0d4e20ca42cc06500c616d60a4814f1e39052e2da814b10b116d62da814b90be1adc0a5485fa2b2235c44288dd0c3a4e3c9d5887e8b6b3c9c00a80230b6a1aa446b885f1186187c0f89033272d217e435851b0a4a218c9c8885e918711d403380610802187c480891908fa230c1c4852511b140ce0ee80bf019e0ab40318061206639040a48f30a067018c03082171c0e22be0a28e248b6b40cc457861d1e4e16d49c648afa0663c9c06780bf00ce018400a802326f207c445783cd07b2391c10782ad1ce14de630c8877271a11fc44681f9124940ce79393790c3e02fc06782ad002a008c0f890329e5f137c7975379a75222be2da88aea0670c549bc4ff99ff2087481953ab8d4e4e429d4c06700ca01841e683d91cb122a69d4850f0a4222a29d4c8af0a22239a9d3d215057d21de30c861f10ed4e9610782131ce94c9e99392b291af4e4c9c888d6a747018c03093999e7a392c0a08faca71720d49c5851b272220ca9cbc015004607c401093a1272e047c9c893990a3620d443581dd12014e86032806300c239749cfcf4902823ef2442c021002a22149ced391023d4e5e032806300c24e5a9cdc2b303ba173c95986a122e922169c9861f2732005401181f100ca018c28d8885106a21ac480812d03ba3cba9ccc015004607c4032806300c220cc43188eb03ba4e5e71e939582923cba9c9d39311ce14bc45453938a361474457539180ce018c253850691bb237430e88d791ae14a429288ae91af235c29788a291bb4e2c9c6852511ba07e443d538d910a07e4481538b906a14944184ff181a2033435385a49e4f3fc4793938581a203342d2806301a2033403386a70a0e12bc2d14ff19e4e4e340318f83270a4e2c0a08ff0a71b3c9c9c2938d2716018c0a78f2aa71f146c442890303f220d29c6cf27270a05249c5c06700c601847578e1909be3a829c2c0631e4e019c281938491df1aa435d487f91de21fc0fc8832a7130344066938882970344066806302964e2c9c6814927123d829c6d38b01a203349c490b4a717052c06880cd00c6051c0a98f8327134bac2d2414b81a20334031806125d616947578e85029638627c0ce05029638aa793cf811e4d4e1e0a08fd49e4f1ae406880bf09363c9a7c0c0d1019a14fc2d28f80905320d40d888289f03018c03086b907f242c47c081471d554e1647c86cd11cd4e0e45d86cd115d4e0600a80230c6e18ec0f9537f8eae0b02449c8af0362224a9bec5710d854dee419812d10494de603280611caa40c410e8ff69163085c109900290ef21dc0fc88b0a6ef0bf4180882090b32164414830510412166186830710b13c9e03180611e4e3d7474081411fa13c9e03180611e4e38540a18e349e4f05340a38f26a6eb085c83753738d3e1ebc8ae537181a202fc24d514789424ac48a39138a6df0ffc03d536d803608129b5c26903e91b7e36f81fca6d31a0c34381cea6cf) (ReplayFast.packedGroup 6 0xf14315472f8f4a1d7c163435b905a13440664101820239f41eb909682030f441e48e7a819b04040108015109604041e280cd01a202fc7118494819b0404009857f2596019c011885f0e5e03343e2883321b23f9c1ea85b306b64312419c3c500ce018c45483d707b2430c7b984d309ba2342397c57f10be4b2c1e280610e5e22a41e883cd09b60f2446884d31d251cbe2bf92cb00ca018c011872f07960f3c86690531efe3d642719023042620ca42fc021002a212e2bb857302351cc61e790ae8b770f648524101802615fc2e283c526e215fc96581010b764e4c397c57f2596018c0308e371d52385c2d984e311cd16ee03183cf07a23f62080c3c526e215fc9658067019a4e4c43590d8819b15fc965806700c601847188e9f25b6384c26e88e680270f1400980cd0e621cbc1e783cb07a2212c08085cb078a0f3c1e583d1109616ec06880cf017e379424b484b90ee43442de90cc82031cc439780cd020120a67c981751dc918860ef82c7074b4c542f54101878a0f2c1e885bb02020e922ddcdff1bb504061e883cb078a034406780bf00ca018c02b80230d8616ec7b6904b24e610b407382691fbe125c865818b083218ec21d8453046e3c140809062874b0f441e583cf078a01940318057004a005401190531bde43347bf90890d863d6407382170be620a481183990c4200e420c863b087a3c4c120884b07491cbe00980cd0e62019c031872f10be0f640a48f7290bf019c1e290d907aa38fc86241bb84de06ea397c731019a018c033872f10bd16ee06880bf0b751cbe39883d700ce1cbc466c8cd1fb5379688482aa919b019c03181411ecd040601b81008e5f02fc1e280d1092e004c06687310e5e16f46ff92528e5f0f1406880bf00ce43746f283d707b2431c86d88cd0e5d1cc60668013078a019c03087311ca23a7c74e83d31c7e3a3a728c061078a394475483c71c7e3a52425c12b1095394603083c5079a0f247498e3f8b9621de012801509a615d41cb47318e6221da3a6c7290e9921de05f83c501a2125a398c013019a21dc7328e511c7d0e9613481b704821fc404b83a50df21cc40fe4e5180ce01846a18d3d079234ea71fcea1083216f41e280cf017e019c031806100ae008c7538e9f1c2e38dc7258e9503160104361842d0c7610ec75282ab046e38042298e751ca2037c71f87f09d4f019c03180611d4e384c0a28e309d4f018c03083c91c2205147174ea3841e4daa750c01500464e0493b85a0915f381c4578e4a9cef05147044e5180ca018413482671ca139961e28dff086e004c06685a110ed38fe11e82411c7d188679393ab0c4137fe01280150d1e1a341cd4877878a019c0308eaf1d420f341e48eab1d2e21dc466c025002a10d4269839690ef01840338ea11d5e0f2474b83cd1d5635141e280d1017e1cbe36185bb886e125a066c013078a018443b80cd0b7e17047428e3900c2351435c85bb0e5e39da2ddc06300c238640c580eb01a202fc24b80611a8a3f7474b86c3083201840328e5f04d2019c75080cf00ae008c216863b08763a9c11b8e0308a639ac01f8101847a1fc2066c87700c204040668eab078e3f7474b40cd802621dc08083c50b7603341e380611bfe23347ee8e7a9bff01940308fdd1cad23366ff84e5017e018400a88cd0d7218ac31b86390bea02ac722803d1bf537fe031806109ca23347088e2f031603b435c844d00c2015c6ff8e65010609bc38086f50c56034405f8061004a005431b86390bea02ac2088e451bf63a4411f841d012d37fe0678023046e18e431548cd89a220a2272c021002a1b0c165c68f023d033600985bb10ee01846a086c310ee018474086b9078a23e443b806100263a0441684d11d26131c35c85bb019a0184010801502320b2c272856102fe232e751841f1bfd13960688025082215a2165c8cb0d922332066c0cd00250406080887700c2019c0098ea1019b03440668021002a169c29a811e820321dc03080671cfa1ae40098ea10b1e0b2c030887700ce018c7098e7d00263a8435c83c50b7604b4272888f063a01840338d3d0d860404439c3330699139628686950d661fdc3fa87570f4e139436482c110e521de0098f7710ed10b606880bf085a125a7bbc3cb07aa019c0318fe10b7e3ddc0a08fe89fc3019c0318f7302823f9243bc87700253f76268882c9217125c47cc6370c5521de1e280250042005443b84d107360e5c08d88d78d1a18dc87d487780ce018c43b83cf11ae3d9a43bc87711ef3dac0a08fdc90ef16fc7b781411fc120d610990108027004c0a5852d8a5a242a388c0bf23d90d6e7ac835b0e211f16033806520a24ea48274711a03e0f6480e452d8da224121adc21310690b3e06880bf092d0b2e29688f6825f17fc13b91970eee0ec4007835d06b604bc16782cb0cb71acc37087f48a5b1b2447c40138b5214b443b801300c2019c2d483c526e23a72009c52f002516e63ad873b0449004e296887700260f1406880cf017e018424d865b1d59004e31f814b10ee14b400983c501a202fc033806500c20054011849b1d563924754854b03e218a427985ef0c2d004e2968877002614bc2dc87c50e220562711c5791059201e341867d0a0d004e1e280d1017e14b424d887700c2004c093c52f1d51004e03088771d5635041e2814b23ae3a4c2a683550082))) (q (q (ReplayFast.packedGroup 6 0xa7e00188710c661e243a084190d820204042807f0106198c42987b70e3a1ed4214881b053e215447f9127082610542ad92871dda117c1b0836d094a237c7788eeb09aa23d41e38537116d10a6040807f02f50a7e040807f10be0a7c06b846b08ce08dc01881cd082a05b42b28ec11d8e3b0c33f8840853f104c208836d253502de00d801d016b08dc06b8410800721c431987890d82156400180f50b8e241c3668938800724bc001874108324cca058c16d0acd000e3a086c10d7a02c400180b7016a021403f8083047218e4890825704a2246c833900120ba4a2c0ee87e3053e1e3c3a787530852109c376879906ee01c424388b71cce16ac1ff90648ab321c43198789125e1d0420c86c1113e031407a84130822171c00e8559108e215405745598ab21d0244fc7410832198c05680ab0036007420a841101ae08dc42ac6c1109f05b42b286870655198e4978741010a01fc31c891b25161f8c3c78429084e0dec1bb847511be22dc3318559920e021403f863912364a2c3f1878f084e16c42ac46638d82198a423c0c3018a08dc01884108f1318cc49788710c661e22420c5ff0c2e249a3c4c7410afe156420c86c10f1218f23dbc07f01061d1c12381d910811e2604280830f6e24d442387890faa18d42e98619124d212623684f107bd211e3db8935010a01fc214842708ea211c42485cb120d212623c8848908f211c46f83751093187c45b48478a8a150c45b8479120d1ede36489388ab31b04040808500fe18e448d928b0fc61e3c3db84290ab20dcc1bd837711fe237c45b84a909aa15042a289070da624d2319c8710c661b2c498482f8d961b6444f478b86ea109c3c5871309891d1618582c68cc715042e1466182da2362319c7410c660214041866125164a7c3314667837a0812331c8550c72247a330c7410c661f7c3c086cb10aa18e448f85d110a2211a319c08500fe020c33086330fca1f8c3a5878f0cce0912330c07f0106198433182448cc3021403f87490f1e19842134741810a020c3a086390c6e231c46488490e8a4a7c467474580fe020c3f2874b048a0a5c41747418e8a01fc04188c50c76213c48d89170e82091414b88388e83021404187410faa4a7c48f4e3f856a0bb2428c1dd0bc91d163a288510c76231c94585d10fbe1e042f281dd105d2146428928b0ba21f7c3c085e503ba207a3a2c07f0106077c12387450eb21e042f2866f058921d62a186ba90e321d44384e238f021792333c667084d381629b84d490eb1b2c43a4dff84fa082a6f7c1db044a4acc616c7cb0e712796016801903e1255e16c820892a306f4104400781ce001a1d6c3550759253e07a80ac8dbf11ac32f4007800e1b7a4a4c4711287069c2d1494186f64b32494c69f0d2a1a6c691490b920630c43208c34920719143218c2c91f30dec1bc89e491ef03c493848e7808a443a0f7c5f7037e07ba46cc4a90ac9234634491cd119b1774019440786ae106c20348a98c1a4d6a42fc1c52269015e7fc821700ad21162348844906720cc42f894f03ba254242fc1d903b6255a419c9411292077c4a1465982060b6c09b46578cae035c32c48098cfa19dc34181c904fa081a388c3d3084200fc071844d06aa1c443c387750eee1db43ca837d0a4a1202388c3d3084200fc07185150a360df494984808b83145428d851f191504ae1aa844d084200fc93187f10df204ac3bb83a88a9703dc9b7452d80f601e4062801d077513962bf85c4885b128c25e435b836e3a8a167c0d1004a10bc208426fa2e607f20d7c54f0b3d04be2b08170819f170436140cd80fe021477140678cfe1a1c17a405784264012009c0d104de02fc1e2849b059e0d6c0338061002639f473d83c71d01004e1ad82cf04de0334009806700c21ae421680571d3a16cc296405786b60b3c06686b9078a004c2bf806700c609bc2a5854d098e142c35580cf085a135c419850d00ca018422c88a900ae0f1c2d98e571d3217fc481405780ca018402b8e5b1d5a17fc4818929101206bc09740cf81a2033c32e442d80ce01841d8ce2f1c6a0f1c718426f819a004c272826f059e0184715426f885a0b3c1ad80cd00260f140338061031e1c4469b8e7d1cf611641e383551d0217041d8826f10be37e2137c6ff01a202fc030805700fe037c01f870b04ea09bc24b8e791cc6106404a8175064238821d8c06100ce39f40318e0d09c6116406880cf0ef60ec42fd85ff0cba3a1a42fc6c301a202fc21d84968e23033400984e58afe217c27283c50d721c42454c06300c23844435c3c71c291c4636088a90b8d10b6167835b019a0f14033806500c2396472a8e57078e396c2e086b900c201946998710859f019c0328063059e10b47a381411f711c4645486c2885b0334216886b0e221704272471181a21c44435c86b07aa0b3c7f0442d919a21ac01d83d5059e0d6c00983c501a2033c05f806700c6015c01188d91eb610b40cc849721463f3420c863b0876115407282371df6418413787f1047a0aac83748cd819a21ac1ea82cf078a1ae47f088a981a202fc48548778482025a435c35b059e019c46642cf86b6018c1e588dd019a21ac1678575078a1ae447c84e490d70f3c1e5835b078a018c8f78ff0859f0f1416783cf07960d6c03188f6909713441cb483380c601840c781991c091b8e37184848f8b) (ReplayFast.packedGroup 6 0x244e36586cd20cd24262ce857b0f120e4c1c3859d094e15fc88a814b022a2424019911b018e168a484c68d057617643444025804a235c46788df121241949ad90e1071a124c48986d7127624dc6778c67187243542028479199e16048714913871a244c48790d51ef94386832857b0f12187c2498f7d0dae33bc6338ccf187210142c091da9efb316466e8bad196e101417e8c270a3a341c62c8c27092611ec85686b921c12426346857b0d86235c36586cd0d9233646828c57080a17cc9ad8ba9121224142bd87891966161c0968f7d027a04ec06980c101aa00b415e938c983311f423c8c18a3b711e4871517386660ad49a4514583b20afa86ac393071a0e1c34684a71fb2045478186a700660aec3444f038bb217549ae48b1893e13523c4c4a70a721352012c08d004a11a43c485a3082f034c0d39144804b009489384030af6233c46f88d7082e104c20a846b006200748ed850d1162418c36686d71fb218642a28cef177e333c6909373187122c67818d07175a419415982fd0c320b0467f88b10eb53c0e36586c919b234147ec86190a8a32cc7778cfd1e06308a20bd2b7082e104c9b88414882f0e3c31b80250af649e495b81691cce030c06b8235082e00741b6917321aa4eca8dac4a52369213e35482b5064a0c9c42f816502d24d2205ac84f016a18dc96d53c780660aec46852cfa56e0ccc96753c5857e4f0e3ab87a8a7831ecc3d59138a77f07b479f4fd9894e3f629dec7ab0f654eee02580a682f306b40bc53738b0212942e982b326e545362c1914c932f077c4cb4fd98a723f629dcc02f003a04629dbc6ad0bba1a229dac5870b0632d20acc06f02b14ece2bc808d022e00cc1b0817f088d4ec61958327050a08da9d7c2ff0612272a9d6c1df13294eae2c38caca2870acc17e914302f54ea62b684a909aa0d849d1c05307314e861198260a73b1aac3445397a5ba4b329c9d317058d0d6e075835aa7231f7c3e38602985b30b4111538f8d160ad435486889ccf399c11b538d81b208dc19b8324a717077c0ec8a0894e3077c538538989464e161bc933b263b4c743e85383894232a29c0c1df03ba262a04ec57d0139399e2ec8e66a6f70bec15f537983ba17a294dd29b0f4212f29b8c0d7006208da9b7ca75025a2aaa9b5c22b25114d9e29485e8a5f74bec262535f83ba268a9adc2b5256e0ccc354831310be0bb29a9c33f25854d16354831305d94cce1bd85e2a637128498d53318eb61f3c959532f85661a8437048a38026228a98cc2b3057d4b7698a82c6a5b715bc0b685650d061a1c89785f90862061296cc6ad05e14b5e98d9312a59f217c71f52cb858e0b1417b86710d76143425f8f930bc94a7e97d9302a5371f3c97e5293a6624bf2945c04d015d213e2b8884ea50f0bec463499783ba265a93dc5130a4632b205bc5d30c9a18ba05ac0b5016e047a93cc2b506660c9a05ac02d005e02d2939c04d015149c61689269a31e4c4a929d3150589489e22f85c2a43303d4054520783ba4aca900c45f082147be25184a1194547b63558616a3b7023487784d506c2475e08a8032a36b161c2aa51a7882e117c22351a5835a25828bec0d5068145ce04684d506c2481a8a6c585194544d60828118a21f443c36586c91935443e64e86d1193d322688786cb0d9a3222887cc9d0dae323286fd0632197419436590678d923412832d0631a0e1b4468450638d9a1b5c3698d2a919f413c467505d8d96340a827c6cd0dae349a819d00116772cec3658b3ea0031b3436b8b529ff300bc7f8c01d023d3f8600e81f0804b00947f04fe9896200ca7f0c0d1082d3f762ba921e9fb71aac2804fd98d4e14027dcc4c31f271e8c3e84f77833a042c0b84f5b8fee3d1e3ab879d05823c9e33884be9e27452c2614f118d7238aa781c5871e053c162e888509e070e9c86f4ef18c8619346174eef8c86193467e4eed825a4532775c6430c9a324a763c033057a3b0e25986889d83128c943914b09793ab62c38cae9d4f03bc8ed4ea5a5ae3a0a751c01b023d2f3e8f4834c979b3a8c5e786cb17993a8e36786d919393a8658c86cb1629237e75086d90db6237a750cea10d9a1b2c5ee4ea197e21b5c5f04e67837e17e2732ce650db21b6c59d4e6595c21b5c5724e518c2e18741dd4bed97da1b3c8d34903920630ca5f6cbed17d5255e24685470b8524f617f9312926707a42fc49318eb20b02497d1a50d961b24692491f923e1b2c368893c923f24dc36489329237246c36586d915d1246e5a986cf15c9245e36486d116a5241e45b86cb0da22d5247fccf90d9633d246fcd070d9e2f72467cd030d963402463c72f098923161f386170c4522de5a986c916a122c63ee932e913f2d243268b529127148c2878b2690ef03a490c478580721e120c9c19322f91fe607087f890ab0d5c9af485381c246d2423c0e924f11fb607487ec908b00f443b4841843222c2187c30f26a5206e3479344901300e496c47e981c6489a117c271045d1f8e07687e88f6f15cc98c40b18ae202c2330c56d0cc11e3e0e38956880f112c2034789834221123a9c57d11251d3e08593668e83039c96e471d8ae24b3a331c10b24d118ce07a92008abf1824404455b8a724eaa2acc1a10abd0a7e42380b70155000e3198081010a01fc041878900060a7c7888eef1d8a0c8478186c51271)) (q (ReplayFast.packedGroup 6 0xacc17f93a691ff1a8c94144038c6a23fa012c403004a23fc20180250c6b1b3436b8d168807100c97788df0806244c9ad80251c4650842ce8635156632c459c8ba719ae340c0ef812d0b0e4efa31ac4031c46237c9ad89130ba240cca04893103be25042528635156b2eb43658ba88c6b0acc17e8635274d25068278cb692632ae43658ab48c6b1a743518cb68807244c46f935b08064d9c31a8ab3190e315459c8ba71efa335c0ef84a306f60acc15f88cfa5f2130a31ac8df08064d9c489935b0c6a322481984a312621b2c62b8ab517520dec0ef82fd272d100e46788df1282244c9ad85d1080618d46449033094624c43658ab51752077c34e82b3242a0b12498cab9175a508c0ef82fd0566309c993861d19fd18d663c8aac880715f446f86a70d1605b438e84af241249bc89d92e5206615fc2cd920b0562052c20180d9066a0ca4115827b0c6a0d243ef82f71261250646f935b122632349b38b3b119e3224a0485d1094625043658c5719662ea420292509283174465b8ab9175a316435181df056645d44a05283825a4d2a646c91311be4d6c4678c890ba24a0ca0484a3206632343d287a30ebe4bfc3658ab527b62ea297fccb7175a1a8c1598672a507233c48988df02da4a0c89d867f0d061a1c9e58327225e0cac9d883370456217c9e7840b016211b4238861727c6505c3ef8713191b32246469303209f1b2c659491392264bbc46f891326b6388c827513983be4d7a827c6d70d9a40cc8278ccf177e33bc2e886a30b02129415991389c474d9c25492829227237c9ad942d12261b5c3669033193a2efc97f8cee97f70dec1bc8bfa9227237c36b86cd02da15c49b3871d241249bc89d859b241640cc82789371596100c2e880d903be388c19a87df122550b646f935b285950ce59a8cab174250c6641942f85660bf494f542d8dae1b34819904f199e32745df82b30ba21a8c25086e10f364ac2a15d315259949462c39250a6974d2c2ab54299f264b3298ed31d1281139e16093c309cd4d9e34580250ae24f7205dc0bb0f7e162263ccb2b173231e40ef82b305fa4c9c30e8cd498f32cac5cc8c1518f2077c17e9366a8470de4294929aa4a3508c92851b5880a46d2871c02d21c532366469303196d509e0ef82b30dc21f24979531f86f24c7a9f1ceef27c6341a977c68b004a15ec2ad86c325de18f2a12c2b305fa0b029d6c1dd2759508e15986a30f994bbe2be868b21f61a9c91784a70f12045c1c28625022a4bbc9e35421a57e04ec01682bd276144e63d79138a6bf4d7c531541f8af61e22a0ec78906e64e5aa0dc5830b0a329aa0cc69b0d3a2e32a0bc5d10c61483e0ef8247241e0b1a972d2e52761103620690e0a50705b4941929d0816105c2d2443388660612a0ac2b305fa504e0ef9328a8230c045674def83f237baa07c7570e1d50362e986a10c824ef60fc8602a6974ef4273462fa69618ba97ec4c31f264bf297fc2b305fa4bfa9eec63d0d854bde2bd816d25ed4f6e17e81df26314f060ef85e8a6d70de417e93c09d8310141bd842d1d821e840ad87dd26d60caa9e0c1df118d46f618a8eb8914712944514285a7620cac0168284914716049e091bc89730dac1e14285806212e497340b59f2617aa012d3dd2196009464480b502da056c30f93dd11ae233ca0493db09461ecc38988a2816b009446b93dd11be187c64480b52812128c819935b281a503c360828505620b043ae87a3114712fc261852911461b2c611540f804a502c9d882bd2805503618382fd13914f86282850708da168a9edd40927c24f6c3658c56a817006c016811ea8133374a03c6cb19b15016159837525f5500e0c294018096047a9eec0251912235c05a90df0c3e1b5c3668c6719de413c9ee8c3897ff14bc28d8bfea7ab14a428a8c0c9fe303142d240b5804a02d486f816d27aa15c434694010d4e12bc2cc86890ad20af47f854018ae2487c0b684170b4a031499a53ff8a5e301a9fec0d509294fee2948af0a7f30db420a53f788fe01bc75453f5a77a43b29f9c45f08254fc63d88556a7df1ec49ed4ff19fe210429bdc2b326f54fb63658a9aa6f707649bd53eb88fa11e460253e9894a160489c48b3802622ca9f3c85f27cb0b7419252a786564a9c19353e38c8233fa9f0cc5927b63372733c46908210a161958327050a399a05ac16d0ae202d42b353df85660b4a9eec4a3080a14841ba8479097a108c3c687a0a7b7128c8794e679cce08dc470c01b00620e5a451cc5906ea309a43dc8a310f60bfc47053d9a24e1402612c5250a5230929ebc6ab0b4613ec2388616a7ab1a142ec93b0882f031c20b53d388d2169200fc089003e4d229e8d0e106494f3e01181cf046a03629e6c585228d4f2e044802927614f2634886970d262eda9d9c47d08fe2baa9b9c5d30c8218c2012c02520654dc69b88b350b022ca29b8c5850b062c6a9a4c3270652022c87052db8112022c19451db825a3dea8d3d0e10066438e0b493b08b3f03142cf50e185760af401950d58bb2073a833d1a70889419613d82369efb0bf45d3493b862a1aea489c63504560ca2012c57b004a12a4982866102da15a423484170b4a24ec3c49065004a12a42bd816d0ad21984234893b260a105c2d287891225223e45c888f05fa004a49dc38f12130d842084025804a242483280251212) (ReplayFast.packedGroup 6 0x94543857709e614ec99048ff8aee1b0c21d93388ce70ad433d82b10d0e00942bb8bf30d86443c219892f0ba232645b28cc91a0619ca211c0250aee487c211863c88eb005c08f4423804a15dc15e8423150e14f499182f708ea1eb447f92830b9617140ad81ed091e15fc03d89e9252a29ea4f4cc03152a28340ef806f1c951eb65a68b4e88eb009429e932305ee2a1c2bb82bd056223fc94185c502b615fc23a829f2826296223acea1085a128c54b8474885b2cd43658b30884700942bb82b5057a108c21688ff2506056c18f816d257e0d2c17b81ed13d229dc53d84a316321eb253dca7b182d29de5918b4f15ae3cd459749e998e22a545898b8103be04b435c8f3c885b2fb4211c0250aee0ad415e82b1085a23fc941815b063e05b41a582f714ee108c4f484a315322b745538acb25f229ca56ec4a3270a1b2c5454a998562504a4f4d3ad0ba20afc646875b06f21f3c42889e88847108c2518a99270a1b2c57d4a9989464b345928f3515b129de750829fa8260a7a216c025056a1a041588bcd15ba2bbc2518af9085a2a6453b92c10d9e2b2a54cc4a303be2a641bc92c1166730e43678bc695f3151c49d4aef95de494457c91a714ed2be657c8379190d2be660e86cf17892bbe928842295bb15dc90f8687086705b4219856888eb4e14529442d894617442168b2515ee2b64351931e885b1b649c28adc8847174458d8ad315de1284351917526750a162168f7d125e0094142842d1efa2a1c2118b8519923b043658c6488470a142168f7d004a2a1c2bb8c97187e32042028af908ea2ccc60383772526108a599c53b091618f42098deb0d852be661f8c97150e320420285772672172c27885950a76104c1ca8c0706ee430486483cf26823a42543c58f0e3912168db8484885b0a14543892f17e62ce401285d1221e10b424684f395be128c9c28bce885b009459c90e30aee4ce42e5857f09e614ec3f994031892056c2168aaf16662e7c9b58c1a885b128c2ab87b30e2610b41bc8c3b16d22cec57c4c49a56e0ccc62a4bcf98761b2c61b4adf999233c254cd42908592a1e87193cb004a15dc29e8a8711fe17142e581650b2a123c08f801b002a4e3419a8bcf06492a1e63c8bcd17da009499185770a7a0bdc90f8c49091a10ec2e281850afe056c54c8a5994b2128c56f4a5994b22a1c53dd3ad0bd129de53d938914ed2a6654b91a715312a5e2518a9698930094607c5770b952e5625e802495bf4a6c25f83790f364fc45434a9995be4f045e24a97a53612fc1bc87a10f361f3c3d892f30aae077c57744bd862a4c8a14fd3ed152d0a161428f7d17e62a6414f8c0f1996318c6948ce909420dec2c384bd0f361ec42ab815b24f22e545dc4c0f970a4b940ad8c0f1d820dec5578ca922962cca607cc4f1892340c2c38c0e9e6b161c5ca4b8599e23b04634429f804a0a142bb816d0656061414f85690cf24f7254cc2851efa2fcc63a8c9f192e30fc54c815b02da32046818587080a43cc3da87dd251208ac95b904e953330fc54c8c75004a15dc897832727620cac93c8185066e006c0188b85027a0a7c951839d025a28440ed8f351e76106c79c52e5a8164ec294ac4a3249f4a542ab514b8942077c98e4285850a452a904c165082d452e4978bf3241632648a58d0324121b2c66652098ba21a6c2c3910f0d962b2448381df24122ef495b9279066608ac0ad834d0aae0a3c92787b4a4130acc339d2f10ce5452e9058cc98d9633b264cc02519a2327c67884a1270a30ec24693390afe2e545e0927902b6303e8a59302972b1284351812d26012d9634d869d17292b1e3c18792850b00942bb90e324124b949ad928311fe056c14287ad158e128c58ccb1906f212f43cd87b10aae161c3658cc89633303c97c8b64958f31c49778b808f5b15dc9418c99158e30d42518379097a1e843e79325148d0a16012920925ca438c47f815b0aee4a0c9ad8b190d960a1425187ac9dd7169c24485ca91ff00942bb94028f5b4e1497f42858ba231cc602869b0b0e129414286a51dd6324c1d3915d0c021f6c3d6428598e612949ad8b830a9e1a2c142815b11fd2c66012857725062c64251935b270a2dac609934ba85e2bea58cd35b153631dc5c384a50d462c642e89426a5ff30445b392f98b0e23fa977c587094a23fa972d2e517d9452e8a58556a5cb48240128bcd0946494496092cd0d9e4e145e352cda70a30e2960c6d90d964e145e452518aee4a0a904d20924164942941c547264149469ad9250a4a703142d35251a4a2494c5ce8ca7285e2cc2929c6cb2865494663f86cb1905482e0b68327066a0cdc058520998f2102e20591a78d9e432e36c8cee88172f5c3658bd481634f2c012816d276244ec01180d908161644058506382da500a827c8ff17093df60128e238aee18f490f4d038946129463a4cd7891e122406c4cb1a75e0c0c56a4c6f8a3231ba646d42b057d321e0ef92532599233635586890bb7176c46642ff8d2e0bfa458c373116131e6871816d1d464ec262cd2c1276e469a59cd3cb02da44bc9d8832b10be2ce2573c30f15cd315642f82f496770acc34e87cc967305b419581cd00620c9c19b85710e3a12bc2cc8569279e44ec2084ab985f62932012c025219600948314941a2ea4aca498d1b70901196e3b486f485ff0acc17f865a9227)))) (q (q (q (ReplayFast.packedGroup 6 0xca591c30b062226f2118c62d04612c6617882ed034604e2589d05f1cc60f2c8304afb9d0641d410b904095f303049294aef8512081a573c30b0622269a56ec46d07790be634e82f885e70bcc1754ab98ae212dc0b58ab9159f399c2b44ab98ae212242b2841102d6446a557cd03270632020b3c1670ac921063568a890d111f363e68e4310823fda54cc1d90445043e087868895130adc5444a95809e477a545c4f9116713bc34447cd91661f32544c2b900652a1e1458206950314ac2988c0094e33a149c38f6093d3161465448b9984a4ffc64548b3843a083c72a487f88f20f72221c0a508850be619782f927bd21ee18289bc909f14945ff47cda0622104736478180a6047a2abcae7061e0c1c4f045218aee487a25ec10702121a22247c57d24d912262b8856288671ae484d428588f20a12216c09b0309105e25b8564859f1a4c663429f88fe30645fb428586ea148486640b1866a48c2051c5770d85008e142850d0046301c4f482850a1a008c05886b1014624bc01285770a1a171435892090b961234244848f180e4c4416785271d4221ec66b8335069610b417b82b1053d0b3e01285770a1a171454392090afe172c2468489091e301c9888417069610b417b82b10cf643ec21d818502b60b3ca09840c885b0d34192827b153247a220bc48d066a1b2445d8cd6814700942bb80a281630a1401180b1082e24bc01285770a1a171490485cb091a301c988932305ee22cc66b8335069a0a3c2168433097a14a454a44bd83be29c43ad87cf0e7621fc1bc83d704522832219c529162510b661986cb1869105e0128577050a143401185c501622a1c2e592090afe1234244848f180e105c216867b221e43ec56f843b094606145e7815b06f23c4c2ab442d804a2a1c45c910f02b62b7c2518bcf0aae1ecc3c0933a882f00942bb850d0b8a2a1c904857f0b961234244848f180e4c4490f932308760bdc0c2815b02d2047c00a8cd7066a0d348f4832505620b3c14f94130a52103654586cb15110b3e2e8842d1d42128c2ab92fd0f660de43e68acf0d3a2bea058c0250aee1434051c5c52412172c244848f180e169c0b68c79030a19ec051843b26ad008e05882850a1a0b3c01182b5004a15dc5f98aef109e0cfc59140b197da103416785d101621abc5e68bf31236077c97987d30ebe4b2a058c43317e5008e15a802502da02c489d832b27620c9c244802326a502c60b6832b2762105c11a80b088eb326c28a8ccc8847009c23a42cf859e2fca20bc025082e1722206c40d0d9e1b2c540440d95961b6454242cf804a0a1455784bd0a1a00942bb921f059e103434382bb057a045c26a8385086e446c2e192090b4d103628680250aee487c167868b0846059459c42cf804a15dc2548b19081a2d3416784d4955f2e54219c2850866494401248b9864e4ec4597832a88672f34294851505ff30443658c12850b00942bb82850d1e1b0c17f863c857f0e9415f42ff804a15dc142868f15f21b0c603853508660bfc95b9279066605941a6827b055603142d3934e85ff00942bb82850d1e1b0c2198c070a6a0bfc48b86b1125e174436491ff22c622e447fc6d1177d22e60ef869712261b442528cce886712a421942ff804a15dc142868f15f21b0c60182ff0c79223e7b58e11079e3d9a17fc0252622301c2a08543111e0ad495b92790666482c0b2834d069609ec17b82ff19ae2b72447c025180e150c29a85410aee223c55782b1081a22e417b88ff19d22ee46948ccb0d3a13cc9e182c0917315dc206853526220d441a5827f066e335c45c933891ff23fc365941315912abe0128c070a8614d49058aaf158a33a45dc8d291996077c34e82b305fa4f142794aaf8a862abc5b28ab90d960bf45de4ab995722f025b2c5d10a8614d447f8b650d962ef466682b309e612943d748ff959a23fc5e04aaf955e50545cf4c03804a15dc142868f0d8618f46018c07804a15dc34786c30b96171421b920909aa12a42538b38980700942a18906978b141c91d8500881b045c0b6840c970b0f2c0ab4b818d221a546674b698d221a5c5df4b4f8d6218aa538c2c1058e0acc5384b4d82da15a257ccaf917e52ce62bb8eeb152d2cbe01192c2963305b43309209254d2be657c8b190d020ad449d4b19804a15dc90f863d15f20a1458c8aef109e0cfc19e80b116452bbe0128577243e18f434784a70ab648bc08b8aef0c492c8e77585c4963300942bb921f0c7a2be41428b190f1210dc2e54b19804a0a142bb921f15f218f43478423152e05b40b28eea9173169c234846d11710d0606180c1068110363439305081a15a257cc285004a150c5f94aefa796316256ec5350aee13440bf9339232210fa211c0250aee4a9c20b842295af077c0ee89a0952f15dc2e248b98d0a1a1c08b84d106e24382339c35f077d0bfe00988b8850b0bfc14286b1125d13ce2c384f285ff0a1436886c90ce60bfc5df89e9856a2a5a17fc2850d62443c36886c9004a15dc4f486870cf61b0c5a9863d05fe10cc2518cee93d30a14358910f0da21b2463c8b5313d233ba54cc023046d2a5e87192b706660d3413d8ea3046d29ee2508a1494ef04b47af4a5984fe0d024f4c4a305ff174417f48ff8566504a339c6d5050913ce2529136884723fc0c24285850a108c33d80250aee4f74339910f125e) (ReplayFast.packedGroup 6 0x4ed601d83d527694ff630692d48abb15740b8472b879e4ed20f2c213036e00e49da81e50e561bc20ffc1ff22ef00e48bb41c98392081a9f8c04700f1484e22683c724254ebe1af93ae9bcb03ec6f252df831e4b7a8d0c0fb23414fb6365858aa1ff063c87f53e387ce488a9efc2171919468614091a0846309cc11853dd878e48aa9edc615040d4f6627183ae8e0b03a438253cf834604fa9e5c44b06ae1022753c6651d4d043e086810ea2ef45dc03850ff889e43fa9e2c06101ee03629e1c18d04d61c029e0c08304e2465a9dfc1a502714ef61fb8bb8a76b03a403853af87c222a2540ca811d2a0f3c8664a81878e0f2c75448b9917214cc54053ad8b6e16ac7d74f819f0238dc7e981471e513e067c0814902a63c7a9d3c0c12221059e2b881668aab12942aa48dd91ba05340a38f228a9b1afc345868f0b8e153297ecd3b19ee34fa965c68d037a07c2090c04b024133de027868d0d1e0d849654b378d161a3c59b8cf70a1e146458b4cf7966e1a2c9d392fc966f1a343458b3725fa144c67b81dd14612cde346868b0d1e143c28c8b36a74f144c59e49478656067c1924945928e06c40d68944928f27640d58946a72f03e403d538d934e4e044ed407d81ee01f29c5c0f700f54e2600d803107354c262e99308a70f129c9ce49138d2e244a9c2c6370af20e3c2225383871a3812317c017005207c22aac4050c5e15529b5c66704b53f2631d90fa9eaf3f240a08f56a6cf00dc3fc535f894a4cba9adc0870116097c0438017011600a431c81f104b548ce045808924654d5e2b58568a6a7129c29a8506a6a313441cd534f8ef6446a2dcc5b9058524ce31c839312654d0e07980a8859b1a34166533b86461a2297fc68d25fd4c969928b16a6531a34345862a96a71b245a9532586f62c1a98ec67b182d4c0607480e71b7907fe0db821303fd2cde64881dd1421296e4d98b3703b6296a558c997156207645155183a306285a97fc25303d92a4e97f868d0d1e2a4c4c852ff8d1a1a3c9c54a9383ba2a4a52ac1db14a94bf6346868f190a281c0ee8b0ca5f305b493c52f198e20d328bad1750bc54a8635f92a101b109be3bc81b704d209ba972c27704d23702971c1b704d207f2966c7730ed54b2e218839ca58310e494052a5834e1712950c59526a14a5635682f4a5270ed431552898d424ef2942d1b115314a0e3e18754a4ab1a3c92a526d83ba0bec1599328a4a713c488c525184660caa80ece4907a24072910c01b244148e602580aea463012c0198115015d48b61ea907ea44f15e41c784d497ff06845ff508780b2016c02f8e128e9b1134228908683c7039c13381b9007208ec10e829d0e9a078a905c5b30365200e1a2826b100548260de927ea3eb1a3c2b686c2a3bf15ac2bb81709bd71b0412f4c3f8af637aa021c043187d464625384d500a644928b1c5730a6a452e02984d4a2771294983513788e2467220bc105082d38162538e04a25f0a24102511b831a03b438550fd88c20f025a2c01d00ed2b5651d89bb03be2682537c1d903b62d12527ca4f15aa07645374a4f83ba076c5274151a1fa05440a281431d05054687e8e0d02a2385a88bd117029e05047a95117a236382a64cd117029e326288dc1451ce9445e72581451c0d43f60a7814d02823d7a171c20b040e0b8c0e450f380560e62871c6c90da2260a864c3ef0b95430625e8118a0c3070493f505f8a9e05c282dc399005e0462827c2750e01405e1ac845307553ffe06080d5092d25e600c89789efb069409e4f6b93f202444cd4ebf80aa00cc1c38ebe8e7b06e411d873c92f300bc1cc47718ee21bfa1fdc0f907f5258e4bc81b112c50a0e0e2828304093d9e10580d302792d960858b649ec301148924f4d808a047a79dc46706ce0f0a4bfc4a70a0925a64bf8be1035a25a24bfc1b1035625fa79cc28123c243f279ac55f25c617e2789c3cd24593c061b08e669dd7040c09d428b8516082a774c1a302793b0e2c892270ac53b062b2856908d20d8405893489d7f01540f94ea188d2103a731cf4d047e3afa6f5d0ef09a9340e259850699d3445c9ec4b2f80aa2cba003c269000d336e07791f4999705fc0b8470580b21c123c7c1c9041112e63c783c3097200c417182088f0f11643c34cc9889a137c3c34ca988a60d641d448d98ada23623bec79d0ef932660a08f3c991b039c03844e1920a13843668904921f39542ff8e7c920b2414365890e99170e3422049578aea255a247c0a5091d32062ba9282969b15c45a64c798c6e4a82422c0e1108905ae2b8816a888315b4952412b80b604aa15dc2bb064910fe22086c1087d31c615282a301b1318e2a085c498b305047ba439780a60e5a222c087011a111262ac089011a15a2627c1330a0e2b742824c498d024f8200fc0890116031c0649239003d30fe07880aa97ef1a1433e82ee973f405c5fb902a95cf061408292c493d34ed44f48cda925300cc0b4934886e312c41b84557973e168a167c929059d0c3e2ab830f15cd30ee4d88405135530962c785c498371aac7614c178112022c1954c07a0b63ffc1208ee89807424484f86c721412cbe0468b2e97ff069c1934bf78d8e40a20b5c16b082d2fb625793429773012403c4b9f81824ff25cad0131e02090483a4b65833a04e23f4c03f0fd12c8e3648b22967300b49424b2f86c2)) (q (ReplayFast.packedGroup 6 0x454c44648bb893e004c45a87b70ae6151486448b5916a1b2c45d54799c52445c0a781451932083c7044f4384263d0aa3bc54f081d51d631c9254a67b1f2c3ab933d10a132d60528cb4926f18e429048dd91ba39ea44cc8990d9e226436c8936a8e71b2c4465471842a3902a37c6a50d7551b646e8e1128d7050c71752bf8ae6170a44ec2171d5d226644c889ca2e7087472e48998d962262089c4a90225042e08592bf033a45caa34c6d318454dc636886d3145d463e34784bd09963a4a59fd18f05a9296e5588a5a96574dc459f8b2aa8cf02f403b4edb84763b6a61bc6c9186d4b7e210803f078e0d5490992cd06fd3b1603f80851d892fc62d992de95972b2c14a8bf0a4eb09b493a546588b60eba32ac45104da199432a4695852a0a6c56446918d2a1a4204bc44b083a12048db8096a32b0d5475b508589be13748424f799a321b2c68a4a478c82291a75bc05f08b6465275ac6c90da2319a25bc689096e12d401949e79d6a279c75b84211ef13cae31d8f2aa1af144c2918a1693c31134228844b21ad268652489a1053227828d7c4510cca121a78cc103235e04e2480d24b01ae51720c8c4d102390626480818903223c72480c9011e313fce0a48ff29f7b05247de546388d6104293ed28f24fa498a0cac08103294b7e22580ed25be47eaa2bc3cf000d4eae06080d50935179e2e781dd0bcd2cfe59f8587163933e69d58cf89827160c2c08c12a227515c8895139a27226f40ed81dd14c526164c286cb1301518666686cb19a13a9e2288ea6a8bf020c1339196a8bb03ec24d4d2983be4c9a68ecd1d1a5147ae44291eb195146c61639133a36208a21edc51122661df41ed53fb86d6185a63cc4ad02312bb6913868318f1149629293fb16191496297852515d905662978158a1e7005c879545ba02641d41079040a8a7038ca295459804e0462a2bcadd100d514e20e9452a8ab129c09151a7a34e2f5aa29c44b0fe151461e28070a83b181c92353dd83ba507216dc2db0a0d2fe6294852517f14f669ec89df060e2b929ecc30d060a26e29ebc27504e240ba9e5c10d279d1a4634b8691172d4ede4f48cf0a70f11649ec530f8d1e4e1a761c56b1d85336e2288cda957300b455c40238bc2008a442c45311094b0620d93ca9f6715d47d9528f889a4f723c3c4db0f0d007e015801e859f1ac416751638ada4a3a8abc4a722c5430e07a92c0918b23143154f03895e4f5a095c3c7025539463528e509573006455c44f38d3613ca00fc017003d0b3e34882ce9d3b175c7814c15856e4eda605cc0b183a161460a4deb83da07c40df8dea9d2701448ab4e8f8232047402984408157094c055445588aa106c2d98407158e1faa2aec5750b9507ce028803302324b140f98387187d06060d0810503021572143c28725192a060cd86c7261d22ce4598a8107a20f341e48e92916722cc74783d707a63a72747d0c307b23a3a459c8b32189004600890a4a89f045c08a85daa89b0a24105544b8a7206948af54499f920092454c3e91151511e2bd8e04a88b1d1c1245443813603f2a20c545255150fe35c8fd0839f080c0e7543d820604e295ac577256a0d2a645c541191550ee2ea8c78a7ab2b9c1314501876a1aac2538500a1b3173c9444a778a3e29da7ebc68f255922ce45990d89a4b070c2f7927e9a3b347468f864d1a49347632186451a3934a66918d2b0c8234a27abcf571cf13d8e7eb8f6302823a1a63bc6ab0a0d166e0d182e722510bce179813682cf166c0b34c6d83b2076c5a14c018a5631da427c84f27aa300428e8c6ca87315e426a53ff89a24ffa8cdc08323354d460299350a86f17549ce54358a0e040c5e2543383f204b416a4155825a0552a16c05309a244c408f533183ba0bbe99882c683930bbc1788289039119667da8f45028239521b2c5f30c49069625384d500a60e64017836506be140428381a5026e196440d478f895e1e3aa15c3a10a0d120e22684828ee300fc1be87710129301699e85e497f72fec602837718794cde1839336a8531b2452554278da2508e3658a4ca8431ac486f541587f2124aa07c16d0b4d50260a081451c0144f627a8f7c9ed34ee42ef913d00360462145c60f05153a46749841d1d21279e75a8f6891f323e44f389f6a7ff014c7fc839aa7a7023c11e8c0686d70dac1dd5149820a45224f5c37b15d9279e4f388f906ea27aa47cc8f913cd117e284840108be103a964c45525914e4e02581849fd304247f453918cbe48741924171820a05c290cc04b24314d1602580a882ab0bf40aa940f26253f4e0ee9392983325a47e9429f853e30646264d0993d234227d9c67522113e7e0ee9345058d38a67cf93911c52084c7d95391843a083c7134f9f9f3e389410b8f9c86df0dbc20a4433886643329a2d3150bcd32d631d826298eb15cc2e545c190be4a52298c5c118ea14ac2988c6c98eb170463a8cb49e5712348864c758b82149463a4e398b02333a652cca50b0a335270cccd9283633ba538ca711c323cac0a38e389c3305340a18e18816f02dc2e9939091672a041ea8e9e8abf1a2c3549159268a0bbc1a4855f11662d927c0c63b092d05460a88f80a53b18e42fc4b4da53a2d345ff93d2a333069c2d244438c76110a176c6850cfa0bb2055c0f3009a02ac87d919899970414665524581da49122c6c5b30b19) (ReplayFast.packedGroup 6 0x172298fc5d1263d38666598d070b0e386271cd41b1c723862381c703078e39eaa45c4a1199d417674183cb214d0f7623d83dc986b1b5c82e4903920630d23bec5730a8e129c353878907c250d21eec37507ba1df42624f119e2238da1edc375074e0f6aa44ca891176206a567c4a9159e0d842b44f0f88361084787548783b2271aa42c66d09852c36045808704c12c262e9864d251122c62b693828a4718e4346937c8a33148c58485191619178e2e885e311621b82567c4a9159e2362a25c57327052f265e386cb17914f4e0ee9318a79706ac4b25063852a2a9a53cc29714f12ae655c9062a703006c03c4fc5822e04545444b85842e3f1243fc06f10fd29469c0938d03b62942274c47f18a113062748b850981469624f943892f72164119936892cb25940d8897a92c325840d591a517b10da61b484d481fb175407e48578afa215a8d7c0ef235d0b8e22782e29e2703b4789497781da25da9a4c4cb26912ae60178ab89d8b02047624c5585ca4f2a2afc3130abd245662a8914a7871a9ca25430986123f4a05bc64d016d3a9e1368ea69e071a0c781412b81c604aa922c28f27a5482e07593c28b1b063c92242e3831e16320ffc21303fd09f613e82e29257021c4954f13889a3c4a4bbc18f2415001e10b800692474b6c491496192c206c44bb4f938cfe3e4a1cec0530739520e34491cd09960e5a5b6c37916d951ee01783b728f5520628685cb0a6149ee1da86ab28f945362a0914ca33705b4953514d86323afa181c30322990abe12982aea29b0c444e84a77860629da280c5370a0131ce2958b82963b147c2958c728a47148c2898b1c9fab041474744e1a3e2405a223cfd51fa23b347e58fcd09c23c7a1c4c389088d3fc68a68ff09d5b05a40194ca58b3a42d2316c62d233531be93d8c6e8b0732942c18eaca60f128c983547f8d560ed429b947d894e50d2185c30b06062692a3dc4b1178951ce1a68a81834e068c281445d88ba2a02a2ac0510065475e2c791d6a89f056c8a1425f84be0972a14c63b24ad505e2cb91d6a7f71b3c5f153d182064efa9e3cb65056a0bd29d4c0f32689435e97490d6823712f408d539d8966313a9bbc6b1221d499e2e5849100e521b61a585c510da172a761c53b24ce3b0c208534982121e02993c6d128514bde06b83c285db19f434286830d1a0724081813901a6068c17650d7840e09f412e4a07a1ae281a970d2e106a14bc670285370ada14140d393e085db176410382ec989f1abc62752738356258a12fd27304bd03f62eb9112815f02bc07e52d1870623aa961c56b0d853fc667c8cd282cf12bc0b34c8581823fc22e0c2b5066649e495b8f770b8121063478859108131be6378c84940f280c28c8a06867b0cf419f80d8a56b3d740a08e80a54309748d0825e8733455c1cc5291a2ae14d41ccc39928a9300628f8c00a4bf11841b5524390c6172a2c9c56b0b9617142c98862a47f12ac9244d0d8d9634328e0c6d1238148c65b282f49d233a449ce51fd8162248a8ebc57323ad47a629a9454a3af14d42e24c0d9816160c2c38c0ca35b02942be818498471b346114bcfa5a22f3a75fd3111d7e2a5a8d0c04d03e1463e7bb82f4a3170acc9934155835a146c0aa51538f921f54a0b51178d82098a886c4171d1d43c6061925e9f5b32644578fad02923c6a579c1d903b62bca77ec35124860d2a030c6a305fa01826fed0f11197232c20e841b1df1232e84c84211df9126624c88cb083610846fe50f19dfe42b420f909a9e9f3d3c799821d1c1926364c689a8a1df4a8c2e550e1855a096a7fed3a925ed26360ef898c9f8f445c7e34fe984ba48fc1304f938d061a1c9fd4ec7833e20dc99c843b25d902b607980ac8027004c8c744b7802612da749c0131d253b06009944e9d7f004c95a41f3802607ca748c0131fd1176e00985da919b004c4664dfb8026462a597c013165d335e00991a098e3004c9504c3f80264bc2420c01310812a2600992909283004c763492b802648c2494c0131d7d24960098c3e9247004c9e8491f802631c248ac0131d81241600989288163004c05848eb8026475a468c01319ad22ee0098a88916b004c870489980264d22448c013278d223600988d09117004c8f4488980264b0a436c01323f9036600980d890c7004c8784033802600ca42cc01321dd1cbe98183050e5d215e8848022907f173c34f89409077004c99c91a106a120de7ff9338905b18ec90f4825a62a4bd2410cf93260516c631d80a504c116b615e81188ab718dc88644e785ba0a0a1c2c38528711386271927c821f043c09c44999d2237ea0a5c35506f9034685390410bfe42da05fd0291d5e084c82b4065843e08647fe4021841e34ca00ace2b1d0a16cc740401389c2226401080150026247c03291590a86047a032d4731121004e9bb801280c702441244061825a0acc2734013923e20b4009861f113215148ac861d00c2222c41d891510da49b449140619132004c30f854522b202fc0308837104a20842e782b3265e46b2030c8990026187c2a29159017e156c03088892662215a030c1f900c223ac9cd886280c30194031812d1e9201940318061025a21647044013802622d205fc013017e22d430e89250d9624aa05fc49f0026226406880bf00ca22d42a2933f22b222ec482814b09321b5c2d685b1107e))) (q (q (ReplayFast.packedGroup 6 0x419413d802d23aa477c921410b856e0d32045c10b0a1a1ac43fa808b056e1cc4a3a88b8856f303c9cf8a9681171fd439882a50d6218e40fd9281015a022c15b4873894e0e1c62788fe8e63042c439873091ff0e4c1c3948890e70adc3fa85730216143468c85ca856f4864085408b811618a2085c6b102160adc86f85c18c721a3405142b78d62437c3fa810b1a3202b489d86ad0baa1a342bb82b506664adc93c868910be0adc9e3410b8fea02b489d85d502160a9494e92810d2e022e31c82610116175494e89330b8121069ab8f010ac91fd643980ac8b830e1c119884089db15cc2e385cb0a6a2be2085c68d015a44ec2ea810a856f171c27685ca839f0adc0e7410b8d5a0ad419992b724f2170442f8bed02164a523cec4a722964ee462781188d2f2c8c181c6b1120e1e7488742d387e64322056c30311fe02b41699370815b1a5c056850d0daa46fc75f46978d2e1acc3fb86d10eae0b4c98989b88e631b44608430b9f8a4a72169d421015a1b54185891705661a5c358831906963afc196850d0a6a1acc49e94750fea1d8439882d2861702b418583118c721a340519420861702b448b802506160c442868a970afe45949bd87550f621b243688c67193a349c9838cee8623245c49e9164861700942bb8ab8815b02b4185831101591ff60fc8c948f3b19a47ad86b2815b02b436887fd15b22da463986b30fee1d5c3ce8f268ffb02b49bb86d116a61a5c989875f0ffa4c32467c8cf262523fe36488fe95e315ac6124a7781ee098a4acd4450eb524f634b934726f502b605694208a3f11ec9d98af0815b15cc056854127061ac418c8eeb14ed02b62b982cd06061b4434686b1294a02b49c5913b0baa2da49938319127a1d7c3fe86b30a3e455c35590c0927b24f44ac81d9058d25664ac8b0515ee024460054a58daa1ac4a4fc31906a151a68098e83043a41d27f4c4410b4d3c9e98982c11e4e2e0a608c53328d1147e299851f182103660d080d8927b297c49e8a7284034ba41008fe8a31f463c1934ce18d9214ac67053fb952e0fe499c53e5846a47f29dbc53b181d4abe97493e4a4331b24299852b181144ee35886289a2341941a3832499c31b4464e4ccf8ad61592600c06f1bf11fee364910f18021fea4d0c51f199d1a5634a89a098bb32fc6708d1122763172403c607100d45f62f7881aa1c3022c04380bd019243822cfc0c10b3d454e36c898a9cb345e42e5494f929e172a5f7c24d06992a0e02b8e59041e39c234ac69517de1a545414fc7a2a64bca3d7c2831e910abe35187ae809b01341574a83852e2a0a7dcc5d10ba628d253dc4a314f528c63cd876105a91ebe3d793e894370e343144a079bfe082c144834c8a1f281c5188a1b0a1e28427abc5d10dc138b636c8d168f3f1e7c98144e988f613a25ecd3b718c925f64be86d90db633d24becbd90dae2f8a4b3c5cf1a11251e9a29219018a527a395c0390e550bae175832683630fdc26a41ab8356251c0d8897c846f4ec411b8170928f06ac4b3423781a608dc4a34d0986f63ee49994b1d83460c9a23acb1d08e9197672f939904823f1a300ce2b1c5a3f2a2f2c0d722f912de2e78601255e1792209c0c3018a197200ec01d0062023425b84128b07160c6844c9b9936190c64f4bdf8d964fea0d5c1ad03562f7a790c6d90d9e30e2716c3cb1f99383e7ab8e2d029a050c7074e2d9e42051c71654a38cc645b419354a18bd64acc1bd8c5ea93f0f0c20051bba376338a7c3c12d1f0d5276647915119bd4ede1bd8c9a8b07160c6738581198d34262c18cfe93d327a468493b70b023342a4dc50507d2142aa2ec47f16ed4b1e03789f2873314d48f4835f073141f68f2945c9ce72744447c6d713910ec6008888f0761396e56e83bd258e141210cce5b043108861108e7307ae0f6483e4e739ce60f4c7374221844239d2a35c5cb0b8a4e7e07d8463092d33a68938bc5005e33a29c2d39904264e7a891c6ab224650d29b7c72312ed4b1e06a91289d8f069c7634ed79efe4b1c70b4e5f9d76502476b42ed8baa0bb2398c6c926dd0bae5b282ea8b7716ec3984c0d9cbe3952435c5f50d850ec61d8946b028621ac7094b6b981a2daa485d439270a2162181c6d10605240e4858902a0933a5470084211d51054e0a9904102923d120a9c153028e3d2272bce590792395a72dd49b1cb60f5c824549b87b20f4c72b5499803a0efa398d0a70e623a0aa11d327274b508c5244e5fa0760f3c81f4b738422397a5b6cb6d16e545ce8d9912f069940d681a93a51c96085c8035035a06a45cc7fd522d9c96408c1e7901e95f7014c1cd4221a45a422210cce5d20960f54829421595f6088410a82191ce9088672e822120695256a4a8e5c94ef1b443648bbf14ee333aa4bc61106d5525682583cb20a13fd6022807701ee0d427b9ceeb02a1304e110821f04323fd2606c6cb16cd302e6068c0b1826309a778c6cb0dae309a4f7c9ed0d9627ba485c90b1de1223e0a38f73111d51aea35888e9ee70f541e58f72a4c3118c2e24d1981f64982381c6cb18d119ae65f8ce10b0e3462008c0110e0619ac74045bb8b763a041e68e7c8b770f442dd52578c6e495aa49c493116538e636b8bac9c3338e470c505da0ba4272a48c06f02ad280e4e1812d1405523e3658bb2a91b4d047064ef19de230e2a0dd1372346) (ReplayFast.packedGroup 6 0x453a584cb0906262cca584c619185e2bdc5b38c3913da50943ad87db161230ca72dc4a70a721a9ca0f83871cb650d2757c2b303f22cfc9bd4e25852e07e4942937a9c430ad495782b6989f19bc42849db9e12276a53ed22d203a0f641e68e4693b72f8c4ed829714f9168600b94668aaf16842ab4bf783d2079c0194bdd862a1aa418e427d8cfa1a1413e8bf682231a240e08111165d1be621083c70df21dbc3bb835524260dfc2fd8e2495c706140828f4c94a329449c68ae303b229f24b1c963189e06b45ed4a79827a14fc03d80790182006409b496594f225940d693cb17b91f3627b813a842308443e64e07834650f24c6cae11319184673f8e850aa23882003d0eb21ca415c86e908d1d5e115c2ff800689f7381c7f88cc086d70ef430887ef09f60daa82ec68d20b90e262468388a05350349419312958f3cbc5638406a00b108488192129eab0384a2f4f51897a4b12797c44b08361faa705d2130eea1bdc93181db25bd120e1e384829c0f3fc48dd413d827604f400c93a6950742348428f5509b63d4202bce0b00ae381c1078a8309be3822703ce4709be381a02bc057043a085c7974f43a052423410790569e63466c2d34e0ba00a137c7988f431c154cb63658a1c9df751e481a4c2b98521b2c6154a798d9625a24ebca791326275c14c8a1894f33bec53c8bd0a61b01ec03c80c326d9492e4f186d9149547867be85c4a1c70aa492580fb21c543d606b91e097933c845e44bfda57a43f42e44b0598562c145fe50e381ae3e02831c9c9025a285a53bd17b14ee01ea82ec63721e9401654190049df70a6c8314b4587820efc0628b448203040482e4ef99df637e41e58ef8a173016402f8e7c927b24f480641b187fe06c24f4c6570b3a27a468e90b88fc31f8430b470788e21c1a4c2d0e31309455681d845920853cd600b94589e133c2414a91549e13266414c8a3896a32d94976450b874e024478441cf8466073a234cb5114910dc625883710a1611a42d1425f8c724ba41038f350186097a983c68d0d06175c19dc6af11760cec01952d18c7207a41c981faa53b18e42ec81e70bf124ce341893310b14506115937286170e3c1854a5f9646297c2af8b7396e64e943658b509ca70e343db4e4d8d5221d2381c70318c92dce526830716a9086e2bf816b1655019610d806516e538962f0862298d31ab49684bd997b21b2c634417da28205f25a8c30716a1304e21f863c93bf292c36789de96a728bc5074ae183ba076c5294a5583ba295252fd3d90d960c32517c6cb142521ee9838a2e861b21ec183830d15d121ee43d89e293674c3494e499f85360a5452f494d8f5a07744a6499d933a2d4c4cf499d83b6077c4dc4305860a0c341838ae0860b26cc18289d8828f1b5c3668a4a8287050c71281471e3525363d681df1339252e4a586cb1299086e0328e4c8423084410d414d85ee51b20a1c143029a381a10dcc1328e238f2108c21b0422087c72942e989de0ba2986c6d7260f1b2c51952f182b6061296cc6cb1929157e15a83330abe49e264fc537022e458259ec54322b10e161c2811711d5224e59e8893162d31a6634837b193d40969d69024a5a34b640818b1894a3178452852cda59a052a94ed05b1495111611982ba8737005c015839b088938fe1998e3ea2c34b444924c7998f2458290cc0a50afa48640c2528182823572939c48d0ab949860b4832aa46710dc05152318776488c2369338a43304143c051fb9fc23a4a833cff90f02419a8efc3f307f21d4a8dfc3212659462e0819402a27716cc52d4fe180623f82886d12115cd20de0d08836a1ff07b418450c9891a15d42a085ca8ed31da48fd505b8d9a28ba7f4c71f02f53f1636489170da21ac49938bbf24da24ba2aac5870aa9130e1bd84c29eb7153c2844f2781223aea4d0c6c90da22682245c5410ae6069c2e582d3091638147f44ec3a296416c26a490b871e242a567c56d159d309617d93d28bbb00bc9ce44ab842e30920e7c5dd039d0e16255838499c3129c9784c73817a30fa633c4af1d85117613c845c98c703b487f4c4f868649ca41dd311107530962269456816f1a6405b40aba5fe02aa5f6c56d221909f613e82f48613245c5f693270d6224bc2e88308957315c455c4c1186424bb2600d25517df0ccc5f792b690ff0dd443f4bed811647025a9c1dd14bd2c161bd8377181124f672183cb201d1fee9a783a88feb07748c545278a4e443a34bc1df13350cee09981c8859f4efc2e242b7856a48c419342018402435a04bc0e3012d05be93085ca815b15b40b78ace81171b54045861b0d2e0adca3a808b056e1a5c05686b1059e0ce419d90df062315ec988854124850b3e04582b7069a47943588697071a475486f94470a823fa49fd42b78d2e0c4434b808b015a0adc19c833b0fea2c8c16747f58d62437c398d31110c64eda15bc2b706960bdc167c2cf0d621b243fd86d12916443a15bc34d011602b4a10853b056d1a5e34b942085d71abc1754697811602b434b850d0e620ce419d87f5071a15cc3db84ad12791cc634b850d01161fd41c6857327061edc2208683253a1cc23facce10d2f022c0568697071a15cc2a087b7095a1fd419c833b127b046400b92428feb022c34b838d0f6e1a0c94e8541088215cc9c18731869a47948ea85a718c50ade91992b724f2)) (q (ReplayFast.packedGroup 6 0x17c0e6903f2086033431f81ef013e40e20f7c44f00763cbc20d88770f2a1e4c5f8821d0ede1e0c133837f1f8e4b0204fd03d1f6a063c079903101e239540e6903f03de40bc133809f0fd907be027903d01e603c472a81cd207e0d9c1ef824f03dd0f7e72a82110e563fda1b3c1cd207e1ba43b9809f23b9002e0799031039a40fc22780cd01b6002c37486f30ee61e641b38481235e0d4c20c94632089002e7da818f01e640c402f81cd207e113c06680db018a365c0058481235e1064822801d205e517c1ef877706cd00769a694630dbe182c00e43df818a0d541cfc90920710d9e06681cd207e03cc81891af208a03c472a87d9013f17ec209400b9f6a03c402f81cd207e113c06680db0f2a1e443bb809f0b1a065400586591f220ea4143c4d716c9027e079903101e239540e6903f018a09b4822809f08220d4c3ec85fb2721027e079903104ce40bc136904501e239540e6809f207d06660e6903f20860f7c1cf903d06ce105c77080f101e63954818826d04ce0664822902f0f2a518c376809f813e10c4143903904224ed220bc4170dfe1e640cc903101ee121472a4417a0860f7c1cf903d06ce02f42428e5501ee40c41368267208a40bca318419224e21142b78ff7082e06fca2a465f82ea3e42242cfb500d2030432f439f839a40fc22780c1090a1e4c3c1839f206203dc7da8e550cbf053c32c904109ee50f21cfc1cd207e09ac1368267206e4114817839f080e154426ec3211f21121606681cd207e036c240841d08363b8481c80f3206209b424243dfa086025c77080f101e640c40cc8e5500b23ed40e6903f089e036c3c88195029e19647c8874f2081066606681cd207e46bc822860d0825025e0e6903f2086113c06680db018a01fc04b8f4500b60664380870b0f221d9c24084190842107481c903d0a12153c2c484d709ba0f7c8204097812e3ed2242d3af20890e7e9d79038812f01fc0e6903f2086113c06680c3073e135c242858d00b2000472a80f72062197c81e80970472090411e8ff7251a40ba32fc0591caa0fb488c4485819a073481f80db018a1e442408421083a40e481e83df223241041f1901c873f410c0c7807f039a40fc22780cd01b6121438080bb0f22153c2408419083a0e7a242c0cd039a016472a83ed114e22b427b85c8819b073481f80c51b2e0f14066904107b20f4c1e68e55207240ec07b80f106be4ebc8188ee11f6a0eec82286650b6e135c13688492086197c0c787ef090a13f4425c05b1e8921260e6903f019a41041e6903b07a640e41e28fb524ca1cb60a28f448dc704bc81e465f839a40fc066904107a640e41ec8e5500920f3481d835f017a22d2242c1cd207e113c03f80db0dc602ec20c841d0a9e0e7e284903c819b3d541e281cd207e031424293af27fa183427b84f11e560e7c7a2904301ee03c446580cd00b640c47708fb509f21bd42c682670cbe40ba242cf55078a031482288492086121481c83df09ee3d1402d81990cb2073481f845101b603dc07890311dc209b403f872d109512164249043039a40fc22880db07aa395407b80f120623b847da8665084213e42d984849093073481f84511eaa0f1406d80c50182212492984f1207240f41dd83d5010a106c0178e5501ee03c49b28fb520623b847a284f904da016c0c5872c9eab0f140e6903f181a40ec1e38bb92071212e02484f90832107481e8361109513e6422912b1fed0ba69d7903a825f05cc0ba8f91020a04ba149d43d1e89073607c8e5500b203d4770803700fe3ed407d9031018202f46cb814f0cb232c4820943d0206135c27b84f509de13e481d91552086063c84182930dd21bb43b9920b1eaa48ac1d49037205e40e41a982e9039a014c019508381f239547da814f20821964060943d09ee040c372cc2926550a4e02c80f901f6036c05e807104220fe474989ed06a60a4c3725067a392196255ec659287a135c27b8abd2075415e0a78fb4a03b053c72a4ff1829e4102795ce55207e30341ea9247207132c689486588713029431d8575071248647954c2d94be3f1465848e1852e076c18081f9185a4bd2247c6b921050e2e94e861f11c10286050826286170c2c8d6810528ea4b12185c38b061646b408280a50afa18e40b690668717023405e80cb2622110c247838b093505f6a1281ad02f9256614b937b03b22562790c3191b05348e3d19484925b1f4c15982fb1259347e68f86cb1a453c2652f89bd05fa274a76bd10d03d938fe209807a990f414c84482171d5130e62fb8394986f015c81a4c338a3a457232dc357083e4b2432d8094985313443c04bc7859204b435c8b451dd62b5a5a2c3c5168a19cc1df90fd005e04ec76b4ad78d723dd2327c01b24791026327840895ab153c2ce4abda4560ebc85085ff207129be3468622937f26fc56a42eb86660ad41758e3e9477045c42c49bf937e29bc56b8a60937f28ec5378abc9353297c4df9411135126fe52f830705fa26fa5b3c57715cd22260d3888895ef08cc01249ed987230dc7908bc715ee157c5b382f9185230cc93689ec95e314f45784c238ba2077c1628c870eaa0dcc8d286e0966751ac1a64b098af64f0a17ccaf718722c2417c8c229613297c17e8b6685f32c2499182ff18720be45b3855f16650be6159812d26fe1d8c8a782f9065a0d2c5e34c2fa4d2) (ReplayFast.packedGroup 6 0x73481f85b3089e033406d807f003a12043c987910f2e1bdc392800b12ee0254000803d006e16347fb8e5522fe40c4148809880173ed400580c102e605d40a5401d839a40fc21090390016073481f80c5083210749ac903c8017153c00e800b1f22012477081751f69012600480050a9e002c46c801d02e6041c090400b800a030415a800b1dc203c4658400b800a0c7c81b832327ae40bc00490430336073481f844f01b6002c81880f71f6a39542d98059012e4f04127903a8017001400e8173064640bc041831f206e4f5c004904303360a3c11e804900163952024c1cd207e0024821844f000a1a143408687019a036c6cb806900b200dc38294530fe2084481e8421022240e200ecfb5003a3b840e6903f0012410c2278005019a036c06085b3013a40dc0248f45013e40e432c8145025d027e21089310fd102760049043039a40fc2d9801d1dc20014060809d12ee0d1481880f71caa19640a7810d0272410427b82e3207502760049043031e073481f85b3089e1c8c3dd858b0d8e49ac822401d839a40fc0049043089e001406d80c101e203cc72a90311f6a01642d9818f003a012481b834504d625dc39187bb032a16241438f90809304347f6401d81e21962004c04900120014005c0450b5900260059039000a00247da8153019a073481f80db02e600747c8804901ee03c48188ee125da00fc21087e9013a1bec37f87250f32336c8229137206e0d3c1a2826b112a06cc5e187330b6e113482083eb207500760248173001640e400280091f6a054c3428681019a073481f80db0182365c07b80f120623b8401f84210fd2007437d86fd0dfe1c943a8879919b6411489b9037068a09ac0d982a108ee043c42587f08017027c0054153831a062c81b8c551e89027e7da8009000a1a1434080c11b2e05140878f448093002400286850d0203046cb810f0cb1007600286850d021a1c6cb823d0091002600e8fb5001240ec27884ff0e5a4102004c009207203c4770803f039a40fc21084d7251e1dd43c186f702c500760049039039a40fc72a809f2076196427a90410e220074770409f89e213fc0a94009839a40fc0048451089a0ba48224049a67640ba004c009001741041fa90668013002c004850d000a1a0434380bd0092027c283835f1169027e00286810d0e0b9408684ff1789002e7da903700163954024809f025f0fd4820409f8016395407b903104d60074770807f09ae001406681cd207e030405e81451e8a13fc894903b1176017c1a987fa803b03c472a8fb50017027c7f84009a0ae3952002cfb5001239540028ff080130014820800b019a073481f80db018203c47708fb50b6e007481c8421001205cc0ba8f91025e05c481e854f08961da4203400981e23b840e6903f003a40e42108009207600148208fb501ee40c400580cd0fd21bfc3cc8cdb208a05141f693fd09fe3d1200ec0092076002c0628d9706be0f8c1b5400981e23b8400290410016073481f801d2072002420c841d1e0240f2004c1cd207e11347da80052082002c06680c11e261e543c987770f061bdc0b180090752135c26f829282c703c47708fb501b6030404a835902e605d42a7814b82e23e4200ecfb501e23b8406681cd207e036c210803f1e261e543c987770ede1bdc664814b012a3d1425d817311cd0016005801d20760664770836702c640e40e6903f084203dc81880cd000a411466d87930dee13e2002c05f039a40fc2268421031240dc06680db000a252457c85a909ae1204880928e83133ed407b903100fe482c37a84f8800b073481f8421089a017c066854f03123e442b0903d23d6135c0024189807e073481f84211f6a03dc818873304d644dc81b416387ea0d9a002cfb5039a40fc22680cd01b603046428af90b52153c24087930e321e0c37b8359110a001481e8561025e4f447c8818902c50d9e833800a86b3036c0608095110a1b8a0ccc00b01e2419a04fc4f502823d1200ec00b018a365c27883e9292e4af2005c00b039a40fc82185b31f69002e82181992076002c7708fb500fe017c0e6903f089e033406d80c5003a16343c8848108321074210839f2079007604f81cd207e113c1718e5501ee40c41358267206e40bc00e87930f061bdc1b3903d06b2107496484dc86cf073481f80db01860d9c4228ff7251a08e4190865f01310d9e20c842128c60d8481c401d819a073481f80db018a365c2408419083a007481e42e3831e073481f844f019a036c062824f0f2a1ef4240848708321074210903d20724d642a793ec849f01a40e6903f01821ddc0a786592082040ca1e84d7251e07be6149038813f017c0e6903f089e033406d90451f6a027c81e8359083a12045f887950f26093c3c18408813f411404f903101ee3ed402f80cd039a40fc06081ef06ce1f8c3ca8791049e1eec32982e30cb2135ca1e43679f6a063c0e6903f089e033406d80c50c8e192c8029039049e1e543de84810b1610642a79358849f0334060877728ca4e1c26b829283df39547da818f00fe073481f844f019a036c060858d232e1e443bb814f0902410420c8abd00a613441b091c4813f01fc02f81cd207e0334136866518c63ed2005c1992076017c82180cd039a40fc07990311f6a002c81e8085013e4114136866518c5027e81e83591f6a03cc81880f11caa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5360a688dc8e1301bc50f4705a6823aa237ec61f0dfa2e8a37fc2c30ce2342237ed0331f8a2eac4e4861d060e07741778ba48ddb255499f89528dcb4bcc3d646e384ae3bf236fc2b324e107ae014801703d50d661c7835915d91b562e78c2503ba4c5a362c1dd058e3e7c691875c8cbf2bb404543e582da0f9232dc529191119664e989c1138e27345d789cf0c9a1552329caed0c4900f602993b9023200f49d146478d9611da1f2c3e508810c4e4d389b706260e9c5e389a48c7f187c4f74477949611dc82d46278cf23e4a00ec3c700390a1e60b82868c170bec71242e58d260b922fec38d10e516b643683508b5301a49c242cf82060b3a2d3c52f10fd166606493e48b170a34a0d4589a3d233822b0c56b108114660608c7288ef11dc4ef44ed8a8617142e592bd1ffe3a7c7f3943d18b108d697c8333256e30041a69065046a497427682aa88ef292c23b86c9149111de23b856122b214642c445618a86283c4dc856114be0bf44e8458988ee210c75f82f71372158450784eb89d61a1c2548a97181e118c5ff85a689d7148408b81151d7e1adc54b8c0f08c61a2c2bb84d524660b4c1b2946b013a223418f834c88ef26e427584f9023a2cf44e882fd26261d543b082b308ee28648a7832d0a864ee422083df00a62262275c4f9023a2cf44e882fd26261d543b082b308ee28648a786a3025a0b543d38a27094a1b8452586c509e613ac28e85fd13de1874520447789f2047459e854327721a2c42186a7094e455c8f48477286a04642ca941d005a25022b0c4f90abe274415984bb253e286408e82c90a330ba450784f90aee14f42e58af1152e118c513857f0946487c1cc861d0c3e32045208a3912ce27f21ccc4a313de0274294815b249d0ba62bb868f0a6a47a4a0b82e91d7e44a491983190d4e1df490f93530be60e6227cd327149113be42b88d7185513762bb853d1665059e0b3871d0b3230fa243d38b0699121660b8ead276111de253853522ae2a5c892850488d751347138e5d028a0b7c70443499bfe51341a444558cae41e2226ca1b0c7247d434686c3255a2dcc586929d0bf224cc86b86850cfa113418c82eb899e0baa226c33305e50bae17589e9294614145ff93e088732b2c5254431852e0a644f14111948a0444523442fa1ea48d220ec529191d105e14b81d922664512208c61f183d0afe0ee82be82e307e40b844098d7239b2203c1dd053608a499e8738874b0ddc0ee83a518490fd63978c8887d7209461243e5895215b42b4842f159d0f8e1598c2e87bf150c7ea439f8a82151486f436ba7ea4fa21b3c57327850d66028800e869f3ba41a6433d9db23b442718eb286474c0c262837505fd0bce15a918e85d315cc29a85ca85cb1a6434f8cd085c70cdc1a642a78d1a50da149ca4f134a26240ef89ca852344e451e8abf03b22d1a143c0b1064909ce048806302f61c7c3a4426594be2b6c1838f08849f11e4a2e424b8d962c9204ec185272603d404e4231834e503a021c04315c508be9aa8ae283df2b640fc89b8839b012c082817f0231072e36c8bbe83332efc5db8641177504460888a44832b3a1c10b90788327243c7434189a7e229da0b8c3010001058e7de8e2682a71134802414b87c219ca097c9af03b6295a090cf331c8605047d0411b974e2acc4708cfa822319143218a3e821f45ec36a830f019b347c0008dfd13fe07e45bc40bb94261ff45c3409d88763e049514099837208c204bc4612355025628c889280931874924403d8bda12f200ed28f007e1084966400180023ed2007c11d0232042426a400d8c5e47ea005c1031851001603789ec8003000400280731ca900262108770800b01a40a786592082040c8339043000a002427b87cd02722d9463480d51f22486c79d83c1207240f41f2855108aa40fa004c00500d219640068b1d001a01a40a7904120ce001432c81031b2e04e42778a8b00123b84043804b119a2a24a0085371fb2189a004cf9122aa40ec821818f01ca05d401b81030272135c0408059000230a400490392456196c3ba8777001640f2006c069029e41048339155000a410c0c786590206039402c8001011206743318b6505e6135c0078ee100fe00340b981ad1eee0c842a7833d205e02ec2c482730f7e41143cb921108d640fc606903d083a1202007c08902fe332c19e926f268900365b284d72076040c01b800d207a30a400490391952107c415400d80fe2d9426b819d020601640008c29001240e491587750eee002e37b91970fd209946fd903e800b0ad40024009820630a481c803700d20f1499583d509ee446481f922316ca40f49dc8f9102e6196a002c0051dc201a40a7904120ce410c0c7865902060394658916d0cc63bac3e680d31f22135c81d915502ea1b940f79037006e01fc02c800124561dd43bb86f7232e024c1358239055640c2002c6850d0201a40a7904120ce410c0c786590206039402c8d97009600240d1819d1f220ad477587cd000a046c26885371fb24cac5e74005a2aa40ec26b8081206e012c043800102e600140e5803306a6002c1d48777232e09ac13c9031208a092c1a582a680170f14606932b08723ffa002d03b010240bc9eb819327821c24007800d0eee1cfc11783a90472303454a932a800300140008ee101e20304004c2b51961000600490431f6a) (ReplayFast.packedGroup 6 0x2842fd81a3004e1a9c31284b30d0e1a0c8ac8e5b0d16281c9a08f51023e006c6888efa844703548ea83bd28e5068e259915909fa04dc8ea947282cf014c2fc40a18142009c1a391590bf6189472d830b0716082431c8189126e124c32b816700de196c7548eb11cba07e412781991dde2e9a0b3c5fb22b22dac48181f906924162050c5fb0c4a0c2c8ac8e5b07164d6c0b38639096212cc5fb80a10065059e353915902ce141489481a30699059e2fd86a70c4a24dc8ac816708da50d20b3c52312860d32035c1ef004e0bdc8ac806b0d6e187c0f681670b5a088c1688a73157607e42e7899d26320e243aa42d183de187c013806b03da456417b81670b5a088c34582d1227d0e2615986a10ec21f0c99782d50c0a127c092942a85a3173c0ee88510fea1f4c533875f0dfe215c5324223804e1adc17b91590d16076411182c70eb61f3c97a860b291d088e0ec85fb04464b74397422383b217ec35081f926f63abc3ad875d0f9e1cec3d192f5153208941478069029240d43c7949c82cf059c1118b9307d632f2111c60b0d962e5a0b3ca690fea2a82084c2631822096a035c65122b201ac35385ad07da3d340849434816f412c8298ee524fa4142035c1ef004e0bdc8ac868b0686187c32885ad071202dc7e4806b025307743c88b8280d707742e7806b16ee4acc98a86fe80d708e40fc82b30d4207742e78919263216e439c87630fae1d6c02c806b04460b5416890d90c0a1f3c135812908b64ccc4649188816f17ec8ac8bb103f2059c34c80b682cf009c8ac944d08d61ccc0a782df02c502de68b8c5b03f2247468780b7080a059c66f4389804e194430f81ef05ee0e243fa86cb004e0bdc8148d128edf4fe467446998d163f221c4c38922b2523a1c4c5fb22b2173c42887c90faa1b2c34c8a970b1e0e245dd8ba116f606649844699a2b21e0a328c34322b2009c17b81ef0472187c3b786cb0d322e4c47a88f3197a0acc0fc85cf03ba24642dc87390ec61f5c035822305a20b54301826b032e19448c44791925a4aca3b7d1590ede2e5a3c1c6d715691dbe0f7802705ee1fd46604733804e0d1c17d90348b5b1a9c39941ef83de1eb21a4c34d23521dba0f7c5ad0bf6195c0809159069207bc82c43498b5a17ec32b810122b240cc60791790ede07be0f781f906911dbe7e0814f1cc11ccea0f83e128f916b62fd8641113d04068ac8a06804f16b40809159004e0d263658ada804f009c080946f22b20d242f3c647137916ee09685168b5b0404013946f22b22b6423b8349869205c228bc3a70a3a2d147758f74843f087c1eb83d31d55087e86783d91d2d040610f8101004e1aec340867f25d6456423b85170b5a07e45df8b93060e16ec08e8ebf1752161485a8b4d222916ee09184411c3232922d6d15928de040423b8349060e000228bc101043e009c35d867f28de4bac8ac85171d7e048c08e451788ee1e0c5c9851b17510bee4f292c485f307e417d800085df0bbc52d421f8bce04048ac876f17621ccc30f85f30bee0be43c88477043e3afc7eb811c843f4baca378673004e45645c983a7175216b428b8a7d0b76087c74f476f8202009ca3791590f0611da399c5e7020251bc9759159176229cc30f85f705f219cc23b873303b20c1c80745e782020dcc01384770bce10de0ee87d30ebe0bf618382c685df1b3414841018d96009c17e861f22b251bc177878302020dcc21aca3d284a4c5441842fd85de0404013946f25d64564339876f0f2610d465b83a705fa14748534435a2b24bac17781010ede1e4c23f82fd0a5e42bc2498437086a487a3c9c2ff1352309c096851b1dd63d7a21bc43709251dbe75f876f272e31d408e476fa5d645647b942efa5d645645cb82ef0c3e2dac28e802725d645645cb861f16d60e9ca37876e85df45645d9802722b2274c0ee826505dd040601386bb0cfe4bac8ac81010d962e5c3c98bb30b9e274c42887d10f4638e40919303170d1e4e08092eb22b21b2c5cb80270d7619fca37861f16d60e9c3c9876f84ca1dba3c9c5170a222eb40918b868edf429c96a8199216d040601386bb28de4bac8ac81010c3e0bf43b789b30cfe048c15986cb143a284c51e84a10b9e34246948a011f66268a080c2fd02010446a4a8e5707ae0f448234101a2b251bc0138783004e51bc9758ff513de040487e92d51d4a044485083d32165009e013946f0f261e5a2d6c493086a20b2032c065000240541098e84804f1aec33f8ebf0f76048c2b980530232009c2d647bba8de1efc64987bf0f7651bc9759159198a50bc5da47cd998e2edc64a8c311486128428882fb25ad1efe3dd946f25d645643658cc7176e50bc64a4063852e018a3ddd46f0f75130e66386cb198902d61bd80b509851ef625d811c8f772d2c3658b488f2f33fc36b8d208f271b2c3668cfc8f2344141a8424b84962ca23b7c1f90edd1e0e0fc82fb0edf0d240004769a7720eea3b3cc3b0f591d3e36888b68e9307645504237805a045408382368aa73dc474c81411fc50abe451836b0aa60aba16bc2d706311cfe4f3814909311cce5da83a717251cbe5d892f517691cb641a8e808e5707e45b8471f931e0a644ea416382c63c7238ec14f028a384238ccfdf1c5e052479147119c763fcc79640dd81ba03a40718df481bb38d406e8ed488373b3c76a841b1da5)) (q (ReplayFast.packedGroup 6 0x1f3c979818883df15cc8ac81dd03130b345c6411b804e15cc17f806f00d60bdc0fc82b3284a16e43ad81dd0fb6046c1668cbb281a32f208dc2b305fe01bc0fc85b903b22a9c8148aa480d70bfc006802705ee45644ba8b21171e50943ae86e7023a02846578573268201aa050c1ad02b101ae17f800d00d604740138b21001a45645c78c45074a32e4159806f05ee02840298119059a3114590897524722a8c59c81d9012237da050c06f11e22c8400784d5003624cc0c48cc480d7009c006811d0af201ac00780510ca501ae2bc8b2105ee0dcc1c78cb90c4220b4551400d80d6009c050827b023600340f78347051646fc8d6428b8d16009c35386190c3a15f49a082df051620148ac947b243e0fac0cf841d178a129c57d84ef28920cd446888b2883b009c30c861d26820d1c16f81ed0c2a3bea145c4b3020e447468141ef801a1a648ac81ef05160d321f5c57d28064bb421e941e85174754345828b026e18749a0861903da13bc03788af05c71b2c148428b8966041c891400d8d4e1a2c402800d051600b400c8d030c0e041c748428b8c32187414582e3004a187430c828b004e2c24a008347258a0422171c027068e2c243458577152e303c2ca8ed72806125c190921f01ea096c31e428b8c3a1374145861d22b21374243800d0d4e18645848395083a0fac2b8876f05c50fae20e91590d4e187430c8b09001a121c1a684dd07d6201490f863d023e006c8b9843b286a140c0d08f0288770a3c30c861d004e0bdc1dc860d123e068421d441d8c3a186458492c487d718641ca86a7280615c43b7828b258a0b8e249939903060faa145c6190961003630c861d16120e5401382f722b21a2c20e82df090e0d3426e82e3051e0034249923b051618548b788b308760774615400d804e456420e86a70c32187458482f70d160a3c1a3938b09ba0b8c09b923b23a2185c27e84b1001a10ea258c1dd080510ee21d865b0962053c8d844b1872a3e8c7d88fa51f5e1b1c582443b872a392c5cf901900de2c1220ed1590d161a0c34291228823393c72486651c810fae32d873f17f22fd21a4cea10a050b8e0868c1a850b475417141ef8c32187434581ef0aee2a5c6078595050a2c242584285952e165c9a08c0f13da456434592331f92507c0f6806f050a44a420e830b83ba22ba0f7c6190c3a009c17b81ef0d160c2c2be89ed00de0a142978cf527ba3402185c9ed00de196c142d34106923f240f68abb03b2392a0f7c61d13da186401382f7161207bc30e84930c322c244f6852f050a323c61e93eb06150a164f6852f072a0a149bc8c5a83df33d4644865b26f1046e03580a104f6009c17b915902360fac3128e5b03de27b45da8c9318be14a4a0241ef80d602841f591590c4a396c08d81ef0dae10420f7c027181e046c1f58a970b2a125c07d834d05be2bc48ac8a072682189434581ef0aad10463128c530822124c23d806f0cb61c121f5c11b04f6456430f85ad07d610ec686446b8dae0faa21dd159004e16b417b81dd08762dfc5ba837b057f02d433882be887745642d692d9004e0bdc15982bf06f61b2c63043eb976a342c64981dd125a528208dc27b22b20e2430f811b176a342c9368d1a87bb45ec571438991ae189208dd1590d16187c640811b0dae33ca08dcfc90dae2e94936811a84f74564345827b0712187c5a0885704f645641c485ad1622187c5a0886f16060dec1ee90330aee2a5c16992670b2e44a438e871887bb45642d6861f04f604041ee8733206615dc54b8c0f243e0d342cb8863054618f21eec3fd0a3d0e265a48af50c4a01bc72d8b110a52235c1ee8b0284f7187430c827b13da2d0c037838916120e5458a8bfb0a520faa1c4cb4313da456434583490a5210ec58a4349a6823f240f6899d1c9509ee30c861d004e0bdc1a48c2b00de0e24235827b0a3f303c819446ba2b214a4587843b85d240ca13dc57d268230ac037868b1f92487c0f68a5d0876392c14b8e011cea08fc6f2827b1cd10e2630c861d18562c245808395161e11ec29483751d2a45e421943498c321874345838916120d242358577152e303c2ca84b19dae125c07d80f5069a1b0c084863c88d7186430e8b09072a124c292851f061627ac86643498c3218741c48b09072a2bac1a4806f0a520de41f5d3411d290e26345885686932c2457e430b8c32187420c83771612124c1ca90cc81430284035861d0985062620b8aa2814302840c48222844b08940978b1e844b07743a442238d1651220c4c0a11fba0284607857d02de2a5c04e81a1281d02860508577152e303c0b7810ba43e51ac04e823106990286035802722b2028430c80272682124c17f82f722b201bc0859033195a310c1bb8b8b05660afa085c52f1d5211fc23c8c468143124c17f82f7164233145c78c450c4a32bc03782b308f614bc20b8ea9154618e40c4406b8bf601ac05082ff0c4a01bc085806b01420bfc2fd91590d160c2c31c92550312028c427838b092608247548e5d03f2093c5c541ef8bea3bea085c06b01420bfc8ac802703de01bc2fd82f72682068c53482b303f211ac2dc81dd1542235c0858aa705fe2a3423d8a9f092614bc38241a383b20b1c3ad873b044a08a40fc82971725028603585fb22b21a9c3128e5b0142068c7fc943504462b74894850485a31a9c9f041a380d6) (ReplayFast.packedGroup 6 0x385c01c80371e7a094c75d411181ba001426b9159134a272c088811b025e0d34093847703c2049479e8255243d04be06e9159000a046c0a389c90b16273c4e984770c863e12093c0dd22b2001408d8f2909ae044411c817306860d347b28477031a049490f8257049a3aec7a580df012609c437a8765066104962bb888e8237135c775411183da0a4c7758f3c81bb201400284d722b204b406e81ed022203040628c3f028e27242bb8a97046210b2088c0dd1fc227948ac8005025a201493f8051258a06fc2bd84770dae2ad40b791fc81bb0014096880500d645640508577181e05bc08480dd02220d3415184970b26187432c4111900a02c2084c57702de303c54b800509ae03ec07a834d04620612050c00522b2028206ec12d024a0a4c0399398814f4d9c75d40a189ae051c831406b91ae01ac402800509ae1a2c42b944909d62822035c4bb01421a2c7e4800508ee235c0f6915909ae3bac03540a18afa0f72002c00508ee0014996800d800a456400680a7014102de36584351485029e353868b023a046c253922f28720e4405b81108143051c3de80a10c3e11dc43d8a2f0d4e1a2c01e91e881431ef44d9915901421df45a940a186ce2d4a027c6cb13a50036002800d0142456402786a70d1626cc2bb9311152e303c0b78af10b2e44a405180a71dae18f448f834d021203d4a0080971a05029e3458c0f22f2028c54b857f0aee05bc30f82cd0bea27bc1cc946b013a14a44ca817f0cb902868ac8b53009f16b458486191cb50036027800522b21a2c00680a1014e0ba4a2440a7804e0bdc8ac868b1386282450682b328263f244c840a1801a11dc2be91590d1612ec4d98a9719023b5c117859713de44a47e4852900d70b8c9cc404f800a179a006c61f0c320e22002c00d009e01ac00291590d4a1a2c08e947d2066181c08e915721810016035804f0c3a003400293410d4a186430e8c2b22b251ec34580a1100e04742538505014e01bc86080530096455ca1c8ea10926126462d8c5109d2049a053c4bd1d1d028608e8619232215cc2014005a2b2009c02786a500d6186430e800d0d160014050811d03ba0bdc9a0947d0fce246430686070e7212f41148119051e03748ab8493082102860029159004e1a9430c861d0d1604744f681dd28f60bdc48c870f01ba4a44053837712de028462b40dd894e15e4a3e914b016f181c86040a7a6821f9c01e8e44800b18740029159004e1a9430e82f70d160774a3d811d28fa129c1dc86070fde12f415881190586455c3ad87cf1e0a30d2035c24b009e187417f8619001a009c17b91592772047403584d3274601bc0538b8d197a0acc20b882d1541029e8ac804f0c32092c30e82ff001a01bc3f393411dd60c2a035c00d009e18643f3861d26824ee417f80a700de01aa053c04f049618640ee8cbd0d963302035ce4b1c8a0f241e98e4724463922027c15f009e00343f3404fa2b203740278b8f1642057c65c926d1985013e0af80dd004e0bdc8ac804f00d64cc45c6406b809e009c17b86a103f201ac8d4834d065a1b7a035c1f922b20034327820901ba3bac0b1812f1cee3972027c02722b20034327820905ee01ac06e804f02be3bac56881f9014e08e409780b702ea38240a2816282eb0374013804f22b20bdc0af800d1dd601ac327820915a207e40538867023a01148d4885904c61b040d840b79cba4ef41fe83ed016d04be2da85a8814f2c7c09780a7272a3fea0afc61f00d5057608e804518f1029e5688b2114ae37bc58f404f80d600348ac861f009e08341048951041637fc00d80c3014d013e00687e700d600340278189009631e2027c0dd001a45640af917b001a057402793431df505768bd80dd00d600340ae415f82760d3c00c934282bb4ee44a340dd80d600348ac86a70c3e0624917947d0c9e1f9c1f6820902ba456403586a70312129ca3e83e10f1203743318181293505760259343224a3bea06ec06b031248bc3539159001a51f41f0844127720ecc207864f04120f9c1f6861f0fce1df41e2815f01ba12640ae814f1f563e94210841a82bb408c787901881bb009c006806b078a187c0c491590efa48bc353947d07da0f841f3864f041211049dc83b3081e057c3f384a709760bdc06e817502ba1bb44ad896b0fea25b20bacdf7029e3b720aec1751c3e053c7c740dd9d8a3e7406e8fab1f123e947148fa91d92112c01f834706ae21547d1837d0ee205740d1876a82bf129c25d8227051607bc0d6827b02bd0a2e81981dd18a1057e7628e2f1c4e387471a8df51c6600fc02e81b710aa0d5c0af849c84f7084c13d8fb71d963e2c7dd81630f0a13fc7df427b829e20a2113c4990426089c0a78fb71d96107c7dd4227a0963c3c82941ef8dda07744b541a380ba413a0c4c00d0239029e053918d015101ae03586a7001a4564088c111023751f408e4111a7720ef456e80d5023a44a44bf406b85fe01bc035800d004e456408d934127720efc3278209022207e44ae8b8b0a5e06b471b41118c9e047417f868b0222397435b8f590a5e00f471e903315da460a08dc11b004e0bfc037915900d62b440fc800d05ee062452b8b25052e089c39b87c3281a1eb20c4c11d0ae60b34312411b801a047417f806f00d6009c17b9159023606240d18a68831315cc01382f722b22e440f782c70eb6))) (q (q (ReplayFast.packedGroup 6 0x472049c11d258a3f2459c404f8126193c027890b00a22bb2027c093000a135c8ac8eeb0af2013c9a080370fce20b4056cfad03b2293c776840c81374464911843e812715e400288d7009e024c35182b301361474615851b184220b4611840c8137024c8ac800509ae3bac46b804f268200dca148eed03da30ac4c6806a8127235c0279341006e00148ac8093285207b4527806a8127147428d8b60809f1a2ca24804e80db0acc351943280d7001426b91591dd64e62027c61f0af220b40f6800509ae4564775861d006e0574027806b149e146c9cc406b800a135c8ac8eeb0c9e082428d81ed006e0014030c12d0b52385a027c61f03da456452d86fd000a32640968f1a806f001401382f722b201ac027851b0a3a27bc30f861d01ba00dc95490c9206601b44e440378bce45640138005009e14744f7861d01ba187c17b803705660184989875b0eaa1f3c0498a35144628fc2528f5681270014027851d13de187c30e8093144228dc7dc935e812701ac01382f7000a013c28d851d13de187c30e915901ba01b42b982b30b9e4d7c2f18a2480db0acc50f8a2d14564c4c25285cf2429018601b806b000a013c28e89ef08820dcc30e861f016e11da01bc06b000a013c28d803722b2272403083df095215842204061a2b20014027851d13de187430f8658809f01ac01b800509ae45640368eeb277250a40568093093e132423b841501d6026c02784e500c103ae4d2876723b5024e013803700d6024c30f861d2772193c345809b0ae6452c2ef81190d6e12f204dc0eb004e01b40359429015a001417b91590135024e036802700d650a405680eb000a0bdc8ac8093013739cc81981552626287c3aa87a709e628ca049c06b00da50a401b8573059a3b0a036c0eb00d600dc013800509ae0bdc8ac83431dd6193c9dc91cf02120494351812d1e7a024c4f793410136385c2fd806d025e261c40f8999056605549898ab103ae1d542b98761024e0b52097c34322b2009c002806b01d6135c77580370c9e4ee48e78109024a04b479e809313de026c9a08e1700da17ec35182f71e5206b40978a5b136a20e42b982b32626074c0938b3e825f27bc036806b22b20d0c0ef81d5104640cc2b981271e920a0c8d98f4b03c63d4a093c02713de03ac00284d71e5205bc0d483bb15ae0e8c0fa835b04ea3d4c1a38f648127193c8e784d71dd604b479e93b9021218740938093136d049e26b8eeb025a193c30e82091e92473c79e93b902120bdc0938987133205549898ab10b9e1d542b9932f05a6127c09141278c9e473c0968f3d09ae049c0aa8ab103be15cc64089f7129e3c9a093d3b90c3a193c8e78f3d024e2b5c2ff8f8508264eec91b8ebb04823d4a093cf3b24920f9c7c19163257e2caa092d159004e001403580eb09ae3bac01b864f2772473c08482f7134a272c14982c70eb61f3c092861d25662732092d159006e001403580eb09ae3bac32793b9239e042414993412731042626b86190c3e2bb44f783bf125604244e089890a162732084c4d7025a16ec7b58eba815b00dc0358e8f015a1102075c03712950286a178c8880d7047401bc005006e14545a98005006e15ec28d806b1cb221ea035c00509ae00dc28e89ef0c3a146c035883d09d628b2035c0a100d6456400284d71dd6045c01b851d13de187406e861f0a36201450391610062029c81980eb093e129426c8a1f02223cec924848881d728ac15985cf022e0424075917482233c940a78e1282130acc24f883f03a225ec4cb40eb86e64d82053c805000a135c27540a1800a00dc28d84d722b2209c27589c880d7001401b851b09ae45640969063104e13aa01bc00509ae456403580370c3202842bd861f1dd64d044f7925508ee029c09689cd074e1b5c27689c8814f385c5a28f75079617cc7b640a1806e1864035800522b2029c05089a5136e26b4096861f09ae27bc1ba8b45074e43147ba9131027502868ac80370c320284505800509ae280c07540a1804e456400280370c32135c17b929f0566273405080eb8a2e18fa050c005004e4c0c3d087dd22b200dc30c82f7253e0acc4e682b1014215dc0b78477139e04248a0828681bb1a7c35189cc814f00dc30c806b000a135c8ac89c113f216ec31f40378222009c035803713560acc4fb80050d46201417b80a724aa27ec2e880dd06e627ec2e89175094a0f944f940dd93560acc00284d7088227cc15784eb13e9029e4d582b3253e27c204dc4d70b760c4c049c697146900de00284d722b23bac06e8173004e45641a18f2901260d1c7a980eb024a00dc79e812f22f6049c128873d1e9500de1a19159004e03741a38f53006e08e40b9917110023d2470b812704d20964053403784723d4c0b980c301363aec0978f3d0cce3d2413487f9007e00dc7b693bd1c2d04be75d8f5303a2447c3d7825a824b03740f68f3d05de01ac711409388ee03741a68093025e03ec03980dd069a11dc04991d5100a04bc66b8f8500d634648f2861d01f607b479e8127024a266c32289a2825f07b479e8c0f1efe11f452d412591164cd47a5817f047e3aea049c34d054a01cc06e834d054a049411c8f291eca06340b983431c2e039409382571d76024c37d87250dae06ca093c0dd00d61a2c92a921f26fa3fe41ce81831eda3aec47c841f08be3dea092c0352222) (ReplayFast.packedGroup 6 0x1426b8097000e002430e884f0c32013c01b9159023a4d0417d800f03065004025921f005a4ae48b99034801f003c01380070012186417d861d000a135c04b884f2682013c24983950d4a00dc8ac868b0506049430488b3097a30ac035811f15c2006c12d82a30409003e00380090c320bec30e9341000a135c8ac8eeb009e025c2498395109e00dc2d4806120923a545b68b5e801300248d4800900e600240039341001e3d3430f89e4801f4564061820b012e001426b8c85018a00dc004800701ba4d0409e8f431ff204747a683c302d6086c09d81dd0c3e13ea004c007012e013c01b8005004e0bdc8ac80090c3e40cc0078c8926061e6c3b0801316c201b460f401389ae3fe41cb8108801f001404b8007206602848ac8005006e013c04b80070012187c24984d7109e003c5b193f71769003e0278007000a456436b89ed17062ddc12783da8013057c0028037002601240048027000a025c003915905ee00dc027800f0026012436b81288093456401382f7000a00dc0278097000e18d40074013a2b2009c17b8005006e013c04b800708d6003e8198c890942003c6798c5303ba02d2007c69f00122e8c98182b3025a07e451840099042481a003c013001211040039159004e001426b8eeb012e013c01b800f0c3a124c9a0903309ae167430e8fad03ba02fc61581251165003e003800f00124d8408b8805124a45645039369012e2bda009c00f012e51d40124009801e00242f992548013456400480130c3a281a009d1590012013c910917280134ef40039159000a135c7758fad22b2009c002804f012e002430e800f0c323ff435b90f31d8225e42bd868b29061a1c8a5889106be185c92a93bd000e00dc26b8eeb186e4ae497681652066467c0ee80be8013009c9de86b7000e003c8ac800509ae3bac01b868b029630dc92a8347100a0d9408b9349070645849738922800f001c00785f524a9001e0e8800f22b2001426b857b1dd605cc25d8097009e1a2c0f68fe10c5e004c2209361082a127c08b8a3b2412495489081b5037e095400393f11002489407c83c50c3a0d34062859f243a0574541800913c2434c22b90e8801301240ba8127007e002442990688093439c78a800921a1001e0278441082a025c01b800509ae001c24980490b3a038c1dd8449013e087c110889d0431038e459809f21a6112c22990da8093013c04b849322b2001426b8eeb006e302c28e8eed190e093c55a4007809e003c220841526c2127c04b8037000a135c8ac83c50c3a001c1d0804927c60f0c224809f1c32160c59584fb0d3e4e6c08d84b6813f003c25d8037013e038c0888eab20aa085c845411182e60022071cee71c06085c77a409f9d2e413410b90808013038c04f800906ae3faa003c61d078a003c9b08a3b036a127c2209159000a135c7758173012e195c2ce811102ba2a0c003816302eb3dbc26f90c682c700fc4298fc3029e39aa0aec097006e001426b91591c32160c59584fb0d964e6c9068ba08223135c2ce833d02ba397ca0484db0221057600381279d7a137c7854013804e18bc7f0805503e2070c35b8012823719140cc400f801e009c34586b7023617bc25e91d282371f9c00741098c320efca4940f987da14b2007c11b024e025c01b800509ae456477593b90c9e057c0b1917b00e646a402293410186031407c800f0c3a187c10283c30d82098c084815d02763e9c26d8fae82c7049c5f6800509ae4564775815f2772046c04b804f006e3eb40ee8163017e05d430f83bf0926195c4598c0b12063e1c5b54175800a135c8ac8eeb006e057c7d681dd012e100a05fc4d70c32187427d8c2b0a3a02fa0b1c64f22b245ca0afc0972065046e04b8037000a45649de815f0c3e046c7d684b12065057e027868b2772134c46193a2824b1a2c30a812482bb049c04b8037000a45640ae813b02be2ad40968f3f09b63cda0afc5af2049057652d81ad106504ee7a18f3d09c6407a093c097000a135c093856d0b39049e00284d7012e049c254859c825f0f8491441278216013c26a8acf000a135c04b859c821715648a59134814f15cc2e24097821615cc2e280a7021615cc04b800509ae456402785cb02de51ac24b80c3024e03d428c82cd226e3b0c312862705064daa093c10b0ae6172c04b816f009e125c061800509ae45647759341014e1da4a358037024e18641058c371672474a093c10b0ae6172c04b816f009e125c00284d7014e3b0c2548af8814f029c085c097023a15dc0b7800509ae303c54b804f021504060588326812f025c2b985770239025e30f809713ca4b142e2861f012e07b490f825509160d3204bce59012e17142e5800509ae05bc8ac802723c2187401b868b05a6049c0808c37068e1b0c96d812f123e09340d08328825f001426b91d523c6110408e816d0309049e30e9159140e396404b85cb000a135c8ac91e1006e1a2c61b86c3009618ca04bc5cb0922013c04b41258416035c25c404f825e15d472c9159000a135c097857523c2049c092804f006e32047d6905d149e3bb45798a52825f013c8194127809e40cc056c63b1fb9013e0278575105a456400284d7009e15d48f08125024e32049a080ad006d049e82e804e824b41740f641099066293c0aa8ab081d70a0c6ff825c81bb1454644404f809e088c08e40b787ba)) (q (ReplayFast.packedGroup 6 0x4261e291a7000a1ae47fa91a7000a1ae4514808700de33bc673865719d619047434101881239d207ed37f0eba1c3c3d487a3098103e62a186d719b9038e28685330a3a33c4655800d234d0376962868f1d2503666039245047e400a066d4030239032623180d8817f1c440a2814f1c3502b621e92ed020a30a2001c0030d921b4449c4085823a1a3c860408383b211da001c083000620bc49c40838d9e000c44d8003105d02063548e2080ff4fcc90084b5199d000e04280bf01c6021405f80c9010600142a3853d0a1a01fc056800301b901fe040807f1016033442640038d16000c961808100fe4a5c19192ab102d0376040807f102222fc066c79f02f5032604280bf000a150c040807f01922182041c0050a86020403f808310c2038c064c8130abe450c43e408390e20014286853d019201fc0418087241e03343d2875f284a0374071c0030a4103762af880c819b001428692970a8e14f43458323260623944768815117e18dc9be40c988521c6c3ac8713019212fc3388087058103269818864817f24fc3658934810b02fc06680c901ba038c0018085010203e4876929911f6001429c88e281f300143458081010a01fc3d987b50f721eac3c6872102f203e44938101021203f429c8813114a512445e8479084d042604284a50b020dac619855f10f1040600280850a8a14fc469855f021103e6080861d01f104261b5887c81f3001445280f90a720bfa080c0050d16021403f83c501f203f429c8813289222f423c842506ee186446d40fd91a6495440a40f9800a021426b836b0a92157c92a880c81c70014286929681bb0014286868b00fe21a406e88e50a7214fc46a88ab0006157c44180e302fa230487d881681c7021403f80f881bb21a406e88d50abe220c0aa88170006495206ed3030f4a1d7c2af94251105033605f890d11fa2444002850d0abe221c06688e90a724a5c64440cd800a143404092ee817f02fc2af80050a1a1a2c040807f010e0334001921f26fa15bc06e80e30a7e03f40d681770e361d6438984c5097e19c4160885b06ea217207ec08500fe203c40880f988f21e2a071c0e3103a20549e6880c81c7020403f81ad02ee1c6c38992b110ca05f444040dd810201fc819888722862062066cc89000647d2064c6cd127d02fe49f86cd121902d63658be6813f2c5c28a8b26810f021c3238f08812f14f4819408786020c1c52f8ad90d960992015c5472065001e253809726c204540438007022e15ec013809f085a2454015889900da45b419b93111892305a015c4a726c20454015835f178a1a04a5181010a06165486f409f803e01b41af8bc50d020c9c54092a6812f14d486f80878af6021a003c57b010e001c0448117022a176c013930f0112045c08a85db0d56198c0b68165116a51ec1db853509a20dc2003c0070c51021ea148007059a4f0a039ccfd03f22ea2003c02728fe001a030d1c704c5001e030838d0c4614dc013800723790186039806100a214dc2209447245e009c25393b926c6040c04380970a120d2204bd1bd063614dc0a8947f12a246f418d922f021d021e03084a70a6e01449b1810300e6009c8de831b22160542039c53709ae00340398027293d01ce8f4853709ae02d429b806122fe014401384a7237a0c6c9b1810302a1018601380bf237a009ca3f8e050d8248bca23809f2752098410691e9017e14dc22093b900c21424750840f08be021c2814061861e4ea4184809700c203ec03940bfa88e48bc184802728fe14dc26b800d089a188a04fce050d82511c9178027094e47a429b844104c623dc9a280c12252054404f84d7016b003486f409f85a20c6a04bc30f062e0332043c0c523ed01b601988b524a100de48f8350804f009c0368bf2804f00dc013806d0c4500de01b8537094e4814099868f182a021c64f8e8f1eee49e2043c0370a6e129c90281350266140400b80c901964c1408c87310b4500de013806d0c55009e01380370c722c3404b813311fe021a04bc2b51036009c07e8097099a0b3204bc027006e18e4043c06d03f500de15a917c804f0ad440d84a7054e01b4357868f071a14dc3db88b1288e00dc3ff93e10b12031c13e834d004d00de1c69447116200dc15a881b0bb2129c153863900da1abc86b82f306660c7201bc2b51036176425382a700da1abc52f868f006e48bc1c687b7270622c4a2381c906de04cc7b081190bde097c025808b05d6018201bc2b51036175c2ec84a7054e01b43578a5f0d1e072409982cd0ae615e401b92d1067500de31c8017017a032c2d08b0d1d3a12542f8803680db021c31c806d0a720ad4253881b054e17c458685fc810f021c0368539094e452c15a8049000e1abc34791cd22be418487088eb25ce16c49d183e10a0e0b7c192404980920462043c4d300db14e415a86af094e1e24a0f84410d82457c40d864f1a4a4ee40438f690c1201b440340878d5e0a9c30f90d7222601b616f82f280d747a486f406186120c740d580011f963e847158fcf1d9a084c20f89fe809f267455d404982661abc024804f07c2340a027c3f3009300bc0248afb12f24d4434781330d5e340c2bc879d09660ae488e40498d1a006409986af032203f48604037811a021c6fe80111141009e2ea85d903d20c749834013888a0092007c6f924c500260de91a0800b) (ReplayFast.packedGroup 6 0x39e3b98059078a005c0dc80e71b7236dc1aa83ad0302135c26f80ff1ab60b9c9e740e7878a1a2c10e80e704ce08ec03886f10ea20a741a18bf2831b17ec0f440958d161a3404a85fb0c45025699483e71a7a0fbc69d80cd1a62350c00b8d3502fa1a3433b86750d16025469988c5051a0634107826e831b0f141d690170f0e2cdc69f8d450922069c6fd4095a6520334698817d002e1a3434586bd012a12340438d3709ce097487f89be812b05f4345868d0c464ca40668d311a8619e404a859b2409062600b8db925c6366a0a4c0171b021a2c9ef80871afe05246c1831905c235620bec0170d160d345f9415d802e053c6b64153878a17ec00b8d431b7e378c1f78039043a039c6ed807106aa1ba43b991810756116c6f9860f1b4202e60db80b8826b1a3434583e70c5504c664d8c96816702cc69d80411a61039635f828d034e490c0bb40dd802e1a3435e81bd05c20a0c95081ec819b1a3434782fa819728441bd89fe802f005c99440b3807600e46c340ab838626fa04fc05125950256346868b0d1e02542878b3703ba31bc65f40178d7e1a3c07283dd01ca033400b80cb013e34c46b480b30155027e072868b002e1a3c09880dd026a054c0ae809e81bb0394345868d026226fc00b80dd01ca1a2c00b8153120e057634581dd2845054e346868b0d1e32fc64893030f361ec455c866b18b904c600b80cd0d1a0c2409881358d161a3c28692730a6104c60e180dda3be35e46a180dd02823592065c087002e032a066c6bf0d1e4bfc57340cb819a032a072c68f0239037635f868f16ca462a066c6bf0d1e078c0ce81030199032ea1e81e2816735a434583190d7e1a3c0fd819d02620332055d43d03f5005e04381e90bf6135c346868b0d1e0574164818d036604cc0558017016613dc27a862b078a0fcc1fc80dd01ca032c0ff80391b3636646cf88471c1650046a440dd80b235ac6ba8d711af635dc6b982750336116407483ad0ef605f2065c0b30d1a05740c6867501561a2c0f481b309ee18ac1fc83f3078a13d400b8059026617ec26b8679019618bc7f080dc819735fc6c88d891b0a361c6c6845904ea032c1d640b3802e07c40ae818d0cea02ac0d98135059207a42fd84d70d1a19dc345867902a63f6c383862b078a06240f080b3029e35a2059c0b3029e35aa059c1b7042607fc05980e5232635d20f0cd791b42374c6c780e504ea07820c4c68d0c5e247c0f6415383d21a343459292802f06cc0f486bf0d161a3c0a98017076a13fc9c585c51172350a00bc15302ba063433a81b3026a07a434686770d1619e48f68fdb05021c1c315818901ee444400b93c48313063433b81e923da0a040ae81b3026604d43478781084607bc2004153831a02ac0d981e90bf6135c346868b09ee13d42a58d451a6634bc69e8d3908b2017413a862b078a0fe41d78d4101971dec0c440ab836607c41a380ab23f234da055c1f1068e02ac6b7814f1b9102ae0f8815d067206cc09a818d03d213d405580cb0a9902ae0f88347036613d46e584f71b8a35bc072818d0002057416481e90bf61af41e283f307f207fc6e18dc71b0616cc05581531a9906ce0c6815d03e207a433a867b05e20d1c94a418d83e20d0c0f485fb09ae19e4307861503ea31dc2a5908703c60d1c106818d1aea35f46ab8d7104f2065c99483c507e60fe46b98d7701d2000a0c6c68b0d1e03940a08d611ace357c08e845b04f206340b9817902f61ddc39183af03660f148f3420d83d219e463b854b0bf61a343458d2d1a5e351c69e8d39031609e431583c507e60fe469d8d4101da000a0fdc68d0d1e050417d8d5883c7078c6ae41f582ba0b9c8dc81f082bb057435f868f016e4ca40f882a505464c7434581f501aa31c486f41f583e20a94151931d0d160c6469b834b1ade4904940415d8d1a1a2c0f6815d137e3c820aec68d02b907c63458bf281971afc346868f0d7a03ec0f780cb0736125a0f7c6770cea335c3f041e98d1629ba0f1cd37028235ba0f0c1b70426493492d41d78d1622dc0ee847683a727b40e98ef083ab1ae417c41d3979e2f242af8bcf1792001429e82ff0a8627b43658c0926962daa070c0e104820a720e7c2a92005036660380d91db63bca0e4cb851c55070e3648290835706ac96741b583ce073a0d5c2b5066606aa0d8d3f1177217e20d5d3e7056d06a63588bf3056a1b4c3688a5f0d921ac460b8d0703521acc3498b811a4206ac8878669122d06ae15a868f094e455c01391d7046e23320d4c2b5182e4adc4d086af0a56327434784a722ae47a401391d7239a4b9c11b80328007000c8ca41a380063ada0d0c00308b90666001858c8323000c75341898006446a0c0c0030db905f6001870a82f7000c38041798006465a0bbc471233105d621c8431150a0a6c4d14163a2ae01220afc37b03ba021c15f40eb92a203aa0aecfc5238105565918b7280c70764031413d8d9a03e209dc6cb01f1004635c80108253001449d41278a524bea092c0870bd1046e2a1800482231ae4002410fa2be14e40028314805700ac0024109a85e2e62050cb7d014231aa07cd1ff19e2038c00291a681c72cd407c8ba123fe33c40718c1d0a7e1514a188caa81f347fc67890cb0abe2f5a071c0e323fe33c2071c1090c32469c6718cef1452038c0028b35010e07742f480f91905)))) (q (q (q (ReplayFast.packedGroup 6 0xee1bc81d2804303e401d8020813f15cc0b18788807700ec00bc01715bd026600190f6812b427c74283cb215100ee2af813b00750166037841680ab18e47eb403b8076005c676403b800a143401d81d300aa150c29e805915a62c2c58d9303025a021c3d289b10e2a524202cc13b000a015429e8ca700b204eca178b9c80e307740924059800a01542a1803b03a614345be8087025a50943ae80711409015601d81d3000a143402a853900b202648198b991912509415980870eb61d7497d87db0f460de425f8cd30cda336450f8619012a335204cc6cd00b10256322928880b3038c002405580b2015407c40718dce524202cc03b03a62c6c5c48ca112e650940d680870eba1b9c0ac8a1480ab1b3401d81d3000a14348198b99010e5094096875d0dce1c240ab403b800a15142a3853f0056028407c803b0d9a328201dc6cd0211008636586cf17a9005e36480f88007000c35f868f016d003e1e981d28013173c7cf40038006025400b868d0d1607a42fd8009001e008469a8da71b2a4c040dd91810dd21f1400b868d0d1e496c0388d81006a279408f40218012005c34686bd004207b4950801b13ca0b2a007c003019a003a004c009037e014493b4009802e00846c080031b2a06dc69a8039012a4c046de868b001e13e40f485fb0d1a1a3c3158009078a08e492d81ff03ca1ba4375877323021ca40fe880925ca1b44159860d142236e442392130fb21a8c250835d22e900863458003001e13e40f485fb012a005c34686bd004200ec6a08d330cca4b8c6a387350c560024306877b078a098c69e901724264bf201dc1e90d16000c00784f9004217ec04a80170d1a1af4980803b1b3e19946d2862b001218341e282631b36496c374877323ba484c6ce8cf71b3100ee0f4868b0006003c27c8021007217ec97191810dd201549ef40218bf6000c04a8d311afe363425586651b1218346c9400f801e008469882171afd008610e8020801f005c69a8d8104263652004c1e90bf61a34345862b078a0024001801709f2003c6c086d1137d003e2fd8665001e34c46bf8d93095618346c4400f8d1a1a2c05540098006025400b8d411b3e36f46c69301042e45dc97140038d1a1a2c311800f012a1a343458615000607b40048d411a62183c6a38665116e11dc4ce81d91575002630a80550006003c04a803b00110156346868b0f8900ee30781d30d161a345f9834303da17ec1f9803b00aa19946c98df3043a00e44df80591bce144c42340598d1e2a4c4d640558cea1a2c33c8477010e08746c18d8f00aa141c170831880ab1a2c3478474807737c46f08d8d04da087401c81770dd21bc43b98751202e03846f48cf71aa50026345868d0c2a000c0f6800f0bf60254307862b00120f1405c8de0801302cc2fd868d0d1618ac1e280091bce377c6c9921323e205da004c66508ee08746c48d8724261de43bb87c10f2a195436691ae800708e400785fb012a005c346868b0d7a19e40018d410c1e18ac6a38665010e34dc004805507e634c412e8d4303ae0a0c68a82e1240a2682004cd410cca09b469e80ef1a76484c3bc87510f820a8436786548007003c04a868d0d1601640018de10c1e18ac6f383c50cca11dc043821d1b8a362402a8009238603746ea8d511b9e358421081970321000e3078239001e17ec04a868d0d1618ac1e280990172000c6ef803b24261dd43bd86f70de6498c0bb8d550012364a001c017012a4c0400785fb0cca11dc043821d0006027c6c1400384721a2c18c82dd05c2000c04f8d58800709b434680031b0a3734004812b1a9d000e332826d00b2065c0d081910346000c3f68ddd08320d4c7338dd68173005c980868b1be237641368003010e371c18c82dd05c237440cb8d628133005c35e805504c6097467b80991b1a37a401c84e102ed026604c8d931bda00e40bb91f123b902661418a5f04da199423b821d1b16360c3f684e705c236140cb8d58801f17ec04a80170d7a36f469a86150c1e03a46dc8dc1079e003c0728d4b013209741418a5f1b66139c1708db51ab609e40cb80030fda02e46db4099802e02542fd8d350c2a36e43078dc11b7a03946a5800f1b021d34346868b137e30b418482911b66106407381351b6e33dc6dd91dd10be1dd46d39187013104d602c80e9002e1a2c90987770f2a0c6424182dd05c2192c6da8d5b032e05e2073c0171a6a00e404a8dbd1b720f3c0e980e90bf6039c1f98db706aa484c3ba877b0eda1bcc1bf81db00e1039e00b8d3502ba36fa072c0171b7a003c6c0868d0d161af404782630155003e00b868d0d160154965800903da36dc01a8d4b0472003a05cccf71b75015602a92ca812b4ca41fc9329019a1a3434580951b1e0f9c0a98622812b0254994817d019a063409a83ef0166039c1e281490dd21dcc8c0819b078a005c0728db91b2a36dc1aa8213017103961e2821d25c606246cc8355202e0eb43c383ab1b3a135c6d1845b011a03946d240e7819a4ca40be8095031a04d41f780b301ce07148c2814f010e35ba0a4c017029e35b40bb8d6881cf0f1407386e902920f140ae8177843a3232073c28907de0f143b9819b01ce36a46d583ad0f0e0d5480b84d71b5e0eac6d681a708b6023443181771b61066e1e28d891b0e0d5480b83ad0f0e0eac6c584d71b22116c04680e51b25) (ReplayFast.packedGroup 6 0x1644d086910d661fdc3a187572632257c53a8063177d016663380b880ab008404581d10d62005c038819b00aa1d3c364802116461ac4368892f221e01645df84a303a6244c30d85d325a5066e010808b03a206a43fb875716461ac41638906829301145f9407180e203262bb8021011617d407240718d92008404581d10d6201c40d487f70da23ad48b28bf30e86260c048824704564ada038c6c9002e0084045928b264e1ac48b286d11d6a24bc4c18bbf080a024403892d312a207e4771916b082901c60108b230c36074c0388058804347040108a5f1f8900867e281a90fee1f2c064830903a21d5c0104131808a437a064c0c901325082064c0c922c9032e2b1801681933f140d487f70f961b2436884772616349a058c8d9002d008660286e4802300140e986c102364c44010834b06a23b1c117801104fe234204ac37503a501162bb82cd0aee0254058917b030a3964022853b07f644b48889339069a031411840b181920d3406581a7012a068c1a882df01324c442458131061202c42df886305123bec9d241318aee0522058c0cb0162164404a93b7034615dc064834d06a2122ca4082d3226e026416f8f79155e2f642a98131253624ba058c0c9069a510c98880b081974fec04a40c985460a94988857701ca095c0c280cb181e032454b40cb812a15dc072825704aa068c04c853b0a822d44065819b0359032e8a4808718520484065814c835b025418c81a38a8e001204ac62b012a04442bb835101bf095c0724095812a046c3154095a292047c00d862b012a157c8b940958132068c47c857726823fe431580050a7a48c49888185106e452409c908703a60e5400892010b7e05240728087047206b41a8893d1df200dc41d8601012a42ac000824d01be11240c7821304ee06dc589862d1cfd06b6088862a834702642bb8185106e452431580050a7a04e49a083950d720532065c1d106123de499281dd0195068628881d2833b00c40618598833715dc5f780e4832f14fc00241918c720ad40f3823321aa4adc100418d8aea03920c4c4cb15f505f6304861301f901be03781d282ef427c84c85511f2d004600893390a860472008c53d02ee0f1489e87f314be00bc914801082ef14f42a183c502ee05e67fc922882ef1ae41d8416383be0b1a0aec5ed01f9056622b845b1d35055e459840103a5049609293a282a73cd401e88d10ab9024e5e886cb17a5000e0018092807b000c01e414980063b5a0a3c00324bd04f6001911c8277000c884413580063f22095c0030979028e00180a2819f000c067412780062232092c0032399042600181c081fb000c34440e781ce151400280fd12ae237a07ec0e70a8a51042bc922f2642167207cc00511bd03be6168b7281d7000ca2440e983da0bbc7d640e7a192437a072c0030d85038600186af05b61a2205cc0710d62074c29380711646245c3688b690d661fdc7a3937680e301c45a79421000615cc43540ad854e18a2038cb4f01162c8c35880710cbe50ec28693c90d661fdc3ab86c90da2241c9898bbe80e32c8c0e980598d62149c1814021800602b405140178816021c03880e50832005c002850d01c2074c0108539017211e424980590bc20ddc077405981ca03840e9805906ea03ac00b80050a1a039c4d880e91329039e07280e103a601641ba80b9002e001428684c50f421dfc2d3405981d6005c00280210a72038407381d316fa2c2c5488c7f0566016450240eb802e0014010853901ca038407381d301f20dd45be8b0b18f618e430c8a0501d6075463e40f98172005c00280210a72039420c80e701f20e2c30c8209028e005c07380050c3203f45ce8b3103aa339207ec6d7017103e6072841901c201c424981d3017211e400b8005004214e428680ef872a10ca05cc071002e0014010853901ca143407080e703a62e64819940519110086038903301ce038403880e503a604f45cc802119a60e9450f402180e2039c5cc82b30042038400b80050a9215ec0e98cd9059a2ab402c8a1e80e3038400b8021010e15dc07380050a7a3bac2a1822f03a601c45be8a0501de31aa038c0e1002e008404380050a7a039428680e703a60dd407c84c501d21e9438a80b900e2271c50a8a2514f60acc351931f0b822882038c0e501c2074c1ba80f9002e008404380050a1a13143d2853d01d21c5405c857701ce01c4037815701fa04b41668b9a81fb005c002853d004215dc1668ca28173039c07081d3132a02e4a4840f981c2005c01080870aee039c002853d1dd6150c11781d315a626c458d80ef80de04b435c8e0c81d3039c07081d3024e231c159948681cb005c002850d01ce03a429e80ef16de2bfc62082b3010e04b49bf870f01ca055a077c003002e00142a180210a7a143407080e703a603e442b88d7165a2e6c63d8ca328320acc8f78087025a03f498940e9804203bc07488d7002e001428680e103a6042409d8b3108ee01c463f410999a61b5c66f40ef8006038400b80050042039c29c8eeb28922dbc6258c41092604b414f934101ca3852074cc4d0dae312a073c0170abe102a072c0e1258e074a071c3bf02960da2070c0f9002e102c00285470d9a501a06ec6430f59033629781d2817329ac0968a9c816f000c42b40b3866600941a5834d056a49e46888169046a3a8a050c47b03a5)) (q (ReplayFast.packedGroup 6 0x22da05ed1b5125d00de0648bf2802f1874002811b0d72005ca0a8579105a41f41a84017800a134401b861d0266001435c8087000e012488c8efd28520d2c26784c7054204f405e93b9063e48a400b40bd863e061200bc143002d00de30e86190266001435c8087000e02f406080c5099e134402491190ed2495401b82a11825050e05c817704f61842024c0e1009104ce00286b91fe9043e13e8fe4820f3c4471a82871c6103f68548f990aa2428a070c0e11cf60a0484b40e183a609ec73e40c98abe08e414f811d0666157c95b834d049a02b205bc1df21bd02b67eb90de802f097c7338016813f1e641494043804e0524003811c804f001c01382b905761b0431b8bf30166027c064804302aa05940cd83191dfa01bc9358e86813f009c15c82bb17e6009405980070d82027c31b892f053e07d415392f10579027e0a1825902da005a013cbf3013e009c0d990df03761a74003910f00aa128c48382b3125e07f498988cf0eaa1b842e985d103f6008482e81f50c360252013c027013f0ad43578bf324f24adc199885f21be0bd402a82850266417a013c9070d96070404386cb036e261486f892f284e4c4c3ad87cf12b23c14158905d0041003684882832125001e0138007001a18aa03fd3a309a901ae0ce81be800f00340038027094e01ac8ab8119020e02b2003c007004a009c15d85f323d10036013806b2896188c29b800d24f501c604382c680d7437c013c10f001b01ac29c800d004e47a446f402780d614e4013861f0c3217742538393070e17b4a44802926ba0384975406b804e129c035838d00e218a2024d09b1d020a0c8524027804e01fc2b98539001a237a013c07f0a72003404f8027112e1b3c490402780fe009c04f8539001a25f2013c07f0f12012405b8ec1004e148431280e70c7902de03f85390f124c8c02984a70d5e03f204fc07f0f120dcc0138a5f013e19bc2e887ad05821d6c3e780b681fb03f4070835f117502de4a685ea813f027c03f8539001a399403f8789016e0dcc11940b78f120dcc29c800d004e297c23b862122a5027e03f87890a721abc991809f05a6069204fc07f016e027a03fc0270042297c4978bf3256e08ac03f419d8d9a06ea0b2c14905760abc15c802502ca0afc7298687022e021c60b819d063a07c415481fe857f0afc5f941ff8c3607fa15fc1490576009405982bf054e4bb215fc92f055e0a7c0ad816d03ea241c15ed423010e0764163910f27de1d5215dc0a321bd0236046825e8573437c15782b882cb03040b2933482df05bc2e242b9829215dc31e80e482df05bc92c425d811602c412f812304ba2422157c14900450a7e0a4916884a3094497641498292437a0b3c32b0652069c95d40b9853e42b2036c25702da0abc05c8017011a1a0c1b6863900da2fdc0b342af82da095c13041df8c4618e47eb81de84e7094c07241df808a04720dcc42124c646dc3f540ab85ae0d4202ac0ab00aa49e40b68984815701544c2825302da0a9c0c24055925e055402a927902b602ac0d49423120e07648b441a982d6078c0cd81a9116e0a5c139416b858e1d741588fe881574adc115905d004201fe05585d11f8e05ac0ef80c880ab05cc03f905d00aa047203fc90702aa0c64157931305661d543b0807f04b20d2c19681b880ff0abc158944f04a6098403f85c6856f443c3ae87a322a1077e0ef931702c506e604382b7229e06e215bc0870d96241c1f181e8856345a404881f4855f06cc36581b6854f15dc18c82a0854b0764a1142a380de390a150c35101ca03cc371429fa16215447cd40cb84aa032a14ec6cf012502fe05f87111f0a05047584293878a1202146c3c507010a2e1e283a883a70f1c0e94287879a074a141c3cb03a50a061e781d284fb0f440e9427b87aa074a13cc3d703a509d629481d284e311fc0e9426f8792074a136c3d903a509a628e81d284cf0e9c0e942658a9e105200bc565002d09862b3801684bf15a400b425d8b22005a12cc58f002d05b60b6801684af15c400b42558ada005a129c56b002d050e25780168243050c090404980a60122127c11b2299092e0438f4e846f021c7e941b5810e2a620c8c1b5032108d604384068453021c114418986c60622097c35f025d003626b800c813b1b0404e4233860e3e7a118c08728d108be043945a80e317543568070844f322c00b419d8622150406b819d22c1088e19789c484431b3c528421f9f9a1ae47f3421b8db6024a10cc10924fd085e23c81d2841b0af493042018cc2005a0ffc1ef08a900860108f7883fb008423441fb8042347a0fac0210e0507c6010869483df008468e41e9804233320f3c02116f107960108a8e83c7008458341e1804231920edc02112e1075e010898083ab008452641c580422b220e1c021156d07060108acc837f008468241bb804234aa0dcc02119a106de0108bc0836700845de41ad80422aa20d4c02114c1066e01089ba8047008401188d71ef105ae0108ac9158a190c56640dd80425182064c02116aa037445b40b982d6005a045c4a9002d01c615a80fc80c70a0c104944d0575016602c8ac1053629fa02cc295052e2f9a02ac0e70c550086a1080550aea008431b80e480ab1ac4483805503521fdc3ab8021011607443a240559d6a01542b58021059a022c0e886c9264e2c8c8b589170192) (ReplayFast.packedGroup 6 0x1bc788409f800a246a04bc0050539022643a801c80cb187400e405d800a2f32008c1dd00764a1a002c01d000a1ae4008404d8f421f3c0594045a6364c4a01cc08700761b12008c01101dd005e0448260802b403c80682831c8500461a88011007200540268017092600541a88011009a005c0438044802f005c5b3404586a2004400a8039220e011423b80bd1d023f440a08f5d003a005c00285491872025a022c01d06a2004400a804d0072441c00b80050a922b9c61c825700de01242788f5b0c2205a49624015803a00e40088005285a007400a80450072005c002854906a2021c04f801109260d2c13f81730686012427884f71ff2039445493db00ba11dc05e80dc80bb000402e849300ca1cb47b1806f04ee38ac0cc936e813f00e47fa401586960d4413f91670072005c008809f072a0d4468c91e5010e012400a802b9ff20eea00ac01d002e0e5404380490056001429e84f1019e23e403780f9002a2ac204fc01d002200e4002942d003a18640088351007234648f28017010e3fe41de8048812f13dc0244039803a025c07f88050c3a065c0d1801106960d4413f8173002e0d0c8ea808723ca0aac97093c501b603cc0c282571ff2039470381af28ee473c5778611017200045388121042600e4a2886e90dde1c5c39289771e3e05847c6409781fe025c1508184812f00740cb81a304ae2b54002808707f20fcc1f48239069605cc7038183088e00740cb81a315aa00141f983ff0c3e005c1a1809714e205342d980ed12ee113c6448cf90e4e0dec04f40ff803a001407f835107f20fa41a5819f100a247c0cb81a3002e05b456a861d0022195c2398ff904c903fe00e81a30049004600e8011034603aa008c01101d503e61ca900d01f2390a07ec395213e3a1407cc06f11f1033e0f6900d1f96426c89d909e812f0ffc1fc80dc805700740158017023a00740438097002e00142a480f9008a4d0406783511a324ce407e942d009103f600b817881f3007404b8017000a03bc07c85490d72004600e80111fb903e6015801c81df005c08e40e5802e502a06ec01d287e1ae495a4097803a025c00240cf8222007205bcb39021224a200bc01d000a151405b8017099a032e1b280e4816f007400280b70a961ae41a840b7803a001435c8545010e001c00b80b727720efc024801d000a005c2a2811b0c4a495c24940c981d6124a05bc01d000a151408d8017016e0e2424940b7803a00142a29341010e1ae400b80b7000e01241e0835123ca51d43124089811205da05bc01d0af602dc90f40bd84e202844fa40b7803a005c002854506c902ce6279336815b3ae400e40ab8c32007204acb5d05362efa048c091012a3a2c13c90be812b09bc1418e8c812342f4744827d2175023e87180ce811b021c73c900b043a41aa044c611050603f2035ce6d04f241b202fc01d000a25942234055803a048c07c403f8ae603e400e4023803a15cc2a180230246022c87c8026804715cc1668023285200f2013c5cb1ffe05ba011c01d0ae6150c33f94291d850086044808c803b2fcc01390df0ae6008486f801d00a9008648382cd125e00842e882372845007601390df003a24bc483805f0ae6026406482cd0042174403586cb03c200fc3d980bc803b45a400e80b3004602aa00ec027003a023c0038094811f241c04890df28460764038875b0e76023c0d9905d125e49b4010408f83b2009c0738297011d024604881e303b607840f3942305622562048c419015a0244055c02721be001c127831906960d4492a8ec723ca346492c9338812305544839423130a024420c81d900e206a43ad815b0e8e091c124822b051e0ca4055832a815b009c003801d012b1ab40d5405f804e001c06e403f804e001c0dd81e90366129459d40379d06427414190a6803b02dc0f786570c52009c00e90df01ce15cc2a0804b21dd007601386290c4600dc00e83e707d200fc86f40418116032a01fc0070ae6394c91f85c2806f009c31185f501590076013862901ce188c0fd8007125e174c00e81c1035a07942aa808b1ca600da00ec1fb004e188c49785d30c52001c172801d0c621f7c3f287c70e96180c01f8041120e0a941214041925e07ec2e986310fbe1d64120890705fa508a01fc92f0c621f943a58edf007e3bdc1079422807f0a3c122401d871a178400384bb045608b400e8edf1e0e3c34020823b00be0d541468ef70ed647548f28773030203fc01f8f1708b20a2c27181391cc500fe0038094803b0e342f08007097608fc11e901b2042402401f805f06aa47548f2828d0ed61dcc0c080ff003a40ac3c3902d012b169492c8226803b039c00384bb0a8250542d28139204e40b47a084e30039023e03782288107034c8ad4027804e241a035c23703a9009e08e8bf30262009c86f942722d215dc04381d9052e0b1c3ad87470492023c0c2815b055e05b449782bd03e9010e952816e806f1b340e1402780d6009c82e8027116e15d45f98021008604ec0e280ef08ea015415b8162804f04cc5f990df221e078445b802703be18e40fe82730946186c04a88cf006e06ca013c8b7221e020c3378155253e009a041c1c5116e020c45b8bf3027a0acc0d980b314be49e40eb815b02d504f688788b703760b143aa813d004f009c0f4413d89421a6c370413380420784887942302be))) (q (q (ReplayFast.packedGroup 6 0x160c8800480d30a1c137827d005641b403a8e6c800b0014014c0e70db23482002c005016a03bc0cc80a7000207e4014806900d500a601480ef0332029c32b81928053001405a80ef0332029c000802901ae0fb41f38211042a00ac7f083c3030603942db81c8800b029c01480d7018606640778625000a04e410880cb0bee00ac07980af0935029e0148289035a08240e392e9064900a60ea80ef033200040fc802900d2001405a806b835a2efc56d8bb3046a040a002c0ef033200040fc806b045e06040d68b97000a099c0d0906f01b602ea035c0ef03f218940cc910b240617dc01580c5082603ec2ff8181033203bc1e081ad000a41ba014c65701de08541088199000207e40ca819303c239b401480b507ce0f847f0802b20da114405680a7047201aa056c0ad0785039668386d901c901ae236846720ee41c42d58ac70372154477981cd1f2900a6014806b08c2485a0f0c0ef035a00120c9c001032a064c2ff9374814f07b414880a683ab06b4105415f98ae27d414d815e817b02f4249802a8323058c0884185842a25441184139842a480c11740318412082c01892f682531b2c073411f8afe161c12985c4820f099c85340fba16e003c85040dd820e03ec0a580dd214d041e083800f04da39ea083d09d04f63a0a07dc28705023a0a079c0f31cfa09e484b40f384de09f473d40cb801e09b41438e7b242e39f2057c18117f900a6015826d1cd9004e9c08012804b0bdc08381e102520402009c0310052006c012940b007e001c45a80c10c9e004c193816f02d9009608f86250336064400d8029005a2a24a05803f000e032c06280c1032e022c92c85c5007e00941ac8493015d032e0628031023e0ef407d80f302ae032c9c485f70be64e8409940cb807e0314018811f077a03ec065815682530a0c0ea411f823e04a4101801b006200a445d80c1005a061409c9294830b04a41018031018a00a4016801b0bb60614062919c823f006c0168007023d078613782791ce1041e737907b04fa41fa00ec10704da0a0400e412982c604a20bec2d902f9043e71a810f1fdd04263678108839718dc312409583f2072c0814005800a0252047c005011d077e002821a803b087c00e4107820e007202cc00500b1076e00289628203040400e4081810200720ebc00513ad0756247801c83a7001438f41cf800a0c120bac00502e90716002842e8387001452c41c1800a276a0dfca79003906ee00290e2836f001487a41b5800a472a0d9ce4d003906be0028900835b23bc00e41ab800a17920d4c00517bd0696002896083470014528419f800a25120cec0051e71007e002801e833700141a04199800a0c32094c1290039065e9c7801c830b394400e4183a64600720c0d2eb003905e62a3801c82ef14fc00e41738a7a00720b5c6b70039059e35a801c82cb1aa400e41638d4a00720b0c00517b5024e002809282bf00145e5415b800a2f8a0aac0050559053e0028ae4829300145744145800a2faa0a1c00517cd05060028b58827b00145ad4133800a0aa2098c005062904be00289d8823700144ee41198d720072088c6bb00390426002898a820b00145ab4103800a2d7207cc00517c9039e0028be881cb00145f040df8a86007206ac18301bd02e63678d20816b187c00e40b382da0ca2058c5770b8e02a600285e5068215dc0d388890152083418f9402815300142f28f3080ff00fc045807e8113001405a4083800a088202bc4770d9603ba020cc2927fe007435a85ed025500ae0438fd100ae021c0208e81029e4ad4857800b020601243f984f722322d94a1e80b901aa02c40154057803a001404380411d023f440a792b5215e151429f81031c0e4b14a00811d287a42548088eff02e6472c839821d100501060438fd10e1a42bc0a28f5d02063c640038f4c8013007400280410c4a001c00485430ae60c54044867f244e009a020c00511be001400e86a5062a0222004c0570012095404580b32296135400380f901ce020c1f891110b96031464289090081020e0028255011602cc26a80f901060b4c4b4408381f2095404580b309aa0b4c12a808b01ca02cc07c914b01de001400e80e7000e1f9c08c81050162321404180a9055a096c714861d25d103e6002800701de4d040118969019a03e207fc01d0a1a1ae410f8f1105063f2a059c01d000a15149a0854312d2143405980ee81f302cc00e40e5800a007407780e501f214342a18969003a187c059c087016503e600e80050c3e09540458007010e135405b8023019a3062072c01d0c3e4d0205bc005003a187c5ee838f0079029e002808702ea073a02bc00900ae039492a4057803a09542a1813502da0972004c005003a022c12a800701de033c2a180a702463964167812f06e6002407c8ae900ae0a5c5654009803a150c045812306e603bc0438a63016e187430f8ac300122afa05bc005003a001c555825501160084077808704d201bc7418e9f17ba099c05b8ac31c96186414840f9803a150c1b980ef052a027c02bc01d000a001c07780870c420764163875b0e7608a40da806f03ee187c0f68cc10552015c00281ed052205d4154900681df001492540e5800a001c0b68201010609440b340e3991200ec644903304ea4bea06ec26d1cf9036e01f800701c5033613480cd196d033e00288de8167) (ReplayFast.packedGroup 6 0xad458c400180120004002817702e6000c9d58137021a00b401780190926001c08e81350909000e0008005001213dc0bb8003010e002c02440099dd60002001c001037e0012000c01300ca00244d98013268202ac00880090006073c009800f000a00dc099800127fe1d4a000c133047200ac002806f1c1a38aca16805b031603b40248e7b0c2a18340008f6308a209dc0bd86f524c603546fc4037802200ac00480032066073c0078045006e01bc7068e6d02be02845d48cf5025a0acc659800701c501160e781ed14b60a8a01bc63b014a110c3a98cb500c2279459740118012000c009800f000a124c0d783fb0afa02ac008863b014a50a49ea401183da296c09040038db6013c002800300ba001c1cf8093010e0044096806f29190046002800f073e004c0b1800908ee02f413880ab00560fec2638219026a00da001c01300ca400425d8013000a14340018477015600440ad40038026003c004800504e200ac1fd8493015604d4001803783460482009c009000a01140238177073e004c01b804d012601748a3804f8dae04f2026c009008a011c36d8037800a0e7c04381772066322402c804f00aa130c5c58037196d004e0048005008e0e7c0438177008a003c02690331912014402c804f0026130c01b8b8a802740cc6448059009e15fc04380050a1a161c02f83f503b20774536806d0025017ea17903280b30584097810500c605c2028c00502ee0164049812f00a2041202cc005073e3224819808702ee013c65b8055800a0e7c8198c8902ee14341fa81dd016a004a027c9c9285e285a026c009000a011c0bb804f13660014023839f02ee143436d809300ba052402880b5260601340a04051810e052415986a3025a4dfc3b182d503f2039a027c58503bd00de0fc832f006e0002023c009009e021c249802b008e018c000404f801e00240754047808e013c05e82710e56314a027c47718be07e45bb4047842e02840398476808b1c34002400f823a013c0078005023a021c004839f000e011406180c504160f042688059009203fc0d7819f042201442f78167010901160078009023a0014043839f000e4ee42688045077e012407f81af0936119402a819e801f001408e808700120e7c00380470156013c9dc84d10fce01640a681b70422067c07f800f1c5501660278005010e0e7c00393b909a21f9c1dd804901fe06bc108819e809f00141cf9340808f001408e839f261a002408e8045800a021c1cf80070c9e134410280c301ae1da424d8048806f51346ff89510119004e5d180451959003e911827b0055002600280df00120472006c00502f24ffa004c00502f24d0400780090026028c0048005010e037c0c181790b7e06ec0238037001a06ac0cd8f812816473c8978210801b003473c40479ff2488a01bc183000a05e407f806f1c1a3a147368e7d068a138c04940138056001404380df030605e47fc800f01c20efc1dd81630c2a035c06281550c0e084409592c4801f00140bc804080130024007802a8013002400280ef010e060c2df8e0f14e2004c36385871ec64764059400f801203bc002808701be060c0bc801f28163fe4482801900a6012c00780e1077e11b4237809b015623e460140138446024a004c00501be060c00480b0801f001406f818302f23fe43c083bb01c10026051819b0356001406f8183015203bc0438179011e3e04538809d02d205b40bf8321258a161c06c8992800b017c0048005016a07b400783fd07ce06b40098191030211dc0188087030a01d4108900f1ece137c125403198da013a002c005019d004e0048132800b003c00285bd1cb206b40c08f7d02a1001600481330322004c018800504ce00ce02c899b02360a6423b4031810e01a483a4005800a060404b40138012003c09980870322060487e801303ae41ba009c087001e06440c090fd2152047c002400f8322021c004803100d600ac002803726aa004c099800f172a0422007c02b00d600c40198477014200240998037019e4d540c08287001e011c0a5906f0aba074a023c477001204cc2ad81d320d900ce015806b006e0024009807701060012018c0cf005601ac0438009006e00c4009d20303d645ac59c8047002600ca018c06b001204cc04381ad030201f483a822f03ae0164018810680fb00ac035808703020a1c007807d212e4af42e4407d80d600ac0438bb9006d01de0c09013050e003c8078673201901ae0048005026606b405a81ed010e015c02f806b133a400c02c86cf027a1b540a74075801207b40998181044a075c801406b8d9e056a02fc6cb000900260d6808703023bac004815080ab064c0ed4009801206d40db80f70386222c192868102210026067800907fa01548bd91170b950156023911100120fdc088867f00aa011c05a89e507fa0fb411c818101820314078813f1bd62b9c2e585a500bd00260c880090222189433e8639036100260c880370056033c0048099038900260c880370056060487e8009019e18942e090c30bee0d94131403783020372004c0f3006d0016004800500ca066407781ad1bfe000404a8028801306040cc806b000a033c0d6811102c637fc0db819d078203445a580090f9901ae002806b00ea00ac0e281bb031901d60c08191000a0664007828701ba03dc03e80772932425a035c1810199)) (q (ReplayFast.packedGroup 5 0x8a2004c0570026000c00d8001001204cc05a85fb002a074413a806f001e002c758903528162a1a00ac001001202d42fd827500de003c0058e4b28162ce40f581f2802706a4008c09f00ae481c04f843700ad003e007819d27163ac2007d08f1c7e004a005c1752682019401980b500ae1b2c00e400780de004a001c05d00030004004803f00060b4c067400380020194004803f000e1354045800b0022010c06740018006000401280ce8007001c00582b5001e051c015400180164d04004803f0002495408a8117002a000c26a80c90116009c2e24015803e002c15a800f099617cc09381cb024900060039341001200fc00082cf287a449402993ab0005000600593410012000400b8021000600641b984cb002a40cc0cf81a5032e173411940218002005c327800b056a002401f80210226124c09d93b08043003c004803f09aa00f409d8009007e002c26a81970bda4d040744017800e002c004803f0b9617140b7810b0116008412f4001a682421c003864f003e002c15a800f0012034c0c3833f05ea081c8f980ab002e05543f3818910b2000c0008091006a012c9d58fff0e8209ac011841903ae07040ba8fad017e09a44ce865d1cbe19243f84025800e002401f800f0186030406285c524b2022c091802502a603d492a816d25d9006600c810e800b00140d480f8804f12b401f800715aa118c92c81a7277e009c0638067070a080c0de865280430954045800922961354010816506c210ac45d815d00fd00ae06780258ae6037c2e5401d8062070495987d30ebe01c44cf814e80371b3c32686450289000601280008033021c00e401782fa000200ac0b70001004e043810080230204000400f82d60002005c1310001002608c8000800b1b3c7164003800204640ab4001819e00040d9801105f6000406781b3000a015c0088ff902f24d043128183000618541dd81b70421000e00280cf000206cc02b80110006047452f8179268204d42bb8ff927fe08e40c190b9009200542df808f24023ffc878800901fa03fc007943d2346002c0c781cd1ec639b473f815924ea37e2008c0030002033c0d9800d8b820472001c0570002033c0d98183000a05e452f8133001a004405580030082502c7fc82ed239e0efc2fc8211009218dc8788206801b04cc00081b3000a05e452f85e103da01bc00981a303ba29544cf803b001a41b2009c00502f2000452f93411c85004600081b3030600140bc8a5f026607049a080411ff239b4836827b050600ac911906e801f000452f80168017000452f8283043a41ba004c00114be39ec10e906c800700040b2807b00f2030c00d8019040e) (q (ReplayFast.packedGroup 2 0x400280890d9e001600080288007000400180ab000a02e40a14005800602ac00086d90251000e0028057000600e404f40018002004400240018002001c00680ce800f00040048057002204cc0ba800b157e2a6c05a82752682001a005c011000a027c004805702ea0764005875b00e1002e05a806f0e76) (ReplayFast.packedGroup 0 0x300ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29223 : (runProg 6 (evenMask 217) (s29223,get4 s29223 0) p29223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h64 h74 h76 h80 h84 h90 h93 h94 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,Z7506,(R u1 Z3 1)⟩,⟨Z954,(R (R Z5147 u84 84) u127 127),Z954,Z954⟩,⟨Z1866,Z5665,Z1866,Z1866⟩,⟨(R Z2634 u52 52),Z6727,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4335,Z7709,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5244 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z5766,Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z6843,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4650,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u12 Z1402 12),(R Z5367 u90 90),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2236,(R (R Z5847 u117 117) u120 120),Z2236,Z2236⟩,⟨Z3382,Z6997,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z685 74),(R Z5054 u120 120),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1736,(R Z5469 u117 117),Z1736,Z1736⟩,⟨Z2402,Z6358,Z2402,Z2402⟩,⟨Z3661,Z7284,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4126 u84 84) u90 90),Z7551,(R u65 Z25 65)⟩,⟨Z987,(R Z5166 u84 84),Z987,Z987⟩,⟨Z1937,(R Z5689 u117 117),Z1937,Z1937⟩,⟨(R (R u116 Z2713 116) u120 120),Z6769,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩⟩,⟨⟨Z290,Z4472,Z7747,Z290⟩,⟨Z1206,Z5279,Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z5789,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6866,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u74 Z491 74) u90 90),(R Z4692 u127 127),(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,⟨(R u93 Z1487 93),(R Z5385 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2253,(R (R Z5867 u120 120) u127 127),Z2253,Z2253⟩,⟨Z3458,(R Z7193 u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R Z5071 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5487 u127 127),Z1765,Z1765⟩,⟨(R Z2450 u127 127),Z6434,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3712,(R Z7401 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4179 u84 84) u120 120),Z7593,(R u1 Z45 1)⟩,⟨Z1088,(R (R Z5184 u84 84) u120 120),Z1088,Z1088⟩,⟨Z1973,Z5717,Z1973,Z1973⟩,⟨Z2826,Z6795,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z320 71),Z4523,Z7797,(R u71 Z320 71)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),(R Z5304 u120 120),(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2160 u10 10) u58 58),(R Z5806 u127 127),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R u126 Z3207 126),Z6919,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4904 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1604 u127 127),(R Z5403 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2279,Z6010,Z2279,Z2279⟩,⟨Z3527,Z7214,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R Z5091 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z5508 u127 127),Z1816,Z1816⟩,⟨Z2491,Z6530,Z2491,Z2491⟩,⟨Z3756,(R Z7422 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4275 u90 90),Z7645,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5206 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2010 71),(R Z5746 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u64 Z2886 64),Z6817,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4582,Z7833,(R u7 Z337 7)⟩,⟨Z1375,(R Z5345 u90 90),Z1375,Z1375⟩,⟨Z2204,Z5826,Z2204,Z2204⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨(R Z620 u29 29),Z4985,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2336,Z6206,Z2336,Z2336⟩,⟨Z3572,Z7254,Z3572,Z3572⟩⟩,⟨⟨Z884,(R Z5125 u84 84),Z884,Z884⟩,⟨(R u116 Z1847 116),(R Z5637 u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2560,Z6634,Z2560,Z2560⟩,⟨Z3806,(R Z7465 u80 80),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3955,Z7521,(R u1 Z7 1)⟩,⟨(R Z967 u84 84),(R Z5151 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,(R Z5671 u127 127),Z1894,Z1894⟩,⟨(R u116 Z2643 116),Z6751,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4346,Z7723,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5255 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2058,(R Z5771 u120 120),Z2058,Z2058⟩,⟨(R (R u121 Z2964 121) u125 125),Z6848,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4664 u120 120),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1409,(R Z5373 u90 90),Z1409,Z1409⟩,⟨Z2240,(R Z5852 u127 127),Z2240,Z2240⟩,⟨Z3388,Z7018,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R Z5058 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1749,Z5473,Z1749,Z1749⟩,⟨Z2423,Z6374,Z2423,Z2423⟩,⟨Z3671,(R Z7293 u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u84 84),Z7561,(R u65 Z29 65)⟩,⟨(R Z996 u52 52),(R (R Z5171 u84 84) u127 127),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5695 u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z6782 u80 80),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩⟩,⟨⟨Z295,Z4478,Z7751,Z295⟩,⟨(R (R Z1230 u84 84) u120 120),Z5283,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z5794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z6874,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z499 12),Z4702,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5389 u90 90) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u12 Z2257 12),(R (R Z5871 u117 117) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3489,(R Z7198 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5076 u84 84) u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1787,(R Z5491 u120 120),Z1787,Z1787⟩,⟨Z2454,Z6462,Z2454,Z2454⟩,⟨Z3718,(R Z7405 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,Z7607,(R u65 Z65 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5190 u84 84) u120 120),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,Z5723,Z1977,Z1977⟩,⟨Z2833,Z6801,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z325 71),(R Z4543 u120 120),Z7803,(R u71 Z325 71)⟩,⟨Z1341,(R Z5310 u120 120),Z1341,Z1341⟩,⟨(R u74 Z2169 74),(R (R Z5811 u117 117) u120 120),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6932 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4915 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5409 u90 90) u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2290 u76 76),Z6050,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3533,Z7223,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z853 65),(R Z5095 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z5597 u127 127),Z1820,Z1820⟩,⟨(R (R Z2505 u80 80) u128 128),Z6554,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3775,(R Z7444 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4283 u90 90),Z7679,Z141⟩,⟨(R u7 Z1135 7),Z5213,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5752 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6825,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4595,Z7847,(R u7 Z341 7)⟩,⟨Z1386,(R (R Z5351 u90 90) u127 127),Z1386,Z1386⟩,⟨Z2213,(R Z5833 u117 117),Z2213,Z2213⟩,⟨Z3351,Z6972,Z3351,Z3351⟩⟩,⟨⟨(R u93 Z631 93),(R Z4990 u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1700 65),Z5452,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2346 u125 125),(R Z6294 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3620,Z7266,Z3620,Z3620⟩⟩,⟨⟨Z909,(R Z5130 u84 84),Z909,Z909⟩,⟨(R u116 Z1852 116),(R Z5646 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6654,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3824,(R Z7471 u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4079,Z7526,(R u1 Z17 1)⟩,⟨Z972,(R Z5155 u84 84),Z972,Z972⟩,⟨(R Z1920 u117 117),(R Z5677 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2647 116),Z6756,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z267,(R Z4366 u127 127),Z7733,Z267⟩,⟨Z1184,Z5269,Z1184,Z1184⟩,⟨Z2074,Z5777,Z2074,Z2074⟩,⟨(R u57 Z3019 57),Z6857,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4671 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u12 Z1414 12),(R Z5377 u90 90),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2244,(R Z5858 u117 117),Z2244,Z2244⟩,⟨Z3434,Z7024,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),(R Z5063 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R Z5477 u117 117),Z1756,Z1756⟩,⟨Z2429,Z6390,Z2429,Z2429⟩,⟨Z3689,Z7322,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4150 u84 84),Z7578,(R u65 Z33 65)⟩,⟨Z1046,(R Z5176 u84 84),Z1046,Z1046⟩,⟨Z1957,(R Z5701 u127 127),Z1957,Z1957⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6786 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4494,Z7760,(R u7 Z302 7)⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨(R u121 Z2123 121),(R Z5798 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,Z6880,Z3071,Z3071⟩⟩,⟨⟨Z531,(R (R Z4719 u117 117) u127 127),Z531,Z531⟩,⟨Z1578,(R (R Z5394 u90 90) u120 120),Z1578,Z1578⟩,⟨(R u12 Z2261 12),Z5974,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3501,Z7204,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5080 u84 84) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1791,(R Z5496 u120 120),Z1791,Z1791⟩,⟨(R u64 Z2462 64),Z6490,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3733,(R Z7410 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4239 u117 117),Z7614,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1112,(R Z5195 u90 90),Z1112,Z1112⟩,⟨(R u7 Z1987 7),Z5732,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z6806,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z329 71),Z4554,Z7812,(R u71 Z329 71)⟩,⟨Z1363,(R Z5318 u90 90),Z1363,Z1363⟩,⟨(R u74 Z2177 74),(R Z5816 u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z6939 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z565 12),Z4931,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5415 u90 90) u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2310,Z6074,Z2310,Z2310⟩,⟨Z3550,Z7241,Z3550,Z3550⟩⟩,⟨⟨Z864,(R (R Z5099 u84 84) u120 120),Z864,Z864⟩,⟨Z1827,(R Z5622 u120 120),Z1827,Z1827⟩,⟨(R u57 Z2512 57),Z6582,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,(R Z7448 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4303 u90 90) u120 120),Z7691,Z164⟩,⟨(R u7 Z1143 7),(R Z5218 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z5757 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6832,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4604,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R Z5356 u90 90),Z1391,Z1391⟩,⟨Z2220,(R Z5837 u127 127),Z2220,Z2220⟩,⟨Z3357,Z6977,Z3357,Z3357⟩⟩,⟨⟨Z647,Z5010,Z647,Z647⟩,⟨Z1706,Z5457,Z1706,Z1706⟩,⟨(R u126 Z2384 126),(R Z6314 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3641,Z7271,Z3641,Z3641⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5138 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1857,(R (R Z5651 u120 120) u127 127),Z1857,Z1857⟩,⟨Z2596,Z6686,Z2596,Z2596⟩,⟨Z3840,(R Z7483 u80 80),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4095,Z7542,(R u65 Z21 65)⟩,⟨Z978,(R (R Z5162 u84 84) u120 120),Z978,Z978⟩,⟨Z1924,(R Z5684 u120 120),Z1924,Z1924⟩,⟨(R u116 Z2694 116),Z6761,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z271,(R Z4458 u120 120),Z7742,Z271⟩,⟨Z1197,Z5275,Z1197,Z1197⟩,⟨(R Z2080 u120 120),(R (R Z5785 u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3029 57),Z6862,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R u74 Z487 74) u76 76) u90 90),(R Z4682 u120 120),(R (R (R u74 Z487 74) u76 76) u90 90),(R (R (R u74 Z487 74) u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5381 u90 90) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2248,(R Z5862 u127 127),Z2248,Z2248⟩,⟨Z3443,Z7175,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R Z5067 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,Z5481,Z1761,Z1761⟩,⟨Z2438,Z6418,Z2438,Z2438⟩,⟨Z3696,Z7355,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4167 u84 84),Z7589,(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5180 u84 84) u120 120),Z1076,Z1076⟩,⟨Z1963,(R (R Z5706 u120 120) u127 127),Z1963,Z1963⟩,⟨(R u126 Z2816 126),(R Z6790 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4506,Z7767,(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5297 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2131,Z5802,Z2131,Z2131⟩,⟨(R u116 Z3117 116),Z6912,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4727 u120 120) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1584,(R (R Z5399 u90 90) u117 117),Z1584,Z1584⟩,⟨Z2271,Z5994,Z2271,Z2271⟩,⟨Z3509,Z7209,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,(R Z5504 u117 117),Z1808,Z1808⟩,⟨(R Z2476 u46 46),Z6506,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3741,(R Z7416 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4262 u90 90),Z7629,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R Z5200 u90 90),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z5737 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6811,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4566,Z7823,(R u71 Z333 71)⟩,⟨Z1369,(R (R Z5324 u90 90) u120 120),Z1369,Z1369⟩,⟨Z2191,(R Z5820 u120 120),Z2191,Z2191⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6943 u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 (R Z572 u10 10) 12),(R (R Z4949 u90 90) u120 120),(R u12 (R Z572 u10 10) 12),(R u12 (R Z572 u10 10) 12)⟩,⟨(R u1 Z1672 1),Z5437,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6178,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3566,Z7249,Z3566,Z3566⟩⟩,⟨⟨Z875,(R Z5120 u84 84),Z875,Z875⟩,⟨Z1836,Z5632,Z1836,Z1836⟩,⟨(R u121 Z2542 121),Z6610,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3787,(R Z7457 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4323,Z7696,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),Z5238,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z5761,Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z6839,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4618 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1395,(R Z5361 u90 90),Z1395,Z1395⟩,⟨Z2225,(R Z5842 u127 127),Z2225,Z2225⟩,⟨Z3375,Z6993,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z5037,(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1726,Z5462,Z1726,Z1726⟩,⟨(R u126 Z2391 126),(R Z6334 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,Z7278,Z3649,Z3649⟩⟩,⟨⟨Z926,(R Z5143 u84 84),Z926,Z926⟩,⟨(R u116 Z1861 116),Z5656,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2611,Z6721,Z2611,Z2611⟩,⟨Z3861,Z7494,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,Z7512,(R u1 Z4 1)⟩,⟨Z958,(R Z5148 u84 84),Z958,Z958⟩,⟨Z1871,(R Z5668 u117 117),Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z6728,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4339,Z7714,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,(R Z5767 u127 127),Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z6844,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4654,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u12 Z1404 12),(R Z5368 u90 90),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2237,(R (R Z5849 u117 117) u127 127),Z2237,Z2237⟩,⟨Z3384,Z7003,Z3384,Z3384⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z5055 u120 120) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1740,(R Z5470 u120 120),Z1740,Z1740⟩,⟨Z2404,Z6362,Z2404,Z2404⟩,⟨Z3663,Z7287,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4127 u84 84) u90 90),Z7557,(R u65 Z26 65)⟩,⟨(R Z992 u52 52),(R Z5167 u84 84),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5690 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z6774,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩⟩,⟨⟨Z291,Z4474,Z7748,Z291⟩,⟨Z1210,Z5280,Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z5790,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),Z6869,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R u74 Z492 74) u76 76) u90 90),(R Z4694 u117 117),(R (R (R u74 Z492 74) u76 76) u90 90),(R (R (R u74 Z492 74) u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R (R Z5386 u90 90) u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2254,(R Z5868 u127 127),Z2254,Z2254⟩,⟨Z3469,(R Z7194 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5072 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨(R Z2451 u127 127),Z6438,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3713,(R Z7402 u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4180 u84 84) u120 120),Z7594,(R u65 Z62 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5186 u84 84) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1974,Z5718,Z1974,Z1974⟩,⟨Z2827,Z6796,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z321 71),Z4530,Z7798,(R u71 Z321 71)⟩,⟨(R (R Z1312 u10 10) u58 58),(R Z5306 u127 127),(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5807 u117 117),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6925,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z552 12),(R (R Z4905 u84 84) u90 90),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1606,(R (R Z5405 u90 90) u120 120),Z1606,Z1606⟩,⟨Z2280,Z6014,Z2280,Z2280⟩,⟨Z3528,Z7216,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),(R Z5092 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1817,Z5587,Z1817,Z1817⟩,⟨(R Z2501 u128 128),Z6538,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3757,(R Z7431 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4278 u90 90),Z7663,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5207 u90 90) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5748 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z2887 64),Z6819,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4587 u127 127),Z7834,(R u7 Z338 7)⟩,⟨Z1376,(R Z5346 u90 90),Z1376,Z1376⟩,⟨Z2207,(R Z5827 u127 127),Z2207,Z2207⟩,⟨Z3326,Z6965,Z3326,Z3326⟩⟩,⟨⟨Z621,Z4986,Z621,Z621⟩,⟨(R u65 Z1694 65),Z5449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2342 u125 125),Z6214,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3574,Z7256,Z3574,Z3574⟩⟩,⟨⟨Z885,(R (R Z5126 u84 84) u127 127),Z885,Z885⟩,⟨Z1848,(R Z5640 u120 120),Z1848,Z1848⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6638,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3808,(R Z7467 u80 80),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4055,Z7522,(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R Z5152 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1899,Z5672,Z1899,Z1899⟩,⟨(R u116 Z2644 116),Z6753,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,Z7724,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5257 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5772,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6849,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1410 12),(R Z5374 u90 90),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2241,(R Z5854 u120 120),Z2241,Z2241⟩,⟨Z3390,Z7019,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R Z5060 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1750,Z5474,Z1750,Z1750⟩,⟨Z2425,Z6378,Z2425,Z2425⟩,⟨Z3674,(R Z7294 u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u84 84),Z7563,(R u65 Z30 65)⟩,⟨Z1023,(R Z5172 u84 84),Z1023,Z1023⟩,⟨Z1951,(R Z5697 u127 127),Z1951,Z1951⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z6783 u80 80),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩⟩,⟨⟨Z296,Z4483,Z7753,Z296⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5284 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5795 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),Z6875,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4706 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5390 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u12 Z2258 12),(R (R Z5872 u120 120) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3495,(R Z7199 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5077 u84 84) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨Z2459,Z6466,Z2459,Z2459⟩,⟨Z3719,(R Z7406 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4218,Z7608,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1105,(R (R (R Z5191 u84 84) u120 120) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2834,Z6802,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z326 71),Z4546,Z7804,(R u71 Z326 71)⟩,⟨Z1355,(R (R Z5311 u120 120) u127 127),Z1355,Z1355⟩,⟨(R u74 Z2171 74),(R Z5812 u117 117),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6933 u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z4918 u84 84) u120 120),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5411 u90 90) u127 127),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2293 u76 76),Z6058,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3534,Z7234,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z854 65),(R Z5096 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨(R (R Z2506 u80 80) u128 128),Z6558,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3776,(R Z7445 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4286 u90 90),Z7688,(R u12 Z158 12)⟩,⟨(R u7 Z1137 7),Z5214,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z5753,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6826,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4598,Z7850,(R u7 Z342 7)⟩,⟨Z1388,(R Z5352 u90 90),Z1388,Z1388⟩,⟨Z2215,(R (R Z5834 u117 117) u127 127),Z2215,Z2215⟩,⟨Z3352,Z6974,Z3352,Z3352⟩⟩,⟨⟨Z632,Z5006,Z632,Z632⟩,⟨(R u65 Z1701 65),(R Z5453 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2377 126),(R Z6298 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3632,Z7267,Z3632,Z3632⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5132 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1853,(R (R Z5647 u117 117) u120 120),Z1853,Z1853⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6658,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3830,(R Z7475 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4083,Z7527,(R u1 Z18 1)⟩,⟨Z973,(R (R Z5156 u84 84) u127 127),Z973,Z973⟩,⟨(R Z1921 u117 117),(R Z5679 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u116 Z2648 116),Z6757,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z268,Z4422,Z7734,Z268⟩,⟨Z1189,Z5271,Z1189,Z1189⟩,⟨(R Z2077 u120 120),(R Z5780 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3020 57),Z6858,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4672 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,(R (R Z5378 u90 90) u117 117),Z1427,Z1427⟩,⟨Z2245,(R (R Z5859 u117 117) u127 127),Z2245,Z2245⟩,⟨Z3437,Z7027,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R Z5064 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,(R Z5478 u120 120),Z1758,Z1758⟩,⟨Z2431,Z6398,Z2431,Z2431⟩,⟨Z3690,Z7328,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4154 u84 84),Z7581,(R u65 Z34 65)⟩,⟨(R u93 Z1054 93),(R (R Z5177 u84 84) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1960,(R (R Z5702 u117 117) u120 120),Z1960,Z1960⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6787 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4498 u117 117),Z7762,(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),(R Z5294 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),(R Z5799 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6902 u80 80),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z535,(R Z4722 u120 120),Z535,Z535⟩,⟨(R u93 Z1580 93),(R Z5395 u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u12 Z2262 12),Z5978,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3505,Z7205,Z3505,Z3505⟩⟩,⟨⟨Z782,(R (R Z5081 u84 84) u90 90),Z782,Z782⟩,⟨Z1796,(R Z5498 u127 127),Z1796,Z1796⟩,⟨Z2463,Z6494,Z2463,Z2463⟩,⟨Z3737,(R Z7412 u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4243 u120 120),Z7623,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1114,(R Z5196 u90 90),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5733,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z6807,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z330 71),Z4555,Z7818,(R u71 Z330 71)⟩,⟨Z1364,(R Z5319 u90 90),Z1364,Z1364⟩,⟨(R u74 Z2180 74),Z5817,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6940 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4940 u90 90),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1659,(R (R (R Z5416 u90 90) u120 120) u127 127),Z1659,Z1659⟩,⟨Z2313,Z6082,Z2313,Z2313⟩,⟨Z3551,Z7244,Z3551,Z3551⟩⟩,⟨⟨Z869,(R (R Z5101 u84 84) u127 127),Z869,Z869⟩,⟨Z1829,(R Z5624 u127 127),Z1829,Z1829⟩,⟨(R u57 Z2518 57),Z6586,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3783,(R Z7449 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4310 u90 90) u127 127),Z7692,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5219 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R Z5758 u120 120),Z2024,Z2024⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6834,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4609 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1392,(R Z5357 u90 90),Z1392,Z1392⟩,⟨Z2221,Z5838,Z2221,Z2221⟩,⟨Z3359,Z6982,Z3359,Z3359⟩⟩,⟨⟨Z652,Z5021,Z652,Z652⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R u126 Z2386 126),(R Z6318 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3642,Z7273,Z3642,Z3642⟩⟩,⟨⟨(R Z915 u90 90),(R Z5140 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1858 116),(R Z5652 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2598 116),Z6698,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3854,(R Z7485 u80 80),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4111 u120 120),Z7545,(R u65 Z22 65)⟩,⟨Z981,(R Z5163 u84 84),Z981,Z981⟩,⟨Z1925,Z5685,Z1925,Z1925⟩,⟨(R u116 Z2695 116),Z6763,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z287,(R Z4459 u120 120),Z7743,Z287⟩,⟨Z1200,(R Z5276 u127 127),Z1200,Z1200⟩,⟨(R Z2081 u120 120),(R Z5786 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3030 57),Z6863,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4683 u120 120),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5382 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2249 12),(R (R Z5863 u117 117) u120 120),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3454,(R Z7188 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z725 7),(R Z5068 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,Z5482,Z1762,Z1762⟩,⟨Z2440,Z6422,Z2440,Z2440⟩,⟨Z3707,Z7357,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4170 u84 84),Z7590,(R u1 Z39 1)⟩,⟨Z1077,(R Z5181 u84 84),Z1077,Z1077⟩,⟨Z1966,(R Z5707 u127 127),Z1966,Z1966⟩,⟨(R u126 Z2818 126),(R Z6792 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4510 u127 127),Z7769,(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5300 u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2136,(R Z5803 u117 117),Z2136,Z2136⟩,⟨(R Z3120 u128 128),Z6913,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4728 u120 120) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1585,(R (R Z5400 u90 90) u120 120),Z1585,Z1585⟩,⟨Z2273,Z5998,Z2273,Z2273⟩,⟨Z3512,Z7210,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5086 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1813,(R (R Z5505 u117 117) u127 127),Z1813,Z1813⟩,⟨Z2481,Z6510,Z2481,Z2481⟩,⟨Z3750,(R Z7417 u80 80),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4267 u90 90),Z7633,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5201 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5740 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6813,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z334,Z4567,Z7824,Z334⟩,⟨Z1370,(R (R Z5326 u90 90) u127 127),Z1370,Z1370⟩,⟨Z2194,Z5821,Z2194,Z2194⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6949,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨(R u1 Z1674 1),(R Z5440 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6190,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3568,Z7250,Z3568,Z3568⟩⟩,⟨⟨Z877,(R Z5121 u84 84),Z877,Z877⟩,⟨(R Z1839 u52 52),Z5633,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2547 121),Z6614,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,(R Z7461 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4330,Z7705,(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z5239,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z5762,Z2042,Z2042⟩,⟨(R u121 Z2953 121),Z6840,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4619 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1396,(R (R Z5362 u90 90) u127 127),Z1396,Z1396⟩,⟨Z2226,(R Z5843 u117 117),Z2226,Z2226⟩,⟨Z3376,Z6994,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z5039 u120 120),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1729,(R Z5463 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2393 126),(R Z6338 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3651,Z7279,Z3651,Z3651⟩⟩,⟨⟨Z938,(R (R Z5144 u84 84) u117 117),Z938,Z938⟩,⟨Z1862,(R Z5660 u120 120),Z1862,Z1862⟩,⟨Z2613,Z6723,Z2613,Z2613⟩,⟨Z3863,Z7497,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7515,(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R Z5149 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,(R Z5669 u120 120),Z1879,Z1879⟩,⟨(R Z2637 u52 52),(R Z6749 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,Z7715,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5246 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,Z5768,Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6845,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4662 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u12 Z1406 12),(R (R Z5370 u90 90) u120 120),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2238,(R Z5850 u120 120),Z2238,Z2238⟩,⟨Z3385,Z7012,Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5056 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1743,Z5471,Z1743,Z1743⟩,⟨Z2407,Z6366,Z2407,Z2407⟩,⟨Z3665,Z7289,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4130 u84 84),Z7558,(R u65 Z27 65)⟩,⟨(R Z994 u52 52),(R (R Z5168 u84 84) u117 117),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z1946 u46 46),Z5691,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z6779 u80 80),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩⟩,⟨⟨Z293,Z4475,Z7749,Z293⟩,⟨Z1222,(R Z5281 u117 117),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z5791,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6870,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,(R Z4698 u120 120),Z493,Z493⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5387 u90 90) u120 120),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u12 Z2255 12),(R (R Z5869 u117 117) u120 120),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3472,(R Z7195 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5073 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R Z2452 u127 127),Z6446,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3715,(R Z7403 u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4182 u84 84),Z7596,(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5187 u84 84) u117 117) u120 120),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1975,Z5720,Z1975,Z1975⟩,⟨Z2830,Z6798,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z322 71),Z4531,Z7799,(R u71 Z322 71)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5308 u117 117),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z5808 u120 120),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u64 Z3221 64),Z6926,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4908 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1614,(R Z5406 u90 90),Z1614,Z1614⟩,⟨Z2282,Z6018,Z2282,Z2282⟩,⟨Z3530,Z7217,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),(R Z5093 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z5590,Z1818,Z1818⟩,⟨(R (R Z2503 u80 80) u128 128),Z6542,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3760,(R Z7434 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4279 u90 90),Z7674,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R Z5750 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z6821,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z339 7),Z4591,Z7837,(R u7 Z339 7)⟩,⟨Z1379,(R (R Z5349 u90 90) u120 120),Z1379,Z1379⟩,⟨Z2210,(R Z5829 u120 120),Z2210,Z2210⟩,⟨Z3328,Z6967,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z628 93),(R Z4988 u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1695 65),(R Z5450 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2344 u125 125),Z6218,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3606,Z7261,Z3606,Z3606⟩⟩,⟨⟨Z887,(R Z5127 u84 84),Z887,Z887⟩,⟨Z1849,(R Z5642 u127 127),Z1849,Z1849⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6642,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3809,(R Z7469 u80 80),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4063,Z7523,(R u1 Z15 1)⟩,⟨Z969,(R (R Z5153 u84 84) u117 117),Z969,Z969⟩,⟨Z1902,Z5673,Z1902,Z1902⟩,⟨(R u116 Z2645 116),Z6754,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4358 u120 120),Z7727,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),Z5259,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2067,(R Z5773 u127 127),Z2067,Z2067⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6852,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4667,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u12 Z1411 12),(R Z5375 u90 90),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2242,(R Z5856 u127 127),Z2242,Z2242⟩,⟨Z3425,Z7021,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R Z5061 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1752,Z5475,Z1752,Z1752⟩,⟨Z2426,Z6382,Z2426,Z2426⟩,⟨Z3675,(R Z7297 u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4146 u84 84),Z7565,(R u65 Z31 65)⟩,⟨Z1030,(R Z5173 u84 84),Z1030,Z1030⟩,⟨Z1953,(R Z5698 u117 117),Z1953,Z1953⟩,⟨Z2735,(R Z6784 u80 80),Z2735,Z2735⟩⟩,⟨⟨Z297,Z4485,Z7754,Z297⟩,⟨(R (R Z1233 u84 84) u120 120),Z5285,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z5796,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),Z6877,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4707 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1553,(R Z5391 u90 90),Z1553,Z1553⟩,⟨Z2259,Z5962,Z2259,Z2259⟩,⟨Z3498,(R Z7201 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5078 u84 84) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1789,(R Z5493 u127 127),Z1789,Z1789⟩,⟨(R u64 Z2460 64),Z6470,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3721,(R Z7407 u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4219,Z7609,(R u65 Z67 65)⟩,⟨Z1106,(R (R Z5192 u84 84) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R Z5729 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z6803,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z327 71),(R Z4550 u127 127),Z7808,(R u71 Z327 71)⟩,⟨Z1358,(R Z5312 u127 127),Z1358,Z1358⟩,⟨Z2173,(R Z5814 u120 120),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6936 u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z563 12),(R (R Z4920 u84 84) u127 127),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5412 u90 90) u117 117) u120 120),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2294 u76 76),Z6062,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3546,Z7237,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),(R Z5097 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z5614 u120 120),Z1823,Z1823⟩,⟨Z2507,Z6570,Z2507,Z2507⟩,⟨Z3778,(R Z7446 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4294 u90 90),Z7689,(R u12 Z159 12)⟩,⟨(R u7 Z1139 7),Z5215,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z5754,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6829,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4599,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R Z5353 u90 90),Z1389,Z1389⟩,⟨Z2216,(R Z5835 u120 120),Z2216,Z2216⟩,⟨Z3353,Z6975,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z635 93),Z5007,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1703 65),Z5454,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2380 126),(R Z6306 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3633,Z7268,Z3633,Z3633⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5135 u84 84) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),(R (R Z5649 u117 117) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2589 116),Z6670,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3833,(R Z7476 u80 80),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4087,Z7528,(R u65 Z19 65)⟩,⟨Z975,(R Z5157 u84 84),Z975,Z975⟩,⟨(R Z1922 u117 117),Z5680,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 Z2649 116),Z6759,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z269,Z4425,Z7736,Z269⟩,⟨Z1193,(R Z5273 u117 117),Z1193,Z1193⟩,⟨Z2078,(R Z5782 u127 127),Z2078,Z2078⟩,⟨(R u57 Z3021 57),Z6859,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u74 Z473 74),Z4674,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5379 u90 90) u120 120),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2246 12),(R Z5860 u120 120),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3439,Z7031,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R Z5065 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z5479,Z1759,Z1759⟩,⟨Z2432,Z6406,Z2432,Z2432⟩,⟨Z3691,Z7343,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,(R Z4162 u84 84),Z7584,Z35⟩,⟨(R u93 Z1060 93),(R Z5178 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1961,(R (R Z5704 u117 117) u127 127),Z1961,Z1961⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6788 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4502 u120 120),Z7763,(R u7 Z309 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5295 u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2126 121),Z5800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),Z6909,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z538,(R Z4723 u120 120),Z538,Z538⟩,⟨(R u93 Z1581 93),(R (R Z5396 u90 90) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2269,Z5986,Z2269,Z2269⟩,⟨Z3506,Z7207,Z3506,Z3506⟩⟩,⟨⟨Z811,(R (R Z5082 u84 84) u90 90),Z811,Z811⟩,⟨Z1799,(R Z5500 u120 120),Z1799,Z1799⟩,⟨(R u64 Z2471 64),Z6498,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3738,(R Z7413 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u127 127),Z7624,(R u65 Z71 65)⟩,⟨Z1115,(R Z5198 u90 90),Z1115,Z1115⟩,⟨(R u7 Z1992 7),(R Z5734 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z6808,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z331 71),Z4559,Z7820,(R u71 Z331 71)⟩,⟨Z1365,(R Z5321 u90 90),Z1365,Z1365⟩,⟨Z2183,Z5818,Z2183,Z2183⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6941 u80 80),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 (R Z569 u10 10) 12),(R Z4941 u90 90),(R u12 (R Z569 u10 10) 12),(R u12 (R Z569 u10 10) 12)⟩,⟨(R u1 Z1663 1),(R (R Z5417 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6098,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3563,Z7245,Z3563,Z3563⟩⟩,⟨⟨Z871,(R Z5116 u84 84),Z871,Z871⟩,⟨Z1831,(R Z5629 u120 120),Z1831,Z1831⟩,⟨(R u121 Z2535 121),Z6602,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3784,(R Z7450 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4311 u90 90) u127 127),Z7693,(R Z189 u76 76)⟩,⟨(R u7 Z1146 7),(R Z5221 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5759,Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6835,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4611 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1393,(R Z5358 u90 90),Z1393,Z1393⟩,⟨Z2222,(R Z5840 u120 120),Z2222,Z2222⟩,⟨Z3372,Z6989,Z3372,Z3372⟩⟩,⟨⟨Z654,Z5024,Z654,Z654⟩,⟨Z1723,Z5459,Z1723,Z1723⟩,⟨(R u126 Z2388 126),(R Z6322 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3644,Z7274,Z3644,Z3644⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5141 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1859,Z5653,Z1859,Z1859⟩,⟨(R u116 Z2599 116),(R Z6716 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3858,Z7490,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4119 u127 127),Z7547,(R u65 Z23 65)⟩,⟨Z982,(R (R Z5164 u84 84) u127 127),Z982,Z982⟩,⟨Z1928,(R Z5686 u127 127),Z1928,Z1928⟩,⟨(R u116 Z2700 116),(R Z6764 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z288,(R Z4466 u127 127),Z7744,Z288⟩,⟨Z1203,Z5277,Z1203,Z1203⟩,⟨(R Z2082 u120 120),(R (R Z5787 u120 120) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3031 57),Z6864,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R u74 Z489 74) u76 76) u90 90),(R Z4684 u120 120),(R (R (R u74 Z489 74) u76 76) u90 90),(R (R (R u74 Z489 74) u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5383 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2251 12),(R Z5864 u117 117),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3455,(R Z7189 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5069 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R Z5485 u120 120),Z1763,Z1763⟩,⟨(R Z2448 u127 127),Z6426,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3708,(R Z7398 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u84 84),Z7591,(R u1 Z41 1)⟩,⟨Z1079,(R (R Z5182 u84 84) u127 127),Z1079,Z1079⟩,⟨Z1969,(R Z5714 u120 120),Z1969,Z1969⟩,⟨(R (R Z2821 u117 117) u120 120),Z6793,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4515,Z7772,(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5301,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5804 u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6914,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4730 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u93 Z1590 93),(R Z5401 u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2274,Z6002,Z2274,Z2274⟩,⟨Z3519,Z7211,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5506 u120 120),Z1814,Z1814⟩,⟨Z2482,Z6514,Z2482,Z2482⟩,⟨Z3753,(R Z7419 u80 80),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4271 u90 90),Z7637,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5202 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1997 7),Z5741,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6814,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4570,Z7827,(R u7 Z335 7)⟩,⟨Z1372,(R Z5340 u90 90),Z1372,Z1372⟩,⟨Z2196,(R Z5822 u127 127),Z2196,Z2196⟩,⟨Z3317,Z6955,Z3317,Z3317⟩⟩,⟨⟨Z603,Z4957,Z603,Z603⟩,⟨(R u1 Z1675 1),(R Z5442 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2325,Z6194,Z2325,Z2325⟩,⟨Z3569,Z7252,Z3569,Z3569⟩⟩,⟨⟨Z879,(R Z5122 u84 84),Z879,Z879⟩,⟨(R Z1844 u52 52),(R Z5635 u120 120),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u121 Z2548 121),Z6618,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3801,(R Z7463 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4331,Z7707,(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5241,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z5763,Z2044,Z2044⟩,⟨(R u121 Z2955 121),Z6841,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z386 u80 80),Z4623,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u12 Z1397 12),(R Z5363 u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2230,(R Z5844 u120 120),Z2230,Z2230⟩,⟨Z3378,Z6995,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5040,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1734,Z5465,Z1734,Z1734⟩,⟨(R u126 Z2394 126),(R Z6346 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3653,Z7280,Z3653,Z3653⟩⟩,⟨⟨Z940,(R (R Z5145 u84 84) u120 120),Z940,Z940⟩,⟨(R u116 Z1863 116),(R Z5662 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2629,Z6725,Z2629,Z2629⟩,⟨Z3864,Z7498,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,Z7518,(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R Z5150 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u116 Z2642 116),Z6750,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4343,Z7717,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5250,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,(R Z5770 u117 117),Z2055,Z2055⟩,⟨(R u121 Z2963 121),Z6847,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4663 u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u12 Z1408 12),(R Z5371 u90 90),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2239,(R (R Z5851 u120 120) u127 127),Z2239,Z2239⟩,⟨Z3386,Z7015,Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R Z5057 u84 84) u90 90),Z705,Z705⟩,⟨Z1746,(R Z5472 u127 127),Z1746,Z1746⟩,⟨Z2413,Z6370,Z2413,Z2413⟩,⟨Z3670,Z7291,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4132 u84 84),Z7560,(R u65 Z28 65)⟩,⟨(R Z995 u52 52),(R (R Z5169 u84 84) u120 120),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5692 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6780 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z294,Z4477,Z7750,Z294⟩,⟨(R Z1229 u84 84),(R Z5282 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2112 121),(R Z5793 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),Z6871,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4699 u120 120),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5388 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2256,(R (R (R Z5870 u117 117) u120 120) u127 127),Z2256,Z2256⟩,⟨Z3475,(R Z7197 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5075 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5490 u117 117),Z1773,Z1773⟩,⟨(R Z2453 u127 127),Z6450,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3716,(R Z7404 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4187 u84 84) u127 127),Z7605,(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1976,(R Z5722 u120 120),Z1976,Z1976⟩,⟨Z2832,Z6799,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z324 71),(R Z4539 u117 117),Z7800,(R u71 Z324 71)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R Z5309 u117 117) u127 127),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R u74 Z2166 74),(R Z5810 u127 127),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3231,Z6931,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z554 12),(R Z4914 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1637,(R (R Z5407 u90 90) u127 127),Z1637,Z1637⟩,⟨Z2285,Z6026,Z2285,Z2285⟩,⟨Z3531,Z7220,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z5094 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5595 u120 120),Z1819,Z1819⟩,⟨(R (R Z2504 u80 80) u128 128),Z6550,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3763,(R Z7440 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4280 u90 90),Z7675,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z5212,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z5751 u120 120) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u64 Z2898 64),Z6823,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4594,Z7843,(R u7 Z340 7)⟩,⟨Z1384,(R Z5350 u90 90),Z1384,Z1384⟩,⟨Z2212,(R Z5831 u127 127),Z2212,Z2212⟩,⟨Z3337,Z6968,Z3337,Z3337⟩⟩,⟨⟨Z629,Z4989,Z629,Z629⟩,⟨(R u65 Z1698 65),(R Z5451 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2345 u125 125),Z6230,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3613,Z7265,Z3613,Z3613⟩⟩,⟨⟨Z897,(R Z5128 u84 84),Z897,Z897⟩,⟨(R u116 Z1850 116),(R Z5644 u120 120),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6650,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3823,(R Z7470 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4075,Z7524,(R u1 Z16 1)⟩,⟨Z971,(R (R Z5154 u84 84) u120 120),Z971,Z971⟩,⟨Z1919,(R Z5676 u117 117),Z1919,Z1919⟩,⟨(R u116 Z2646 116),Z6755,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z247,Z4362,Z7729,Z247⟩,⟨Z1182,Z5266,Z1182,Z1182⟩,⟨Z2071,(R Z5776 u120 120),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6856,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4670 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u12 Z1413 12),(R Z5376 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2243,(R (R Z5857 u117 117) u120 120),Z2243,Z2243⟩,⟨Z3433,Z7023,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z714 7),(R Z5062 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z5476,Z1755,Z1755⟩,⟨Z2428,Z6386,Z2428,Z2428⟩,⟨Z3677,Z7316,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4147 u84 84),Z7568,(R u65 Z32 65)⟩,⟨(R Z1044 u29 29),(R (R Z5175 u84 84) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1956,(R Z5699 u120 120),Z1956,Z1956⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6785 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z298,Z4486,Z7759,Z298⟩,⟨(R (R Z1234 u84 84) u120 120),Z5290,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2121 121),Z5797,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),Z6878,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R (R Z4711 u117 117) u120 120),Z519,Z519⟩,⟨Z1560,(R (R Z5393 u90 90) u117 117),Z1560,Z1560⟩,⟨(R u12 Z2260 12),(R Z5970 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3500,Z7202,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5079 u84 84) u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1790,(R Z5495 u117 117),Z1790,Z1790⟩,⟨Z2461,Z6482,Z2461,Z2461⟩,⟨Z3722,(R Z7408 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,Z7613,(R u65 Z68 65)⟩,⟨Z1108,(R Z5193 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5730,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,Z6805,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z328 71),(R Z4551 u127 127),Z7809,(R u71 Z328 71)⟩,⟨Z1361,(R Z5315 u90 90),Z1361,Z1361⟩,⟨(R u74 Z2175 74),(R (R Z5815 u120 120) u127 127),(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6938 u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4921 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨Z3547,Z7238,Z3547,Z3547⟩⟩,⟨⟨Z859,(R (R Z5098 u84 84) u117 117),Z859,Z859⟩,⟨Z1825,(R Z5616 u127 127),Z1825,Z1825⟩,⟨(R u57 Z2509 57),Z6574,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,(R Z7447 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4296 u90 90),Z7690,(R u12 Z161 12)⟩,⟨(R u7 Z1141 7),Z5216,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),Z5755,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6831,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4602,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R Z5355 u90 90),Z1390,Z1390⟩,⟨Z2219,(R (R Z5836 u120 120) u127 127),Z2219,Z2219⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R u93 Z644 93),(R Z5009 u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),Z5456,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2382 126),(R Z6310 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3635,Z7269,Z3635,Z3635⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5137 u84 84) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1856 116),(R Z5650 u120 120),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2590 116),Z6674,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3837,(R Z7479 u80 80),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4091,Z7535,(R u65 Z20 65)⟩,⟨Z976,(R Z5158 u84 84),Z976,Z976⟩,⟨(R Z1923 u117 117),(R Z5683 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2665,Z6760,Z2665,Z2665⟩⟩,⟨⟨Z270,Z4448,Z7741,Z270⟩,⟨Z1195,(R Z5274 u120 120),Z1195,Z1195⟩,⟨(R Z2079 u120 120),(R Z5784 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3022 57),Z6860,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4679 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5380 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2247,(R (R Z5861 u120 120) u127 127),Z2247,Z2247⟩,⟨Z3441,Z7035,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R Z5066 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5480 u127 127),Z1760,Z1760⟩,⟨Z2434,Z6410,Z2434,Z2434⟩,⟨Z3692,Z7354,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4166 u84 84),Z7588,(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R Z5179 u84 84) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R Z5705 u120 120),Z1962,Z1962⟩,⟨(R u126 Z2815 126),(R Z6789 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4503 u120 120),Z7765,(R u7 Z310 7)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),(R Z5801 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3106 116),Z6911,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4726 u120 120) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1582 93),(R Z5397 u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2270,Z5990,Z2270,Z2270⟩,⟨Z3508,Z7208,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5083 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R Z5502 u127 127),Z1805,Z1805⟩,⟨Z2472,Z6502,Z2472,Z2472⟩,⟨Z3739,(R Z7415 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4254 u90 90),Z7627,Z88⟩,⟨Z1118,(R Z5199 u90 90),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R Z5735 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6810,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4562,Z7822,(R u71 Z332 71)⟩,⟨Z1368,(R (R Z5323 u90 90) u117 117),Z1368,Z1368⟩,⟨Z2189,(R Z5819 u117 117),Z2189,Z2189⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6942 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R Z4946 u90 90),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨(R u1 Z1666 1),Z5436,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6174 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3564,Z7248,Z3564,Z3564⟩⟩,⟨⟨Z873,(R Z5118 u84 84),Z873,Z873⟩,⟨Z1833,(R Z5631 u127 127),Z1833,Z1833⟩,⟨(R u121 Z2541 121),Z6606,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3786,(R Z7452 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4322,Z7694,(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),Z5235,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,(R Z5760 u127 127),Z2038,Z2038⟩,⟨(R u121 Z2951 121),Z6836,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4614,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1394,(R (R Z5360 u90 90) u120 120),Z1394,Z1394⟩,⟨Z2224,Z5841,Z2224,Z2224⟩,⟨Z3373,Z6991,Z3373,Z3373⟩⟩,⟨⟨(R (R Z674 u10 10) u46 46),Z5036,(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨Z1724,(R Z5461 u120 120),Z1724,Z1724⟩,⟨(R u126 Z2390 126),(R Z6330 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3645,Z7275,Z3645,Z3645⟩⟩,⟨⟨Z917,(R Z5142 u84 84),Z917,Z917⟩,⟨(R u116 Z1860 116),Z5655,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2602 116),Z6717,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3859,Z7491,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4123 u84 84),Z7548,(R u65 Z24 65)⟩,⟨Z984,(R Z5165 u84 84),Z984,Z984⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨(R u116 Z2706 116),Z6765,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z289,(R Z4467 u127 127),Z7745,Z289⟩,⟨Z1205,Z5278,Z1205,Z1205⟩,⟨Z2083,(R Z5788 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6865,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R u74 Z490 74) u76 76) u90 90),(R Z4691 u127 127),(R (R (R u74 Z490 74) u76 76) u90 90),(R (R (R u74 Z490 74) u76 76) u90 90)⟩,⟨(R u93 Z1485 93),(R Z5384 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2252 12),(R Z5866 u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3456,(R Z7192 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5070 u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1764,Z5486,Z1764,Z1764⟩,⟨Z2449,Z6430,Z2449,Z2449⟩,⟨Z3710,(R Z7400 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4178 u84 84) u120 120),Z7592,(R u1 Z42 1)⟩,⟨Z1082,(R (R Z5183 u84 84) u117 117),Z1082,Z1082⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨Z2825,Z6794,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),Z4519,Z7778,(R u71 Z319 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5302 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z5805,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6916,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z545,(R Z4731 u127 127),Z545,Z545⟩,⟨(R u93 Z1591 93),(R (R Z5402 u90 90) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2276,Z6006,Z2276,Z2276⟩,⟨Z3524,Z7212,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),(R Z5090 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R (R Z5507 u120 120) u127 127),Z1815,Z1815⟩,⟨Z2485,Z6518,Z2485,Z2485⟩,⟨Z3754,(R Z7420 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4274 u90 90),Z7644,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5205 u90 90) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5744 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6815,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4579 u120 120),Z7831,(R u7 Z336 7)⟩,⟨Z1373,(R Z5344 u90 90),Z1373,Z1373⟩,⟨Z2198,(R Z5825 u120 120),Z2198,Z2198⟩,⟨Z3318,Z6958,Z3318,Z3318⟩⟩,⟨⟨Z606,(R Z4965 u127 127),Z606,Z606⟩,⟨(R u65 Z1689 65),Z5443,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2334,Z6198,Z2334,Z2334⟩,⟨Z3570,Z7253,Z3570,Z3570⟩⟩,⟨⟨Z882,(R (R Z5124 u84 84) u120 120),Z882,Z882⟩,⟨Z1846,Z5636,Z1846,Z1846⟩,⟨(R Z2556 u117 117),Z6626,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3805,(R Z7464 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4334,Z7708,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5242,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,(R Z5765 u120 120),Z2047,Z2047⟩,⟨(R u121 Z2956 121),Z6842,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4639 u120 120),Z387,Z387⟩,⟨Z1398,(R Z5365 u90 90),Z1398,Z1398⟩,⟨Z2233,(R Z5846 u127 127),Z2233,Z2233⟩,⟨Z3380,Z6996,Z3380,Z3380⟩⟩,⟨⟨(R u74 Z683 74),(R Z5041 u127 127),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨Z2401,Z6350,Z2401,Z2401⟩,⟨Z3656,Z7283,Z3656,Z3656⟩⟩,⟨⟨Z941,(R Z5146 u84 84),Z941,Z941⟩,⟨(R u116 Z1864 116),Z5663,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2632,Z6726,Z2632,Z2632⟩,⟨Z3866,Z7502,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29223 ok29223)
