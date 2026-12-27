import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s44522 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 981879282806915083) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 8633850937998068514856) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829174317131) (lf 1035930176930496570) (lf 58829174317131) (lf 58829174317131)) (node (lf 958563) (lf 1044942875756363798) (lf 958563) (lf 958563))) (node (node (lf 1433745) (lf 125352379449355) (lf 1433745) (lf 1433745)) (node (lf 33538393350181) (lf 7822230229749414133804) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750363153) (lf 1035944470581657684) (lf 53331750363153) (lf 53331750363153)) (node (lf 3260687) (lf 8191291210914331230250) (lf 3260687) (lf 3260687))) (node (node (lf 117659959230615) (lf 918817891968155672) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074931) (lf 1035922480349102124) (lf 4094074931) (lf 4094074931)) (node (lf 50033349713947) (lf 7305586267904576503816) (lf 50033349713947) (lf 50033349713947)) (lf 3227973)) (node (node (lf 87971467575436) (lf 7527082315773431414812) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094074925) (lf 1035926878395613236) (lf 4094074925) (lf 4094074925)) (node (lf 13208400242012120989734) (lf 1044925282898968588) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3441009))) (node (node (node (lf 1613973) (lf 1026919677798285319) (lf 1613973) (lf 1613973)) (node (lf 1384489) (lf 7822239234749645635624) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 117654187327560) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 1044926383752790048) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 702645112806801432) (lf 5436219409) (lf 5436219409)) (node (lf 96768634421388) (lf 819749698234925100) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839151123) (lf 119854821277786) (lf 5839151123) (lf 5839151123)) (node (lf 3375389) (lf 7674728344649111994430) (lf 3375389) (lf 3375389))) (node (node (lf 88520954929289) (lf 963853889584152600) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309015) (lf 8043618184630142189620) (lf 4228309015) (lf 4228309015)) (node (lf 6510338135) (lf 1044926382142177288) (lf 6510338135) (lf 6510338135)) (lf 3391821)) (node (node (lf 12819112095) (lf 819740902141902876) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 100063611781174) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870068535266164902) (lf 5903633724897170210836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 918836583665713163) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289447) (lf 963862685005971496) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713499443340) (lf 126451891093576) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577781943) (lf 1044931881579446308) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122323) (lf 6862963498122637312024) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 1035922479140896812) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 666609718516678668) (lf 1761367) (lf 1761367)) (node (lf 3326247) (lf 127557845942340) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 1026904285978066968) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421737) (lf 7896125296833490157620) (lf 3691421737) (lf 3691421737)) (node (lf 193520556703776) (lf 8191291192222633558024) (lf 193520556703776) (lf 193520556703776)) (lf 3490135)) (node (node (lf 10625756950164884619280) (lf 85769960620060) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55530505183301) (lf 963870383869182006) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630361895557480490) (lf 1044931880505704468) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 774702701744422919))) (node (node (node (lf 112711552868493) (lf 1035944469373550603) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 8486466136592473571368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040730831) (lf 1053954471044661324) (lf 16040730831) (lf 16040730831)) (node (lf 3326211) (lf 1044931881713664038) (lf 3326211) (lf 3326211))) (node (node (lf 14295670933) (lf 8412526029114077249560) (lf 14295670933) (lf 14295670933)) (node (lf 11879686313) (lf 8412679162496524402732) (lf 11879686313) (lf 11879686313)) (node (lf 122609976533143) (lf 1071971068376105040) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522869) (lf 1044957173300052048) (lf 3522869) (lf 3522869))) (node (node (lf 15944730714125) (lf 6641602571436743295004) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399003) (lf 8486466143189543338036) (lf 34638710399003) (lf 34638710399003)) (node (lf 1603345245797105732) (lf 7305577262904345001996) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3391845)) (node (node (lf 55528357437477) (lf 981870488727535644) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 981886979388538938) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909359) (lf 1071984264596013076) (lf 909359) (lf 909359)) (lf 85768349646855)))) (node (node (node (node (lf 286739) (lf 1035922479140667403) (lf 286739) (lf 286739)) (node (lf 88859811120682653817520134) (lf 810740296735686696) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918090) (lf 112156629106760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 1044949472826228758) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 128650914381831) (lf 1695919) (lf 1695919)) (node (lf 11068316686594672508964) (lf 8412526040109193527340) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027440332) (lf 1026938369496318038) (lf 14027440332) (lf 14027440332)) (node (lf 3227925) (lf 1044939578966261808) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 1026904284635660312) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557072917) (lf 7527091336166825705524) (lf 3557072917) (lf 3557072917)) (node (lf 1558295504352788506) (lf 1044917586049024008) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260743)) (node (node (lf 2214846491) (lf 810733701276532764) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 7822257256844736544822) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 7674638245168773726220) (lf 131407277777063) (lf 131407277777063)) (lf 3359091))) (node (node (node (lf 188423) (lf 1053941275965161483) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 8412535045109425029160) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104516) (lf 1026940568519524424) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023543) (lf 7674728328156437577760) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 6862945483724127797272) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 7896044227642150830124) (lf 4228259887) (lf 4228259887)) (node (lf 119861130461395) (lf 8634112174264247173210) (lf 119861130461395) (lf 119861130461395)) (node (lf 3522845) (lf 8191291221909447508030) (lf 3522845) (lf 3522845))) (node (node (lf 119307817394325) (lf 963853891194765336) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642841239) (lf 8633913994989921583156) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245099727) (lf 972881982243979272) (lf 122610245099727) (lf 122610245099727)) (lf 3178833)) (node (node (lf 14966579355) (lf 837755299040804892) (lf 14966579355) (lf 14966579355)) (node (lf 1450145) (lf 8486421108292781178934) (lf 1450145) (lf 1450145)) (node (lf 128108541542568) (lf 972865490374623252) (lf 128108541542568) (lf 128108541542568)) (lf 3416479))) (node (node (node (lf 352267) (lf 102262634921995) (lf 352267) (lf 352267)) (node (lf 128104984289417) (lf 1053934678895558696) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 954875279242330188) (lf 5436465223) (lf 5436465223)) (node (lf 7986864223) (lf 972888581192892452) (lf 7986864223) (lf 7986864223))) (node (node (lf 46732801187861) (lf 8043555118842196099096) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 918828888426643500) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 999883787524096026) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3309867) (lf 8781587036667273412678) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 6641584557038233780252) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623145) (lf 8486421107193269551156) (lf 8120623145) (lf 8120623145)) (node (lf 6778806339) (lf 1071975467697684488) (lf 6778806339) (lf 6778806339)) (lf 3473755)) (node (node (lf 88521223381137) (lf 8633995046589074866204) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377247941) (lf 981884782378696758) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857656139978) (lf 8781505944386189901844) (lf 130857656139978) (lf 130857656139978)) (lf 819738698689216523))) (node (node (node (lf 112711552966797) (lf 1035945568885194759) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167055019) (lf 1026913080728879144) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 8634040113371674230868) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 972885282792177702) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 6863008534118911098904) (lf 47832447000599) (lf 47832447000599)) (node (lf 797232803100295312) (lf 8412697176895033917484) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 7453115184498247565320) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277113) (lf 130857454731374) (lf 3277113) (lf 3277113))) (node (node (lf 33537319477269) (lf 7527046286976412385308) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584834534455803985946) (lf 8412697181293080428596) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 128108474425541) (lf 8191020978444014092300) (lf 128108474425541) (lf 128108474425541)) (lf 3359079)) (node (node (lf 99517413531813) (lf 85769960816668) (lf 99517413531813) (lf 99517413531813)) (node (lf 15436726471) (lf 102262635036730) (lf 15436726471) (lf 15436726471)) (node (lf 131407344877774) (lf 972867689532129302) (lf 131407344877774) (lf 131407344877774)) (lf 1053928081825431563)))) (node (node (node (node (lf 1155209) (lf 837768490630152199) (lf 1155209) (lf 1155209)) (node (lf 127005338443943) (lf 8043591156435308150824) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314784459) (lf 112158239719496) (lf 129207314784459) (lf 129207314784459)) (node (lf 13651122103079349665842) (lf 1071984264730230806) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 6641530511643681980440) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 6863008545114027376684) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027440272) (lf 8634103164865969160278) (lf 14027440272) (lf 14027440272)) (node (lf 3277079) (lf 972888581998198832) (lf 3277079) (lf 3277079))) (node (node (lf 1677910025) (lf 918817893310365720) (lf 1677910025) (lf 1677910025)) (node (lf 12148162724) (lf 819754094670823476) (lf 12148162724) (lf 12148162724)) (node (lf 122060489244874) (lf 1044923083607244808) (lf 122060489244874) (lf 122060489244874)) (lf 3424585)) (node (node (lf 2080595991) (lf 810733702887145500) (lf 2080595991) (lf 2080595991)) (node (lf 4228309039) (lf 918834384642572342) (lf 4228309039) (lf 4228309039)) (node (lf 127008828350631) (lf 1044939576550342668) (lf 127008828350631) (lf 127008828350631)) (lf 3506547))) (node (node (node (lf 40134926016521) (lf 100060390408203) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 837761894499958824) (lf 26940786647049) (lf 26940786647049)) (node (lf 1495239061920055308) (lf 125351037239368) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147447) (lf 999917875270238240) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 7895963151853741735960) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 8633913990591875072044) (lf 7449468971) (lf 7449468971)) (node (lf 1531287650685304852) (lf 1053967664244621408) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3277089) (lf 127557845893182) (lf 3277089) (lf 3277089))) (node (node (lf 972865490711134356) (lf 8634058094784834912280) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 135802505322647) (lf 963869282075738164) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177982622) (lf 972885280778911752) (lf 122610177982622) (lf 122610177982622)) (lf 3391829)) (node (node (lf 8191210140627843104918) (lf 837755300651417628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 8412670160794827784246) (lf 5033746499) (lf 5033746499)) (node (lf 15638233256) (lf 1044925283435839508) (lf 15638233256) (lf 15638233256)) (lf 3539325))) (node (node (node (lf 42334217707533) (lf 8053653511) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044931881915957384) (lf 8412634124301227360296) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6375989323) (lf 981896875395989580) (lf 6375989323) (lf 6375989323)) (node (lf 210014640521278) (lf 999917875538673700) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 99516339658901) (lf 6715425574329711493144) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719405) (lf 8043735273822407524396) (lf 3288719405) (lf 3288719405)) (node (lf 122610110881991) (lf 936842188833816618) (lf 122610110881991) (lf 122610110881991)) (node (lf 3522861) (lf 1044957172628963398) (lf 3522861) (lf 3522861))) (node (node (lf 102265185861787) (lf 7527028272577902870556) (lf 102265185861787) (lf 102265185861787)) (node (lf 8120606745) (lf 954862083492184116) (lf 8120606745) (lf 8120606745)) (node (lf 7181459523) (lf 5682263784414951669772) (lf 7181459523) (lf 7181459523)) (lf 3375457)) (node (node (lf 725166411895472272) (lf 8486457122796149047324) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125358554316997) (lf 8486529194683838267446) (lf 125358554316997) (lf 125358554316997)) (node (lf 1071985919098699946) (lf 972888580119150612) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 774704900767711243))) (node (node (node (lf 385041) (lf 119854821228555) (lf 385041) (lf 385041)) (node (lf 128655344124075) (lf 1026913082071089192) (lf 128655344124075) (lf 128655344124075)) (node (lf 1712209) (lf 981901275053113428) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 8781587019075087368230) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 8043600154838469885976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187619) (lf 1026915279752134700) (lf 3557187619) (lf 3557187619)) (node (lf 14564376788) (lf 5534689829625983565832) (lf 14564376788) (lf 14564376788)) (lf 3473723)) (node (node (lf 10478020867438799962124) (lf 774704904257503260) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 102816351084699) (lf 1026919677798645812) (lf 102816351084699) (lf 102816351084699)) (node (lf 127558718603428) (lf 7453160222693544607756) (lf 127558718603428) (lf 127558718603428)) (lf 3359083)) (node (node (lf 125906229469349) (lf 1053928082765594652) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 7896161328929044070458) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 1044926383081701398) (lf 131407076245678) (lf 131407076245678)) (lf 819747494782369803)))) (node (node (node (node (lf 1220749) (lf 918833285130780679) (lf 1220749) (lf 1220749)) (node (lf 126455515512999) (lf 8633886966795087544360) (lf 126455515512999) (lf 126455515512999)) (node (lf 1053962173398221003) (lf 1035944469373550664) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1859795) (lf 972881983451938842) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 7526974227183351070744) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 8043600165833586163756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107603027) (lf 1053959968602800214) (lf 6107603027) (lf 6107603027)) (node (lf 3162395) (lf 999917876343980080) (lf 3162395) (lf 3162395))) (node (node (lf 2214797321) (lf 8412670144302153367576) (lf 2214797321) (lf 2214797321)) (node (lf 1499191) (lf 819754096281436212) (lf 1499191) (lf 1499191)) (node (lf 999919527894007962) (lf 1044925282630533128) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195211)) (node (node (lf 6375596055) (lf 8043600157037493141532) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 100062001168438) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 999917873928060940) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424633))) (node (node (node (lf 9740205152083120300038) (lf 1035927976698888203) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318121824421) (lf 8486340035802906968104) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362968260804) (lf 1035953265466703944) (lf 114362968260804) (lf 114362968260804)) (node (lf 7986798679) (lf 1044926384021225508) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 8633832914803465977880) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 963864884029227052) (lf 11879702699) (lf 11879702699)) (node (lf 118761551708308) (lf 128650914381920) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211559) (lf 7674755369545411149892) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 1053925882802733080) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161174) (lf 1035926877187407924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 193520556818512) (lf 1044943974328483848) (lf 193520556818512) (lf 193520556818512)) (lf 3539285)) (node (node (lf 53328528777241) (lf 981870486714122268) (lf 53328528777241) (lf 53328528777241)) (node (lf 55530236715075) (lf 8043744286519220420662) (lf 55530236715075) (lf 55530236715075)) (node (lf 58830516477995) (lf 7453250299084138692628) (lf 58830516477995) (lf 58830516477995)) (lf 3441023))) (node (node (node (lf 9887797121270329483274) (lf 1035940071326973963) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 58827831894059) (lf 8634031081983163662376) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1053954470105055308) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 1071984265669754916) (lf 3227907) (lf 3227907))) (node (node (lf 117110136316053) (lf 7822230218754297856024) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288670225) (lf 8634031084182186917932) (lf 3288670225) (lf 3288670225)) (node (lf 135804250415255) (lf 936859781019861066) (lf 135804250415255) (lf 135804250415255)) (node (lf 3309873) (lf 8781587038866296668234) (lf 3309873) (lf 3309873))) (node (node (lf 119859250970779) (lf 8412471988117571960860) (lf 119859250970779) (lf 119859250970779)) (node (lf 1405189058061565976) (lf 954862085102796852) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 15772475619) (lf 6272559594774731063308) (lf 15772475619) (lf 15772475619)) (lf 3490145)) (node (node (lf 1351717) (lf 8412679153700431380508) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 1053942376416755766) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960527) (lf 999917874464931860) (lf 7449960527) (lf 7449960527)) (lf 918820090991050759))) (node (node (node (lf 647199) (lf 8053850119) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 6715425585324827770924) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 116556286394452) (lf 53331750395977) (lf 53331750395977)) (node (lf 3260685) (lf 1071984265803972646) (lf 3260685) (lf 3260685))) (node (node (lf 118209782161559) (lf 8633895965198249279512) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550840499) (lf 8486529189186280128556) (lf 12550840499) (lf 12550840499)) (node (lf 14564376728) (lf 1044916486537379848) (lf 14564376728) (lf 14564376728)) (lf 3277119)) (node (node (lf 88521223397517) (lf 774704905868115996) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 8486529193584326639668) (lf 102816283967642) (lf 102816283967642)) (node (lf 1892455) (lf 972862191302819852) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 15369347237) (lf 774711499716657192) (lf 15369347237) (lf 15369347237)) (node (lf 1477224663142154308) (lf 1026922976333529146) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 24696963120) (lf 972881983183503382) (lf 24696963120) (lf 24696963120)) (lf 92367030124555))))) (node (node (node (node (node (lf 155659) (lf 94564442800139) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 774711502937882664) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979623499) (lf 1053944575440011322) (lf 58829979623499) (lf 58829979623499)) (node (lf 958547) (lf 7674755344256643710998) (lf 958547) (lf 958547))) (node (node (lf 1695889) (lf 1053968763756265483) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 7896017206044386557996) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416017) (lf 1053958869091172436) (lf 5436416017) (lf 5436416017)) (node (lf 3293455) (lf 127557845729322) (lf 3293455) (lf 3293455))) (node (node (lf 963870386419859607) (lf 954846689523990552) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3557187605) (lf 1053936878858616876) (lf 3557187605) (lf 3557187605)) (node (lf 1558297154224275530) (lf 7674521149379438624776) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162439)) (node (node (lf 86321998758028) (lf 7822230220953321111580) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094074909) (lf 1053941276905127988) (lf 4094074909) (lf 4094074909)) (node (lf 128108608643271) (lf 1044926382410612748) (lf 128108608643271) (lf 128108608643271)) (lf 3457393))) (node (node (node (lf 1613989) (lf 1026919677798285323) (lf 1613989) (lf 1613989)) (node (lf 26940786663461) (lf 7896026211044618059816) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1026938369496236104) (lf 44535388921869) (lf 44535388921869)) (node (lf 958565) (lf 972874287273082912) (lf 958565) (lf 958565))) (node (node (lf 10805715085) (lf 6346436649659320827928) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 837764093523214380) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 8486529214475047567450) (lf 14430150867) (lf 14430150867)) (node (lf 3391773) (lf 972886383914434622) (lf 3391773) (lf 3391773))) (node (node (lf 119307817394327) (lf 8412679151501408124952) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691307031) (lf 837768493180338228) (lf 3691307031) (lf 3691307031)) (node (lf 6510338127) (lf 972874285662470152) (lf 6510338127) (lf 6510338127)) (lf 3440973)) (node (node (lf 14966595743) (lf 837755297430192156) (lf 14966595743) (lf 14966595743)) (node (lf 12819243169) (lf 7822338321638029361206) (lf 12819243169) (lf 12819243169)) (node (lf 9076870067985174806694) (lf 7674521155976508391444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847))) (node (node (node (lf 92369178460297) (lf 1035930175722176523) (lf 92369178460297) (lf 92369178460297)) (node (lf 128104447402121) (lf 92365419773992) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362968211596) (lf 128650914381896) (lf 114362968211596) (lf 114362968211596)) (node (lf 16577650871) (lf 7674701308757696561188) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004497941) (lf 774702703623634968) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226795) (lf 1053936877918814252) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 936825696159399948) (lf 52232641470535) (lf 52232641470535)) (node (lf 3408169) (lf 1044957172494745668) (lf 3408169) (lf 3408169))) (node (node (lf 85231410240267290920763402) (lf 1035911485232824344) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421721) (lf 8043699249423435006004) (lf 3691421721) (lf 3691421721)) (node (lf 1859683) (lf 1044949471886704648) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 88521357631641) (lf 7896125283639350624284) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042054213) (lf 981884780768084022) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962027) (lf 8781442893991406600212) (lf 131407411962027) (lf 131407411962027)) (lf 774702701744422923))) (node (node (node (lf 11611119757) (lf 1053958868151468043) (lf 11611119757) (lf 11611119757)) (node (lf 102816082665643) (lf 8634040089182418419752) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893198023) (lf 8043744303011894837332) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 7674701309857208188966) (lf 3350935) (lf 3350935))) (node (node (lf 954862087519273109) (lf 8486313005409049673752) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 97318390276241) (lf 8634040091381441675308) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798002144061571270) (lf 1071978764957499486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178809) (lf 8781650092559614853200) (lf 3178809) (lf 3178809))) (node (node (lf 33537051025429) (lf 6715389547731715719196) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576050203) (lf 8634040095779488186420) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603345245797105700) (lf 7453151215494289850380) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3424613)) (node (node (lf 55528894308389) (lf 1026906483659112476) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 102261024423994) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960551) (lf 972865490508840982) (lf 7449960551) (lf 7449960551)) (lf 85768349646859)))) (node (node (node (node (lf 548883) (lf 94566053412875) (lf 548883) (lf 548883)) (node (lf 88859811120685952419553286) (lf 7527082322370501181480) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 1026932871938015304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 8781587010278994346006) (lf 811091) (lf 811091))) (node (node (lf 113261375897744) (lf 128650914381835) (lf 113261375897744) (lf 113261375897744)) (node (lf 11068262641749675245580) (lf 8486313016404165951532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912791199888) (lf 1035945568885276758) (lf 114912791199888) (lf 114912791199888)) (node (lf 3162391) (lf 972885283463266352) (lf 3162391) (lf 3162391))) (node (node (lf 1677910037) (lf 1035911484024619032) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 7822239241346715402292) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245066907) (lf 1044919785072312328) (lf 122610245066907) (lf 122610245066907)) (lf 3293511)) (node (node (lf 2214846487) (lf 8412526031313100505116) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 837769592691966006) (lf 4228341815) (lf 4228341815)) (node (lf 135805324288167) (lf 972874285930905612) (lf 135805324288167) (lf 135805324288167)) (lf 3391859))) (node (node (node (lf 319495) (lf 98964099989511) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 8486322021404397453352) (lf 26940786663433) (lf 26940786663433)) (node (lf 12248998395249496195084) (lf 1035947767908483144) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 991351) (lf 972891879459389472) (lf 991351) (lf 991351))) (node (node (lf 11879456905) (lf 756688305114120216) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 837764095133827116) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1035947769116541018) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 1044949475510583358) (lf 3178785) (lf 3178785))) (node (node (lf 119307280490633) (lf 981868288093667352) (lf 119307280490633) (lf 119307280490633)) (node (lf 100617327796375) (lf 837768494790950964) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245099679) (lf 1044939576281907208) (lf 122610245099679) (lf 122610245099679)) (lf 3244369)) (node (node (lf 12819095703) (lf 8412553052910864777244) (lf 12819095703) (lf 12819095703)) (node (lf 12752126112) (lf 918834387595395126) (lf 12752126112) (lf 12752126112)) (node (lf 128108541542568) (lf 1044923084412551188) (lf 128108541542568) (lf 128108541542568)) (lf 3441021))) (node (node (node (lf 614411) (lf 6443040779) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 92367030386728) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6376005711) (lf 963882476886474828) (lf 6376005711) (lf 6376005711)) (node (lf 7449862207) (lf 972891879727824932) (lf 7449862207) (lf 7449862207))) (node (node (lf 10182836931263069331474) (lf 774702705234247704) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16040583343) (lf 8412634126500250615852) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038389123694614) (lf 936836691275677728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3391789) (lf 999917877820375110) (lf 3391789) (lf 3391789))) (node (node (lf 120407194837147) (lf 6715371533333206204444) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120623129) (lf 8633995059783214399540) (lf 8120623129) (lf 8120623129)) (node (lf 6778806307) (lf 1044957168468213768) (lf 6778806307) (lf 6778806307)) (lf 3490139)) (node (node (lf 10805813401) (lf 918820093944234012) (lf 10805813401) (lf 10805813401)) (node (lf 14295867589) (lf 1026920777310273590) (lf 14295867589) (lf 14295867589)) (node (lf 130857656139946) (lf 7453367392674450538516) (lf 130857656139946) (lf 130857656139946)) (lf 1035911484024225803))) (node (node (node (lf 918828892453732493) (lf 1035945568885194763) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102266259734699) (lf 1035920280117837864) (lf 102266259734699) (lf 102266259734699)) (node (lf 16040714439) (lf 963886876543598676) (lf 16040714439) (lf 16040714439)) (node (lf 3227913) (lf 972891879862042662) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 819738699897421848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466419) (lf 8486484153190006341676) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 7674476113383164837896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309881) (lf 1071984269562069086) (lf 3309881) (lf 3309881))) (node (node (lf 33537050976269) (lf 7822194192156302082076) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584825526706189451290) (lf 8486484157588052852788) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 128108474425509) (lf 1044916486805815308) (lf 128108474425509) (lf 128108474425509)) (lf 3408231)) (node (node (lf 11611218085) (lf 8634103132980131954716) (lf 11611218085) (lf 11611218085)) (node (lf 15436792007) (lf 7896125300132025040954) (lf 15436792007) (lf 15436792007)) (node (lf 131407344877742) (lf 1044925283570057238) (lf 131407344877742) (lf 131407344877742)) (lf 85769960259595)))) (node (node (node (node (lf 1220745) (lf 837768490630152203) (lf 1220745) (lf 1220745)) (node (lf 127005875314855) (lf 810740298346299432) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 981901273039798344) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023651) (lf 972865490777276442) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 6715317487938654404632) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 819749695013699628) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027423888) (lf 1026938370838528086) (lf 14027423888) (lf 14027423888)) (node (lf 3293463) (lf 972891880533131312) (lf 3293463) (lf 3293463))) (node (node (lf 18143619751945) (lf 8412634115505134338072) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148162708) (lf 8412535051706494795828) (lf 12148162708) (lf 12148162708)) (node (lf 122060489244826) (lf 7674584199774221926408) (lf 122060489244826) (lf 122060489244826)) (lf 3457353)) (node (node (lf 4228112411) (lf 6863008536317934354460) (lf 4228112411) (lf 4228112411)) (node (lf 4228309023) (lf 954863182198407222) (lf 4228309023) (lf 4228309023)) (node (lf 135805726941351) (lf 972886380558991372) (lf 135805726941351) (lf 135805726941351)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 954863182198259719) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751766537) (lf 7527109343968265453608) (lf 2751766537) (lf 2751766537)) (node (lf 114912724082885) (lf 126450683084872) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 127557845647392) (lf 974951) (lf 974951))) (node (node (lf 14027202705) (lf 756688306724732952) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 837764096744439852) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 125352379449440) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195173) (lf 1071975471321563198) (lf 3195173) (lf 3195173))) (node (node (lf 972861642219094152) (lf 981868289704280088) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135801968320663) (lf 981883680853655604) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610177917086) (lf 1044942874816839688) (lf 122610177917086) (lf 122610177917086)) (lf 3424597)) (node (node (lf 1318945) (lf 918820090991411228) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 8486457137089800208438) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 972868788909555732) (lf 1925227) (lf 1925227)) (lf 3359103))) (node (node (node (lf 42334217805837) (lf 8053653515) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044931881915941000) (lf 8633995053186144632872) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7449731147) (lf 8486484170782192386124) (lf 7449731147) (lf 7449731147)) (node (lf 210014103650366) (lf 127557845680164) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 117108525703317) (lf 6862999526919656341528) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719401) (lf 954857685445673004) (lf 3288719401) (lf 3288719401)) (node (lf 122610110881943) (lf 1071953476190060592) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178801) (lf 1071984267951456326) (lf 3178801) (lf 3178801))) (node (node (lf 119857371906203) (lf 7822176177757792567324) (lf 119857371906203) (lf 119857371906203)) (node (lf 8120508441) (lf 8412670159695316156468) (lf 8120508441) (lf 8120508441)) (node (lf 7181459491) (lf 5903624713299868942348) (lf 7181459491) (lf 7181459491)) (lf 3408225)) (node (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8634103147273783115830) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 972891878654083092) (lf 1957999) (lf 1957999)) (lf 810733698323546123))) (node (node (node (lf 647185) (lf 126450683084807) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 8634112146776456478760) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 1026937269984690260) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178765) (lf 999917875672891430) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 819738701508034584) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187603) (lf 1035922479141093420) (lf 3557187603) (lf 3557187603)) (node (lf 119311374647448) (lf 5903624711100845686792) (lf 119311374647448) (lf 119311374647448)) (lf 3522875)) (node (node (lf 10478020865789331144716) (lf 8412490002516081475612) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 104466155454634) (lf 1035926877187604532) (lf 104466155454634) (lf 104466155454634)) (node (lf 1044961022799544484) (lf 7674521151578461880332) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3391851)) (node (node (lf 15369314469) (lf 6641602578033813061672) (lf 15369314469) (lf 15369314469)) (node (lf 40136939708425) (lf 954865383637680186) (lf 40136939708425) (lf 40136939708425)) (node (lf 1076488969238724782) (lf 972874286601994262) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 92363808899083)))) (node (node (node (node (lf 1351821) (lf 918833285130780683) (lf 1351821) (lf 1351821)) (node (lf 126456052383911) (lf 810740299956912168) (lf 126456052383911) (lf 126456052383911)) (node (lf 128657491853515) (lf 1053958868151468104) (lf 128657491853515) (lf 128657491853515)) (node (lf 1859763) (lf 127557845598234) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 7822122132363240767512) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470564) (lf 819749696624312364) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704933443) (lf 1026940568519573594) (lf 5704933443) (lf 5704933443)) (node (lf 3195163) (lf 127557845778480) (lf 3195163) (lf 3195163))) (node (node (lf 10330320810210796666888) (lf 8634031073187070640152) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4228309043) (lf 837768491569725492) (lf 4228309043) (lf 4228309043)) (node (lf 1826911) (lf 7010510420318724866056) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 6375858207) (lf 819740900531290140) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 1026920777310076982) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 127557845483532) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251))) (node (node (node (lf 9740205152083657170950) (lf 1053942375476805643) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 92919941079177) (lf 837761897721184296) (lf 92919941079177) (lf 92919941079177)) (node (lf 936861435992506508) (lf 1053967664244621384) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 972870989006585892) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 756688308335345688) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 981879282807144492) (lf 11879702695) (lf 11879702695)) (node (lf 972894631594852500) (lf 1035953266674679908) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227943) (lf 972891881875308612) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 83570937561112) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107986125593821334) (lf 1053941275965325364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 193520556818464) (lf 7674755336560062316552) (lf 193520556818464) (lf 193520556818464)) (lf 3359063)) (node (node (lf 53328528777233) (lf 85768350007324) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128323) (lf 963870382258569270) (lf 46734412128323) (lf 46734412128323)) (node (lf 1630363545429098570) (lf 972870987932844052) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791))) (node (node (node (lf 11611021453) (lf 1053954470104891403) (lf 11611021453) (lf 11611021453)) (node (lf 90067113590792198824411146) (lf 954855488033030184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448523) (lf 112158239883340) (lf 14027448523) (lf 14027448523)) (node (lf 3260675) (lf 1044928583178731558) (lf 3260675) (lf 3260675))) (node (node (lf 12147990677) (lf 7896017195049270280216) (lf 12147990677) (lf 12147990677)) (node (lf 11215841098488869093392) (lf 954857687056285740) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 118761215402064) (lf 122609976631495) (lf 122609976631495)) (node (lf 3391797) (lf 999917878491463760) (lf 3391797) (lf 3391797))) (node (node (lf 1286173) (lf 8486258964412544385052) (lf 1286173) (lf 1286173)) (node (lf 1405189058061467672) (lf 8043744285419708792884) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 128658297356515) (lf 6493920523659648335884) (lf 128658297356515) (lf 128658297356515)) (lf 3514795)) (node (node (lf 29140078338083) (lf 963856090218020892) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 918836583665827898) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960495) (lf 127557845549076) (lf 7449960495) (lf 7449960495)) (lf 918820090991050763))) (node (node (node (lf 647215) (lf 8053850123) (lf 647215) (lf 647215)) (node (lf 33538124898341) (lf 6862999537914772619308) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436448841) (lf 8634103163766457532500) (lf 5436448841) (lf 5436448841)) (node (lf 3162383) (lf 972874287944171562) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 819738703118647320) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550856883) (lf 8634103141776224976940) (lf 12550856883) (lf 12550856883)) (node (lf 14564360344) (lf 5903633718300100444168) (lf 14564360344) (lf 14564360344)) (lf 3309887)) (node (node (lf 86322065875085) (lf 6715425576528734748700) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094124085) (lf 8634103146174271488052) (lf 4094124085) (lf 4094124085)) (node (lf 61029808136231) (lf 8781343810401557757964) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 15369412773) (lf 7822194198753371848744) (lf 15369412773) (lf 15369412773)) (node (lf 1477224663142154248) (lf 1035930175722487866) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 202317522141232) (lf 1044939577221431318) (lf 202317522141232) (lf 202317522141232)) (lf 810742494416699399))))) (node (node (node (node (node (lf 286731) (lf 1026915279751708679) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 6715425583125804515368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 963882476215304264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 1044946174291296278) (lf 974947) (lf 974947))) (node (node (lf 1433759) (lf 126451891093511) (lf 1433759) (lf 1433759)) (node (lf 33538393350157) (lf 8043591158634331406380) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510223377) (lf 8412697199984778100822) (lf 6510223377) (lf 6510223377)) (node (lf 3326223) (lf 1071984266072408106) (lf 3326223) (lf 3326223))) (node (node (lf 117659959279767) (lf 963853888912949272) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094074917) (lf 6863008549512073887796) (lf 4094074917) (lf 4094074917)) (node (lf 1558297154224275482) (lf 972859992011096072) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211591)) (node (node (lf 87971467526284) (lf 7896017197248293535772) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094009373) (lf 837769591081353270) (lf 4094009373) (lf 4094009373)) (node (lf 128108608643239) (lf 972870987395973132) (lf 128108608643239) (lf 128108608643239)) (lf 3482023))) (node (node (node (lf 882795696851353736) (lf 1035926877187244043) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 2751782949) (lf 8043600163634562908200) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 117655797940296) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 1044931881311010848) (lf 958549) (lf 958549))) (node (node (lf 11879456909) (lf 6641584554839210524696) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 7527109346167288709164) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 8634103167064992415834) (lf 14698586323) (lf 14698586323)) (node (lf 3440925) (lf 972888582937722942) (lf 3440925) (lf 3440925))) (node (node (lf 119307280507017) (lf 8486466127796380549144) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638307581975) (lf 8412553066105004310580) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338079) (lf 1044931879700398088) (lf 6510338079) (lf 6510338079)) (lf 3457357)) (node (node (lf 10671579287) (lf 7527109337371195686940) (lf 10671579287) (lf 10671579287)) (node (lf 1564849) (lf 918834385984782390) (lf 1564849) (lf 1564849)) (node (lf 128108608659625) (lf 972859992816402452) (lf 128108608659625) (lf 128108608659625)) (lf 3375485))) (node (node (node (lf 106507) (lf 1053944574500093963) (lf 106507) (lf 106507)) (node (lf 128104984289445) (lf 1026913080728682536) (lf 128104984289445) (lf 128104984289445)) (node (lf 1695823) (lf 954875277631717452) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 1044939578160955428) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 46731190542357) (lf 7527046284777389129752) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452267) (lf 94566053642284) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 936831193717538838) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 972891882009526342) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 1053925883742339096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623157) (lf 918833286473154612) (lf 8120623157) (lf 8120623157)) (node (lf 6913040483) (lf 999917873659625480) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 10805829789) (lf 918820092333621276) (lf 10805829789) (lf 10805829789)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411765419) (lf 972881983049285652) (lf 131407411765419) (lf 131407411765419)) (lf 810731499300257799))) (node (node (node (lf 13758603405) (lf 116556286296071) (lf 13758603405) (lf 13758603405)) (node (lf 129204361732267) (lf 963862687287787560) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972619) (lf 963886874932985940) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 972881984257245222) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 8633886957998994522136) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 963864886311043116) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 5460866824533992112136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211577) (lf 1071984268622544976) (lf 3211577) (lf 3211577))) (node (node (lf 33537051025421) (lf 6862963500321660567580) (lf 33537051025421) (lf 33537051025421)) (node (lf 11584834534455804051498) (lf 963869284357554228) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 13134604253569890156580) (lf 7674512144379207122956) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457381)) (node (node (lf 55528894341157) (lf 1035913683048071196) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 1026922976333332538) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411994831) (lf 8191075027137100775446) (lf 131407411994831) (lf 131407411994831)) (lf 1035913683047514123)))) (node (node (node (node (lf 548899) (lf 819754091852234759) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 7822230227550390878248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1035940071326974024) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 999917874599149590) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 6198808653873847435288) (lf 1187857) (lf 1187857)) (node (lf 11068316684945203691532) (lf 8633886968994110799916) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912791199888) (lf 117655798022230) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211543) (lf 1044942877501194288) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 1053925882802536472) (lf 18143619768329) (lf 18143619768329)) (node (lf 93091568025196665124454420) (lf 7896026217641687826484) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245001371) (lf 972865489569316872) (lf 122610245001371) (lf 122610245001371)) (lf 3342663)) (node (node (lf 4228128799) (lf 8486313007608072929308) (lf 4228128799) (lf 4228128799)) (node (lf 4228341807) (lf 8412553067204515938358) (lf 4228341807) (lf 4228341807)) (node (lf 128108608413863) (lf 1044931879968833548) (lf 128108608413863) (lf 128108608413863)) (lf 3424627))) (node (node (node (lf 581639) (lf 98964099989515) (lf 581639) (lf 581639)) (node (lf 2751782921) (lf 8633895973994342301736) (lf 2751782921) (lf 2751782921)) (node (lf 1495239061920104460) (lf 1053962166686400584) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147495) (lf 1044949473497317408) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 7527028270378879615000) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 8412553061706957799468) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1053962167626055770) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211553) (lf 8781587032269226901566) (lf 3211553) (lf 3211553))) (node (node (lf 119307817394313) (lf 8412697165899917639704) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642742935) (lf 918833285130944564) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177982670) (lf 7453367386077380771848) (lf 122610177982670) (lf 122610177982670)) (lf 3342673)) (node (node (lf 14966579351) (lf 8486340029205837201436) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 8043735279319965663286) (lf 4765294659) (lf 4765294659)) (node (lf 128108541542568) (lf 7453223277486374420500) (lf 128108541542568) (lf 128108541542568)) (lf 3473789))) (node (node (node (lf 1155085) (lf 126450682888203) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957412) (lf 7822338313941447966760) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449747535) (lf 8412679180088710447180) (lf 7449747535) (lf 7449747535)) (node (lf 210014640652382) (lf 8191291207615796346916) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10182981059645553180693) (lf 8633850929201975492632) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 8781505959783715651750) (lf 918828890037256236) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 936839989810561062) (lf 119311441748167) (lf 119311441748167)) (node (lf 3440941) (lf 127557845958726) (lf 3440941) (lf 3440941))) (node (node (lf 120409073885339) (lf 6862945485923151052828) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557105689) (lf 918833288083767348) (lf 3557105689) (lf 3557105689)) (node (lf 7181492323) (lf 1071984263790706696) (lf 7181492323) (lf 7181492323)) (lf 3539291)) (node (node (lf 10805813393) (lf 954848889352650780) (lf 10805813393) (lf 10805813393)) (node (lf 15369609413) (lf 1053942375477149750) (lf 15369609413) (lf 15369609413)) (node (lf 130857655943338) (lf 7674728321559367811092) (lf 130857655943338) (lf 130857655943338)) (lf 83570936971271))) (node (node (node (lf 139271) (lf 1035947767908483083) (lf 139271) (lf 139271)) (node (lf 128654538801323) (lf 92367030583336) (lf 128654538801323) (lf 128654538801323)) (node (lf 16040845519) (lf 981901273442500692) (lf 16040845519) (lf 16040845519)) (node (lf 3260681) (lf 8191291208715307974694) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 7527091320773662916632) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691421747) (lf 8634058105779951190060) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 972854494452875272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359035)) (node (node (lf 10477894764999764770828) (lf 7895981168451274506268) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11584834533905444192282) (lf 8634058110177997701172) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128108474179749) (lf 8781316788803793485836) (lf 128108474179749) (lf 128108474179749)) (lf 3424615)) (node (node (lf 125905692598437) (lf 1026906485001322524) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200178887) (lf 8633995063081749282874) (lf 126458200178887) (lf 126458200178887)) (node (lf 1076488969238724782) (lf 6494001593950499291158) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 810740295393411079)))) (node (node (node (node (lf 1351817) (lf 98960878764039) (lf 1351817) (lf 1351817)) (node (lf 127005875364007) (lf 8412526037910170271784) (lf 127005875364007) (lf 127005875364007)) (node (lf 119860593524939) (lf 116554675683400) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023635) (lf 8191075029336124031002) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 6862891440528599253016) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8634112172065223917654) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 8191291214212866113584) (lf 3326231) (lf 3326231))) (node (node (lf 2214797333) (lf 918817894920978456) (lf 2214797333) (lf 2214797333)) (node (lf 99517749035156) (lf 8486322028001467220020) (lf 99517749035156) (lf 99517749035156)) (node (lf 122060489179290) (lf 972867688592605192) (lf 122060489179290) (lf 122060489179290)) (lf 3490121)) (node (node (lf 6375596059) (lf 819740898920677404) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 963870381587365942) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143297191) (lf 972891878117212172) (lf 131407143297191) (lf 131407143297191)) (lf 3375481))) (node (node (node (lf 9740061028098951421958) (lf 1026920777309929479) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288670217) (lf 7822257249148155150376) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 128649974775880) (lf 114912724082829) (lf 114912724082829)) (node (lf 974935) (lf 7674593222366639472676) (lf 974935) (lf 974935))) (node (node (lf 7674638256168252833928) (lf 8412471985918548705304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 918828887084433452) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685190164) (lf 1053968763756265568) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3309861) (lf 972886384317087812) (lf 3309861) (lf 3309861))) (node (node (lf 972865490711134344) (lf 1026904284635856920) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 855784546461073558) (lf 98962489540660) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609909481630) (lf 7674737322161552801800) (lf 122609909481630) (lf 122609909481630)) (lf 3473749)) (node (node (lf 53328528793629) (lf 954848888547246108) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 8634031089679745056822) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 1044926382947483668) (lf 61030076801099) (lf 61030076801099)) (lf 3383707))) (node (node (node (lf 9887652997286160605194) (lf 1026932871938015239) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1400875) (lf 918826691014000680) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 981896877006602316) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 1071975469576732708) (lf 3187075) (lf 3187075))) (node (node (lf 12147957909) (lf 810731500642664472) (lf 12147957909) (lf 12147957909)) (node (lf 3288703017) (lf 8412670155297269645356) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415303) (lf 936853183950094398) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211569) (lf 972891882277961802) (lf 3211569) (lf 3211569))) (node (node (lf 981886983952629915) (lf 8043537106642709839900) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1405152774043533336) (lf 8486457135990288580660) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 2885984291) (lf 954848890963263516) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 1026920778652483638) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960551) (lf 8191291198819703324692) (lf 7449960551) (lf 7449960551)) (lf 837755296490422279))) (node (node (node (lf 385035) (lf 126450683084811) (lf 385035) (lf 385035)) (node (lf 26941055131685) (lf 1035920281325846568) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465225) (lf 1035944469373648980) (lf 5436465225) (lf 5436465225)) (node (lf 3195149) (lf 127557845696550) (lf 3195149) (lf 3195149))) (node (node (lf 100615985504407) (lf 8412535036313332006936) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 1053936877919010860) (lf 3959873587) (lf 3959873587)) (node (lf 119311374647448) (lf 7674512142180183867400) (lf 119311374647448) (lf 119311374647448)) (lf 3309885)) (node (node (lf 10478020867438799912972) (lf 8486276978811053899804) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 104466155454618) (lf 1053941275965521972) (lf 104466155454618) (lf 104466155454618)) (node (lf 125909249589412) (lf 972859992279531532) (lf 125909249589412) (lf 125909249589412)) (lf 3441003)) (node (node (lf 12148121765) (lf 6715389554328785485864) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 963872582892437562) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449747505) (lf 1044931880639922198) (lf 7449747505) (lf 7449747505)) (lf 1053934678895296523)))) (node (node (node (node (lf 1613965) (lf 954862082686615563) (lf 1613965) (lf 1613965)) (node (lf 1035927981531660455) (lf 819747495990444072) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128657491869899) (lf 116556286296136) (lf 128657491869899) (lf 128657491869899)) (node (lf 1728691) (lf 1071984264998666266) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 702645111196188696) (lf 3288604689) (lf 3288604689)) (node (lf 96768634470540) (lf 8412535047308448284716) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933395) (lf 1035947767908532314) (lf 5704933395) (lf 5704933395)) (node (lf 3244315) (lf 1071975470382039088) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929301) (lf 954846691940007960) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405335) (lf 7527109350565335220276) (lf 3691405335) (lf 3691405335)) (node (lf 53332690034775) (lf 7674593206973476683784) (lf 53332690034775) (lf 53332690034775)) (lf 3342667)) (node (node (lf 10805829787) (lf 8412535038512355262492) (lf 10805829787) (lf 10805829787)) (node (lf 12819292335) (lf 1035927976699035702) (lf 12819292335) (lf 12819292335)) (node (lf 8781695141208057757862) (lf 1071975467966119948) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473785))) (node (node (node (lf 79791760605869320014209030) (lf 100063611633671) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447402149) (lf 918826688061177896) (lf 128104447402149) (lf 128104447402149)) (node (lf 936861435992506508) (lf 125352379449416) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986667575) (lf 1044928583044513828) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 6641602569237720039448) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 94564443029548) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 1053967665184194660) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260711) (lf 8191291225207982391364) (lf 3260711) (lf 3260711))) (node (node (lf 32437539397651) (lf 8486529178191163850776) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220062870) (lf 98964100153396) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457250336) (lf 1044946173351772168) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3408215)) (node (node (lf 53328528744465) (lf 1026906483658915868) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021443) (lf 8412679167994082541622) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545429098538) (lf 7453277320681902964756) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 112158239719431) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 8043744278822639026216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 1026932873280389196) (lf 14027448519) (lf 14027448519)) (node (lf 3293443) (lf 7010555472807673069606) (lf 3293443) (lf 3293443))) (node (node (lf 14295474325) (lf 8043591147639215128600) (lf 14295474325) (lf 14295474325)) (node (lf 11879702701) (lf 8043744281021662281772) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 999913474338046032) (lf 122609976631447) (lf 122609976631447)) (node (lf 3424565) (lf 127557846040656) (lf 3424565) (lf 3424565))) (node (node (lf 18143888236565) (lf 8633832917002489233436) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405189057927249944) (lf 963869282746941492) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 1876069) (lf 7010429357724455305228) (lf 1876069) (lf 1876069)) (lf 3539297)) (node (node (lf 55528894275619) (lf 981870487116922908) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 954865381221662778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909415) (lf 1071975468502990868) (lf 909415) (lf 909415)) (lf 954848888546885639))) (node (node (node (lf 81605370723245044590002182) (lf 1035953265466703883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 810742495758942252) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 1026937271326900308) (lf 6510223437) (lf 6510223437)) (node (lf 3211535) (lf 1044931881982099498) (lf 3211535) (lf 3211535))) (node (node (lf 100066162573463) (lf 837753098406936600) (lf 100066162573463) (lf 100066162573463)) (node (lf 102266796671155) (lf 1026915281094344748) (lf 102266796671155) (lf 102266796671155)) (node (lf 1794139) (lf 6124994647185017716744) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 88521223348365) (lf 6862999529118679597084) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 1026919679140855860) (lf 4094124077) (lf 4094124077)) (node (lf 13208400242012121219142) (lf 972865489837752332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375473)) (node (node (lf 1026919682631073957) (lf 774711501327269928) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1477224663142137864) (lf 102262635233338) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 24696717360) (lf 7453367393773962166294) (lf 24696717360) (lf 24696717360)) (lf 810742494416699403))))) (node (node (node (node (node (lf 548875) (lf 1026915279751708683) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 6862999535715749363752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 981896874993221704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 972891878788300822) (lf 974931) (lf 974931))) (node (node (lf 1695903) (lf 126451891093515) (lf 1695903) (lf 1695903)) (node (lf 33538124849165) (lf 810742497369554988) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553310987325458780586000) (lf 981902374564741206) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 972881984928333872) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 83569326751768) (lf 1253401) (lf 1253401)) (node (lf 4094074901) (lf 819754093060210740) (lf 4094074901) (lf 4094074901)) (node (lf 1558297154224209946) (lf 8191029983444245594120) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227975)) (node (node (lf 1302559) (lf 8043591149838238384156) (lf 1302559) (lf 1302559)) (node (lf 11658617006051033448476) (lf 7527109351664846848054) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 131407277777095) (lf 1044928581433901068) (lf 131407277777095) (lf 131407277777095)) (lf 3506545))) (node (node (node (lf 73735) (lf 1053941275965161479) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 819747497601056808) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 119853210615880) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 1044939577892519968) (lf 958517) (lf 958517))) (node (node (lf 14026940557) (lf 6715371531134182948888) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 7822257251347178405932) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 1026940569861783642) (lf 14698602707) (lf 14698602707)) (node (lf 3490077) (lf 972891881472655422) (lf 3490077) (lf 3490077))) (node (node (lf 88520954912905) (lf 8634040080386325397528) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841255) (lf 8486340042399976734772) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 7674701293364533772296) (lf 6376087639) (lf 6376087639)) (lf 3490125)) (node (node (lf 12819095707) (lf 8043618171436002656284) (lf 12819095707) (lf 12819095707)) (node (lf 1564833) (lf 8412634131997808754742) (lf 1564833) (lf 1564833)) (node (lf 15638249700) (lf 972862191839690772) (lf 15638249700) (lf 15638249700)) (lf 3391869))) (node (node (node (lf 221195) (lf 102262634921991) (lf 221195) (lf 221195)) (node (lf 128104447385737) (lf 1035920280117641256) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 8634031101774372962380) (lf 5436465227) (lf 5436465227)) (node (lf 25502318652) (lf 972886382169604132) (lf 25502318652) (lf 25502318652))) (node (node (lf 46732801155093) (lf 7822194189957278826520) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 8043699245025388494892) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672326) (lf 936833392740794394) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195179) (lf 1044949476047454278) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 6346436651858344083484) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691323417) (lf 8412634130898297126964) (lf 3691323417) (lf 3691323417)) (node (lf 7181475939) (lf 127557845450760) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 10805829785) (lf 8412634117704157593628) (lf 10805829785) (lf 10805829785)) (node (lf 11953868503918762827842) (lf 8634058111277509328950) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 129207851638955) (lf 1044939577087213588) (lf 129207851638955) (lf 129207851638955)) (lf 819738698689216519))) (node (node (node (lf 13758734477) (lf 116556286296075) (lf 13758734477) (lf 13758734477)) (node (lf 129205167038635) (lf 981877085797302312) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 8412679184486756958292) (lf 16040714443) (lf 16040714443)) (node (lf 3514795) (lf 1044939578295173158) (lf 3514795) (lf 3514795))) (node (node (lf 47830836387863) (lf 810731503863889944) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879653521) (lf 981879283209945132) (lf 11879653521) (lf 11879653521)) (node (lf 9076798002144061571222) (lf 7231754255613330292744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227961) (lf 127558248759390) (lf 3227961) (lf 3227961))) (node (node (lf 18143888187405) (lf 774704902646890524) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834534455804051482) (lf 981883681256456244) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1603345245796859940) (lf 972858892767887372) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3506533)) (node (node (lf 10773348923201055662114) (lf 1053928081825988636) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14362984647) (lf 1053944574500208698) (lf 14362984647) (lf 14362984647)) (node (lf 131407411994799) (lf 1044923084546768918) (lf 131407411994799) (lf 131407411994799)) (lf 1053928081825431559)))) (node (node (node (node (lf 9518817198302440800262) (lf 819754091852234763) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 100617059377319) (lf 7896017203845363302440) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509478091) (lf 1053954470104891464) (lf 129206509478091) (lf 129206509478091)) (node (lf 679987) (lf 127557845565462) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 6346382606463792283672) (lf 1140957193) (lf 1140957193)) (node (lf 11068316686594672459788) (lf 810742498980167724) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912791199888) (lf 8486529212276024311894) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227927) (lf 972886382974910512) (lf 3227927) (lf 3227927))) (node (node (lf 2214797335) (lf 83570937364504) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 8043600170231632674868) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 8191075019440519381000) (lf 120410684874907) (lf 120410684874907)) (lf 3408201)) (node (node (lf 6375612447) (lf 8633886960198017777692) (lf 6375612447) (lf 6375612447)) (node (lf 4228341791) (lf 837769594302578742) (lf 4228341791) (lf 4228341791)) (node (lf 131407143526567) (lf 972881982512414732) (lf 131407143526567) (lf 131407143526567)) (lf 3473779))) (node (node (node (lf 1122313) (lf 837769590141796363) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 819747499211669544) (lf 3288670245) (lf 3288670245)) (node (lf 1495237412451287052) (lf 119854821228616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8121147479) (lf 8781587015776552484896) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 7822176175558769311768) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 8486340038001930223660) (lf 4228243499) (lf 4228243499)) (node (lf 1531287650685304900) (lf 1035953265466703968) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3244321) (lf 999917877283504190) (lf 3244321) (lf 3244321))) (node (node (lf 720660063086346376) (lf 8486484142194890063896) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802505322663) (lf 954862082686779444) (lf 135802505322663) (lf 135802505322663)) (node (lf 1004422578034032798) (lf 7674728314962298044424) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375445)) (node (node (lf 14966841503) (lf 8633913981795782049820) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 954863183003811894) (lf 5033730115) (lf 5033730115)) (node (lf 15638249640) (lf 972867689397911572) (lf 15638249640) (lf 15638249640)) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 128649974579207) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044928033423917192) (lf 918826689403387944) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 963882478497087564) (lf 5302214727) (lf 5302214727)) (node (lf 210014640652350) (lf 1044949473765752868) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10537345173) (lf 774702706844860440) (lf 10537345173) (lf 10537345173)) (node (lf 1450033) (lf 7896161321232462676012) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 792727000757698602) (lf 119311441748119) (lf 119311441748119)) (node (lf 3457325) (lf 1071975471858434118) (lf 3457325) (lf 3457325))) (node (node (lf 120409073901723) (lf 756690504137375772) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120606761) (lf 8043735278220454035508) (lf 8120606761) (lf 8120606761)) (node (lf 6913024035) (lf 5534689831825006821388) (lf 6913024035) (lf 6913024035)) (lf 3318163)) (node (node (lf 10805780625) (lf 8412670146501176623132) (lf 10805780625) (lf 10805780625)) (node (lf 15369674949) (lf 100063611977782) (lf 15369674949) (lf 15369674949)) (node (lf 129207784521898) (lf 7674755343157132083220) (lf 129207784521898) (lf 129207784521898)) (lf 774704900767711239))) (node (node (node (lf 253969) (lf 1053962166686400523) (lf 253969) (lf 253969)) (node (lf 128655344107691) (lf 8634103139577201721384) (lf 128655344107691) (lf 128655344107691)) (node (lf 8781650092566125297862) (lf 8634058127770183745620) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3293449) (lf 1044949473899970598) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 7822239225953552613400) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959857203) (lf 981879284820557868) (lf 3959857203) (lf 3959857203)) (node (lf 119311441764505) (lf 1044912088490803208) (lf 119311441764505) (lf 119311441764505)) (lf 3391803)) (node (node (lf 10478020867438799962132) (lf 8043555121041219354652) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 105015911211163) (lf 981883682867068980) (lf 105015911211163) (lf 105015911211163)) (node (lf 127558718603460) (lf 7231799293808627335180) (lf 127558718603460) (lf 127558718603460)) (lf 3457383)) (node (node (lf 12148088997) (lf 1035913684256079900) (lf 12148088997) (lf 12148088997)) (node (lf 126458200178887) (lf 918836586618650682) (lf 126458200178887) (lf 126458200178887)) (node (lf 131407344681134) (lf 972868789043773462) (lf 131407344681134) (lf 131407344681134)) (lf 810740295393411083)))) (node (node (node (node (lf 1613961) (lf 98960878764043) (lf 1613961) (lf 1613961)) (node (lf 100067236446375) (lf 8486313014205142695976) (lf 100067236446375) (lf 100067236446375)) (node (lf 128656686547147) (lf 1026937269984591944) (lf 128656686547147) (lf 128656686547147)) (node (lf 2023603) (lf 1044931880908357658) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 702645109585575960) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 7822239236948668891180) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1035945570093285462) (lf 5839167571) (lf 5839167571)) (node (lf 3490073) (lf 1044949474571059248) (lf 3490073) (lf 3490073))) (node (node (lf 1677893641) (lf 954846690329395224) (lf 1677893641) (lf 1677893641)) (node (lf 12148048020) (lf 8633895980591412068404) (lf 12148048020) (lf 12148048020)) (node (lf 120410617757850) (lf 8191093033839028895752) (lf 120410617757850) (lf 120410617757850)) (lf 3162443)) (node (node (lf 4228112407) (lf 7527091322972686172188) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 981884780365283382) (lf 12819325111) (lf 12819325111)) (node (lf 135805189808295) (lf 1044949472155140108) (lf 135805189808295) (lf 135805189808295)) (lf 3408249))) (node (node (node (lf 9740205143287027277830) (lf 1026920777309929483) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10920688686960707141640) (lf 8412553059507934543912) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 112713566560397) (lf 8053850184) (lf 112713566560397) (lf 112713566560397)) (node (lf 974903) (lf 972868789983297572) (lf 974903) (lf 974903))) (node (node (lf 1543675923) (lf 8486258962213521129496) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 954857684640268332) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708356) (lf 126451891093600) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162407) (lf 1044943978355015748) (lf 3162407) (lf 3162407))) (node (node (lf 972865490711117960) (lf 1035911484024815640) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220161190) (lf 1026919677798449204) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332689952801) (lf 972886380290555912) (lf 53332689952801) (lf 53332689952801)) (lf 3490133)) (node (node (lf 53328528793625) (lf 963856087936204828) (lf 53328528793625) (lf 53328528793625)) (node (lf 46734143692867) (lf 954863184614424630) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 8781397857995132813332) (lf 61030076604459) (lf 61030076604459)) (lf 3408255))) (node (node (node (lf 9887797112474236461066) (lf 1026932871938015243) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 58827831877675) (lf 8412670153098246389800) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1026932871938179148) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 1044957170347261988) (lf 3195139) (lf 3195139))) (node (node (lf 14295441557) (lf 7527082313574408159256) (lf 14295441557) (lf 14295441557)) (node (lf 3288702993) (lf 8486457131592242069548) (lf 3288702993) (lf 3288702993)) (node (lf 119311441649815) (lf 936857581996605510) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244337) (lf 8191291228506517274698) (lf 3244337) (lf 3244337))) (node (node (lf 119859250954395) (lf 756690505747988508) (lf 119859250954395) (lf 119859250954395)) (node (lf 1405189058061565992) (lf 8634031088580233429044) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15772459235) (lf 6124985642184786214924) (lf 15772459235) (lf 15772459235)) (lf 3473761)) (node (node (lf 2886000675) (lf 963856088607408156) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 1035927977907241014) (lf 56630687899719) (lf 56630687899719)) (node (lf 909419) (lf 1044949472692011028) (lf 909419) (lf 909419)) (lf 837755296490422283))) (node (node (node (lf 385055) (lf 128649974775819) (lf 385055) (lf 385055)) (node (lf 33538393350187) (lf 1053934679835361320) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223439) (lf 1053958868151566420) (lf 6510223439) (lf 6510223439)) (node (lf 3244301) (lf 1044957170481479718) (lf 3244301) (lf 3244301))) (node (node (lf 118208171548823) (lf 8486322012608304431128) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282405043) (lf 94566053838892) (lf 12282405043) (lf 12282405043)) (node (lf 119311374647448) (lf 972858892499451912) (lf 119311374647448) (lf 119311374647448)) (lf 3162431)) (node (node (lf 88521223397525) (lf 8633850931400998748188) (lf 88521223397525) (lf 88521223397525)) (node (lf 104466155389082) (lf 98964100350004) (lf 104466155389082) (lf 104466155389082)) (node (lf 127558718357668) (lf 6272586616372495335436) (lf 127558718357668) (lf 127558718357668)) (lf 3457387)) (node (node (lf 125906229502117) (lf 6862963506918730334248) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 981886981401952314) (lf 44535120437257) (lf 44535120437257)) (node (lf 24696963152) (lf 8781442895090918227990) (lf 24696963152) (lf 24696963152)) (lf 92367030124551)))) (node (node (node (node (lf 1351829) (lf 981883680853491723) (lf 1351829) (lf 1351829)) (node (lf 126456052433063) (lf 7527091329569755938856) (lf 126456052433063) (lf 126456052433063)) (node (lf 1679437) (lf 981902372551442504) (lf 1679437) (lf 1679437)) (node (lf 135255098540210) (lf 1044925284241145888) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 8412417942723020161048) (lf 5436088337) (lf 5436088337)) (node (lf 95119165653132) (lf 8633895976193365557292) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107619411) (lf 1053962166686449754) (lf 6107619411) (lf 6107619411)) (node (lf 3277083) (lf 1044957171152568368) (lf 3277083) (lf 3277083))) (node (node (lf 119307280507029) (lf 8043744270026546003992) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309031) (lf 7822257255745224917044) (lf 4228309031) (lf 4228309031)) (node (lf 6510338139) (lf 972868788104249352) (lf 6510338139) (lf 6510338139)) (lf 3375437)) (node (node (lf 10805829783) (lf 8633895967397272535068) (lf 10805829783) (lf 10805829783)) (node (lf 12819292319) (lf 1053942375476953142) (lf 12819292319) (lf 12819292319)) (node (lf 9076843046387410583718) (lf 1044957168736649228) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506553))) (node (node (node (lf 11342651529) (lf 100063611633675) (lf 11342651529) (lf 11342651529)) (node (lf 97318121824393) (lf 954855485617012776) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968260748) (lf 1053968763756265544) (lf 114362968260748) (lf 114362968260748)) (node (lf 16577781975) (lf 972874287541518372) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 6715389545532692463640) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 1026915279751938092) (lf 16040468655) (lf 16040468655)) (node (lf 118761551593620) (lf 1053968764695822438) (lf 118761551593620) (lf 118761551593620)) (node (lf 3309863) (lf 1044949475913236548) (lf 3309863) (lf 3309863))) (node (node (lf 50031738724379) (lf 8634103130781108699160) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 7822338320538517733428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 972891877848776712) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424599)) (node (node (lf 10625473221738958618640) (lf 1053928081825792028) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 46734412161093) (lf 8486466144289054965814) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545428901930) (lf 972874286467776532) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 756688302966505483))) (node (node (node (lf 112710479126669) (lf 112158239719435) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 8412679160297501147176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966989007) (lf 1035940072535146572) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 972874287675736102) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 810731502253277208) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702697) (lf 963864884700430380) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 127557308424272) (lf 118211661586583) (lf 118211661586583)) (node (lf 3473717) (lf 1071975472529522768) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236557) (lf 756690507358601244) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8412679166894570913844) (lf 1531963) (lf 1531963)) (node (lf 55531981545509) (lf 7231790286609372577804) (lf 55531981545509) (lf 55531981545509)) (lf 3375461)) (node (node (lf 29140078370853) (lf 8412697168098940895260) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 963872580610621498) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909391) (lf 1044957169273520148) (lf 909391) (lf 909391)) (lf 954848888546885643))) (node (node (node (lf 1302673) (lf 125352379449351) (lf 1302673) (lf 1302673)) (node (lf 33538124898317) (lf 7527082324569524437036) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223433) (lf 8634112170965712289876) (lf 6510223433) (lf 6510223433)) (node (lf 3244303) (lf 972891880130478122) (lf 3244303) (lf 3244303))) (node (node (lf 117658348617879) (lf 837753101628162072) (lf 117658348617879) (lf 117658348617879)) (node (lf 1482805) (lf 8634112148975479734316) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 6493929528659879837704) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 87971467575444) (lf 810733699665920028) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094124061) (lf 8634112153373526245428) (lf 4094124061) (lf 4094124061)) (node (lf 13208400242012121219110) (lf 972867688861040652) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408241)) (node (node (lf 1368103) (lf 8412490009113151242280) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1026922977675739194) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 7674728322658879438870) (lf 974965) (lf 974965)) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p44522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196e32d800e8cb3196400746578cae003a81bc097004e40da842c36303260abc1ca4fb380563eca7e8c0bb00523f4283fc18920fd40a622e9028a10702c47915037a06e00d2840c19f023a03f283fc047017205740a1507d851a1b7c367c7850d9d41ee2ab85cea0f3067c09080fca0ef0aa47efc09d05b51b16362825c8d8f3f7c3635033832600ac1929032a08708ac82150758a6614d4839c4a70a2d1bee3a786faa087026482146bf86461afa838c52115b91c7637e871c8d3319cc3d08698a0df118421f506d816e0424075506b833e022a834c46d20a914062808f0aa0cf11a42d146818506024c369407d8d0201f2832c0b320c71174045468f816619fe22f808a8cf7009c03e80270cf619fc3d087930cd21a3c01a80eb04420c6410b50618e0619a282fc0270096198c826502ba0560702824c3b120913f567ea807c9f670ab47d9505d8166416282dc7050e331e8c38c50598572022a7ebc07d1fae03b282bc07d0cf61e843348036a0ab0aec04550538326011c05d8325200941462da8f0aa09b111c01383b12099413e013904d87ea0f72342c68500f9412e013810d01d941262db840a9fe3009c7f8504784ea0b6a816c10d2059411633d807c9f6b3ed4103504382221afa3c5c7a90f161842820c027044e00d281fc66b0dad3f06086809704560a9c35fc027207a1d3c35f820500123f0281ec0270cde00d27eacfd504151be63bd86f89f8701f47e181c09f9b003c03e8fcd0cad1b263a786c8a07706b481cc4d301fd1c063c987008e1b1bf4386467d8cfa01f281bd009037d40d63358676a06702ec0755031893e1474282425b8092096a817c7b70ddf1ea4377502d804e025c0c581bf01d640ae7ec86aea05316341f650278c56409628f8f98a047072c0bf50218c8e1e5c3d487a6a03f13b409184e2a03b0aec10b4f478f6e1d163d487448f331e6c3cc46838d0601f2398c7a90e611b163628f4705b5406e1098336a03318d42908650a02f069c1d0501585ea0e2c1b347b38f6a1ecc7c4501395de149c572501188c2022a807c25d00fa3f34363500d8f421b12805c5b10b351aee3c986baa0131abc335c7930cd5401e08681bea00b00a403e8fd701e51bb63da86eca007021c1d046758f4619d2785c6110c8e3c2c3c450019ffa19427ffc6211f123ff63238f0b0f653fee77b875e9fd7012401581d71fd6097435c8ff98f461b1a7eacfd50d753fde0158fea9feb0f0479d46b78022004c0c146638e1a01f433186848cab195435b4ff38cfe01f27f8c07d0cf6195632a866900713fbe1d6807d07ba19fc383c7930e0d3fb635f874f0e153fae0eb82069fd30ec426283e29fcf02ec36c4fe58052026411a8fe382223ec27f0c05505b619d47efc7a30da93f7622d808a9fb73f5c03e46d98db201f27ecc7930d1d3f5e3478fd58f2619fa36cc6811e7e03aa32fc65f0db11a2e3d0868a9fa700a404b810d1f6300d403e8fb10cd11a7e3bd869e9f7b3ef435b4fd1832203aa7e7c7a10d6d1a6e3d1869a8e071e843814fcd8f4619f27e5c049054a3f2604e8fc7837e3f1603e8fc39f621aaa348c6910ef61af27e0c0eb006a3efe3458fbd8f4219a2356c1bf01961ab4343c7a30d0d3eee04e86d29f73197c35f4fb78f6e1dce3d487729f6b1afc03e865f0d053ece0eb82048da70b6c03e86d31f631e8433d4faf80fe3eb604083a09f570b1c10b4fa9858e08623c1c5f90ccb19943c14fa78c563e963278fa39df219127d0c51f0a713e7e05582e89f3b11c421c4f9b83e20c427ccc47f1e9d3e5e02081349f2b06e429d4f9381f20cea7c8c05f08853e3e1da84429f1b18b43224f8b827e05ba7c4c62b0ca11b6e3d486da9f0f03447c14f858c720f5c2634f8385ee0c4a7c0c0890a693dce323853d1ee61e9a7bfc5d71dbd3df631b86509ef703447bcc2f906253dde29c8f758e623dce3d487529ee3128c2778f3781a612e236ec6471e6e1b727b7c0d906253b262ee83d71d911e361eb8ece8e671e3430846a58d4a1a5e3cd87328ccf199c34b4f6d8e5e1d0e3da87429ed71d0c3da87949ed3131c7b3c72f0e771ed439d4f6584da0dda7b1c79b0db93d86162826c9ebf073402f81809ebb18f47adc0e909913d66161826a9eaf0b041364f55879210e27a9c41108713d4632685f70f661ed43be4f4f8c8a124e29c87990f361d52244c4890106124a7a6c625092e12ba7a5c37506f20b0c1364f4988c610727a3c7a10da53d1603f80830a651bde3d086f69e87020c04381d09e831c2479fc77b0d213cf617c83109e77188c2b38f398c8e1d8c79bc79b0f55139631f84e51e6b118c1f44f3388c60f9a798c46508393cbe236808a9e5b184c30c84e69e57068c2974f298a3e14f2793c0a9033e04840e84f25825213ea791c45f09213c8615f85f09e3f118c20a44eb89d618542724f1d88be124403f85329e37068c0e8453188ba0fa2296c531010e14b278cc45d09213c5e0d1845f0a653c56219845b08293c4e22e83e69e23100c787c5031e1b191c3a18f0b8f6a1e92784c4030b7d3c1e3cb87618f521d82782c2891e07191c36787850f593c0630e861504260cea77fc61d0c2a06940d383389dfb00840c24efb8806142277cc7951def1ed43d94ef58582087a779c51d1de3127c28146458c421912777c47b08fe316a776c3d707f1) (q (ReplayFast.packedGroup 6 0x441423887e50a72150428d816910d61442421c7310ec2158430584ae904b129425e442b90ea44643cb87450e4205b48a588610856209442c83bf1099209621583b5223205b43cf875922aa455c40491050fca0e0c1bf8825108607dc8acc2f9062944160349104a2af0e041be88251ef2210a8aad11922a71e5c8a8c6210eb510ae02591190f2e1d14023816d0e42452c43090e310da1e5477b87730e62012425784950c1610ac42c91390b82220a8a7c069229b05340c151398c56155c20885112272172287bc5d30c9910ae88c87970e42012c02290f70855452e0258045222a12f41da83c9109a216423c842aa29312948a3c3c90979451639087528b7f1e443a785bea28703e48a0c64309d944fe3218338a27b128c25d513b83e20c5a89cc5d30a36193289bc78f0ede170289ac5712267008c2b75131894612e2897c14d225b104428b512b879215d2894c64301f20ce2893c1f71e7944961338378a247175c2df416d82da21d2890c5570b9105b6315816d22271d54887c7990c8905b605e910f02da2184435911310da012c02280490a72146c88c87970e421cc43b984b10c1610b42e088591106447e20885108e3f1d3c38f51198c561912435d11310da125425384b110d620e639885210eb905b6887816d094a445443687450f97147c3aec7530a7105b688780bd008e01140b691190fca06e43e580d9104a0e0c0b986a90eba14e41a2851b0a4220e4435911d8c8603e427784e6a2370534289416da21e02f4023804502da1aa43ae854082db05b43f2911981be034c41283510f95445e28f8506a22b011c0258495094a14244365113808e012c87184990e8e444634b84b0a21f11fc426510d81ba12f2885c74f0f2144262388538a20f12c425780bd076a44160c28443036611c42a05103894a1442880c0c902e543fe13385caa1fb155c2b850fb8f220bbc376836aa043408432250f984ce0dca87bc479109943d63928748a1e70be41b950f185de0daa877c04b008a43a2876c04b0092439a875c7990ee943a623e842ca1cf151c2e050e585ea0e2c1b650e38932142280bc2c306de405a870c02b0e161c1c7dc8ff3000a081a86fc0a30115437633a87049b13026c04780991b1141861ee879ba0c200e226dc469033a136c285852e8ce700a404890dd0f361a2c33950dd82ce015286dc2a9072943662ac85c8a1af0aa486ac6830df60e52869c3f307ba434683080369d173a3c1f98e8aa19f14a4866c4a70a21432e0d28150a1930c8407550c7831a40da862c0fd020a134c09b50c3833a05dc0a850c181121232819c32520661a4410250bf845a3eca85ec4610be142ee25184b6a1731ccc3a38502a16f126428150b583a641047de8204a1670bdc18850b18dba0c32857c24505d142b60d5808aa1570fdc2138037206a015a854c1ad01f9429e3c587b71ef942962ab856ea1470afc17450a18736022a33cc67900a93cbe0d78f2ea13f0eb41ed509d88da4222198c3310652187a797c2cb1e5d426e02a80cb0d1219da84cc5590b3d425e22f8534a0db41b47d9509586463f42849c2ef06c942462138056a11f1bb43c8508d89a20f9a845c4c501e5422616585f0a10f11ac1f4506d8d7a1ba41aa505f9e721592829cfb30d223f42362c0490d8919e633c86b1037d413e335803ca09706240ae9036a08b012413a9044a093045c01a504583aa1b127f5c0351f7e3f427f4c7a71fc31d6429c4fd581260a0c3d84fd388523f0639387a69f6b04347e8433d81fe190c19b4335866a185c19e47b59fda0f72362c2a50d891ec60228fe08d03011434047af80563ed23d6c02b1fa91eae227905e8cab00b432a47a983163f4a272c4e509cd1e9602590488f470acc82947a188a23fa23cdc18b20d91e4e0c5904a8f0b062c7e0477b8892413a3bbc2ad1fd500e60138038806b009c01a403b804e00ea01bc027006d00f6013803c8acb188c2b24143808e050a102c02b04090166022805884bb012412e4145808e05120a3c047028d0f7e01683de87bb00b41ee4055808a0152203c04b080d0f6e01683da87c700b41f143e1805a0f82104c02b04110836015820c840f00ac103420b8056082a079c02901e503b601480ec81df00a407740f1805203c2075c02901d5101602584048813012c2044057808a015a3b8c47d08510c36313830c896b189425a44b38c4a12ca258c6250961098602482608817012c20544af8c4a12ba12fc04904bd159e31185668ac3188c2b045638c46158a399c79b0e651db63cd876c8e7f1e6c39f47118f361c423b1c79b0ec51d6e3d487a48e431ea439046cb8f521b2a351c7a90d4519663c986588dcf1e4c37346898f261a2238bc7a120891bfe3d087168de71bfc37946e18dfe1b82368c6ff0da11aa637f86a88eb31d6c3ac474b8eb61d2a3a0c75b0e811cde3ad87368e4f1d6c39347158eb61c52353c75b0d4d1dbe3c287768ed31e143b747258f0a1c92389c7850e251d963c287648cc31ed4330474f8f6a1dc2396c7b50ed11bf637e872c870f1d3c1c346eb8e9e1baa35ac74f0d691ba63bd86e88d631dec35846578f46195a359c7a30d65191e3d886468f4f1ebc32347a58f4e191a3c8c7a50c8d1e3e3d686468f131eac32346118f22184237ac78f0c2119863c48610870f1bd41c3400f8cc2003a32ec65d001d) (ReplayFast.packedGroup 6 0x143429945eb813200d22f4c5e9011217aa96dc267053545be2a291730bba45ba96cc2411b4b0aec10c46b38d661ae267bccf70222369205dc047017606447e6528781564a1a380c57b0e014b5e24c84ae9a77074c69d52d5a3361502969c50d02a519e60b380910cf13d067a083e2895312a430f4d7982ce05746bc52d183323ade26280ec8d3b3adc1fb8ec68d131a2434e52cf854e1eb2966c56f2597186425e52c989f613e4963c4a309794b168d485f6a5870c943c252c18bba15f2958d2b107f14afe1f98ec0a57b0fd476e52bb83ae1eba7fbc2ad1fed42d611390b4a3a3190c8e84d3b84464a02675cd3b084a33aa95cc14d0d314ade38487071e7e3fcc00180eca56b15542b852b38c32184c27452b18e2a1e7a957c5b10b5e4ab62aa85748b4315142b0459d8b42184c2ce52ab8d1603aa8a3c4a3228d4aa6315864ca54f10442e452a580d2110a951c66307c54a861d88404a38b06448e2529f83ca159a94ec00d20c1437624b8f8480af437402b529b818e12d2869c3ad21a54a6611182271a4533ee0e88da899e3043c6784cf399f6042c6794da18232045c0888da081e7083434880f2a52f45dc3a85295829a05fa949d28b1eb94a46201842ca51f07dc435c86b06214a36924875ca5171cec3a84f67892e4a247b38f5ca513031c8b852878492010a942c66d07ea00da941c5c50b8e166286dc18d21b54a0615387ae8d7f044435f527f8caa081a93ec2710d330bec1ba4145812a06540b084ff21221a640a2527b83a61c0615a8206878f111c2108405078e1c0438d52798b1a472a93bc5e50ab2166293ac083010217ca939c43708293f1e0c68fc6828b02e40b081448a17142c0ac5271832202ec079526f832e02dc08590c8a4db0ab4106526b832e03ca934c40d219d499e1e7801f0ae9499612a83ff0ba1498e3c7876f0b7549863b78748939f4984931889f018e273a931c0c301922462930c8e1131603145a9525f89464976321861ea4b70f0c92cc5470ac1495e07c864324ab129c2888f3509d9494e1e08560a4a306848cc524d8a3e49343058607249f16ec7db864ca49b147c8c09234a497158c30584b0a4930f0c42152478c1612b42b2523f870a48fa922c181003205fa921c411088149063938766a47f014c91ec78f0e4a10c291dc64309c548e6207843ea46f175c8a5c547229616ea91ac51f0a0548ce7e08770a46317542a685baa45f04642a0522d80d20a72915c2cf0bf148a63b18780a44f18ec2a68f0aa433189490c522583c2159a6b9c47b0bed35be9128d73084235ba912c423084a37fa911c47d1fd1488628d85148cbb1bac32e521fa33614ea90ecef70c9d486e39b84ae8c2312c439b8610a4330bd490bc38b239948563ad8808a427186c1885211817a483e258920d8e6e482e3cf8644a4131d9436f5207817a060a902c6470d5205ca901c5470ac548062018502a3ff126425847398dc21ce28fec4a50a2d47ee3c791f98cca17da8fbc7830f1d47d63c787650ac147ce3b785bca3e3095c8f7d10b0b7947b67fe864ea39b0df48e651eba3d20d526e2cdc502c2363a8f4c6eb0cdd479e09f908f06cd479609f849909621cbc3a191e38a3e14128f0c037206a01628efc7330f71477616785faa3b719943c75111a2221e228ecc861095d408631090209afb05846be51d7858208628eacfbf01d5474e15d82390431293652b8a4d078228fa8e8c0f90946139c27491cf88d20fa28e6c2570f221bb41b251cb847a0862247c53500fe123a82dc44f07620f8c82d840aa393114c1d8857b07c5471e2bd83e0a38b02ec7eb51c38096114438b51c18566066c7f951bf81aa0c5a8dec1a706de05428ddc6330c9d46e60d1808aa36f11ac1f651b585720a441354d25a36a34941168e60a36b08a411a8d20a3671ecc3ca51b1894e446a8d7c5470ac946b621184211abd46ae2fc91a98cca1e728d3d0d107b546967a38504a34702c40518d64a34311241fa879b07c136de15382ab1b6d467e2ca821ea33b40d402a519b8eb21e9a8ccc2c30115465e2e58f48a32b02dc05d8d509faf00a47eb51938c82187a8c8c083010217ba363c2e500c20a7212dc2a505b61b1c12d425d854a075413a825ca31f022410c518d834a04128c5c4d108d20fb27edc18b1fb603c28c4c36f1eb1461e2de91858712460e12a8372a3031d2c3de87490ede175c2dd917f8c0a19328bec39705f60dca77ccef90ca145ee0348184a2f345c4290872f22ef3bdc326517588fe3d426f7c3211bdd45ce2a28562a2e3125c258516f8afe1cb43af5165892e45928b6c7610ac545ae290901922d314ec8b3c7590f79459680c84b122c71a5c3dc516181a20c4a8afc4a70a2545762eb864ea2b7129425b51578a8617228a5c561222b1d8c3ba510580d20a82443c8610969220e0ec831090fb10d424448758f1e21b633285fc82db05b4443486b8c3615d2430c7370f4d216628f853a909b129425c416d82da20263cb91188857076418b416d885621f43b9816d21da220a3f2cef721ed05b6215887d0e8a1c843b0816d0c56012c02288750fca218488a84bd076a1dc42b0864510b2150c3ce8665109a169c23f85f70ba6172421b84331b2d1f96215887d0e8a1c840b6862b0c42011c02590e30eb643bc322886d22ae21643cf841110121d6442183b51ea6))) (q (ReplayFast.packedGroup 6 0xd1454d5497868a2f0aa4ac3451531524e1e28842a9230e5ca1ec2132879523e50a8349162552061c09480a91b0c0c785548b8c4a4e749e78f0ca913491c785548787024cf2a42c13906ed520e1a28a92a9030794a0a547f85d60de2a3ec4c51ad150c6a188766a8f73d5c19b5479878a1dd43bc87630e4e384c143842ea8ef148432654758f3a1da42be5473a89a2c0a9c1c54d0bc64e0aa38c3cd0aed51be1a28baea7371d643a087370c6a125c290939aa8db0534289861d1e9551ae1e68574a8d3189490a54678a1e187a8ecc62523b14a2631292890f4d51961c49000a8c745f41cb9456a887510c5ec5461868a2f4aa2fc04d02e94a2639b9288a8bb04e40b7545ba30a193aa2cc5e31701515e7ab930aa8ab10bc9208564a8a70d145d85451868a2e8aa27c345152d4cf61e286250f4e1e2499e87270ec610bc13e8e12a89b0d1454f544b868a2a52a24c1390a254f069e0830ca88f014c21754458ec6384aa21c2ed2161510617d839706e950fe1cb943d8c824c2aa1dcf03051950e602987a70e4e10baa1ad435061950de0f6829aa86b183c25954339e0e4462a18c737096950be4218808a85b450491d80f909f550ae129942980220a82a13c13922bd50960f19172a8470d144cb54218a42487aa0fc463082d507630e8374a83706740d08376a83318ac3198cbaa82f0dcc0d38152a82b151ca09cf390ac55046033829ca4c7151c931540f8f2e1d14779540d88b61242a05c63f0b4550261bf897ea80f2e0c9e48b7ea6ab4d549185405869e28b2a01c5270a05500631a852720014ffe8b38538a7fb2db48138b3aa7f7107422d8442a7f30d4449f5113a22614ea9fbc5d70a4e4ba2642c52119094fd61e5910ca7e70a4c1d553f18eea1d8c92c53ef8c42188c5be53ed810e03f29f5c7450eb94fa617082a0a7cf12d42578309248d4f969db8b76a7c715bc2ba81ed0b5d4f863a7877ca7bf0f0c59e41c38386022a9eec13903054f6e0a48180a7b34df425751078f2e1e7c3988759220d4d661bf8986a65f4d6499753d7868a2f1a9eac2250afd4f4e39b8766a7a33c3487153a5969e4e945ab53cf89324e749e6d3b90e8d4f2e1da856ea79317747d353c786724f160d28152a787147c9bc53c18c1e12c29dfc1d9076a15d29dec0b109214eee23385eea7731a5c18384b0a76f49345b753b587124ece09c8374a76311fc96a4dab837236aa9d7c773275b1dfc2fb53ab88fe17da9d4c2e103da0a829d3c6330bba19329d2d24d16a14e8e2a39308a74311fc59d539f85661afa631c51f0a42318a9cec49924693dae24c92351ed644629cdc4af098e0fc429c539986922c427b6d2351eda12ba9cbc4f109f603e40975395983a32043c68c6aa727178c97453919972147c656538f962e0d245c1538d8e861d429c5c10502694e265038349160943c61bd90f097f745cc5fd538786a20d3c45c538585ca0a829c1c3d70af94e062eb92e8a6ff0f0c7a6537d8e6e1e7c88c537b81ca13229bccf9916754dde2eb8fa6a6eb008c2215373a0322d8a9b8d1230bae4dbe3b787bb0c9d4db61e6936b83f215d29b4c6210c4a2d629b3c5dd23754d960ce808aa6c70f34221536186f60e0c4d4535f868a2f2a9aeccb926b70d145e64fdb80523f6a634cc8318fe4ce4634535986f60e0c4d7535783f20a829aad0eb1f194d4e88a8562a6a314845af534f869223429a6c0c913e14d2e1a28351069e229a9a4c1b307554d1e311933ca68b0b041385343868a2ed23c6c5e30f194d065da834519054cfe817864ea1f70dec87d533d8a8e44da99dc6250706032490253398bba4cde29092e8a66b0b142f75333964a0dfc4c553318eb21de2997cb2906fe263a885d10b224543160d690c48f63024c3d850c78232431a960c63325814a1604d92848d7f08b435f43c7875e0f1a8e0c02b238145e631a9178891f117c24751a1813646828e8c4ef23a140ce1599032a0870a9c82147ab81361eaa34ec4710d393e2e1bf8f8aa57f4afc766524d8bae49328e3c457238d424604a9090a193068c29a50af816642ba855c1972191412e04a90aa8227044c82547a5889e1e923d0c02d0f414b9e22392e6a5c304b497052dd83524b72969c1a925a5467e164919ea65b023c02c531f86f64c7a285c1a90a153d862c292d88b87170c7b0532b858209aa994c26d0112105a993c57b24fd4c960a68514a6470534990c5130c3a0de298fc047009243c298ec46d26370b14045531988fa14e298bc6470d5205c298ac62706f61e3a989c1e505194c460a692eca61f098c045530d8f1e1c94216530b85f60cda984c1e30ac54c1e15d821ca0af415c00391a6a60b0c8c97b4071a53a0822037c323022208b405b807101d601dc037930384163ef401a4071845a1a4c79f8fb90cda082c0389048a603187419d52ff85f20dd297ec23920394bee053806aa5f3119c16285c50bd949fe94e927ea5ef074c1128204a5eb11b40d78532a4db075c9364e13878a46ba6e2c383070a2a3a6becdc51c3135e66bc8d7d1c251a761fa869c987f17742eb8c3ea57b351c95e8ecca5e70f141e18a3ca5e332041e28c5ea5df074c1598204a5db129428952eb83520542974c62b1f461932973c3af08421012972c587210d4676047919d00694b8e2878158a5c302a402152df8232025c01a52dd88ca) (q (ReplayFast.packedGroup 6 0x3d5c784930b0c86312aa7ec065088153bea20917d072e05e4a6cc26d05720eaaa5eccb929522bd2a55c5dd0bed4f3e2cf859b268311ac1f346818d02119496e85330dbf02140d78f648d030bfc36f93cf26221a04a558aef26825252a55c3ff24991b7e34093cf29564c441c0862707fe4cdc36f841aa6b70c3413a85f8a66f1e443a1878f0ede147c88b92350272182c30385c120022a7e12a94d88dbf175c1e4935b0aea076499b8f71258e02f4a5e82ed068a0c346178a9f0dbd52f65e488f186a223c299bc5d7266e18dc1a28c870a423d4423f8c2ea66f2f2499b8bb8a9574c449a053cfa6224d049e7947395360d1457b53cfa6221a049a083810c4e1e443a18ef70f1e1dbc1ff9323279e106aa2bc34312754f3e1ff83c926b60d142b794bd0b4a4f3a991d3231785510e25193f4a8730d44479540388e253a29e7c34114d94d6e30c9504a68345f4136808908394c8e2eb9123109e16ec12a83890c160ddc63fc1390a1131de24f940291130beca77484f8bae16ec302864e8d032224a7e8681109e189c63b8c7f12ee03243c4869722e22b8ca399207872e327e8be864328ad31fe4278681111231dca7e862718fe07943c486971ec653f464f80c92781327e8aa89f098ff189c90a8cbc98ef53f43138ad918f607943c4876322e631fca8f934098df189c3c4878f1ec61b3c186828d009a481a62cc0bd036605fa444cc9f109e31dc62c8c6f029a4c8c20685131ebe1874444837498df0ffc9ad4c59a8da213c3408c7718b20ffc31387910e864e74a554c598c4e2b6463d838103ca51b41ff8c6f0f121e4428f87630e86140c305856291130e6c8cc4681a79e53f434083b5109e189c1ff944318b222241ff862729fa5484064888698b32bd44f3943918b1510e1e68680a653192c2fd4c9f88364ca49914681a79e53f4427862707fe31dc34088892a2a53f431383ff0f4e1c9c64f89c92a420efc4df530d87121a6264fcb0318c2311e23e80530859222656c8c4713a611f4029930c8d03213c9e794fd193e31dca8a8c830c4e1e243d386970d4e27c458180c922e23264253915f02724cec0b7804d037206d4221894508e21a042aa863f0aea187c0ec82fb28851a0644486270eb61dfc3c88ef7197e495c2ee93a726ce2f64a2185fb0a460e440ef8680a98707cc2ba4c77a79e53f442794c318ed53ae23d8c34a98751a465c53cfa8da327e42793cf193e0ffc641948b19594f3e4278c9f07fe53849adc38115b24f3c5764c9f98ee2bd465c83ff193e0e0431387910e86438c09c88cda8824d6a427c8cd2622545ca6194eb109d548691989c8a9d70ed4a7e8b0329d632f2a8fc64128c5530ea8b88cd262253f431383ff1972213c1da83c924663182427c8cd26221294289951729fa04e431383ff109e1e9c353872713e23184a618b02909f233425293110a26545c4278cb8aa3b14847ca484f894a12f405e94fd0272189c3d386a70eb227c40b9816f009a02440dc81b5088611c429c8523160611c425284bd017a011431387890e223d8c43a82d505a20a0c18682ed06b61b8c38b8027005a0fec4274cb595ea32c40f28345179a0e5c8be8f572616190465a951ba2e61d94a8cc79d1f19545e46693112a2b53f4a70c62724292a7e23f91f8919b53841da88cd153e2c0c65e950f870253ae0f28f3aa9c3233454f950f29d612f4a708cacaa2706e490f54e1817a0ffc3138b03197a0e040f287890f223d8c3a194e1061953ae1ff8cad092a189ca8394eaaa231d1c39f8f5caa1f233465c4a9f953e0f2420d4a9f953e106a8bbc7910c6617742909176aa0f0e0458155038a3e4e9a54fccb9195a2a7c25e80bd16060e0431387910e861e247b183ff246a183c18681d92a0a44aaa3dc73f0e8d2a7e30c8575083a116c00d8442919b540ca8388cd076a2a7ca549026a86704e4a204a9f95da50cc65248cd86a22a7c31384bd242a0e0c1c0897701a6233254fc3450c4e185430e9215070251ec54f550da2fa0e5c0698f57097a1854985550b85561b4aa83d5070835409e8138ac2aa0f0f24a8384bd2a0a499aa84c3812429541e30e8f4b083a021c22d94e902a5541630d8f4b083a021c9fa8152a86750cc94f547ba2fa0e5ca3d5503883a0224136917d26b554061a888cca9ff06e40b754fd870653ee1c08976a9f30e040f294d2990b147c64254f79ec653d6306830ca9e70e044bc54f181a613e2a77d45706e553b6293851f191953ae7869234a9d301941e58442a9cf0d4447a54e587060e044b94a29868a0d3c51454e388f214e2a70c60f2469537e7838644a9bb183ca6854db85f6497aa6cc38906ed535e2938c88a9ab186c1b954d38f1253467b18763061a53042b254cf876a12f2a66c3431755530e1c294c2a98b1294a6254cb8032110aa64c3b5235d531e31f861ea98b12dc010884ca987014c217817329830ed405e84bca97f25042778c92a97b48c465b54bb894a52e6011801f09794ed69da8f888927124c88c54b78b763edc954521b8786496c90d8766a96b1264a59c497190d52c618e84c8a81f503c32254af86962382a56c1cb0309303e1e283c3181d52ae5768b6d195a52a61c09154a94f0f148ec54a5878612baa51c0bd061952863db949ca93f1ef4a4e43038f4e3c2c39b8303096152762f186330c99526e24c91d8a933) (ReplayFast.packedGroup 6 0x2cb4584863120492f0e280878d27492eb69f592348cb72d1459a8b1116ee2d445b383bf0c62483496b4501a9b21e342804551877e11e425784290e4a1cd2280c681175a154428083810cb62bbc5818acd158a1a7e24c8403077e3db232dc381292a196c24c83812916147c9dc84030eaa538c561465b8702512a280c62729c21e9c39b8501185e31541df8479096a4b5491e80bd036601340c245018c4e1e4477b87a70e96478c280865b077e526a32dd597188514063138c6117564cdc31b851f05da14042da864c8aa7150c9df45518d022eb40ad8551070251ca2a8c62706be1e9c39b874b17862f3c62d8c3710f621e49db8ca119723bec17683bf0c6e3c447859395032a154c2a880c10287050c34f865a9787189c3d38737068a2e945cc8bc3077e4b5a5d6d46f27ee2eb41a28c70a7ef4fdc1c0944f15b54fde313945119064fdc62454518c4e51441a293f7176951bea378c78ab2f100c9ce53a58d022cfc5a78b5708064e92acac4990a093bee62d93b719423bec65c54d9a2fa3d5ca208149072e4c2c19a864301fe072ca6c53cd89324f348f1559189ba187a9b9c60723b1464e2aa9192a3c712648f14bb38c6218b45d9478dab223d7c3c6937324d212449b1c06526c5564e31b864eab2305349b9558f8bae147c974558d88fe562e1c0958985aa21d2ac3c2d5051156161a28a20ab030d1451353b79942126463c5395896631e23d9c45f08711e369b9814d0d0251b436f851b0a6a0224206846908da560c7b28517076a0e2424a86150c3218741bc8f570b465104ac080bd0f1a1ecc9db478d89e24e543c684b30e5e3bdc634d0191efa2f023d9c3452b0a31a425987b30e5d31a69bb8c68ab0b4ddc5e6478d986e32e4646878d196d4e5627893951905560e22f840d087146ce8d99118ab034dcc0a6957f80ca060aabec4650a694dce1e69372aaf73b7471985371dcd3d9e2908f66aaf3072c0bf918d026121b6436879caaef0f9c2ce4f9181623e42a9ad441072e05249f2c0ff06694dce03293fa8d0355749b98681094a4c440a6851708ca54d2340c68126e60f249f2557588fa11fc59655738a3e2db2ab8d0310a3a4faaab7c34b11b955b65b188e5162e559424f8f5caad72c441a588deaad315342ea85bcaacf14e49c68506aacb2db428e8b62a9e312dca7884bca6e74dccab1c4a5221955865c1955f8c563e62aa6d54d16ed557617c955b81be0c4aaacc5210a3e2d6a9f2d3e52a9a4ff4aa8c5d722324ba43ce851f0cca2d0caa7c47d0bed55365a28b75166a175c88c954b88f64b12a77c3890755501e00c93faa76f4ddca035373a6e6128c8865373aa96034caa7954b01a65534340954b01be53bc9db813906ea0e249b9554f8c3a55329fbc403266d4dce9f293f722321e5477b937726e54edeaa584950d02037ca7793f7276e44643cb879d0f3e55443a286650eb20e24aa7847d0a8217f40d99557859e0eaaaa7cb4b2a9e2d0aaa5c4bf2a9613e2aaac1a102fd552e25e86192a95554e15c80a505d155463ca8ef70f2e1d149b9954f20322d6aaa7d0311df62d029dbcb8316de2d3420193b6a7cb2e0c5b78b4d08064f92aa5c5750396550e00d8184a9df53bcaa1954b2a9b13e425b554b8c3a3d2c0bd93faa9df034c0e584bd030a05fc30c912b002a53bc8c6812ea7ef2d9c5ae8b7527ee2ddaaa4caef20622b92aa3c5371d2555167a4841927da13b2aa1d2c9097d4fee9fd8440aa8311040538490aa7f0ae4136553d84aa0ddaa9dc62f0c622eea2e1c3730b86187a340c681094a053428b931108ca54d48865539954211f4813c5d70c6e409aa98c6272a61549e2eb847d2a4d54de1a2835111f154d61e48416aa670d0c5e75439868a50e2a98cc61160611f41c08fe8aa0f14749f58ef29fcf00a47f34681879e1a02a7ec5210c6a175c32651f992663dc46435027a7fe19327f0c7a70a423f82625c40324992b1e2a685e3230e46ea340cac70d02312c1c08aee98971a045638c4b29fa32b42eb862718aa1e3c56ec47d23f11a065638c4b0d02147c81383812a0e2b74926840315992b767aa8add08e254be3ab86652a5b175c2fb50278a3e189c3c787910f4e1dbc77b87430eb22b7481385d70c9a194c302952b8c0e0e242de8505290b0954a4250278c4e1e9c3ac851f2632318256ed1091ea92b1e62594fd204e53841c08aed158e175c23e952915ba3dc41a888c8aa531484a93d3ff2551548e1a88930a04f18ac28f95230702409c9268f9908062ad2813d0272a4554962ee8f50aa47147c31387911dee4aa42eb851f0c4e1e443a18fff07120d1477b851f0c563e649d38b9f288245f409c8f5720624c2c32186411929548606994acaa2f190410985550b4a166aa7ec68129f952f63c88ef7292f175c95450278702409a80dc6412035312ea5e8c4b292d54562fb87810f324462a4bcca115ce175c1c086270f1e1dbca4b917d04aa3d5c2de950d0a9a190464e550d872e4c2a625d4bd18961a04a8695150c4e1e3c3c8876f1dee1d0c62d85d708063c2442785bb04aa0e24305837702723beaa86c6272a1a54561c08af6aa1b3d5423895058bae47ea991c4610921312e1e78c4b07020d141a88a9b2a1a232a625c62b0d02189ca7e83450f1e1e443b78ef70e86175c954864f0a4e0e246258ba508064c8a625d17d04aa)))) (q (q (ReplayFast.packedGroup 6 0x572a637c1e50702188c32386e1061a02f40a695c502fe09540e5837718de23ea13fc62317062c642a3863704fe2dbc24c8733267b1d1c3ba87b92a5509fe5c18547029a570488d85170a361b7c29483ff29122d341e2827f267952267af808b07325166a9e843aa87f09dca4f86232b6a50fc5c18cad0702147c3ad87910f6e1d0c8f1813928820dd45ec83891ef950fe2a3948922fa09547ab95fb288204e48be825516de478c3a4876f0b7a50fca2c54898a8e188cade838103ca191c3c8878f0dc21d0c3b295fb04aa574c5e482ed0c6e522418655fb8c460e043c8874f2bf3151cafbc5d70b7956f658c8b6f0a3e56f4afac13923c61d2c3de93f6ab7b147c1ba83891efa1edc39895bd167955461f285a29f27190c7c9549f84ee527cace93b71972486c61b549f85f209dcace8fb72bea2a8457795510e5e527a7dbc2f922c23edaafac2772b3a0be48b095ef195a2f644a2851f2aa21cbc3a891ff022a14eaaa8c51f1dee1d0caa88f7cabdf175ca0a4f478a3e478c7a38f7cab37147c49942778c4631e456d827716b20e04acd8bb7288257bc9038c6aab370e04641959b2b9a31c2acdc1e50a8e188c0a68c6f06ea0ddc30e82552236146c21d4c6f871231baa70c7b9203131be0a6863705da0e04637900104aa146c990427798f20be48b0959d18e209dc5db8fb7a2fa0e5c7ab88890c8654d213bc51f1906151c56d94e104ee0e2487982550877175c9fb827b9f6e16f213bc1390c6e147c17c86231efa40043db8745222e100c62485d72baa09ec13b959b087557ce1a28b5eab57524c3cb5479ab563c1aa0ac62326a61d6c3c894150efe1d3c2fc82752b8509fea3c85c104f609fa9a9d3530efe1d843b9920304f6570a9f8d3f12b8557c631195f10a8e2c0c65683811e1957c6af983812a9257c455055f38f121e9caed874b20622f22af8d5db0e8d4e9609c93a48ecf188c3b355ef827205347868c709e0f19147839202abdb0f0459a547ba8f6141290ed21d0ef909fe13f9454abd72d9c1c08ae6abd318d424f8527234a1942af3c7450a0957960328184aaff0534abf55e3894a5702af0c76322e5577e5e283431259577624a94d0abb70bb431e8732a99304e40bf516996be40c409c817f017a034c8b88b5295d32da41c08ae88d0345a4328443b8a3e49342eb83ff0ca61a042fd87b708e21d84a64843aabb32db41c08aecabaf41c41c09558a2d72d8c5ab8c59a2d631648b255d5ab863edc329517fa2fe16f2ae9c51f06e60de41c48139200257463038504ab9f11f496a55cb8a3e18943ad95cb0f6e45faae6c6230eb61e443db87430e9e54ae28f85470bae194ca95864cab97147c3ad87910f6e1d0c3a7865323c616f4a42c38929094d4e2a385f904ee0a049a995c2ab9318d42eb9297a52e14ea786cf0d2061571e2eb8635119957160f28c6ea0e3147c838491f8a3e148448f536fa6de570e2a385bcab83053488d85170dbe55f279ccf3924b155fe067957eab7f0a042fc55bd87864b5aaddd2290bf94a3623f928cab73080c73755b7a4924eb28f9c78f0a8e47caadac14d1e9556ce2a6863b0baa56c6101857ea8f751ec26455af88ca14baad6c4670839498687192610b7547f60a691fca28b45142145445880610a23b3d4450f111c563b3871507f956ae0ec8f3ca903188ca405511893e1474a889030ab53188ca0a55a7a7a6159aad2c4e709d211a429955a388f610a2ad0c0190301567e16482168a03020c29a440188021404acec14d29c1566e0bd8312ab33513c29c5293a52614e27cec3ff1f3921b616a886d2231527ea4f91feab2f119420c551585aa17e2a5ec5d72a291406a5e8500a71b04e429c938d23c5558623f8538aaa355448f155398a3e126417c95390e8e1ee48f18f892aa304e4aa6c38925fd54e634b9538a97b0be4a5e5539a93e12c2a98c7731dee2b1aa93c0bd1f05538617c8f4aa9b31d0c28254bd81b607ec18a483990723d32a4fc0bd062551fe81391e2a8e70efc23c946f9eee4b5aa36c7470d2e4b5aa28c521274d513e3ac8786a89700740c15187876a4b5a813c74b293d1e36396877c8d031dfc3be87731dee19343298605230d1006280814d0f1a10043408b77169a11f45c1946d0a3651048138b188d031a04280878d080251b428d9343292e1ef43ac95750a714d0eab08b3a8d031e34aa684018f1a14040a6944128da146c340934308020e04581953915991006313835f0eb61edca98840127ef175c31b864c88031e443a7875b0f6e1dfc5d5883d154220fc23e85d71ee6194c32685fb031a181416b90d7080216ea9a1c62715ee32e45e78381152b18dc2eb88cd8eb61edc32646818a020534a36851b28821e344668681070251341a2952715291a060a694410c4e1a049a18789243e1a5c0d9817f017a12c43039020a687189ca5e9342919b14040a69441119a0e04a4c48cd8a020534313946d0a3652f446653eb8eb61edc32953bf88ca105a9d2c0bd02fd4e56317920d1e993db61df8f4c9e2352ac77dd1a91f192f0e3ce87690afd1d76238851b0a711a7e06391fe8cb715542b9455184aa51fa280c78d0a021a04a6c865b0aa22d3459e8b5916de1a7c5c145518a021e3434094d90cb62f0c2a8955116d9154677d855118962cea2a8c499077e11e42a892d708061cc4ab9875c9df7) (q (ReplayFast.packedGroup 6 0x1874988814d16b7145c29480dd04fd1bd613b854704f60bec175861d0c46570437a8aa115ca2bbc31e851d093e1e2c399873d0e8e3d74aa4842f119d1bd6311827b05d60be417d854704ee1874ae094f916322d9431e8b6f0a3a127c3c587330e7a1d1c7ae903111ce10be09c830181a6408a13fc4bd030610dc20b427b84fe10bc13d8cb9080232d213dc27b240e0c0413d8f710dea10bca1c827e84f71bd42a3842f2b6a09fc5ad917d04aa3d5ca8686290c822f3456f8ae715e6149c2f1827b0c992f3637a827f085e2d6c8be82552bf52d6ea4c81e52a763c1a37ac42f060209fc37a8f711276481ca9946f584fe10bc57b81e52b6a3284646849f16b62f3c31e86f496b710bcada8ca104fe2bdc0f2917d1eae5434a768641196e45cc7fd949c8deb151c31182ed0dea1d949014611893e1e9ca00874b06070e249d98504860309fc217840104ee32d45ad827704fe10bc31585470c462f34180861109320c0a308d02715cd0c0617f8301060e57ac24c8610979b18ac8138ad296b709dc0a6837904aa0dd41c48c6e84ff2d6c217827f16ea3edc8b08bcd069624e213fc27f085e47e6af78a86a0ff05341ba427f84fe2d6a5dcc52719512d6e2178b7715db556c13b4ad98c1e1412498c0bd177110be2178aed12622d6c28f91f922d648547b8907f15b148568b59500a3f3147c8b58ae3093e32a488c516b8c465422344c1b3243d10be5768931085e2d6c344851f162e23947b88b5720ff4464838c49919512c5e1a59207162d32a63cb87950e8a3bdc9da85048d1313f40ad835f16c65594654810703964464344879716ae1d1406994c920611a2624f91190f2e1e7c39887450eb212c4818853b0172032c344907e995344645b184fd0f2e1e543a2873b206250ccab64bc7893e0394a3d4b5b95da563c4984aed978e2d6c5768f712b6a24c4a918aed240e2f1c57695b516b63dc4498862b204e2a641a588c8978f2bb4903842f15da56d45ad8f7111ba24c41a58b0e96b710bc4988aed16b656d46548345240e2f1a654caed240e24c4315842f16b656d48fc4c69855202843694b5bab6a2d3cada8b6d22321e5c3b0925b16652bb6498842f16b6578c634916b22fa3d5ca86864120e22bb465481e52a3547e6813949498d355649c08b6c96b724c4217862318d22d6c8b5917d1eae543432090712bb24852838c62b204e41c49c98aeaa2d74f5ca4a862b204f07947834b5baab22db45ad917d1eae5434320939316d52d6e5b68547169e2d6c24b862b0c462c3c9fb87b70f721e2c39f94b098d324c4217814d06ea0de4813814d288231a4a268255071205346374c6984aa31a2813c14d04aa0e248b58c6f98de44627a5c3a7248931be3cb87950ee63bdc8738f8907fe4882634c38103ca053431195c50f1218343b18562926310bc13b893118d2481c25186230a3e409c7a5813923f207941c087890f4e1d2c6378504a3f3147c5818aa10a8e18dc8fc825506e60e2432887b70f761d1433291170b6e4eac56251f98a3e10ea813c51f17062c6431b8f4b0272409c12a8373071219443db87bb0e8a199488b85b727562cf2813c51f266d31a649884fd04ee10bc3118c6922fa51047ab81392a1a1854320851f204e47e43a595490a0a07941c0860b0c1e534a8fcc7bd0f4e0e04581949d1601409e28f8b8316ca2e04813903098d324c413b842f0c4631a409c933d23f232645e08ae50a8e0bb431b81e507021e24aee8f0aa67b147c5b295e907120dcc12a933698d3147c311837506f20e2412a8c690f6e1ee43ad933707022c0c5508ae50a8e127c853533797062c642a3843aa3f313f424f95f098df182ca6e4bb9876a12fa498c277085e24c4ada8b6f1772481c5e44bb989820d0c8fc493184ee10bcaf18aef195a321c2a38b6f03ca0e042908931179245f412a8f572a1a190465585e304f65272498c6350a8e0bb49fb86230f6e1ee4aee878a8dbf008c25e442faab609dc21795392b6a3edc8b086df12620d2c5e348838c5e18c45dc47499ee2326236fc62b28f110be13b91611f6e10bc48d834b176910be13b827f8c56220c7834277880209dc6598afd18fa32f4312827f0c3a0bac17c82fb16fa2f541c086370eb61edc2178ca709324cdc2dad0512b9510be5ea8cbd2236146c9fb427f880209dc63e8625197a2bf465995b5194e126413f8b7d07021e443c493372b961d0c2da91e3214e04e4a208bd484ff147c65e8fb717aa57d47a5427784ee527c13f8cb915ee2ddc217838105f62f3c31b82eb0a8e188c36f93b71e151b7e17d8bcf0c3a053428b83ff290e316cabf9456885f09fc57b949f16ee0e0465c85470c4656d49db875b0f221e243db874f214e2b1c5e7951f196d09fea4f82770c4609fc5478b030a8e1d2430e82fb154210bc5778499214e4cf2217cb030a8e0534ae0911b0a2e146c36f852907fe51641c483991efa022c3db8f5f039a1c845668181078a01342174749960656d457784990a3e31bc09c91e30e8e1d243a5876f0f7a2b1c58090a72a3e2a82853c2ed0c6e1cca637d44106ea2a841c482ed0c6e429a13fc277293e50fc17d82eb0c3a188c13f838103ca191c3c886e10e860c3405e80c718de5224656894523c654ae0e594c8a913079431183810f1e1d9432386e1061a491c2a38f0b0c6e2f24afd93370b6e) (ReplayFast.packedGroup 6 0x4f3623c83fc9f0b127c2938f84a773289428f8a26a76f194c8dd8cab0a3e32da9dac0f703614ece07b812ea72701a421f535f81f20cd291dc0d1062d43ee91d864320af187419b4c6d8c4e43ea632c9330a4e24a2495cc650a4e31b248fc91f1256149c4904a5d8a42147c52e4749805a415a0e4c62b0e91070e0e481c2a6bb18947f44bad8a3e2eb29a9c47b10e94c8623c9320a67b01740c0533788f610b2990c3bf1d7545d62ab82670b9642a48ba814d26423cbc1bb5175a2ea47e62ab936ca357124422151a58a364ba28bac2670aae173c2e58467082942861cc90a0a2d305241bb50a980ba0b9414e4fff8bae3d427dbc49911053d6e31f859a9e1b0d0465ac343117532961a08a66994713a485484e2993f151c9294c91829a145a647c633192d31ee1fa905698df2c040f28b8098b307940f18a02980f151c2dd4b5b84a200541264ad58a4e2b5257dc1ef06212bb62eb8ae9a356446256ac49f1eb510061e28400953b1d849d64883a9b21e423a4c6350c6e2f02308c6350a4e127c8d2864c8b6b3ff49b344018786304213fc3c50786301a13dc499093e31aa13bc5d52829050e0a1840104ee32cc13d82f905f64d7c5b8427b828609dc2008cb304f6322413f8b71068a481c5e5427f828609dc200827f196509ee0a18277080209ec64d8cb315e21884293861107022dc413fcfb722c22f2c1a5893484f710040a1827719660534ace8b71068a51045e542778802050c13b8cbd0b6a2dec13d82fb28c109ee200814304ee16d45bd827b197a09fc6488f7127f109fe200814304ee2bec2da8b7b070209ec13f8ca5197a188428e86108b6b557413d427f8802050c13b8cbd094a0534988851708ca09fc06f8b7b0e9256d213dc401028609dc2da827b240e2f4a13dc401028609dc65e8c7b110610040a18277197a567413d45b58802050c13b8cbd18f6188457d8c910a4216d417d8a9d194a54e45768b7a953b16d454ac14d288116d6200814304ee32f463d8bd30b6a220e652953904f516d6ae0861d2b6909ee1a28b7a84ef2a742da8f71080209ec17d82f904ee050c48c45b5880209ec17d82f905d609dc0a18ad50c56188454a888309322ba42da4ad584ee2a748d8851b223205343cf87590a7606cc9224a9d880209ec17d82f90c3a09dc0a195c116b6188454a8c59190a246406981cb15aa05fc54e81391e192d6e0a1840104f61874ae0827705f60be4642862b152a0bac310888318b2125c48c8ad50b6b2c4c54e85b529152b560e5834516b509ee56a8397193e2b548be8f5704f6543430a953501a6072c25e8b17803a061256acb17080209ec13b814315aa3dc448c4ad5962e1004ada82770286188454a8c590c5e14743088ad5153b2a741c08b1298b357cc5de4b17aab609ea37ac521270109ee37a92072b6a09dc0a1840104f62a544418ae9153a2c4c1c085d72b952ba6315851f15ab0d147cc8b3692332464a738b1292330d14a574883a8a62d4a13dd5b504f51bd613b81430802220c37a8fb722fa3d5c64294412a1a190409c862112322ba456a875b0c221e5c7c68c8e95ab0e049e68ad495d32d4ca3f8b7892332ba4651875b29411bd60a18401110609dc37a8c850a5a188448c8a95162e072c5898b5ba7ee1edc398874522d12a565e2834516d1246631084f50202383448c8a95162f0d1454e8bbd15db0e043084a9596be2c4c07488e09233577c5b446f5910609ee200814304ee458437a827b069654e448c48838802050c13b814d2b820dd4a208495071256744418a9507022b5457093b929c12a567ff83450a422ef2441cb5318b22d7a37acbb12a722f1213dcbc5069624b213bc40102862bf413d8b7d0702189c37a861d05f62f5413b8ca70a3e2a5213bc14308022f5413b95c11ee20d0c4a046f58286100457e827b16fa0e0431395b5194e147c3ad878f0f221edc3b787432ba609542eb917e84f70be4576414384f60be417d81430dea4d745ba46f58dea2c5c0a1827b05f6220a58bc14304f60be45bb861d162e2bdc1758cb4962f09dc0a1827b05f61bd4441d48129311bd60a1827b05f247e20a1c27b0dea220c0a182fb162d1d2617d861d029a446c28b846504fe034ca9b41439106050c37a827b05f60bac30e862317b22c0c1c0863716b632b428f900118de1e2419083430c161cfc4a284c90e912d6e0a1827b0c3a0534ae08b5b2235220e37a827b05f22e0c44182f927f9220e13d82f90dea2e0c0a1861d2b823dc44414b17a2d651320a1c27b0dea09dc0a182fb295251320a1c27b04ee1bd431582f905d6188c0ad835f1052209c5ab8b1716da55cc24c91190f2e1e5439887450f163bdc25891e30a92152c7c480b90326050a58bc27b05f21bd45ab82770c3a570458b957f16963d76ad59118962f0be4441cb1711c91bd68ba88830dea09ec17d94811eb948867cc8a7ca42b0b9c045517591061bd413d82f92bde563c54250278696235a811d5972a892f361a588d49107053413d861d0a2e0ffc44191b10a361bd42a385d7296d220e5e6827b0c3a570437a82fb11063d76ac794949107563c4419026979b09ec17c861d2b8255649c086f5979a1bd413b827b05f60bac30e8cb515422bbc28f8637158a175c8ba4cb58a8e31be31194f8979b09ec17c86f516de2a3cae685d726a51bd637a827704f6))) (q (q (ReplayFast.packedGroup 6 0x7bc4ab47e387861f86a6f85668d9b410c18f962e85af084c19a4289824e255c144895713d20d141a8899b113a0b5c36687e10c561f8c1c48fa48fc707644d486cd0fc218ac7d187e30c9926a60ff8213208627923f1c51b066a4d7c86589d70a4e546c4ee89e50c820cdc30e85128fc3174c2ee85d713ca279c10986410ab2166a366c23d0d9a279432087e10ba6175c4f385590b9643642d18f3326be07ac7ac47e18c563e8c327864d0712146c19a935f066e432c4eb861d0a4e144c4ee46cd83b2546c16bc1f313c50a264f4835f03b20d144cd839722fa0954a1e89e50bba546c4f182890bba1f8c3f081ed12e20b4416b8efb29564f24974819b08964352144c1d90bf21dfc3b086cb22e6278c0f6897107020a22093c95713d2188431589c513c658dc09382cf05c20b7c4b889cd133642cc4c481e513520e048be82550512443c36649a992e226a48e2877f0bf2174c2eb89e704d6172a8e2c37d0eb538662078440939b27a41a58345113a46fc4c44127938a278c4ab89e92c6e18aca8c81271c32266c1a58345113a262418b89bb01b227341e190c38c8a210c3cb4e19849658e41c48397135238644f4862b0c8a4ddc7d3879713ce174c37785cb04aa424a093c9e90c561f8c4ab87e103fe049c10989e50a8a1774821857f0ed21db43dd8781274e4d9ca5585f903360aa4b1481e51c3342cc4c4412793d218ac3f1899b06960d1444e898906220c5c79e861d017a03644d4821f139a0e2c09383a1035e069c28989dd0932483a093c3ab024e071c0e790c3210204a4129808b0b1a111470c8d291f4e46cc7438df91d4602642f091c4aa3327a4315963d03fe08444f285450bba15fc3b49518ac7b092cb1e899b073a58e2b1ec9e9068a2624b1dc013062d58e619a8f27075558de4f4861b062226241a2899b2c6e186c309833707124f244f2855926ee279ab1bc957138a27a430d831113120d144cd854313c618ac3f187e103fe084c4f290430bba07942bf87690eda1eec3c093a726ce52ac2fc8c698896066c6345633838e37861cf83aa938b255cb1989c50ae215dc30d85550aae3e6c2f489891cb20c240108de0a6ab1da43dd49c592ae27a42d289e52c6e155c2b489e7138a3c447ce9354938b26ec4e289e8ac6f255c2d289e5137615d41e689c5938a11ec788563588f652aa958d2b10c8958ce2eb85dd13ce27942ab96318b4a15c2161c2c3074158be9b38ffb22e558b60e583aaac570dfc3ad4bc38a9a175c3158aed0c8a08a45e14a2b942e0d1451556298142112c36955f38a8e1d943b795f30ac54ebe9d785baa3e7188c8f9562783720dfc96a56258ec21cc43ad8567061612cab11cf75095d588613482630285587e0ce80b11fb958760ce8150ac3716341f450bf864642fa33fc0ad035e19fab0cc2c10115585e22783b107b5422e0cc908aac2b171499a56138aae172aadbc47f2b6d584604c8038ac1f156487f541d829a5072b06c2b30729128605b84a109911ed622b81d30f69582e1ff85c8ac1304fc818560785de0dec1b35009812e06fc8048036ac0b0fcc75f56038dde0d92b00c51f20e157fe28d91b2abfb1e7432255fba21e1e02afac61b0c260ceaaf9d5c303b257c612a829aabd71cc47a655e9a59615d2af1d0ff04ce53528b7c59527f9410e319916e82130c8c82140ed821203b2aefc06908814fbe31393ee8db300a436c50d7831a435a95bc029256d577618f92eeabb315ec8e48fed04151ed62bd87b50e0103b60c580ecaba70fdc01b52858cda00d28d3c10d250a0fd479f87930016469aae6c53922ce1942ae5c6230eb5571617282dd011557060f48310ab7b02c480855b583b2159a7c5c1e91e791a9624c80c509621a947c555ab85420a7c16e8270ab3b56741a883531419567646c834f115d565e28f8f7ca70b01749c2558f810a021c2f7557f8b964cac2d1557da9b20ba295fd2bf1a8d55de79a8531087155ce2788130aadb0f242b75565866a08e42b8955b8c36184c19c4c8f8c56323a2c9c5930c3d552624c84b2aa8f144428b90cf0352022aaa2c6410b3d54f62528158aa7706740ac5539803e0612631d4ed18c63282a9ace531a8e089c73a552396a24b5c5b3551f88f23f82a84d1cd193151b6a36939caa03095c1444fd38792110a1b4c25502720da273dc0cf004938ee23c8fd29b0b06bc1ba4d7f9afe39ec6c5827d1c7d35fe6bf8275050636126bfcd7f04f238eaa7cce511b320a0c74c54e7a0e6425c28a54e18a36457a2cec59d1eb63cca92ec4a724b953767ad9576a9b30ae415f85caa9a70ae413554b7834a03faa59c5572269388eaa38e22a267186c89954b1868e0d3458c4cf799ee045c0858d04a95f069407e54a1834e0562a4fc38106f62aaa076c0b701d9424e1bd9092a93b0b0c1385499a8662a3aa4ac0df097a522e30e8312a9130cec19b81ab01fd521e2e985caa6d3189c9b44c8f8c6a323aa3fd57d0a2d51ee2908b64a8f3148455451c5898a4712a30c37d20290cf619e8334a8b34efc28b427b84f652cc63854578116514e295944d8296144a0d8c0f5036150fe5fe852117e950ce59582571705484e90985709df318ac88c83891df1505604383e898f7009c63d54019dd23ac43258ee6a7fb0b2410c53f99d063ac41b18e1aa7af11e42a04c638a42321a495cc631255) (ReplayFast.packedGroup 6 0x5ccc6a9818f0a6e1c5c39497472e970fc4b905749820e0702ba3c449090e005c8d65745adfa353ab99c04b089200b4b9197330e161c1c7dc8ff3040a066418c9743a0f2353ab99d7331ad55bb6b91802d1ab6028411880390cd21c0c7e796ed1aae0a9c0e99713040a35b418c846d08ce35a46b191c32c2e06640ca84c11a9e46346a856edae46356c0508231007219a438184452e0235b423684671ad2358c0259617098213146a78d67024603f4a5b832d1aa235740c996ecae8309d46ac573f8152468c672972304625c9ab9ec1051a9d08ee11d8218ae1f1154b878d68ae575cec6ad972b025a359ab9dc2492e5d5cae05480171abe5cac00a8d552e72355c1218042ae73088cb7a857b0e163ee493d5737a50e356ab96c5f51ad95cae260972b098a5cb46b38d69025a4a1c22f8d5b2e6b17d46b257338762113cb0b83dd2e5235b42bd8d572e63090cb97d2e11acd5ca626097292e5a5cae6a7819f2e555cb626084c51ace35a409680171e562094279572b824203fab94c4c1010e11b46b484c51ace353c09680fea8fb02a4835808b1a9e068ca3e5727813600e2b92c3a31ab95c8e1fa83f119ca5c8600b8d5eae3b08fc80e52e386320e7c1d183971aa64b8c0c5810f232a03aa95dc04925754a1608c92850d6206fc0ad9303063e3574b8e8049008e5c7e6ac91bd1aa15c7638b866925bd5c6e024804b1ab2358c22d9198ae33088cb8bc22b1aaa5c5600a8ce4ae27028415a822b2e230fd4993564588665912b87c4490cfe3592b86c50d1e915c2e0cd81931ad214346a841098212353ab84c5871ad55c1e0d981891aa206149695705839e03f2b81c2311aa95c062fa8d5aadff134c6b356fd824a359ab7dc2251aa95be63258d5cadef135c6b356f58af60eb422b83e2ade71384b78c64b1ad14ede00b92ae9e6f01740c24de39e6e0542698cde31a620fd475d4de387e20fcc69f44d58c9e18ac9db44cd89aa133430f4d0d9a1a04446f15007812e401ab77d6ef2de225ac0638960ade3030c0628a80addf231c44780c9117937368d68dcc9b9f5bbc6e784251ac95bbe21384211ac55bb61548ff0add7043407856e9833e03fab73c013026102de05b86d8adcb03e427856e3831603c28f0c08f23c15b860ce81a30a255b7e8eb91d3053d3f5e7eb92b700160f6a71cce3904663482899d13303f936860ec92da99e70e2cae64cf19b4233c467956dd87ea0fc469956dba26a0f42b6cc4a3298d5b5e0f88fa2adab420c21f4d7988fa15020afcd7902bd5b4e050825aa4c7188c93156d18c2e186c2cc56cf84260942b66c49f0a0904f609d813d1f995b2e2aa85990b4616948ef56c983d248ea965c3c9259644aaa6fd4df24b148de221843f076a0ffc91b56c78396034c8bd536b879e4daab62c3850eb55b0e2d18f330b915b060c79036ad7f004409756bd878a4962815c32320555aee29b818f03815ae616585caa65b24ec23e8914a06b40d499656b78bae5a32b5acb59078a2d32b59cb0b06922832b58c34f27315abe2868f2a81df02dc07756ad83a6089c10456ab83c6257a510c34f14415aa61a788b4ad4f01a448a56a584ce45f2b51c30922e55a868c6950d21955a7e1c189d4ad3b0184150409581922d3202bc0952c2e108c02b51f58a8a47d2b4dc09b2ba55a664f480c918f15a5e47381e512815a564ea80c713215a4e0648b80ad23250c0638b80ad1f004409b433f8c820cfa7adc5b11eb55a3631b838b06fe47b2b45d15d1ff6480ab44c5590b955a1e1e18906ab6318ecad842e385c60a82b42c2cf2be55a0e2d18fab064e187ab40c4d11e6559fe19b833b0356497c07f567d894a4bae28b92eb0a2154061be95009d7316cc201841b1d7159ee2e991faacf3174c2fb5677879212daaddc233046a56ec2b3567588224c92b39c46d08ca43626c2c1a91b0934060138029005a3402b38c2a91fa940feb248231207d59be251864301f213a2b36c51f25513d3e317851d1e9d4476251911cacd7537c92d5669804212da7b4cf4d092e3da2b33c38b05ea0d92900c49f240159962ee86331ea1598e18f9662ab7b0b14ade56638566082a82bc61520ad4c9e22b9326acc3063404f8684acbf0b141384601acbe1dbc2dd884f0c023ff2b2fc7bb0f1e17fc327565d84aa04e41b1837717e50fb622e83ec9cc35974112822f1cc1597672082291c71596e109824caba3147c77b87432ba21932b2cc6250eb542662f790990be1595e11f963882bf359c6d3815f1b5159565388a1b03ca280ab29c1df03c22df2b28c2cb0bdd341608781191a09593e0c5810d201159362c48218ac97197c16d503fa07e0b6ab24c2310069591e1c49348ac8b116c20b564387fe1442b20c053119d58fe17a8366ac7b06b40814cf1822a06cc6d08cf0ac730cb41d54d778092011c6bb425b83aa09d412d56379ab635548228d58a057062c81580eaac63012415282750da554660568042a6fb237c29088da937326ec28f89b8a3bf0b0410b51c588c60fba17bc2f7221f007c18947af800e00343d74fa588b2113429c4fa38aaa58c277dc5f725ce301a4f3c2e105352796008824a93bb177c291864c843b0b2410e49d781f204d24e6c49726fa12c24e2c62320421814a0949a9a3be19424cdc5d7153a480a44ec47b07820a262fb92290ac1049e09382891312)) (q (ReplayFast.packedGroup 6 0xd540e081bf060a14dc350804700fa0aa415b8d5b1ada08fcbab93fc8d4305cc3508ef70dda43c41ca82b7255141a60798d53031600b407880eb098a000c8ca8d6900fa06a415482b71ab635b40559068a50303cc6a9809f021e062c79f86b101e203ac0df84c5232a056c6b492d31ac6176c6b552518642074c11282b3040a425e35e86bb1e7e3fcc819c00301d5401619080f31aa6043c0c590051aae074c11282b3040a40cc35e8d511e7e03c426084c51ad206a484b500583b235ac348c243276d17ce3258d6c81e703cc6b5424d8af217ca079c24d1ac203cc3488d5c849b09346ab8243209d09361268f49a5ca35b2126d72f1e9235741248d5b063e40146a7824d1acd40167a48d5d033e0484b7980fe8d235cc46ab8d670d224b82079d72b1ada40146ab972f048e09246aa8d5b01e611841118d64a00b401481ec2431ad5401616382191ad616342c48d612e5635b27a4d00501e509360cb82a9049a339404c86bf022208d46ab903d0df6197c1ca82db06be09cc9958d5900923f9422285df1ada0b24331c5950be1093616780a9025a198c00a80431ad23d24043864b07d235b42c3859504993d26167864b1ada11ac84392e5011608441264691802a355411095dd0d761b5c35e8f3f0492356c18f82b32e5635b43488d59058a3d24043819d033e51f4baa8d509e930b1405495bd1aca088c0454691ae5635b405480151aaa09d416d80a126463592079c0a9034203cc6b0972b1ada0b2c04540f3815249446ac80151aaa5cbc1248d5b055a074c11081ff01e6081435c8ff904ba16cc9728d6d0b6e358c00b8f331e92129c2608f350af25bdc9638d4f0d223544b8684e5025a13ea802c45d25ca35b4b9a973b1ab503ce18c8d5706465d0a002c19700520c940028ff3200a1aec004820c800b000c00280f29a7701240eb8d3b2e2e4a02348c20d0d2249c2bb8cf231ad15dbe2488d64aedb062c0c6976b9a9e0cb46ae5769804e1ea438b8d4f031206346a88d5d065a46320eac1d5055a089c1034fbd9f7a00e2ba6c0ab19ca02bc6a980b31aca0234040818b021a5da46ab974d088e11246b18d610432087c8e282210632130401a8fbf2dd55d3604680ab19ca02bc6a997691aae04340c5808301025d346b08219043e088418c80350cd21a2c07884c107dd5d360578d5301563394086818b0092009c0598d65011a0fd48d384c5006e35a4334866b0e2e5d74158974d1ab95da60c582ad0d7d5d9e083810d01fa353abb2c2a504ea40fab9ec4c1098a5cf2bb1c68b2ebe0c6419697619a9e0444078575f9dea5d5e2c48d6aaeab49c46a756fb8d7e355a846c469211a359a982c4c1056a5bec00a93051aa95bee35e8f3f064603c293ec009040d46b600a96faa09f16348c783e8a01302ac0454db79b6e35a46b381231aa6063c7e797590632041c013808d201235741968d57045a00f433686b1209e1c5c0028204a09f063c046808300fe5d5c6b28537038140260c786f72eb203e418c8107004e023403f807524fa1c5c6ad82b3056e02cc6ab8d6d1aca1be429b8d630382121c35791ad209d01d602380751aa20e5480495ad86be519e0ad81509b6f519c6b381231f9e0fd41eb8d650166356c11a8db70755519e6b49759004e0234a3383f51aca468c0598d532b5a356c0c78d630096470c93e82a70e563572ad6d46707e60fd46af8d6508661222a33c0f92eb2073c6a9818f020e0234041807f0e92519c6b280b32eae58e46ab54678a6e30828d6c23300463552868c08d006d1bf601780af025e03e408380b31aca023404183e71ac241341fa90d0890f02cc6b280af1aa60234041807f1abe46b4ae983f70cd219c437f86fd25ce121c27e85370a5e35a26dbc319065a5d546ab8db7041549f60c682a90e2d1be61968d5d05920cac199975901ea041c18c8467011602346b381231aa60abc6ac85c524ea56b493e858f28cd0abe0c68049055e01f47e386f902b642141ca8d5106be054293ac5c524e95d7602482af1fe55d6e1f38d60aeb3111407c80f507ce358422a85351ad15d561968d5701ea041c09181251aa6339411680972ea95d5e15382ad1ab641746ac575588c20b2c18c808b0166356c15393032ea715e42f8574788c214d2b94c449088e35847998d62a0734b4c6a84831824640ea331c0171abe04b481c8d6101523c8c6b283f108920eb401680432076353c6b5972b250e090c6b68d5b1aae3cbcb9480a12c9a0c8c6ae833507b620c40cb8662a073134427c45dbae96176a394c1870316353c09290388bb7027c0d983b1005a111c02585db1ab65934394871b1fe606340c7818b031235746b48d4f2e8e3542ba8cd67024a40eaba3c4470bea35b479791910b66102c27e81852789176e94385db03165d12395c32d1aad176e3958d69002e46b404f83b1005a111c025974707ba1c1438387191fe6101c15185b30bb635b4ba7c46d0bdd5d1e23883ff002e10f48d682490af2005451e8d55044a36946ab5733835a03fa395c017235a027c2238537090e1cac3839617098a353c6b38125250d1ca6223809f005a012cb2697331ad2063c29b87170e525d1aba6d09d1ad95cce22382cf07621c1c1ee8579036617d46b6909d0755593615182a70556355c6b682432c99088e11181d3054e112401680a108da119c6b48d630096) (ReplayFast.packedGroup 6 0x1eac6b680171abe00546aa86911aae074c7e28d6120ca0af4b7c4fc58be635a48d687011ace1b04092870d1a9e1314b7a47ab857e4042382d75d1ab1162e1588d5c8a17026c01680f3002e354c6af818f07e23fba158c09b0746354c0c78fc520d1097e15d824105d209cc2e98f6107a611948028d63209a1c147fc87190432162c8158d59056216dc3d287ab04be0d7c1c781411aba35442859682a05711946b1904d0e1a19c41fa809b052240ac6aa50058af2401496c8d56a07b090410c502b846600e2802c0310af635b423682bf011517ce0568f22841316346b541a181e6354c6a7818b260900c634a8d650062111c6b1844b1ad208246b096811acd00c634a8d65013606846a985f31aba06ac6a7810f035e35a429b81a7232a00c48158d568be740141048d61010e17cc6a78d6709ae0f9a2f9c0311aae1a546b2809b056608246b08005098259820d0c6951aca026c0188d57030e03cc0cf81a119ca353c9cf8d5c8137026c04f85f2a00b15e410494151ac108260188d570412353c0d58d5d05661a546b2819f1aa6027c8028ce507ea1124823857b207a35b2823c22d24fd40f604380852ea540160188d5700561a546b282091a9e067c6a9809f089206946a88047030e06ac6ae82b31fe61aec3838d67024a401418c80170202357c26087a387e2427a104c6951aca11240188d570056061c3d18d53013e08242628d69035e06a46ae8d51232a0acc19280471fe61b6435d8107021a3394802c0311aae01fc00a80431aaa08849774209a00a357434a8d650f46354c224809f234e33940188d57002a355411283230411401634a8d650f46354c224809f234e339400a86a11aa91e8e34a8d65089200c46ab80f3033a068c0d08ce51aa235a46ae809b098a1e8a7a4c4551ac211647a44eb7852242ba018c0311d6e354c079819f2e62339275bc03127fa06cc75b8ce5047e043c6a781ab07553ade08c8031a7fa00c48024695810e01fc2484031806219ee04e80990be7354c0798ce480635cec34580310dae19acb9b8ce50cf617cc6b0467b81e60b3c75b83aa8be74ff4a3e85f30b2a35b433d86948be7021410f4031859e51f49fe8031207a17cc6b0972f1aaa094c2c68ef51ab20a9482345f3a07a5cec34593fd00623adc6ae82a905b65cbc67282cf2e761bdca3e93fd030e355412996bb04ea0c846ac8d4f1dea06b42c485f31ad13ade0c381ab034e06bc6a791951d6e35a2b9dc6692e6e339481ed03d27f95cde9fe8d6b048208f46ad8d5501325922a3ed3fd28fa5cbe11e8d6aa8fb4ff46aa947d20095bc61208d6aa8fb5bc467283190062061c04c80350cd21bdc345947d2d763572a3ec1a10356069c6a9947d1a9d5aee04c82a9207e0e5413982752d755bc69fe80f3047e3782b5dcd5906be4caa9fed3fd2de23394b5d80f500fe010ab78d3fd033e354c08c93fd033e354c04b8031010a00d433686b1042e4ff40cf8d53035a35a4018818701f603d4458852103814ff69fe96f0ae1b163410c56f1ae1a353cb788d66ae1b354c0d08d5d034635a4ba185f2ade35bc4ba18d6cade33394b8b810d00625c3404b81872de200d400191d4ade35cec0138031030e025cb868feb1f62354415b81a71ab9598604383e680630884b3093fd00615986083966119ca00546aa822f2e6e35aab30d72f04424ff4672811100614ff63488d6aa553115c6b64031810a33946b5803123964aa2018cd6b0b1235b401886959a9e06ac0d693fc806335ac2c48d6d0b1a358422b8ce52d7600c46b481a32cc2354a018cd61098a35b42bc8187063203c434a870d2de20f8c018800700161b6415b839f1ab95d0e042975704315cee08c8d53033e5cc60888d4eae5f353c0cf972b8232354ab8bc45708b2114c6b08d692d02358ab78c4c507c119eeb7881a11aa619ec086903d19c95c3e334868b21555bc66ae970f1aa6068cb78570f836635ac12083aa8cf740f40d78d6908b2069c6a89195030e021467280970cf60aac802570d86325aee0428216acc33394b3092a89fb74adc7ed8049000e35641f1857923ad59866b58ce5012e021493c91cb1ac215e42c48d6d08ae56f686980231abd51f67da8d50a7fb5bc46ae53b785220ba2971c1b325fa0eaa33dc0470cf54b861588d6d054a356cbab974ca5a706ac0824691802a1a42954c2331aa94a06057906aa0d3026c9405053844211c41218241047a16246728d891aaa414c6b083f52e4e19b43589069010e5bb42368d531ad24a0608c96baa0d30b242f850538b12421a802cd6b0482356a7a0c23f2e011bae3508d5d0412355c16385791ad6090c10c420981e6354c08782090af215ec6b68d6b0bb6358c7a080ab1ab60a9c37592f69e83119c165808b034e354482992f91ab108260e982090dd74a0435e467f8d4235740798d53021e062c1108225045e35ac6ab8d5b002e0b1cb8e8d5f2e1e0c641d682190af20cbc6b2867f1ad213147a080f0865f3d8419783270c3e005c6af83ad058e5c3c0798d530bb60fc46b183dd0e123cfc97146a181e6354c087818b005a0c848028d650892027c9288d570d4208841178d6b1ab6005c15d8d5f075a0fc410c85790b120f746b687090e1a0adc79f90332cc11a8601680f31aa6062c0878449013e49446ab8321250241a43498fd90df61bac357975d06b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3554098832f1ac2413c6ab8323056a425c97b432f834235942858d4f07a60cbc33f872888b306846b280f31aa600c47e2872b1ac2176c6b141a18d223d246b6850b1a9e03cc6a980ad021e17cc6b48459002a35540c58029006219ecb2686af0342090c6ab832325ee494435d8d5d2e363fca0d0cf491ada142c6a780f31aa6043c789904f03411abeb26867b1e9235b42858d4f01e6354c08785f31ad211640c58d61098a005c95b8d5f2dea0eb46ab83e3048615e47ed83190435142e37584c10a16359400a8f491aaa35b46b3812509ae4a1ca8c80171ac2356c1218d5f2e72355a0e0c67b0381142e37580f31aa6142c0c78d6909c235842ed97071ac5142e37586af0a16164a357c6eb01e6354c6b185db0d435bdc6b0450b8d42356c37580310e5635b4b7b844b002e357c3578d6107e217742f0884b0a151cae23387aa8dd700c4b7e80fe8d231a446ad46a18d5e593416780f31aa6026c01886a11ac21bac083908d038235a4355844b0f363ccc0828d6323861cac1d5479b81e6354c08381c10d56593416780f90f361c5c0158d570756090c7d5479b8092011c6ac8d51202e0eaa375c0312dee03fa350c6a12e411abe0798d530a6e5d446b446a1889200b4b2680f3013600c41f883ad1ace049400a80ff01fa3554260831907b61c2c3838fb91fe608bc97b87f32cae355a197c79b024a353c19787072e02112400b80152e3a357c6aa831907e20eb433f86eb07b90cbe3cd81251a9e3d040798d530bb6358c016803120ca1abc6ad9009002a5c748c78d550af21a841978d5c8d5f1abc0798d53024a353c0c58107089200b404d82ab2e923fcc0df8537008e056c81c8d688f374a1cb8042239ac2355c3cd8d5504465cb23cdc2a7005a026c22285f51ada119c2368d631ad2012cb91879b0e2e19a401c97148f37063c0cc8d531a9e03cc37f8ce50f36585a111c2a7059e119c6b1846d1ad25c8c025809b088a00c41118ce52dda3fc4971c18f1aa547160cc819b2ed5462e8c58d66a0cb026c16382c1059235746ac8d6d032e012481942af8232025c18c802700624b8c6ad82bb055e4194b418d6d1aca1124223844b1ace35846b18d690b2a13448e256af846635ac6aa858923a55a0e0598031088a4152971c2cf2c8d436e1af90da8ef7356c11a81192eda0c6433d80312c8e35741968d4f006a19a41cb868b0ef603aa96cd0c51ad14b0e040903da07a35aa942d7651ab1434ebb681c0834306846ab509f8aae15d27a4d0851ab635ac230847100624c8c8d180ad1aa6339484f8d571ace434c6a78f49250a063c6b484d32e8d4a1618c82350232174c66092df206e19b43748355070647ea7a4cd5b1aa633946ab90d31a9e0a9c11a8027023219ec01890c5020a35a426084d71e92063c6b092850e9215e41f985af0b4e357c8cac56d0495434e1918784a13f02042c485f082130424672508588c23fbe059849090630cb4b7c46ff8062130437f80fe8f4b357c245c43309151bfe0918d668d370aec10b832d1a9e044434d8d61043215e401897571ada41948698097213d1a6e15d970d1ad514be1509188828f0ec4229870307ba15ec6ab85792c2e130401686ff0096051c6ac87a50b6e13f429792d91ab5198e0ac8d508a5f4034018867b04ba1c5c6aa819b239635a4044852e828f0ec4229870307ba15ec6ab85792c2e1304016804b1fde475c6ad82210cf61c5cbb48d53032e066c6a788311ad101ce0188073057e1a3a039cd5319ca356cb418d572d5e357403983191aa633949618079088a00c429a85330cc6130427e91951aa25bac34686930d361bec32f8147210a0d7c6ac826b04e608d483b407399ca0434039807b25c635ac6aa8589207e3bd4ba04663888a4b746b1844f0cc63582b57cd5319ca5a0c6ab84452d5e4b746b1844f1ac2165484456af8062111429a84c1021a01cc8ca87931e7e19b411a8034ad0701cc03c807b0d7d4b0e16482cb1aae4b0c6ae5661822200f2b0dc46d2191584623296aea8fb5c946a953fd8af65c643d750e183321afa3d7d0e10f5e0f8a9cfc46d0a694c161168d56a5df35748cc8d58a5a30c8c6ab51c19ad246b62688d66a34f586c6b5516f8b220fa278bcf171ad142be1168ce4a13f0e8c6a9441d8a2610722cbc0310a6916462c885970c3d164eb7f8d688b1f163c2c9472b805200ac3958d4ea0cb113422b8d651ec341946b0477b821a062c8ca9467206d002e0cb866b0052026cbae8d590cd21c0c001800b0e2e0acc1548d571ab63d84672877b2de2475a3bdc5790b2a1dec6b04f61847e5d5c8eb44cd832e00a404d810d099a19a433587030d1603ac001800b206635b48b78d6108921decbae857923ae3562266c09b006e0fd46b08d6b1ace3d842c684cd07d540ce22682b71fe540ae0158049013608b418f8fb30d764704bae8d69031a065c6a98d4f106320c46b34eb785723ada808c22b2c213fbe2bc857b1aae09048eb4fc588d600c43d5c2bf20111ca66ab81d31ac21c0435e86c11f723cfc38687ab0e5235a426297448e53355c6b081d30e021af479f86bb08ae0ad4083802b01e6354c2f98d650136359c09287291a9e3fcc19190328f57115c15a857b005603cc6a983e3000e002c3d58d690be6359404d86830e52359a3d5c10725a25d12348c0b30492010c2f98d690062) (q (ReplayFast.packedGroup 6 0xe46ab81a11aca089c04d82a701e63394115867b0062042411184c1020a03fc18c81072605089e2bd81d48447089c22784551ac6088c6b442278342359404d80391aae0a9c33d93fd03a9088e0d08d6508be03cc672822307e61e92111c1a11aca026c01c8d57054e03cc672822b0cf64c9c0eacf491ad9042604d80391aae03cc08441a187a6026c01c8d5701e6339411580312e26088c6b681a1263635620d0c0391aae03cc672809b04560a9c224867b07ea49fc2bc97131ada0f4c11181a11aba0b2c0ea8227215a353a113c199213a35a20eac0391aae012422480f319ca0fd404d82a7045619ec7f841a18072355c0eb81a083a703fc6a741a181e633941fa809b0072355c153822b034208147e786692021068601c831f1aad00e60d082c91ada026c01c9734828f462c6b440399ad600e46b0858d0a6100e60d082c11ab201241638d5d059235b4151809b0cf603cc672802708ae00e40a38d632c8a3c542d9970b00461a0c6aa86c904b9051e0d082c11ab20b246b685b70072026c33d82cf03a6008cb1b403983420b246b682c71aba0b046ac82a3013619ec0798ce51abe0fcc11381d51ac6051c33482350071089e33d80f319ca088411e80391aaa19bc13a964a83ab075410d80f319ca357c1f981a1059235b422b82c11ab201241638d5d0546026c1578d53046a19ec0798ce51fe24714b858f1683ab06841648d6d08ae0b04044809b0cf603cc67285790b0a08440ea8d630916357c1d683f303a641820eacd6d1ab20b3c0798ce507fe16dc2e881d314920fcc6af80231aaa0a6413a8a0083a703cc11a8ce4834300c40d08d651fba358c0ea81d31ac107560d08d650062418a0e9c1a11aca5dc40d08d65013600c47a48d671ada074c8e2818f0332354c6a7812301f9074e15583b1089e012c33d80f319ca009c0188ff30e0e074c3d083e31a9e20c4b9e41d3855619ec02580f319ca009c342871d0baa122420f8406834335ac04d81a10b125cb20d0c21901360b3cb8090531ad9026e6ad8d6b03a6026c6ab82bb0b1a40f204dc0f319ca08b412f8d651ab603cc6728031013635540d08d5903aa022c15f82bd1ada3574226902a83ab0ab4024825f1aca356c0e980f319ca009c22284692056162c6b441a183420ad46ad409b84be35946ad81d3044e03cc67280310135068612f8d651ab6074c1138d6b01e633940188221048a09046aa8d570137026c3348fcf03aa49ec6ac8d6d08d6416204dc0f319ca026c0189041020e04440d08d6684bf356c78c81d383a612440e9803104be41646ac425f84be358c6b08d6503a600c42ed90551aad176e11380f319ca41343858fb9045a3fda12fcd6503a600c482a8d571ac2089c12f8d6d0bb658546ac45db889203cc67283f501360ab4823432f8d7649b215ac2b9276d097e0798ce5056a08b40798ce501365c420f3c0f3215d074e1138d61065e02240e982e901e633941d48d53074a08cc1168d5d1aaa355c14892fd055e35620e9c2271ac203cc67281d31aca026c1fa81e708ce358c826870d0ce200f41d4972a83cf35840798ce503a635940f38d6308ca35a422c83a90cda354c358906883cf11146b0822701e633940e98d6507ea026c94e86551ada1c046ab8d6b07fe097c23741d3844e0cbc22280891ad600c47a4868f08b635b41748d691ac609cc0f38d5703a6355475b8d590b6e1dda0f3c1e70cd21c0c80e87a11062353a0e9d27b0d66074a0f3c3b101e633940f383e30e123cfc80e8319238a20c4bb041e781e633942628d4f0dfe4b7c6a941d384e6074c0f385c58aba16c2197c0891ad603cc6728031044209141208d551aae0cbc6b6927b0d823f3c386866925be354c22c8d650d1e116c6b48d630f42472437f8d4e88b30fd4b93432f81e633940188f4908da35946b4809b23420fd4b9e8319065d089e22c82271ac111662bc84590a62359222cc0f319ca11646ab85790136142c234846b1ad235b415a83eb1ace135c8708d4e8a1715e41f4422788b2355c11382df0a1635940798ce51ad609146aa822107ea4014b938d690cd219b47e786b12bba41a4a3e41a18342353a223d7671aa5089e22c8d570af2089c85182e91ada02242bd82b187d23582113c4591aae0b742858d6504e615e46b580f319ca16ac2ae82b11ac215ec1fa8d6d044e35541488f210bd2119c83d4227844e074cb9381e70d6a19ba158c57908b2355c2858d6500623cd40458469056211ac6b642b19ad2358c223804b01e6339401382b505625be2285c0311e9235b42bd8f6088b315e46b582410576474c8eb829f05d10cbe7de96ac849b041c07e424985563fca0e0d0db02a103ce0798d6a8343135c07f40f381e6354c2858d4f0052062c0d08d65013609341248243048e356c6ab8d55021e593419192f70d7a3ee479f86b101d6070400184770d05093622c8d6d049a4b946b0424d81e6354c2858d4f021e142c6a780f31aa606846b2824d098a35a426084591ada176c6b184670b2d09360798d530a16353c0d08d6501360cbc6ad964d0892062c126974b1fad09361978d5b2c9a142c6a781a11aca11240798d530316026c95b84591ada176c6b184670092001c6ac83e3058a17141264459865e356c0d09734865f03cc6a981a11aca026c2858d4f031600a405584591ada113400a8043021e) (ReplayFast.packedGroup 6 0x2cc0578d651aa60fdc08691d5006d01d601c80471aa2000c18c80071a9e065c00280f319ca00c403a91a31aa60434075902d0d26056c37d81c080eb0c640038d4f01e6339403a868b022203aa03ac0f319ca19a411a81a080730c640038d4f032e001404680f319ca009c38b8ff30d563f6401c80071a9e065c002808d01e6339401380311aca468c0598d531ab63ed486b8d512b5a401a01cc0071a9e065c0798ce500723f946ad4071a34e358201cc005011a03cc6728027000e353c0cb8ff31fb20c6401880af2586354c109810d1f6a13346a882fb28ce3f1a004c0390e2e3fcc36c86690d76002401b820d07ea15e41584039800a02cc6b280071a9e02340798ce5000603ac0118f3f1abe19b4ae9400d800e07fc19a4007800a03cc6728007015e354c08c80391aae03cc672822d0072355c0068fcf00e20c647d98d59000a001c04082e504d600e46ab80710632003437b8005000e02bc6a9835f072e35740c6960c807300e40388319001a1bdc0028007015e354c961832d06565db46ae807506be0e5415b8d6d0b1e16242678dda80eb03cc6728005000e02bc6a98071065a35741578d5905ca534a038c07100ea355a038c03101fa001400380af007203cc038800d0e06001400380af1aa602cc6b28039098202340798ce507ea11248e3961707c235b46b1857925f235641568749031e4b6203ac03101fa00140408217000a03cc6728007258615e40598d65015e00e42608221234201c609b84d71ac100360028007015e354c0598d65007202340798ce5006219a40068d571ace135c6b083f500e24074bb38221007901c60028007016635940578d530072359c2698d690a6e00346ab86ab011a03cc672811921a5003633480f319ca08b40028007015e354c0598d65007202340798ce51ace135c6b083f5023200f2003c0390d42356c0388d57054e03cc672822b0072130403a86690e063f3c003809b044e081c00683de813700e426080750cd21c0c0038d5b00e2355c15380f319ca00141158fcf0062359405a844907b6003410283192e09001e03a86691ab601c46ab82a7007213040798ce507ea35946b3822709a6001c6b440759ab601c46ab80390982164c15380f319ca08ac002845500ea063c04d4075800a02340798ce50f5e089c22c8d6480e3356c002808d01e6339411a80751ac201c433480350232026e6a98459234501c603a8d611ab601c46b5803101fa0cb46ae82a9065600e432184c1013615e42c280070c3e13746b4409b81e6339401880fd046a0cb46ae82a9000a02340408027239635546b3903b1ad211548e29631238635646b1864b24ea35b203ac03100e203f41958039000a020c26f916e80e300e4002808101f201c46b08209043d01c601c80f9020e356c002808d010203cc67280710cd259246aa972f042d01c6381803901f2356c26080711ad201d415582a51ada5d7c6ac4075800a02040038579043d001e22a8703000a02340798ce5004e0f841f183f5000e468c971871680e300e42608005010203cc86291a32e46087c224857907c100e6002808d01e63394018810501fe041c01c8d6100e2356c11a80350cd236dc00280830b2d01c601c8d610062041407f9759020e0c64002808d01e633940598d6507ea01d46ae832d1aae08b401e86691f9e01c40028083010215ecba98d6c80eb00140578d530166359401c8d610062041407f9759020e0c6404680f319ca009c0c680751aae0acc85a8d55013615e42bd8d6d1ad609140738d5f090e574c6b1866b25f21c12073c56d0b55026e002808d01e6339415990b52b7a355203ac005015e354c0c680391ac203cc67280b31aca0fd4018810501fe041c18c808d004e4b0c2bc86fd1ac6434437c86690cd635b437b8075206500e6002808307cd001604d80e71ac200146b281090072039cbad403981ce3584b7b80e71ac200e46a78199238100e601c8d59000a359404d803103a6022c162972c83a7026c0738d61000a3594084c46b2e5900e60028d650212039c6b0809b0072355c15380f319ca08ac33d92bb0af2421cb9641a187ee5c9a002cf4901ce358422e850b000905060c58d52800b00146b18d6d01ce358422e803103a606848cc8d590b6e00e46ab81d70212026c15380f319ca08ac7fb86b91ff21c64130835f091a107c20484fd0282198a0e9c0051ac6012c0738d6108ba042404d80391aae0a9c0798ce5045619ec01882232576074c977422381ce358422e850a83a7042404d80391aae0a9c0798ce5045619ec01380310f5a0c641928fb1049a353a0d0cd5d08ba00c40cb819b1a9e35a42708534800b039c6b08f350af235b40d08d5d01ce35847998109013619ec01c8d57054e130400296f31a9d06860738d6108ba042404d80391aae19ec01891991ab23c4c79a85791a76359c26b96811a9e06646b441099ace11140848d6908965dba084d7171ada039c6b084d12e1246da073c03101ce01e40848223098203fcbac810481cf00c46b3825f01ce0c640d08d4f020a03f4269812325c635a20d0c0e700724b42073c25f034235940798ce5013619ec01c8d57054e08ac1138f491ada49fc1f98d5f0546039caec8d6308b6122a073c1070062130407381d2854700e46ab81a11aca089c0798ce5013608ac153820b1f9e19a433d803484bf))) (q (ReplayFast.packedGroup 6 0x2a6a073c63f09e2190431f809b162250e4abc80bd0c8218fc5dd8baf092e18a4907409b868a0d2c1a4809b11be284c0e5863f0c8218a430a80f116e203cc322879d0e2655e427884bd01ce0f245a240f38b4a18fc5ae80bd01a62d4424b80f282130df459140f38c52184c32287970e624f2c25940f1868a0d2c46f81cb16ba18a430a86450f2e1e74398871301e202f40698b51092e483a078cb5d2bca2d140738b5101d7125c1e284ae81cf12f40bf8b35076a463423d812f005e0ff204dc6290c2e0c4c8b080bd01be245c4598f9b126a483431f8921092e5a1c259407b835e14d203cc2670b9d01de20885ce80eb008c7c8407380ca0f2c22040718c4a3eda01ecc630c9900e630d8613066d00de0f68fa280630274124400d801a39f413e8e40801b0a0c13c8e3c801717a42f884670b9d001e20790d8800b002c18c80371aae001c6a78009000a00349708d5905ce477a006c0f3001a00240188004801703cc0068009000a002c018cd5b016a0aac0ea400b806e355c00480071a9e001400592e11ab1002e0058d5d0062001c6a780f319ca00346a9810d000a023401c8feb1aa1002e00280b31aca00c40038d4f01e633940068d53021a002403d8077011a0adc6b680350cd2002c9554039a37a3cdc8c44037801a002415982ad1aba356401b8d51030a46f201bc0071a9e0c8c002803101e633940068d53021a02347f5403181e63394982800901e633940188d5d05520adc6ad96af1ad900c6079803119c90036004800501e633940578d5b054e0aa46ab8d5d006e08c40068d54806f002400280af1ab60aa46ae82a51ab20aac6b682a71aae01dc0038d4f01e6339401b8d61007219a4bb184c1098a586c6b44039800a468c0798ce5015e356c01b8d6107ea001c6a7808d2cc100de00482a91aba0a946ac82ab1ada0a9c6ab8077000e353c002808d010603cc672859507de044426080352ec619a2004c0071a9e001404680f319ca002403c8037007201cc8d1403780ea356c0798ce5045600dc6ab4039801203cc03a8005016a00e46b18d53007a35840038d4f19ca01c46ab809b0cd21a2c7e78f331e6a13042bc927d0f2500e60038d4f01e6114c22880388137354c0038d4f01e633940868005011a00d2038c009007a3584002808100e2355493c8d6a80e3001c6a780f319ca043403a8d5b000a02349428071001200f46b082091de900de03a8d5b001203cc67280372e0501d60048079000e353c002808d01e633940598d6500e701ccb7d407180120c640388d5700ea112c6b4803d1ac246b4b944075800e353c00280f319ca35948d180b31aa61e146ad4071863200f46b08079000e353c002808d01e633940388d5500e635948d180b31aa6356c08696490cd21a2c07884c1205235aa039c03d1ac2112c2268d691ada16548c54071807a358400280710472084c0398d532346112c0a3407381e61dec6724071800a020401e8d61043216546b697171acd00f60038d4f000a03cc224845708aa35948d180399ada01cc6b44037800a020411082191ad649e42c492a91ac1003611080f319ca008c11a8d5f0d36356a004c0f319ca002401b8d57001a00c611082350466356c6aa80230d36357a006c0071a9e03cc6728111000e353c0068141001a00e43348703201a001c6a781991ad206446a88009006e355c01e80311ab600148d18071064e01d46b0809b1aaa039c2978d5881cf001412e85b30bea46446b6409b800a468c0798ce50046357c1fb83ad07b61304b80961b1ad901d60038d4f033235a40c88d512316136c2c84071800a00340038d4f0322354400480371aae00f40188d5b011a03cc67280711ab25d946aa972f1f5501c60e691bc801b002401e800d000900f60028049008e35646a891bd23120e9c79b403781e633940038d4f0222079c00480071a9e001404680f319ca009c66080371ab601c4334866d0cde00f4358865f1aa60b6c0c590070e2e0e14023920480e3079c002808d01e600d4672403d9f9e1a2c0038d4f000a03cc67281cd217e4254b8f4039800a001c6a7818b1aa6468c0cc8d69011a03cc672803d2e4642346b04037800e353c002808d01e633940578d5303161afa018c0071a9e00140578d530316003604680f319ca009c7d84009800e353c002808d010603cc67280271aba065c0188d5b016602bc6b28d53021a00346ab8325216a00246aa400d800e353c0798ce5000a00c46ad80af1aa604340068d5d011a00dc3d4803500065c3a01bc221203900c60068039000e353c6ae819701e633940138005011a3f8c0068d5d000e353c0798ce5000600dc6aa80231abe00e401886690d1604448554039800a02040798ce5044208ac10b8d568063001404680f319ca00c40d080352346111a01bcd5d01e633940038d4f022203cc6728003000e353c0cb8005011a0c8404d400d800e353c6ae8197000a02340798ce5063200346ab8039000600dc6af80231aaa01c46b291a30166354c6ad810d013501c60258d63000a008c6aa80471aa2000c18c80071a9e020c079847100ea356c05a80710cd21a2c93584c107ce358484596111ad101c600280832e7e01c204dc0eb1f7e592203ac0071a9e00140798ce5015e4b0c6a98213021a04bc11987be806f00e40018319000e353c0cb8005011a03cc67280751ab6) (q (ReplayFast.packedGroup 6 0x2cec5ba847d09821efc82d8771088e1c8c0b481b90d2e239425a84ef16ad1efe59d8b830c564ac23d7c41f094e507c28847ada4d25714150829b00c24c3a3d5c7091e991e4e28d862b0f251ea625293f48f4b04e428b47a1892a4dec130479b96ea11f4249428383460a0a3c9cb7526f22e0a3c2d5cb16f51dee31291108eef04fc4414505893247fc9d285048e930b7c90a472b8aaa44aa394c35311c91c5e1c287888e170bd48f34709a7a61582383c7050f1109361268ec48e0b2a341be83851652050c4c7470185c250da37fc67b1dea0dca37ec0c909691be623f8eec8dd7158c904868e8db3175c2ee8cbe8d9309bc135855901120fa2360c18f031a46ca35fd5470826515a35cc38500a63c0c14746b58c46189460b46b38ab209c2357c545274e4d5496046ab8bae2a7492c46a18b9e172416285f08d3748742fb41e78bba079a349c049201d1a462aa94c68d1f0bbc1bd830c8cff0ce47d4833a8cf70b1c10f467182d214ea337c51f1f2919ae1cb82fb225119a6253911e8cc71e043b695b0823b04741d5465f83ca1d8436d94f50ac519561e193e68c1f189c063860f0c4e031c858460f8c1e44420c5c25721e10436086818b206d18a6269963c8be714747f445db894a16ae20892ea8b2f0f340fc80670886053c14f905d054111ce23985230925164e84f801b248508762c4821c8b233e242c7c7b70dde1d1456c83668b170e141bf8ab28b0b1894443452f82a2055c0d48510884734bc2118d2c8a0f35bc6fe44e189c2141c528450b966e2cb41e28b2e8a0f293427083bf148913869798a4c89bf028c03544dd82420cd226dc4211fd1133600f801b0305122e12b9568890f073c7cb445b841e0e749af445987ae51d47c644578a3e4a5a228c5cf053e119c939444788f245149eb44099c7208b41128d18880f0534ad0929487df099c14f43e39a2214dc6a542a581b60a921f0c3c50ac10cde1e584bc85ef0bdc85942cb81b60c52160c60722210ab600f801502650a960fa9158847f3d5c19f423b95ee11f4566405788ca46e2006c00d1b1a360413a8d8680130cd402b82ad054a33dc00482bb047e0864320833905f60a8c0ab819d065900261568057054a33dc004833507560674151815302b20ce40ad817922fa190416091d7047608841658d751be637e4b388de88597042c6ed42a5854a13e2158c2b11b46045c68142b18216044467a42af9dc217d474f42a5855a44fc15282af05450ab602b8013055a05dc0eb80dd09f50ab6009805702a6055c0ce82fb0562075a02bc2ad001204e41ff833503fe0cdc0a98157010e067417d83ab227e0ce448f864100ae474c1709565216600641658021082a110c2389567124224dc1efc5dd0c210cde1568013066a056c0bb817b07560aec06e8021066e08643208339054601fc04391ab08290cde96e833504260cdcabb8f1e866f08841309141123e13d46a28eaf218e38c2196c01103090ab615682af05460ac2165c92d11ba24bc46481e520850abe043819d055e055c17d82b1a27e13e2157c261030a49cc25e84fa855b0a94004891f054a3b9c0d495ae854b0984321913f09ce0bec0d4815885470bec0ac4289851237940888d0e851304640878d0680130cd400482fb02b2055c03f8087033a0eac12084910b624d8c20a42839e8614d2130c6150c3a0ce2021c1d702ee33da004c04300124f1419a805704820eac0ce815280af475c8be81568013010c0ad8009227e0cd42d78221048208f412183ab02ee05e427c852d19ee247c6a28d9929f24672004c0430b4e056c0d294b702b21304321833d22fa0b048eb91cb0442090412183ab02ee07340bc93e901162224222855724be187c2ba84fb09ba137c1e6848904c24be40048d231b163a3c74980571d21002614182a900110a0e6c78ea71a523a8c02b8ea480130a0c6cc8d951b2600246c78ced033602841fa81170e910a0e7ea8e4b1a2a3924723805787ea015a130c2611d3a39546ce96711d6509861308d951d26392c1558fd484c317d46918e991b7e3a1c7478d890336045c15b8c7a8447066cb1440438c820ce40d2822302b2010c9e242238c820ce419b858524ba52da021d17d0c820ce40d294b7066e161492f85890982163410a82130af2053430f85b109ba088c1d581cd02f2010c045826126ae3d5a130c4fb0b92116c12f826104f33b7c753864b1db5098613c82830c963a8c1308e8685073b2c1308e9884f33a747678261846a468212fcd451a92192c694424d9a620fdc69b4249a7b25672111d17d0c820ea4111808305ca02cc4449363044f10542e4422385d20ad40318efd255d08362ac85570b4d0826461820914fa0d445624209918608241cb8a9306962b12104c8c31e7a07645628353069627e4549943d03e22b04a8d8abe840f06740e842058806460428341e78a8a0a220ebcd051a190756251967683a713bc89841c1870a014ca1d41a18baa17da0ccc60d0a860f2489584bd032f0764a514147893e2ee20a0c3b507fe577a079c25705ea0e2c1be836481e3185c30a80df097a0c541da95b481cf095c741409b8136190430b80e70c7e2eec18980df175e02f44e640e78c8218fc04d86290c2a2c44a1c81cb01ce034c5cc817f097a19148c683b50f2e1e7409787610e2600bc1fe847b174a0f24b638bcb253e) (ReplayFast.packedGroup 6 0x1994b4285f89fef4a94aef9105016650327f8c5a31e3e17227f5c5d322ad3f9e13394d500f13f961e7926709793f8e1e592429fb7007400c84bc9faf007400d909e9fab50746484fc58c3a32427decfbd06de44b27dfc46d20e93ef620880770b9a156484e4fb9a23e59d430c841100ee46f428a4fb7983a100461e4fb589de21327d8c3ff0ee13ea61a28b1a9f37513caa74f978e3a102a7c4d53b03093dbeaa5864499cf29c41a88a148847108c6734f6191ca1ee26f3cd090232379a7adc35100a91ed6088810f1a210eb61d687b49e930ea40974f41892e1dea79fc1f724253c663159112862b3c6418a4f398a3e141279bc25727e13cc635381749e5f125c90d470987861514384937e8893037c25e43db88920f6a796c4fd08293c6630e84bc9e2f037c25f4f0d876a456a6f8c321063e37c26b0cd611ccd3c0e9538619223d3bb61188d1e9d9f073499e4ecb8042512a75ac995068a25fa752d4e515120e144c54ea38c3e0dc413547f38c7a1fca74fc37d06fe25e2748c6df062d1a7634e8d432c0a3b1a747c5212225167e30d86170b3e567cb684e498b92173c162826a81b33dbc30e80d91c9212f2743c3ff1de534e61e087e08d3b1a74b6e8d389cfb11fc23e8bda9c93036471ec023062d28c65188349170938ee8c696be9c070f2496645d98bb211d42fb4d659aca17da6fed115180d37ee09f8c6c9be7142c5a983bf168d2d76aac8b5d16cd2a9e540837b154d37a6653851f19653276029800498eb327496b8c749bcb3b0476683f11db936de0238fe69adf17246b746018bae18026d1c6230c4a31f26d0c3c5247919ce6ca8dd30ce638aa6b8ccb3197a49346534d6fa68a0a72283cd6f0a0e35c42138e029b3b155c2c886a09b33007c01085749b1f01e423390fe9b170b3c6d04d8783da3e8c2ab93e29aef2ddc3478bfc9aeb0dfc1bd89909adb005c1294d6b89f253126b4c2670539359e0f4831696bb149c5ae4d65884216ea3aecf530eba447a6b1cf8d21d655a2660ccc11e5935861918dfa92cb0dec4b24d5f868a23620b1c1632cb135765508a8f0686233a6adc4130a2a145c79786190ba13566042807f05d1058605c81612135355e13396129aab185c30d859a9aa710fc00e84389aa315149294d4f8822436269dc3e70b4534deb3b8619225534c62e98a9a9a5b147ca394d298b5e43f2687c6231e71343623f8b3c9a0f31ec3cb4d0588fa17f2681c0d703a533d62a1878a880b147c2024ce584aa5a22660d1cf256516462f390d8880b04fc2c8408f875e101201ac08f006931ee39891fe98a33144b4a80c501862d62628c91d114203244734c2780ce0f2c8d54c1facb21d4c31283bf08f216142a0816724792dfe2538b7f0a21305e7be90151777146ca134bb9827240525d2c1390a3640548178f7c970709049a2829896ff129c8af90cb09c92dee77a821f0592584a39cc73906192dd626990cb22bd2db61a2805496c7186c30b93452cbe166a5abd36113124d841bf8b22898f127c29384c696970e2c80c4b3b87163df2594c49f0c5e1474263874124152b6630d85c895ab11fc23d8c50953b18aca6f4a9b8c6a51da546c3812625113e22792a08f4711243d14a518526554a526c4ef2cdd28662339614931f0894aee4937808a35da497c1a502b124863128e3a8177129caa34029805202ea48bc63515a9239631390a6910f189caed484b87064402418c3451e1920a660f8521184d209e7998f13087d1eb6310862716dd1eae071802122b51e6e0e383aa8d9309ac364808929ba0fa23c9c36f294114362868f308f0b1854980424d9a62093475a47298a8a1eaa281c3c52185136e3d3949b0e96136c2814707a6e64082382c5391f3a140a324d41f2205165e16784710bf9111e2448cdc870f1484ae6405596762e0c5ba805516c6148431a8f9880ab165c5c1862122321e5c02a87050eb501565c18793088e263c02a91190f2e19245b684a7289a49a41c3876100d2571491682a1266a4d140ec81f903d63d6c5bd85430ac5192631593c316e90e1e5c1862b16ea44643ca8ef713ba1e7c3ac8793088e263c413882906be050c8d8827316da147cb3685390a76178424286c122aa0e1c341459797062dfc7c6879f0eb21e5477b85970c92286233ec38b279119265bf8b83088e263c02a8b750f2617749e4966d07122db42539269289a19243a483aa8c932dd40d988308b2f4e3c5c18b7516fe3e343ca8ef70f261774b368b6d24ae1ca202acb4b17062dd423e8447104e20a431091190f2e1e743cf87990e4219943ac85390a82146c0c787070a3e148c1398b6d2a9e17f486685e1013a0ffc33e90e90cea0152223c15b109617745bf863f088e2d2c4438b6d094e49a4472879b22be2e0c32486210c8a1e5c3cc87610e2e2a343c2932f029e1eb4ae281d90b2e2dec2b185430c3e220e1b894108f0b220c3c2488796ea147c3cdd34316e9111e42585dd16fe2dd444388e5088e2db428f879b170523963c98b82910f45545c1484b970618ac322879d0cca212a441c55526d9212e5ba93a10bed20c69d085408d27146c88943658d260d9238ac4790e291fce290838b20011efe28f95cc8e2b494c1e087148f5f177434d44478c7e056c99784a70f5e13b4271857909fa2cec22383c1077e2dec5ab855509de4bb4a6d94ae888f)))) (q (q (ReplayFast.packedGroup 6 0x175caa74ac3876a28f623e923e937b099cb0790a9147924265cd862b00860d141a4834b166e291448482f92b82458455f89bd147f0e148104a3d8bca179c8509169011528c659c960f00a926fe2e985dd0bae2e74b078b9e8b1f0dfc1c595970a3e04fc2c7440586fe10124d1c3852b9520a61be95ca8857457c253842b21991396414851f0a4e3082215c4fb295e1392078c0690301010e02180f1187a2e845f48623085627041bf8315185e245e35a87908857010c0788be908562e841c58917167a0d0c48780d31ee2072c612817f186e406409c87b70dde405235ac38b1dee1bb47be851b0d6a58fa48bc04311fb037c71e94948e0b147c80046b582724bb2215cba106fa0dec5628b3d01b2037c4878d67068e292a18ac13f147d09fe12b95f881e34554078827f201a2c6c1c189a284ff03c418a804301b209fc1bf909686db0b844f293e884ff010c06c8315069623f2078c315008603c413f837b07160bd433e8fa723664ddc88c8b390ba6146c02a87970f2a5a243778ef704aa0db459a81392b2e4bb4599427f81e23ea418a40f180860c54845842b06fa0e2c06f867d22323e9c9bb87970f2a174c3b08ef701e21c1413f8abb18561ad4616470581be565c55e8c33186a1ad6b4485591ace477c805442b80860c5484580df223210ac3cb8be10ec209fe25284bd076a09fa215c0df22321e543cf873b0eb2036447e891717be128c25e8be30a3e14e41e58e7c862b010c5c2870506fa0dec5498b0701be0c541da8b9b22321e5c3b0827f8856159a021c04304fe2fa459e837b17420e2c35a89bf185e191c37990152cce04e412a86370d6a1d6c80087b70a36193c8ae85130ba6310c30c85ca937f0dec51e427fa2aa010c13f837b165e2cdc583862b0716140c33e8fa726ee26fc5968b390ba601546a78b32937f46cc28f8b3484ff40ac021c6b504fe010c4df8c3d17422fa460e86470de60e2c31b90152cce04e412a90010f221e9c28d8ef70e6e457c289915d184a186462180eb00ee30424dfd1550087010c4df8be906fe27024dfc0430e0a09fc518837f136a26f41c58637223219f428193771f4e46cc3cb8795137e174c28d86ef1dee2d2a518cbe517ba268c7ae838522322f6c55187970f3a1e7c4218759076a2f8c3858be70803175c802404384fe28c45f4837d158a2e841c58c3d183a010c0e580d12d920c5c0c2917b0b62292c14b801507a2100474682351a65010e5d08637187a243c27d90470086310c2eb915d200a1eea021c0690822490c9c980170d2a03f402194e6946309fc518837d22321e5c3778c1315862e4c55b82f5071619f49bb8fa718322e5c60d4ac3a2321e5c3b0837d10860ed460a838b2366146c7d385d322321e5c421862b0a061e5477b86ef06fa19f49bb8b4b181e2b0c81b8c3496973c0c1c582f5181a3024b448b4b04aa3014a13836c982b42fc549806924863fdc5cf4c13a2321e5c3778b9b157e0bd41c5867d26ee3e9c61c8c3b172f174cb44825506da018c06d93dc94632f945ee8b850c62446428187970f3e2f6c3b088430eb20ed45f1870b17ce57bc7fb8aa28e173d4c3ae90410c321184953427f84fe28c45d08be913820e2c1bf870a946328c48aa4a3f8f221bb480a4a3184fe1c14518838b06fe26e48d94a3184fe1c1431886450f2e1cc43cc86b517ba268c5f0871723fe2a8c05e8d6714611c165c2837f132909fe35a827f0e0a2e845f48c2f147b18dc1c590010a3e30da382d15504ff09fc5d08be9185e0e2c1be8ac5218630543db427f972e18c41a486450f2e1e543cf8ef70eb230a4382837d147a304c13f4a3d93f228fc4759493039603448bd8a3c972f2e6c88c8b970f2d430eacb8c36982b307424c8c3d0e621d1442191ff076a430c7db4c13972e0e2c382c74517ba2f84421949309320ed45ed8be30a3e1c1213fc37d182a304c55d884305c207a4882827e982b431cacb8c14a18f1cc48ff80bd1ace565c55e4b978e8a1cc45c98b85172e42fc421837d093247fc1da8a93218702f463f4c2997ca2e6c614838b2b2e30c2385c6b517422fa4617870b138142fe5c98f5d172142d62f285e70115118e2f2927708c64362832d06520222c6a857c3451671429e06981cb030a05fc008892f025d428ea418a7ca13b0ed405e913ca137079434750978696225a475c8eb06960d2445548eb91d60d4c50e5095868e2e82846c75f0e9e570a845c34b01b22422675c3b51e750c560fa831499d304440858cf8884f067c081442382925712210c5070222108c6758421084e33a27c4cf89030541d642684bf1d9600747c450699a8e0444707506586f60e045515055a0aa2422831c41123f9165e2cb92a4a0c30ffc86c505da82a03f269dc6191a7541660d39554a0ab0d4459b505387060e1453e504f814a01aa7fbd25924060ed40ec8ff6a09b52dc19c504789120f44819cc111f6e40cc61b5041882255047a946eb83ca1baa81ec1510a2940ee034917b254a577cb0f8182a073150c953503780d21e5c88387611086125430583b50a22158c952840d03b23fbc15043e18c160f82819c47d1d752f365e6902f86a20d144754bcd979a2c1a815cfa9170931fe03495df03060ffc63f50298ab255fa808c37d06f629f2807c7910f4e526c3a18759076a1c12806c37b2811401e034829ea00b) (q (ReplayFast.packedGroup 6 0x3ae632386f328c10f861f08eb89f9311f4aa78d79263217f47d282ab031e3f228e9c1f92595441e24b9106a28b47fc96b80bd2289472eb4e808aa17713bc85d51c98bae35ca8e3c1691af147161e094dea38707cc7d151c187164dda8dec4a528b24bb28dcc2552ccd46b695785769df7175c77d51ab83f63cf28d3c0332799463e01b81ed231d165e2cb9104952f2a5c8ff8a9898d3175c5769377292e31a42fb49d393a627aa8d1c47f034117562ea954ea34311fc62b518f85360a84826cef513c933062aa8cc0a07f189c7014b9d8c2e2e72263c635098d197e1c0865ea0570df48154da38c42368a194c32925a53ae63139624827b011c09e46c9a6561b22228c4510b9517fe27e8eb8858317fc1604f8b87125972490c3bf12411afe25386be9bc754f46f14b83813240fa5b1c63927052a460fd90c2935f169482643b9877215242b041e9a17e43440f4497789f6328a0f4c2f703d12256070831683d345540f489bf112923064bb838506fa26ba44ac8c1070a0df444a48c191822a441bf896291832d8c1bf834b11812d8e1a5888e92ef2ac41bf897683d33e2c1708d6703d22e0c5b1518bacd6181c90d51798b4a196a44ac99306962252761c6151a75274e4e4850313a50b8e03082e287e73b0c76883f31a952e0e00c80131706092a606d67d082e021c0a88c0c891b1184246516f8bae4dba8b0c0e120db07bc18b4c399d0641b473a45ef987217ba8abc37b06a223028a2c3b518fd32162eb9178955b11f4642497392e626ac1c28aac92e70df41bf8972a22b0d4447648f391e60d4458851118bf6440e1c49556a203127c2938776826b4e2c0d58134a17f07bc8df497da17e25841be897ca1d7019c22150e1817a209247bc34511ed436e4c683851515428e8518a78862b0dfc18a4c858bae54a22f7c4610bdd303e6428c0e834b06940bd812e9b0b053c5e885150c3a36125e8c14f0a2d2ece10f825094032574500805314a52ea630386310c5a2ecc5d494a717a12efe3168bbe935b26b44ba837f155d26b61c2837d1359435e86b894787060e044a350d792920e144f941a7834e0542869d0d306fa0dec53c50d395220e0458250d183de430a863c61d1945430e06d8316a00b4014592837d151143061e2923e8acb182c2b250bf870a0dfc53d50af8c3a1442851c381070a25ea5dfc62f0c622efa47bc35111ed425e03182a0937b146c4de508b827205ca826c5552ad9229e453834506962292453ca0506a2229a823c4a30a22145c2958150a083580c3db4a1d868a287281bc0e30009259e8298967070225fa285c3830a1540ae1c2838112f9402e008825296c707a47c5831116c6279a802c37b07022ab27fbc34f166d08668eb82189f53006ca9c41c38386061275ac555279d38ee09c818a9c070e0c3ad4d8b9ffa2a6a673cef71535326e03493a898772a2c1be8385164e050c4c64a3987020dec1c18aaf028625d250bc51b2c850aee50b837b1471086610c82bb053530e604090c0986b0d4c505432b865604ca619d191264530b610c8038973f0e7c5cf467f8c36184c33f4c2b81ae380a614c4ef03a930861c180c90ef5306e09c8c19870a05ba3d5c7ab10993056026829c982752dc19a48b7942e0d4445b4c0fa9ae326a606d2ed08ca59f2534cb71069e29a252fca5f069e2d7a604c1c50297052c9224c05894e514a5f1c26b0b9927de5f1838106f627da5f3c12f17cb005c25e491f923e0d445ae4be3940e0df44f9450180fe140211fc2fb072e51048be93c5047d2f865f0835319ce22d25f0d6a911c12f6e252861e979b57ac3db4b9f81ea0cd25cec61d065613b25ccc0ff06712e5e06b83cb097d2e4e29a81a90a2d2e4617d904d06e92e1614d801b05392ad603181849493036c0c24a31acd212e24dec3ff220526d617d8397278e51024d1c2e70755227e1a8889e9247248c1a88b5e921300fc097473983b202f4347450b892e032439c84b081bf037c4de90a31212142caf78b968a17037c5e689bd0a161c2c75a905322a91c2e0e580d31ee2061471d817e8a17037c4de862b0a163ad482990208a17037c5e689bd214624243158621039619143cb879d0e621d14332875b0a160e045188281165e2cd42fe88431e7211c41da8f531665142e31087970f3e1d8439887450eb61d642b38381076a142c5978b350e16082679c8b3281bf010c4de89090c56037c3228f79017a3cf40ec862b0c421e5c3cc87610ac6182c4d180d904121c5c84b8994934729244d1920f136929269078ab681bf18ac32280431ef63de406f8a491e7a0764484862b0f2e1d842b1860b24223de2524c90306962e4a518ca3107022cb47ae8b2e94632adc7ae8ab4937f0be457d49bd921218ac0218a49121218ac0218b8500862f6c2d989bd0c421e3c33289bf068a2cb459a847d2a9e52ac2e98a30937f26fc5c8954f173126f6484862b008626f4524ca49172e1004afe4a498c563e2c79e81d91e0e2e7c1a48a48972f2db45cf49bd921226f40214b858c8a2f6c3ce8b850cca2e5c5ce49bd937a2f6c75a8383160e0d245048bdf85c22f760f592da97b73e2c7bc80d511d526f631589bd17b62e745c28644973b42bc5ce4bdb9f163dec4754b9784ce1b1cb0785d30bca17e485082cf06e6220c1bb4b858f3a19943cb87610bba45cc6c585f89697) (ReplayFast.packedGroup 6 0x122423884331f0603fc0ad8d471c1e593c8348e33121e240c483890502fa441c88c443381be10cc6128c371742307424b8521252530ce2448f3308ba11044b9c05f092124e62d890d101cd249e06f890c92233dfc4a2490d891240ca480cec11dba0fdc6a348eb982211f461b48c191823c1c4b948c3920211f448348b59c120fdc70048b19c66043c70748af84d6173a454c251176619ec25d48958b12092a1fac3f51b2522367cb868489ef11fc23d891086533ccc8db9120843b477c10e9612846323ac52588eb121e23ac84a40e781ce2254011832901ce038411844bba42a0eaa194c0e70473036427c4231a91612ea073c0e7047258ea089c4e50a5a3b9a073c2310226039c19482392422094c84f85a6865308c408980e704720c4479e831704a6092c30b858d0b1200649f49028847307bc0894231822608c407382e105be08e4859921106223cf484f861b29a62234194821f0b4e093a194c2df05ce13dc02183290499223679993410ba108e608982311e5e088417f801b0472091427b8c331c1e39d4741832323d510ce06f890e86531a548428fdd21b108c685f8113a4fe044a0d3cd4b045a39da089c3290226069c85984f701ce43f41188f3d242230cc0218ec1115e0f0c45a43298226039c2d89211213d069e8df8113a52e044a005c00b0b95044e8f4811309e2039c0d383291e7e2434852855720f6584c79996db08ce10442198f2b257a139477340af815e55f2194d1e9034e13c40ec8d4718660ca411a822d1d3639d417b92fc865322ec454888d116a0dfc4e241a7822613c40e3801f1185044e2788eb11e5e075c8f48d471c660ca41d58e9b0712069c11a8e1b116622c4457811322c90ca617f91b505ee4bf4194822d1ce9246e34e8042921b4854135422b921a4a6468a822b1c7d243672f8eed1c6d242e68a8e4b07ea391a47cc8f91a3d230e7c188c291f339a41fb8e6a917302447e147b58f6a08a41168d228f6b347c11a8e5e89e713cc191831f1bf113ce6f78e64898b0b84a1540e781ce58ec00a80e683ef320c1df8c60826b1ed46f340e7826a3cbc07381f709e630cc707890d124e24e44a2862f08fe3e6476e84c51e263b320fbc1f72422039c79e90b310d622e209ad0bf026922e661c8cbd008627c464c8c8318060f0c24b837f23b107de09a81f1187207640738cbd1932320c90d8c42826b039c278813503ee22e2118cd471ca654d4118901d1d3507de0fb929c917330cc4a28927123622e424b862f0692483ca9388f883ef039c09a84f123d2242c0fb91ab118230cc4a29205124d242e27891e903b2039c09a890b18673cbc834490b928a243448d893f0c561f8a1d6cfad075504d68df83ad09e20bdc09a81c7003e230e0828132875b07d48df431d86fe4402073d27f01ce39e427b82ff11860eb411081e91e5e383c8348e3d09ee351c3108c33121600ec48289030c5a15347c6866d092e1e5c374878b063a0d52619cec11a8e4afc1fb83ed1db90eb673c8c3309ee230c95190b32422394c32d8ec1043617a41f58e752a6a3ba476692bf07594a8e0fd8c3381ce39e427b88c3186642cc06f921124f3351c7609279257d30ce619929785f2443a93cc3f71e263b72619c0e7118639e427b82f70046037c6a38ec1257e0fdc76e8c331f5a4944a0048c381ce30e493c81f1252e44ea44bc8972d8a230a93cd279253b0c5c01092aea42b020490a527981ce07ec61c4fada0061a547d68490a42b02140e84e79a37e005490a91be826b04d473c83aaa42b3ac427881c705ee04141564eb189e2007c09b4c398b4e07a42d840e7a53a039c18890b31e7a0c5c30d8c3909ee3cbc01080130ae6485261cc0e7237d0ca67078e75064630e2073d29d065213dc7978eb11e7e46ac93f826f20d2233c07388fe9d6300541948eb11e5e13dc94e90689e5f0bdc0804eb1a4f2243a194c1fb03de0ca2741cd47006a366a194d29d0652071c0e7801509e2351c7418e9b046a296c5328a4b1e5e29c2741c3a3056a43cc7588e8302a2386c9fc8f8b17d22fd47978bfe86530054194527b89e21b642f48ee8a4ef0a44a9f4329a53a49ec1d584f10652351c74d80bd046a296c525927714e149ee94e8da305ee4bf408382ff09e2351c73a8e79026a08b414890f324f630e2950c45d1fdd4a769518317004221ac9518317253a004c01090b3020213dc79e9215808649e40eb8f43242a4a8294ed0bf25394a8e0f7929ca5430f9c1265279a4f2247294ec5b123d20c5c94bc02110d53a2e11a8e8aa3d307ec2d84e799ab24e2a6fec22d1cf136266fe920286530c4c194812e86bb0d748f48d889c7b008471e528f88fe499a6c4cd89006a412400252879926149c65352858bae1a6a93fc01324fb005418b527b92be5adc51d527992523cbc4a05277878650c492d5275925232340dc89daa4e7095c56d526bab1e4e7a801c0892005499eacc85fca4a311a41f3521da21e0c4290dc3c32b4e4dfa90acf432779484e94781f72423008418b520d8c4a1e3c3b283c30ac2182c8ec520b88fe589a331c6632a9d48261e79562a00f4b2c1e4801b27f50ae68829007057209c2261d10500464a921d9c02d0766130c95142c185824082902c62f204147f606b92caa3cf15545d4c5a50add2e365d4902097132e245c68f5d170d47565858f5d1611))) (q (q (ReplayFast.packedGroup 6 0x343c57e48b5882a173a454c01907dd13de27b88c2912b304c1ba486b85563eea41cc60507591ebe2a2857e8dff11b435046c9a3fe12d41e28c548cb749a420886a08b5b5b4c2fc459f8a36174c781459b9e6a421c2e44595a2de310a2c5c5d712890fd61fa8cec8b074bb420a4573a95e18a4976453197fe095c57e44eba81a1102274c5dd1285139e641927317e513463c7858523b21d9492344bb8102020c2f8445d802204b40c24449912a094a21ec43d089231f222bc47f107111261df83c318b910f61e083c3189110ce5fa950915c9107677788ea87ef250cb17894087d332dc2908c96875b188ca09435da96a1dea189ccb90a423262188cb03070a27c2187cc8f00790bde135800a858f18cc3d7424fa8fe144a11cc413219d07ee4e8838515ad07de1d4818083df115c65341e987364bfa073cc631dd501be93f82f700dd03460fa90c280df0344548806e81a301bc0fb806f01ce072c06895432475039e17c86170c3a01bc07381e903de25dc0218e3d0892117424893bd014e29220fbc0db062507be0f785b083e30df475c41efa1a201ba0f4c8fd00dd05162eb93f080df0bdc03740d59d3e162c4d8406f828a364c03781e91e6a14c406a83171c7a006c21e41e980de07a40a28d9301ce0f940f883171ef20c4c30e861b1c7a07bc0fd81f5003616c4021823907ca10f448084fb09ae134409781c72c3a073c20e90b50d92172a0f8c14503d2364c0fb801f01ce0f9479e81f104734ef41d641f7803e094c2c6824a83d305146c992a103d20c5c7bc8e3d03de07ec2d8804312020c3c27d41e99b2605140f480d5803e039c188861d0c2e035411c41e9828a364c07383e51fde07a400f81f19e7a38f48d680d50b6207da0f4c14501ce0f9416f82e705c2022c00c8afb01ce26fc03796d7008605146c9861b1c7a09ac21e90bf09f624042c391970a562dfa0a2cd93028a01bc07381e90b5e07c4011801f03f607d47bc83130086187430b869d12ee08c40738fad049e0eac93493bc849f039c7d68f1d09d60eaa118c9051fdd07c66c980e7062e0c4430e81f083d3364c90e80e70c3a185c85f8976828b364c0a2910f1b2607a40a291e90b3d07a66c981ef028b039c31f823080df0bdc037411f858e08cc1168e3480df047c03782df028a07bc0f48e3d10d6169a11cc4fb239e0fa49f684e683e3185c0f841e9843e093a0a2c06f023e12240a2916103d207bc4df8317004245e406a81f79a3e010a0f4d16105be26fc1708489048a16942c192e5062e0f4402180d504d613ec2e581e9283e3bbc76f8ebb1cfe3b542db81f6828b01bc4df811f0912051411c96d707a2246a11cc0e70c7e0914118c317062218740f8c0d512ed05168b0806f823e01bc11881f1062e08e40a2831684734c1c0fd823883e3047c118806f003e07c211cc3d10b5907c62d7831103e2186c2b88dca846301bc08f80e70c7e08c418b831325fa186c21982390b36167c15f846b061e04cc9408136861f039c26b8f48847347a418b4231803e08e411880210cb508c6073863f023e0c4480e823900de035411842c79a26089468e42319e7a122427d80212426431c84f8019120a534c9728417046223e41638225045a3452163c9031dbe365473f8ed50b6e280211cc06f023e16c46e5801f03e34074204406f823e01bc070831703e205160fa814483e30384037831703f6348a0a2c90507d101be08f80d9203a039c2bc80e1062e0c4c69a859f03f63de424480431c7a44f426b88b519d213dc6eb8e6f00de350a08fc48905fe364c0a28221023e07c418b8f79062644ec6b381d90086186c1e885a700361a7412888a91e6a467c08385c904720d7436c8d4c84732e3431588c083e3122411c830f03e20f442d38bb304a20b1c37f83ab00863c9448042398496035425d411f828a364c8368489003e039c4df863f0622094c125861d0b4a08442c683d1008613a412683ab09f6047c11c84ec828b364c2b98317028a16bc10d8d2503f6372a0a2c57306263de418b8d9301ce10cc0fd861b091216c41e880431b96167c4808d2507ca135c26891df0b2a04bc2e5961d0036105c6e6814507ee08d474641459a6633e46858d3d19de05146a54dcd9d2e08d46a1443389f607ec2194dcb89120f44270811312063afa2b9c0d50ae513a6792908109d115ce0738d9309f60084219801f255e15ca25dc67b0976087a11cc1af0471364e07080e709463a4269ac31701ce128c2d8856d0979348e10d80230b5913ae27583130c3a185c80f44eba1023c9427543f587ea3652224c4491a3f13ec48044338b6210ca324c4d10c9111262518448920b022404182e88ae715cc32d8904998302e43564ca3870a014c14746a593da329c5ff86a518f922d645a8d08886712241e8843298733cd4843912098671054350493988aa112c69a49279b9e37346e545ad8b5a122434e80df02262e8447595b9188124362ac96d888df0f9423749078b5e15c2482c6190c26330482e8ca2920711fc23d8a4e8867240449343a1998215d2089c0df1495039e07380db24fa044a11cd0b31e7a0e82089c113047213c2089ce3d022505f61a58353143d044e0898a9101cd044e0738f17127205f448082f70086037c48692a502863d4c089417d81ce1a540be8f8703964e2a0bec0e71e2e24e461992bf0d2a) (ReplayFast.packedGroup 6 0x43f403780a10b5e190484f83b50aae02d43f682fb072e187cb168495049102d6050909f045613ec01081cb016908ae05081fb21fa155c03785af0a1e302484f8017004202d40e690b52c264cac11589f722a902d658b909e8143427c2ab90fd03f601bc0108fd71a52190424480b50a1e0284a6c82e9074a534c03f961302a2174c2c49057234a144a05ac5570fda0beca20861f1dfe054a050c6410aae427c87e850f014213c427d84a72c6605447248513002e5a0405a9029039e42d2050d0fd0aae143c84f85b307ce005c05a921504d6584c6bf85892dde1ed46df8dd31b5e36ec0509044816b37841d580b51eb242d4b0943e7a1fa155c2878641213e58cc51381cf002e42d409985c9205203e420983e6944f427c00b81368a1f190417d839728824c2c30f85890a1e1722457c6432b2244fa3f6c5570b5e359c2f285e7082a22ba0fdca2700de30ec3f781fb0fda2ac2513c06f18761fbc0fd909f076a26cc5f6834f143e18ac10e86448fdb0d3c0fd8a27145a38dc50f41fb80de0d140fd8c3b06920d2c318815b0c8a1e743cf86650eb21fb43f7c2e1231d1fb65098a0b0fda1fbc7e44e3d80c64fa2558cab100a930ee0fd8c3b028601bc71e8e469cbf27dc3ad4e3d987601bc0fd8143068a18c481086450f3a19947324c3b956e01bc61d862b1c7a391e86991549c7b01bc0fd8c3b213e0ed45f686450f2e1cc48aa8e47060e0e0454b4bed97da446261dcab7187601bc1a283490c62427c1da86451cbe3e8c5bd8dee987701bc0fd83450c62427c1da86451c8e314a5f6cb09043a2c42558cb091c6e2c4251cc05514720dec5f64aa5879e38f251cc43108fa53aa2eacc3b06f60e04a4f8a39156217545524c3b80aa042451f85d51875399602a8109169628fa629c7970e62548c10e8c529cbf282c10e8a129bdf3e8c2ab909f05ee0b7c6f74e47a13e05347654e3f876a45e271ec0dd2bd1373e602938504721afcae2826505352b56558837b204128fe53f837d163928865a88b45166a0efca91410982122a1a10ec79d0cca1e5c3908dce83f701bc0fd8ad5147e0874160ca211615087651f81fb00de08744a58a0507060324160421d843a28fc03781fb069e015458489b31c6f18ac32291a9169528fe0fd806f0c620d241a28949043a28fc02a87ef0fda19143ce87950cca3bdc6344a3f8c6228fa4a9c951129e0efc4a94e358f3e1d643cb8731238e12d270dc79f0eb21e5c3988721096a05a40b58de7168a55d42a04de792d610c210ed09f15aa07ec0378de7043a0d3c4dc894a843b01bc0fd8ad5213e43f46f3821d140a2c24588847d0912005c08f4de7876a18c41a28349141a252450589b308fa19143cb879f0e421cc43ac8431096a059c6bc4c75950a0e144c34993930658ac58f496387060dec4c9445587060e044b143b388aa0eca629cb3f25ae2d0a58dd00d1635311600e80192bd12b560fd89bb879e46b24dcc38322a926ceb589581142525c61a48b0892d711ecaba8b349217379cb0941fb83f64fa4380803705c2413244bc3892125223e2cd89888ffb1ff41c1838112d51ff6540838513050a1e14389808ff71fec1c18381111d1fee45e838511211be64b883811311166e1c286f887eb01541c187fa83f707ec037859b22320fd43cb828722a1166e110806f22321e74332859b024e45545a587fba9f601522cdc79722a21e5477b879d0cca0e141c187fd0ff6166a37cc383150d166e634805487eb508c4c04287870a0e0c53f41fb956e43f42d286f903f644645bd909f076a1e5c03791510e420084244855721fa16942cd8fd70c4208e435083ff002e26e41fa8897050e26ca1fac24b05be0b9c1d493b301150a1e31084fb112e0fd4485828712d126e6ad1877120a626ea0fdd09f076a01bc31591190f2e1e7439087310cca40840fd92e915aa414c4dc41fb8ba617748908c7503f60ffc96b877118a52b562fb8f6f15aa11fc6224ab7879e427a44bc7970e621e6438b83832dde12d454046f9a13e0f3c01084f10df2005c55b46f9a1fa169484f83cf22321e5c278806f0042155c2cd83b51fae040437c80170912188467b889712160fd414391549c0305441274df9802e04ca622d2d7188937be00b824a9bcf3d64a6983aa8df31e7438987970e625bbc25a86f895af104495380790d4211b4043903c88a3099c2284ad3a06a00d24aac01d07dd254e4aa92d712a52ade09b8133033e041237ccad3159e2adc37c8ad69b9f1dc4aa78dcd87fe174c8904dcb803a56aa6c9cc4900a62b6a6b3d613224209ac04484149a9b276c5fa858f178134f64998403122934d6277913c9a67257c52a80531405348e2ac96c29a3f3174653840319793476207808a946f13c42d78e9a946b42349014a33946a28dc7ae8a329a2b11fcac44bf19a8e46746cd4beb92b2254c7ae895094e7477cb444a6f84aa0ffc83d4a6397e23d745f54a598f3e1d646bc4a538c4247da394ca5914de294c5398a63078a1ca2676c6190b9118ee1bf89968c7318ec5e0863917ad18ee31d863d192d33a68a4900698272b940298c4e97673e6c6bc4b8d98f20f1462d4afb88fe17ca548c5d713d5292656d920d15f92806af08788937f11ec8d04977887a3eda48dc62320bd23f617b8089186523ae10782f69187324c8b88c7c8a6314c465e48c19606)) (q (ReplayFast.packedGroup 6 0x28c4768b7111c22d1c4c581b914b24462476c8ed22aa01bc6b388ef8c5644646fc879d2d4a100402a48ed9abe01bc0518919068a0d444778f5d11d9357e03791551abe0b8405189190c5619146fc87970f3a4b6c3b0866500aa2ac459290269bf3188432287971326524c6224def8ba6348a6f1d0b50b95359e6b387fc9b6f5ccc16b4daf8026369600b88249b430e0c1a2894a945328a4a47497192e2282a6ceca83070a26126bfc9ab2665359e7ae82869abf1fec1a58351214523be6af88ee914f4d2c4538353269d0426a4f81089acb3dc4a78467f8aaa19fa6adc625218135263128da08eef0dfc3bb45ff883e17fa0d2c179034934ee7de8fb8832306446db4d29811236721c3c635070d33de0418d5a88b318bc22c4c9f8b36049a629c89106fe234a56ec7970f3a2b74622c9812c562c724a6c38306f6253261fca7f1eba2a0261dc06307dd22a6133895511522094619861b282e4492619c0791b1e10521f0c76107c126ae1c1837b135530b61d283a905ba30cc14985cb2d1230b2619c0dd0309108e1338fe706ee578c233842297db475c2d48e60962f1d8402a92590a8e1dcc58b4b25ad7a2d2c5a84b178bae359256ac3ff21d12aee1df91a693d7278c5a589ea956b4b6c5924aa395722a8c0a38aba954b354451b4a399226271ca8e8c4c946f538c23c83c1193e147c290842920b60fe2516c4a5181205341274a2785aa34121f0c3c507c127fe3fe924912cd27e650a838113fd270e233940a936f020c8c88d3a935b2d8c02a497d80c639ea4b2c0cf162d254e6b995a3115f174cb054889a2b6209406b84f88a1f36949af44a9a70e0152124c0d303965a3ca904133894a04ca0fdc4a51c01028e05181fb1112092211fc0dd1f1107ee05182cf014201bc12482e1235a0ed40fd95ab009a08fa237c1cb0ba908fe8aa91190f2e1c845768a3883f708fc0fd80a10146092424482fb072e51040a48a952b8a106c28785550c824ad4254930b115e1624237450f85c208642d780390ae1092611f80a101460b3c037915502862bb4315805507022b5211fc50f047e09242aa936a849308fc28785550aea028c00e829f002e0b7413981fb0c82028418c802104e20bec1cb944111fa13ec1d48249172249749e248fd87521752444c2e113751fb617d8397111219cc309925e8ce70bec1cb917d1eae2252287c0a3014207ec11f82e105ba143c2d7829f2dbe15c413886132a1908fe037823f08b9175609b96e5025d08fe05180a103f654fc8be40a3847e425c0fd80a3065646b41e780a3255a028c050823f03f601bc0a1826f065617540e5801d09f635fc8aa89f706a60d3c45e45d5803a3bf226ec0cf030908fe0518555047e0a8400e8574847f07ec051806f0142155411f845da2aa0cfe4be902b07062592195c5a52cb508fe32082fb072e45f4a20823f1eae4974b50833e81470cac55280a286671864886432b81460cac62282a0865707ec050833300de0caa199c39711120ccc32184dc87cf128c277864301f25692126c4a31461028e05190970142028c03781430c4244643cb879d0cca17543ad42078a52022a095c12b08b906761a88a08814702840fd820709e20f9c139829b05420044244850f049617a49a2839728820eac00e80a3033a07441f58107049a30fc74e8eb31a9239541548b828a1f00748d643e7840e02840fd806f07ce0cac26ec2fb072e45f47ab889502a7054c12543e7840e13c405081fb066612242d78a370aee394c76e801d04de08bc4818d7f13f10cce1cb88890c26241a103c0a103f6081c199829b05424d14008824b1b9646b2199c1fb014201bc103832ba2aa2d5c4d6906508fe3c4213cc0f91bf1081e17d83972882481c15091290756028c1034241849608aeb1c812e82a713741d541339bc6093a050cab7213e02840fd8fa30aae43f409981531866021c11582e1048223f400e82fb072e0cf40e58efc845702840998e3d213e02847d181fb0266155c0a9815b091208841da806f11fa00741cb962d09f64464629835109ee3a4c7538d952ce2392a0a9ce3d152a3e8c2ab88eb1bdd04ce84f80a11f460ed487e81fb00de00840a98133002e0904170855729b2088417b82fb072e497444a833509e218ac09b92810c8a104c3ce87952242199477b85d30456049c54d89c31ae626da115c64520421ff41c18e1a82a73e8c84f81530aae30cc47e8087015d04ce84f80a10266054e00e93e88267427c00b80a103f6427c2ab8fa302a613c40378021076a092c10781330c560bdca2094b719ee1fec810413382660cac199861f0c56125432287970e6212bc3fe902082a7497417d801d27d2005c475824a816b45f4a2091d7278a0cd2057c1532881028684f80a1016a02bc1d480211569057e0e28de0816b07ec87e806f0142427c00b83b50aae00844aa80af003a0a7c05a815707524e5c0af81372b3a44643cb8c530e620d3c4a940b585ca007401085af04e60ed405a822b09e213ec07c8f488457536424485af063208ac1f38f431e3641ac67b833509ee162413c43e78492432cace91190f3e1cdc257849525d6144c20981ad011509262448cf109ee19cc70340b5873e02d48cc422ba9b204dc09981c7250202d685a84130b9102be84f801d0541028684f8557014202d4a6c80af05d2029477e40b583f6) (ReplayFast.packedGroup 6 0x45545ab8c530fb318ac06f8f991a062d7222ac25b0c4644648aa84550f2a1e643ec89b30fc23bdc1a78b0f12f61c5c28f966d14f24e9c2e9960f162911568aa845517be1f62478c8f1161d058e8e089e280db01b403791190f2e1d14398825b0c560b044d9902113260d241a2894902c628424c9c7450e621f841a78b0f12f6058e8ff816323c51f866d08a0480db1f8403789c9068a01548e0806c8fc3096c3f0806f044244643cb87950e8a3bdc5ef9155115a327c3fe849912a2186cb0047e180de188c2ae91190f2e26941a289932492010a349c13f23c5096e12d806f0fc21a4c4b889ab068a01541af89e293571f8412d89c912e3129488f89711e46029c7f1425b8d260d7c12d89ab00de27aa4ffc229208527ae4f189d393a601524f1d1190f3a19943cb87730c563c1c2eb8aed2bf217dc11796d293a70d144e942c185820d14b5949d3a80a015212dc69306be26ac4e4834500db01bc02a82210c56446478387970f3a1e543b986651dee43b4af78aed2bf231a4036825a939301bc315862322321154810879d080201544cfc383133d26ae3f0869300de265e476862b223240844ff879688ab01bc315911920421e5c22a897b2d8a29e2349c06f13560d141a486930c564e244a4837f20411a4e037899713560d143498055138f4464200879c8d271f844cb89ab068a0d2c170841100de18ac2cf902107122d5c62983ab0f3606cc349903c935701bc4d2c7d922a9265e037845c930354dc02a459f9f4e167c8d9497187963d4a4b7c067054125a61bf86b492c7591c889495d8ba643624acc5d32c1d255e5999249169d2546b3688af246923b620880791fce186469d48ad98ea0e0c63a838112dd1f664b187d88fc315743f0487d8a424c623f0c06f0fc221f41a2811303b2265c3f1c38313891f8643e8b090696235c3188113168a076459687e31f321f8459f8521076a42ec5a0487d8226076443e80de91371c9c3bf895291333d745aa487d8c5634e23f3c3ff24691bd66839118850f0f14259417d8ba65a22093c0531519044e0518127022605f48598be122aa3a943e78d7f2d4a0e5c17d9129050e0d3c5a38055155a2d7a143ca15070625620bec1270146044c0378a288227049c8aa8113216605f43f3887d069e0d4c14388d713020dfc58e839705f65a9489480550dea2d0243eca0b070625420bec113216645540be834f06a622b4476887d22fa5a9444d487d822645540be90b3069e0d4c45688ed08fa255c1bf8899164e21f43bf87810f0e1d8439087110eb228dc58d4957a2aa044c859817d069e0d4c45688ed08fa22644c6887d0efe1e043c387610e421c443ac8a3712fd21f623e8b4b2a9e341499785d3059e08bc11a90d9054221f40088d12913318aca5585dd1131244e4c1837f163d23b61a790b316ae45f4b52825500aa57e42eb8773146a1dfc11785f8915b0cfc44787fb072e0bec23e91291b3a227e290849282fb044c8599155024e028c0be90d71eba227c1c1894d060a2fac454847d1336257244fd0b321ae05f44a48a0d06fe281c8be88a91137095402a95f90c774f845a5417d94260e0c4ab4113a2aa049c051811302fa1f7c79e889b069218ec5c3489b91360364456411380de044a44dcbeb06fe28ca089d155024e3d74089834f06925acc4bd837f070a2c1453c88a9156122663b687808227049c7ae91550146368450289492d6618c41bf8385140e27cc4548055238a044a40cc34f11a91f9e5a2834f149d1db62a287630eda4f548b947df92e20d3c1a28a1e8fb70d4448947d9960a0dfc4bd47d583ca0eb23e8d4392ad50f861a29114824f049c03780a322aa0f845a38383138d1f3e4f1838316e10f86093806f0146455475282e104e60f8411091190f3a1e543328ef70f9e208c4c5882118d20dfc55a80548f9f26ac1c188a913d50ebe5a295ed1bcd049e8aa83e1044244643ce87950cca3bdc1d7837b07060e0409387cf0fa21f6c3ec89a518d222a44e447d187060e043e7837b04421f5488c879f0eb21e5477b879d0cca1e5c390862b169643bc4ee8d791a0a553c3f387d08fab0b8488c879f0eb21e5477b879d0cca1e5c390862b04424b6c87789dd1af23414aa787d50fa31b0443547cfa2321e7c3ac87951dee1e74332862b04421f3c3e8896913ba3f246bc8d052a9e06f4360950a875f44643ca8ef70f3a19943cb915507c201bc1108621075e0a1c40c881b188a09cc63488a900a90ebe88c879f0eb21e5477b879d0cca1e5c390862b22aa01bc11086210fbe09cc1708b170b664b6c9f48b5715ba01346bc93191a0a11f44ee85e121d210c404e851f05b60ebc20587190da91f7e88c879f0eb21e7438987970e421d840378221193e2a944b343e187c201bc05187df22aa0e0c75289ab138e0b8496d9119235227aa3efc3e100de028c5b88b4713162d4c88c91551be638d23eec54312a50f8644d8899020e01bc110889f05c245541bd8383024e09cc051862b22321e743ca86651dee0f844d287db0fb24b6c63489d287c31e7c3ac879d0cca1e5c1f087df0fba3f2244fd15507060e043fe8f5d12d1226e315806f044244648aa8df90f2e1e743ca8d670ec21dcc3328ef704e60b8496d8055164a43b440c8c689133028c476889922aa0e0c44f489991da45541c1835111323d7444d48ed80de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19143ce86650bf217745c3834f14c229ac5aa8a46970f2d845b98b3916ab14849474b4991e62c964b7811292b70aec8aa48f391e6072c7d448f391e218ac0ec951b11e6256c4e2494d869e25324adc34f0706256a478c5c505c207ac01f82528ce31cc4311878911e219c2012c1eb00492c5e10c935e8347447427783e7034600544eb4a63888611042078fee847f018c11f4025807e00922e2ca630b89140e88c87970e621d84ace862b0a062c948108305162d2cfe1cb8b90964b567481085630c1612c41838b17986a235a477c1d90aba2714477834f07062faa558c1eb0225121e22d80f909de293424383e501152ab603481eb27d12a5ea48949d149d298e2ae8a370b4d293e1d596e905ad28de1098a2183d60db2505c6410ab259fc30e8a3093d742d469149e5a6ee4cba4e8c1eb00ce4fa24e4c01f0ba9271e0f582e29327044c0ec89c5138e4cba4c7c4a501ae0cda012c06701ae0f2c01242238566088a4c0d3c9113322645a449578c5619143ca8ef70f2e1d8431190210daa0c14531901917f523de29f8b5491e30c14478467196e62d845aa898d0a4219c48b848f38c8a1e5c3b091732b963c1c4c6837f00aa5a9459348f18e621d848b985632b96182c1c1830709622742421d4510a7d20ce01095e4901301949ba47d1804245ea37fc6ff0b911f1e8978619140d1e8e037810287c312bc25a830b248d0b0603493e9155a54e2081c2c107c2040c16088a705c21f440368069220a076431586451e0e1e5c3ca89810ec21d1477b85630ace150c30583b512a2490c3d142c1820601b416085c780c65482160c2c1020601b40e582730b8e0b841d583890f8e18ac2e3822100da056c88c8fa70f2e1e743cf85df0e4219943ac88090a0600045a84809a2321e5c2ae8b3f2492037a3e3c2c1020e0d143e388091eba2eba404c06d02b63d7431588330f93252432247c7868a2e8c3e3830722a90b06081806d03961574b63825b0582282c1e180de8f8f18ac88c9021241e1e5c182860b22d9096e034818105c228dc52741038206096c1f0c7d100da056c2ae91190f2e1e743cf87610e421c4c332875907c2202455280de87c30d441a283e10f921f1c7e4480991ae0d2c584425b80da1c2c12d47938f1253dc1d6425b901201b408185c70396096c3c983ab059e0b7c17386bf223245543cb879d0e62210c33285fd2aea28823c9c1030f2601b40e5838911e2040c88c91550f2e1e5477b884323aa1cc4510959712ad096e03680cf04b523c6067929490870c1c54b480980da040c0a1879390121f841a289928b8f0b047ae87de84b7072c558817e8207096c3e885c70c56040c03686450f3e1d643c981b310b21e8c4f5906313911e8e47883452add1e4e0818ab500d9171e592825b80da08460e58a14820701b42e38793020627ac50389c8820701b42e381cb0f2607140e683a90366188c1088103098214fc12d857d8ab2287a081c52d123e3be4081421180da171c0e58793038a073488c83a90f2e1d8431183a704220ed42d0825b216a436421b80211f11084645381b30c460224299808b0206130429f825b04224ef4221801b13c914fe88c879d0cca1da43cb87610c5615148b985a129564f242ee857f0afa263c7f687a2820744643cf8759020613d448f8eaf25d23a6470685f5064214fc47940898112103c5c38be28f2701b42e381cb1649171e03688f70b8e0ed43118a0b162e44643cb87610ac216842a18b4104b6210c3c983ab248a0b9c0a48a1e968344643ce86650b3e4a9c1c485d3153b48ac1d54843a2321e5c3b085610c16150c2b387951dee1d14398806d153a0c244d59523105225444218ad0953b1d14398806d152e12cc4d588291501282ea1782c091ef171c1da8b17153a26022e3c06d1682188c58b88a70c5619143ce866511ee1e4c2e383ab248a0b3c17381490bf2174c505479387120e6c7d3859f2792174c12d8559143e172c3c98f5e91ef01b45c483ab17be579212dc8f704b52f7e167862b0c8a1e7433285fd08e2532a5c4c06d16820e247ac8b89017a57925c4c62b0c463e9c322859f2792174c3cb85cb152e156412d4b87881e2d3e230843884b72c545b58b5504b62dca519c5d7146644625a0cb17164b44644c085d714652c7660292690e912c5e50a806c952f1cc41a2865f152d2ad606e95e495634634ab94aad839a071403482e127d248b4132808b081e008caef4423884635a252cc02127f5293e17083aa946f405c9164a338f2e1d8492c83b50f3a19943b98c071f3a17da50fd0b51415285606795e48b8f019477e861b06e601942e384409417172c2e496211a39281e20892a72cea05346c28fbe93d71864208911f225a05e4b6a49c9882239224d5cb23163e3ce459049a5a15242824c9c6230aba2e2436ac37b0eb5000698c8d791a0a43bc5a5954f0a3e149404e82ab05b61b4c36a80010e321ec420590e892931e7c3ac879d0cca1e5c39090ef1f911f86ae58c3f147e20a47ae8b1e8fb32c8c5528b1c88ab0cfcae5431b836601340b8425b8a3e18ac7b5849922324ba48d983ff0f2e174c18d8cf50b91058e1c4962e80db01bc036825b068a058c02a425b939201b6037806d04b6157422a87e1068a45544a48bdf114e1f644d949498c56223c456851f1f32037a3f0c25b08aa0d141a5806d0aba) (q (ReplayFast.packedGroup 6 0x1d643ca8ef70f2e1dcc3b0879901ea1174a4882fb0ce245cc56381d9022645544cb83f488ab24c4065428b81ea340c05591190f2e0a2c2318b5d08aa455497494910bba436a231d1190f2e1d141108463072e510409c93c504c20c9c8aa8383193e22b4818896c88c7446422a8796851744643cb877301ea340c055828b08ba45f412a94bb022625c41d7d5f900a90a2e25291190f2a3bdc3cb80f5064e11741af949113c604c44b88187a976044a098caff15ea514457140cb8c461e4a055c0cb039603d409891190f2e1d843988745075e455423180ab150a2a0479c8a86815703d488c87970ec21cc48aa84630e8a1b2c2ae81fd0396056c083837d13560e5c8be866b02860eac12a826916ba14b40c382cf05d202ac0f09225051602cc68b904b1c99118e1a783810a0627ea1d7d1190f2e04c406581cb01ea2a548aa89f7069e12a45408355a4924192098c0cb0396548423190a7072e45f452883aa81970ebc06580cf01f2072c237812b0261032e88c87970e8a1cc43b081cb075e088408380f522aa032c0c383550a062d742828a848a070c14183924a86ab2b3c4958aa715a2127c0c9c2fb1951061e29691190f2e1d14398862b0396041c18c916b10520d545ae86e325d246cc37b82b7072a061c3608193222638544d58b6716a20a8c83840cba2aa44643ca873b0c56056c07a8319152a04242548aa70a060d5454186e5139a148434384a10195140e1bd8307139a2aa2254d155021244643ca8ef70f2e45ac41495ef10861f8459380550ab22d021d7c0f52232157423183af042254847b881cb214e1224008835f29220bec4b284a915450ebe23191190f3e1d643cb87212a4201347b88221020e0c648b5882906aa2d7437192e923661bdc15b83950d8214ec10883ae89530fac2d3869c88c7072c069840592ca2092193c7610cbe530494f42af8ec2197c94f80bd076a4b2489841b18f8e050a0b5c5d700a903d603781b105c203d419382af0b8a0b3c0b586410a062bb488c806909521e7423186652b8a17f40e284710fa2110a193c0f503620b84157862b059e0c9c57684a8864f0b841678c2d0ba657ec2fc42af83620b8407a82af2b3a0b3c8aa911915da1e5c25492490a1d0abe2e280f503620b84172816b064e0abc0898405146612a2202c64108c6309a157c4a3059e190400f829115da12a4a5d8337055d0c9e2e280f503620b84167816b0c824464576879d095219942ac85f90ba643647998598836303d420281b1064e140c882922d146612a400f8265004640ea193c405064e116484b432781ea17146b58326880b03d420281b12b3a44648aa87970f3a492420084a90a1f5a944a68b1a836317140d8816a880b10145928459894652e2202c0f50b8a05ac3208b3f064e12940fd96e11bc10c9e48f852d057713e477341b1acb60054b67416b81ea06c416782e102d6177457441b181ea0aec0d8855d05362fb40b585dd0a8a14fc97484590a42290a15dc1b10542171480541b181ea07ac0d8422b87560e746f0808b16b658e4193833724be00842ad9577081e1ecc8a041b183b2546c0b5c8b706a60d3c47140f581ea018c0abc1cb09b904761d2909681eb0aec2e280f501f20474089866b12de055c894935f02d606c4ae283e52da211b45ce41b1838e1a540978011002e110a0b5c0210032298cad54157822625bc33580f90c820e241cf83a32b8a0f942318157025e0044ad5415781f257fc8a1878500324d1414f413381f25b9c4eb411d91e20aec07a811d01f2076400f815705ca0a4400a917d025e04cc0e390b52d11055e47885c5057603d408e801f03b21904b198157039e05ac894935f05f62e1410a827108c658620b5c641072e0e74202813282af00542ea4133938a253458d932f2316244a08ec11d02260f2c85d411d89de03e415640f5820e1714139862301ea0474089841f09e2394c0338d9b0266351c0098ddb061244643cb879f0eb605ac4c2897f13064e6c4c4413384662b4a08ec8f101ea041c2e2827311de107c2788023023a005414b8d4724f247846cd411d83b23a6c00a8d4724f208d44a787e3141103d615d86410b8a04740898133074a03d4ae2846301ae019c1e5882527f503d607a81c704c2035c5f34133972e58cc150829b00c2143c3208397073a46642318270823b0aec32085c5023a04cc148829722fa263c1d283a90a5a055c0d895c508c60f2c9fd41338b8a0aec08e8b970c8258cc2878397073a04cc0e786c70d66035c9e780150455143e1d581290246098419b41338b8a0aec0ec81331389047615d86410b8a0474148917d2976264c157c55908c622d208ec8f10b8a12240ec82bb0c4658cc08e89c50a1e073c28083ab072e05444a68b5725da446456e9559055d143eb198133075604a409182610dbd04ce3208389072e0e7420289e4823b58cc47885c5023a0e5c099852d1dce45544a68b5c823b0ab408e8023097d1016231808a857723c415d88f3080a425c1d2850e880b23cc15d84c111e2044c58b8389072e0e7c4b795c524d21ca41a7853f16e62634593840516d51ca629f895a857723cc5238957059e23c453081cb142a18ac322879d0cca17e42ee855d15da455415d834f11310aee39496a50575255e530962d220a0e241cb8957130129868e885c7148f23c45a482cf0c56) (ReplayFast.packedGroup 6 0x188c2c2830909a102661d683090ef5009e23f928d249256dc38787530efe3e941fe85410bfa009c04c818f2a1509e6311878f0f121d9434b85a119024f9c5c0424192ee107475d419397d2061e23f899a81cf169c77040d5842601bc3e1824a819b01bc1da845c806b035c01a80ab020e088418c835b0dc63f3c2ad855d019a0b84012963304420c64244841d0b8a15e41099491090e05448de852d18c639b474a82a704150336055855d006a041c110831906b61b9438c855b00de033420f81d301aa169c2f486d907d63b4c07384fd104a113c1da914b07ea064a06ac1d3292203544c78c630c46084c0e9833720ae061c1c486090c6a10ca01ac279004a02ac2ae827903a6041c110831906b61ba4336855b00de09042d385eb0a5a318c6ef84a91cae00d401f8d4a806b00d400d8d9e8bd7129488f84110a023c8c6a9424183a6190410994910fc22e7c69180d518c6179485a8749039e01044d182410dea1ca213cc55b019a0b84055810704420c641ad86e90cda1574244841d04f2169c2628e970bd600546a1427985c258ccb52810704420c641ad86e90cda1904109848703f6318c4f5852d1baa023402090491a8103362ad84890156157420e80cd0d0e09e42d38c630a5a3b82343c10704420c641ad86e31f9e15e41099491173e0f9c631852d1cda598c7d98ea91eb23a02066c0ab083a12242ae810704420c641ad86e50d0e12ac0378fb50fc2169c3d98dd71b8a0c1c06647e1842652445cf81fa8b8b17a424485a70b89039e29680e68fb3188c79d91f506122e023e1c1d92b52032c02a47c1a23e4a9c03b912d0a0206a498e44a983b20c242548a8e88bb343c2ae845d11811bde311878f0eca45cc0658b80828f064c37b814684f313bc13c8d348def188c3c78765032645cc37b8acd07822b123d9c8250f270ed40c9472983b2188c25e8839030d064e311819323ea2c0237bc1e50abe2d349298b3c8deb188c3c7876507120ed42b08605200119c6252824e8b8b1b6420e8ee48ab7548400d80d3039605fca908011034a02ac083822106320d6c37286871ee2056c255855d003a3594444953d0a5a318ca4885a71cae377c18480cc8a7f2ff45bb82ef06cd12a6296855d18c6169c72b81e516ee2e0459e835588fe599219fd11f08221bfa0c9c6232a1e47d45c041878c3a519480d414798820f0462f40f5883a21d2055c06f015603d40a384a908aa1acc1a98671223245543ca833f1dee524442190da828f02ac07a85c506aa061c5b385992232455408482fb2922051c29f8b72830f061c2e28355015603d40c9911922aa1e5c3cf87310eb21bd41be86f705f6156c28796012b39156e0c385c506aa03d4055819322321e5c398879f0eb2455437a837d0dee51041cb813902861e5477b87452922156c26088f723c6210c5b546f595021bd454246f7963e2c8437ad1ff0dbf045442c419391b2237436091190932147c0c943558b8a2a5488c8797030e03d41aa8a81249229f21aad1190f2e45541be8355163d1b0645e88d306fa45522e2c187015603d41a885c522d6231c4649155060e1bd22e2c0ab01ea2a548b5915722a90c9e0f283268517427406541878516061c05580f5095211541a986710d66171454289610c56147c0dc91128d67223c8aa4671a1ae45522e2c28b01ea02ac254911922aa1e5419f83851dee5244421898c89530d4422ac7fb22a90c9e22a950e851702ac07a8327094244643cb84a929520a2a2ccc8df06a6284a287ca1106a62372254c2fb072e45f4a20814302920cf48eb8641121a2e62193c187015603d425483270c56143c5438a850a3e4882287c3511192232c28f940309250c9e2548187015644643cf8759064e143ca4894e908e216647d091190f2a1cec59a8b731f0a14fa2cccf1116d5143e0558187064e44643cf87590f2a3bdc3cb80f506324554414810911a62c8440888132cda21647d2851f037a1b048d982b721a90c9e88c87950e761e5c3b0862b06a20794157832722e6247c30a86190c3a46ccb3f838904261e8449244a9830e03d428791190f3a1e7c33287590b322a1c54284a914fd16660ad80ab01ea0d4446587c30f823f24462450f830e03d428783972882050c88c87970ec2156c25194db0a860374a6785608ab702ac48f94b725d2556c00485d30b91143e0c380f5295244648aa879f02120df451f8759164212a628f93188943128445e835313e512861a7835111451176a8780548517188c72f83531052234a0c3c0ab01ea061c145845d12e21fb2145c7a9030f061c05580f5152a44643cb879d0f3e1d8439087130eb24554084828b22ae29fc53d8aa520210a2e88c879f0eb21e7438987970e421d841c0837d0fb24192055c06f015603d4254828a875f2d74838428b851602ac1d780f5094218ac8aa90d70ffa0d3c5418961150e27340b48e8e894302ac1d7810701ea18ac88c915522d61e543fe83851b3a223c39d89cd0a42124c88984a1013e1b04356450383ca032a1d7c0f51a060a2c0559119075e455419f90d7115a0bec1a781471b390ebe05580f50aba0a2c0fe8113075e0d3c4a39154875f44643cb877308ba45f44b88255075d118e4b191b285170a2c11080ab01ea44642319155067e1ff464f88ad05f619acaeb907088c703d423184a98cd61172231d1190f3e))) (q (ReplayFast.packedGroup 6 0x168a151cc0d118102a601a88c9015108e636c830e8153002405580a9017715742e240b1866a0eac9a280af82f20a72054c035015602a41cf82d701f6302446040a9801202ac01a80a91182128c1098641015e0cec1518912815f128c49789128153157405d82130f0a23cc4784009806a01bc0558239015225c405782fb072e5104a4890f9278a0024aad85c90f262d3c35040af815e02c41cf80850662128c07d955b05ee07ac19b801927d10cc60578971016215740a3cc630a5a051a115c75b243e1edc9d38cb6844f2ddc57b81e51aed051e2d382ba81630e7c043821305ae415c07d8a4f07960cdc00c8fef088502be4b8855d015e0e241d383a50162089c0a384a30b4e271c11541478c463ff40a3422780de188c2ae87930eb61edc0a392c70b4e02f437b81d90921051e631893081630e9432082130ab259fc30e8a370ab23d642e583370026007c22440af815e0b841d592151e86074486f80b105c6110c0ec8cea815f02bc037855d0f2624ac96385a7017a1bdc0ec92c70026094c00c8e190e9102be320821305ae03fc1b383ab079648547a181d121be02c422140a9847200d405584d50152021c1cf80af288252449e2955b00121a82057c0af073e021c04285f1028e0b846f0819f2ab6089a0a3c087010a17c420a8be2815f0e7c16b80fb118102a626a8239015e135411c8035015602a41988389028e188c3c487630aba169c26281d922e60fdc65b8c011882482c4f743319182128c51b85590662190c29f8e4925ea3c7c8a040a9815600d411c84d511822494251864304260d9c1d581d10152092c0ec801f19d612f2498cc8f0ca124ae49588eb27c924ae07f955a89ab00d411c84d5015624960a3855d116f169c0f584c4828f01bc0a344d5894a084ca488a0b25d652ec2098daf04961d241cf8d6b16ea0b5a11cc035015622dc11c83a7156908e60558035116e0e7c1cb8239124a188c055875b0f6e0e2403782210aba0c64244841d0b4e13540a3827305c20e9c74b8e2d05563f7c36b86e706b6045408c86f71a860764a1449258c82084c2ac967f02b21874489c0dd1d9612f2460c52d18c6122420e84f91db522de45b9443118222da47bc21320ae4fd245bc2390b0e01bc0a396a5047d161e320821329220b5c49785871147071492245878ab203fc1b383ab039a42d47f8453f8ab2392478f902886cf15641738749216a554211cc4a527ea161c1ce86230aba1e443768367116a08e4a5d8dce84732a5417b820d04710d9e1cf8389152a190410985592cfe0bac451806f0ce21e1409c85d30a7e0d9c6c58bf48b0f12949fa8c0900de157427188b5028e07ac6e744e3914623c2248c01304a50b366028b1d24d2084c248808b073a0b32248c1cd00be0614a9c801304950b361098c05163a49a42538643152a0eac0e6826f0922022c5ad84fb059a161c27188b720e605e421f48b78a1a019476584428f0b084c45b86410f0a168a45bc6192bea52dc12747859e6622dc3c248f3aca211b423387858a2203fc3c248f184260b5c6db9057296e144a477c1eb22092326a2188c0913313e43d546498b4e3ba205dc0bb094a192451840bba976171410988990426301417382df074a1d2405d80391385231e2d38dda918b0b0454a841100ca3924921843f0c3220cc841911e8473301411c874901ba52ec6b688248dd72dbc6558bf715de151437548c189f212fa45bc4690a6922d62d384f90912107476e48a384721d2410994bb113303746d2824a877b084c32084f90779223e1ff93ae911311fc7f4438d8d1e0e341c781e52c51210e2ee88cc907312949fa85da897f0f2c06e84be877b28c430e9488807710046214035806a0ef401d4811860a0e0c51a89f08e135a7c5ac43bd907202ac2ae83bd0e125a9433585a724f51c260378810895335d4595838313610ef641c806f015615743f1866b09520ef41c08b3d16ca1c245c043bd96022b1457b83bd15c920e603780ab292220463fd802780de1f8c139822110220dec4168b77004e2cf2408cbfd17d2212401347fb96b20dec5f940278786009a3f1c7d5151e0df459547d587020dec559470399022d6456d85eb8a8a1f521edcb3d17d22b144e081e501921a3a1dec3c30bd500ee055810704420c641ad86e30e0600d403787e3098200ec3fd86230f221cb413c920d077a3104343854507b64b023fdcc81183a1bd463c403b8fc602ac33580f90982041c110831906b61ba433686e31f9e1a2c373803500de188c10982d707121fec3c886ed241a2cf45f49607212649c47d9803b007e33f2076c3d1091225dc20e8dff0b0a03b42a047fb8c46307463c886510ce11fc9d88fe923f621d40c7852300611f8e055810704420c641ad86e30d1600d43fd87e28ffb11fc1c347e38aba1f8c25447fb8156041c110831906b61b8c34580350c82084c3fd87e38c461e443c48ef70e761a5c90687e28ff731ac60e8c790c6a148423f8fff1ea237bc64147ed88fe14e4a2785f6895313c42d38c6b183a12a464047e3986e309480c9171092e148431a926f0991090624483d109e209023f0cbcd15351f0e23f86868f67188c8bb4089a48602244b98f528d5f14843574729892e52347a046f588fe188c343c5dd23f517ae31983d70a423da22adcffb0b4112a61eb83eb1d99113e673872e8867) (q (ReplayFast.packedGroup 6 0xdec53b96a5147508ae5368a4b08fe22ec50d84f90aba16c40fe8a0303ca393ca8c82af1a321d4c917422784aa521c2fc41418d5605049d741d18bae28d20cac1e32b51064e31985dd0eda1e042fc822f13fd05de182802682b34a2c264411ba2e23dd4a8e40fb8786492423f870f2b760ff2047c4eb091100d61cf80fb0669009e8b985dd2c5e410c3af876105663bdc3bf93a70bee17e42929628801353cc4c8400580de08840558319004e00145bb835700aa1b9438c8b3d0a8e175c23f889d0fda1aac9d785230a3e023a002c0090236009c055830506f600141cb8034800b0e0c183837b060a0b84139822101560eac01a917d2882524412a86d90bd220440bb81791b86372400282a90f6100d65fe81931805009e013838900de02ac0ca8b7702362cf423f82c7146e2e02013c11b05c20eac0d9806f001202ac0ca803516ee5a94254815f004e2cf43fd847f0a821d5c33285f70bba05645c0419580120dec08d96a501560c140ca83892c5e28dc600419582360b841d581b3006a02acb52800906f62ff4182806f0952057c0138be90ff611fc2a087530ec245cc600815989c623dc2c3411b801200d403780ab1b8a1f8c17d83972882524409c80d516ee26445478b81152a05242ee833d16de07fcae89043021f1df4adf40d5a88204e40558381060a2bdc4bc8b01152a45cc2ee8aef2ba21d7a01cc03915dd02b6a3186430ce500e64bc8ab3063a2b92004c0ad0072002401a80ab0aba0354170810f2922046c0ec8159032a188c3c48763248e01bc26894a711de5ad40638914832b188c3c8874f0f121d8c3d38759123a31e464185d7022a151c8d785bb0a8221649d883c682b3076431187891ec601bc0ac86230f123d8c3d3873700de16149e088ef2d6905665ac868f17e5046e17091050131043e01c80ab015a188c3c4876301aa0b84004803500de1b6413c83b502b2046c1cb917d2882098c54a83ab02ee40ec087415980de0654b4888ef02b106565ac96a31901046e31187891ec61d6c3bf87b7032a01bc1108279078a1bdc0ec910525e25ad442f885d02362fba0cac06f0442188c5ac886510ce2fcc640811b8d0e4e9c2fc838d237503560568039001200d403780ab0c46050c3c8874f023603540ca81d1018e0154595827f151d07464a288ff04fe233a0cac4e72bf2320a06ac1430c461e247b187a70e6e01bc06a91710aba026425a91ff078630bc1668c248237157436c85e901cb13ec32440d596b22fcc84d8ada815b0024037803501c600e4055862318a202b413982e10f4e199c0ca84fb01aa00bc109857904420c646d98dbf054e082c35e86bb0dd21b5c1ad8fdf023636a407283a705ad02b601c8009006a02ac056949100de13ec62880e303a2139c1378dba815b02ac01a81948073002401a80ab0aba02b401c88c5013100e600480350156157401c809882b35a8cb5a410f8c461d6c3db87a70e6e09e436492f1171a540c638409989f625dc1e8841d09123aea01cc0ad001200e4055803500de188c3d3875902b2043c04c891d18e21b7c63c4099ad22151431187a70eb21f64256809916ee239c36f8b6e82b352442ac8227073e05647af90b51bc6001c8cc4227a922084c32182d701f624bc1b386b7099a092a087c009015a02ac2ae806f006a0b040878227076a09e2113d441029245f41348397015200640bb84430882268c7ee410f821e1c0a056c039001200d405580ad00de3144071855d044e5244054422780de314425380e30b56089a056c00900de00d4071803901563144056822789f6033620e84891ba502b60378c510c8626d407180cd032a084c27d8da9015a28840e8c6230f1216147b183c307b506560378c5101c61574054410f8c461e9c39b91ff0dd503360378c5101c6033410984fb1442190c4da85592c3a369c02382131b663d0c9de8dd30af248540d9806f0442188c3c48f63044e487c28d81950896074416b810f1e4e4a0412841d186320e7c1d181d11b7e0234967410fa1f6392413592e5232d03367a1921500de314432189b50be2274431187891ec61e9c3a586eb0e06089c5f180bb89321f9a054c4fb118d00e605580090aba090405488c5007102a60558035001213d40378c5101c602a46d480ad1e8249d2056c91d18f206e44ea40a9806a3d0c90a8009015600e42ae828304823c0c1d483a7149e17c201cc009006a13d40558623007214b463180a91c6209ec3d387370e821d2c056891d18d6043c31a84c8815b14141ae8115126502a6631862303660ea41d38a4f045500e627a806f01c631442968c631bb100260558009007245f4a4882550db247cc65c8cbf0dea310a01cc009006a02ac05480ad019a02b401c86230db21e9c3ac82390176343c93183b507fe4b1c00c8440817732e44a29391017508e62ae80ad0db200e42d385e90c461d6c3db824d0946190c4e88b7525d609bc92a83ff0a1a3a1428d92631c3a194c1b18c02819b00d405586230db21e9c3ad87590f6e08e425292eb07fe498c65c8945062602ee7ca89f0815b00e41de8a37015a128c1e59407066d02b6109806f24d252ec05d839d073e022c3a4824b08ba00440568f8e817701bc16b8b750f5500e605d8a370546107406684a30c461d6c3bf8a31007212f405e8013074a035201cc2130c820b5c01c84d72cf2) (ReplayFast.packedGroup 6 0x188c25487890d2e1e3c3b28033001e275432a89c0801f02ac31184a90f1e1d943ad87b7020e00142ae831900b213f406a81e327464c240658f3b22e6150c302860b0a92152c06480bf18f221944338c83001e195c4ee870d0e3a1a34205817f18d603bc07c85b112ee1044702417f8f6e1cf42908a9b2032174c85592a7099610f41ee40d58156188c25487890d2e1e3c3b2800514b6195452540598c461e9c3a5878f0eca01640f193090196182c0648c7917e60a2c638405994da296c5338693147500f601c8033000a02ac02c803d070612a48be96a504aa07444f8403d8c4656a4ae580cb075a3cec3d3873d0f6e02f42a186050c160ed43a58d35104a00f406a813b872e02d605a8641136900f64f489db13e2278401e88af1de5035669a882518c640041c4813b01aa21d423f84bd0f42309209dcbfd0eee328206ac2cf007a40042fa838926923dca02cc107000a02ac311831903c60c14184835b12be1e3c37286e70ede3fe438c867500b228ec8be96a504aa57e453b40598dae188c3d3874b0c8e1bcc354878f0ede1d6c3bf81e314da1fe43fb827301aa21d42fc8d0508ee12142f08ff300b206d409d817081ab078c167963301aa13f40bf8a771df6343a0bfc2cf03b209cc2d9825d0542424c026907702e903565368a6707ce58245324039807203540ad80ab16ee2a3c0028a1b0066041c18c8193170219040bf87e305f619aca208397152a2d94aac813906720c9c5b7417f83c2188cae5878f1e761b3c11b40d5807202ac0028a1b0066041c18c83590dc61ba40c98fcf0cda0cc201cc039006602ac113815b02fe1f8c1c080d505f619aca208397152a1904572813906722bbc80983278c6a2f1a0bfc0ab000a3164083831902fe572c0ad862301961e3c1d68f3b0d9e15242a58545064e08de3bf86c305aa561c2fe828f2122412c33b832f046d0c9e1ad87f70ff2296c37280c10cad05fe055855d02fd089e01c803301560cf400281070632089c8be8255064d0cf66e294f2864f3164193862301961e3c367958712be0cee0648a5a864f0694065422798b2188c3f180cb064e56a43c783ad0d9e150c0d29587044e4d3427342278f1e1994367958705aa089a0d2cadb019225e20bfca49158900e605580050072286c54781e116ee0b542ae81fd0066041c18c83590dc61ba40c98fcf0cda0cc47b880d32a42072c5b2817f0a4216c40088e571c820694482853486632a3c0f082d50c4626446e296c51e7621d478286c32d3649b411b40398156001462c855d03fa00cc01c917d072e0cec198952114a258b219dd4630c8216a42f486d91cb10cc61cb83310b5202d44b8841d0912393a198c2fb0c8215645ed89b4807300cc01c80d32a42072c0bf8011025e1014497403981561f8c002855d03fa00cc01c8c590aba16c4281950f017a0ed44128d350a5a318c72b403998b2188c0658f3b017a0ed469a882500710c9e62c835b0fee1fe44af86e501960eb405f85490a96195a11cc3810a0500ce0558239000a286c157803304572d6407d8b3c806702ac11c8005143615741158033045e08d42d88e53002a351a16bc623075a3cecad4860b076a01548ad96a516de2cac145c51f0eed00ce0558239000a286c157828b056600cca3d928e859b343443a428b847202ac0028a1b151e15740f08330847308e416680ab0472078c1a6822b064e0b5c47f837b06760a2c79d433b815608e41a6800504560c9c0f182d711fe1574494833b061e007c83a433b8c46228418e87ab12650c9e1a680ab119e0e0419342b98366517a11cc005015622ec53682390572296a11cc33b04560cf400280ab14da22ec2ae85b1149611fc11c8edd14ce1224426926900264ef46a381191c650cf600280ab14da08ac2ae8a650a4216c45258ee708fe14047918edc867700140558a0303ca1574198c1fd045600142ae830f8b62394a115c22b09f50bde9529393076a0ffca3642cd81560abc311834d03c6247416688cf05ae23fc1bd84d12b520eb406587a7076a0f144a2860b017a31443a5891500d231fc921893285af45f4b528255128a162c51a42cd83c6188c16a838129021344ae58945076a0f143bf89150bf217f42e984711ea613a449990d90932147c1ff8f0e85730ae450182cd147645f4b52825514ee151c2eb91f32bee09e43ba8a670d2e1a7a166c2b91406031c311837b0daa4c543bd85850ea6125424c83b5078a299c52a875d080229da15cc1e50702183a151c2fb167e45f41cb864123ae225211fc3832a2508ae05584f904560abc15982a3006702ac16688e7006608fc16b8991152a11646e780550572151c38a8b4c85af11fc311920b03722cac2a0917d2d4a1d4c12a80550ee657e211fc47f0c462dbc28f87ed1fd2175c02a96a5047e12a2166c27308fe02ac311834d03c61f340c38193128a250cb52890d11fe0bac1bd8fe90c8e4b548fd8875075a149429186f3013a1784325854b06c90a8e055822b05460ace59e834d121d0a8e05580050aba16c411582a3055f2ddc1a6893a854715740fe862304f6239c547803308fe078468c95191c9d09ee1a6958d119d08ae00280ab0c46286c52587f70ff229b423f822b04e608e4533824b04f30e0c1bd895f152a28ea125cfe923f621d496a85250a4621aa11cc47f0c46147c3f68fe90bae)))) (q (q (ReplayFast.packedGroup 6 0x2b4137827b0fc62a3ca1982d51a2a333c1188cd08257030411081ff007a0f9c00280c108fe0c3c11081ff007a318c296832b0c8204fc1088249025612246a08235251d04fe4da81550fc6222431387ad19922cac09f8990865716bc770848907da0f248fe801507e50c3e9f78b7d2b162bf20ffc47f018207fc00280c105a20cac187433185aa147c947427b8c4e09ea195c55509463f92187c47f044216bc187848919be09ec5c08b6f064f18cc28f9524861f088419842d196fa0d344a041ff800a07fc27c822118c614b44608edb079208c4a8c8f131d1635120ffc4f9044207f457e9653061d06662aa94bb026103b60f980a2818303b40608a6d142652a44fe4131a256028a060c0ed026203020c5d61300a904c60988643033200d41688b730c5a062c7c691550f2e1e74084859b0df21cc43b48665152a5434a9181ff295617741f88580831747448aa818b02110b4609883512952232c335810922a904c60cc803505a204c45b98f8d0f2a3bdc81081090b361be454a8b5d274d04c6098819885af07cc8fe4131a95204c2168c62f0c5a322a098c62115be18bc32287970f3a1e5436a87690cca3bdc39d8aab29222bcc1eb8b6302624554b1a84c70aae166c37c8ac9140e2b9a0ccc00516e252a457840c181da2ddc57b83810c4e001465980c115ee21ec43c8319006a1d6c3c88cb70efe1edc3a786870bba17e49d39367090611d4168851b0712066c34186fb072a0d7c2458cb90aae23ac0f98c3920ae2adca1640c1800a32cc646819918f2125c313887b10f200146598319006a18d465b91d925123d0439483b706b603042a7865c8333189c16b8c8d094a189c01a8cb70eb61e2434383d70ed63d8c20e819925810b5e646803518c618d44218cb681df00146818be081db03b4077832b000a03b407782d7064e0ce425183310146007c1e784bc867345544fb82fb0cd61284ace83812232580450843318792451c197c01f23590c9e07680ef08fe0c9c195d15513ee2a5486b432794ba124a16bc9f922a903be0768a1b14060e04313847f1fc2299432386f3000a29c43e18a750aaa03bc52d8fe90a36147c53384a724ba0bec51d82d714aa590c49042d7894e447c8af8e3b14ed03be0028a7114060e0431387c314ea155423f8fe114ca1e247b194db14760b5c193803d1ee229341f3904701de507a193c00514e2189c3c48f630f8629d42aa94db14760b5c52a875b0efe22ec9d881150d1e076455b8b4b14ed0b5e8a387390e550b3666f91fa84f30f3484f418b815a155ca6d40ed81da00d40c5827908fe455478884930a3e2a2c5b590db06fa2a54593429388fe44643ce879f0cca1d642fe8541059e06cc1d583891e220e1c5b0427988fe2e042ee86330bee3d443c087870a36147c29087110eb22dbc5b284a724ae239c917854107f606e41e98991241250b201ac6410b4a1554a8b82132a8a11ac13c8749006a3ad213cc1f30655062e0c5847f22aa3c44249838307020dec28f8975155e2a54575418b81da09e4313847f0526146c0c5851f0cd61f543e192571955062e28d851f03161f8c19e8381152a2bba0c5c62708fe1e2496a86471ec61bcc3e18b01128632ac0dc8115094e27bc2888a951e6a30048af942d0d1e04e40ec818b156e32fa149c62703a23fa41c08b0084f311fc13c862b1f3219143cb879d0f3e19943ac85410366189c36a85fd059e0eac1cb875b070251e213cc62708fe0a4c1c0827885272c040f08ae484f33fa434383e884bb3fa44de9232845707cc69b40ed88fe00140768b7d1e222de4a48900522a903b611584c127de001412e94910426401401a8279020e03e47c9935f090e3c041758389000a0c6423f91550f4e3fa457e8bff06b631f43ac851b0a3e47343718ca7197a1a2c88f80ec84f311fc8aa87a70f1e191c43f894117fe1d6433286e10de614e42a0851b0a3e14942918115037a329c347915f027231b4b03963126510976002847f04ba0e048aa8687197508ae002822a84bb2be47888afc84574fbc23f822b04ba52448028fe084bb08ac23f825d07023f8212ec1e115f108de3ed8c5c84572b84a548c92844f155c95341fba3b654520f0c52103a314e48b393a683270ffc7f5417f8ad20cca077c4a50aae3f9206ac61d1c0102d6312862716a5001603780048157006409b403d9ab258ca01cc1b116dd00ce4f880c91905003e64080c913dd0016055800f000a00cc01c8b77143600f42e3822a807b02ac0078b77000a286c01c81931702190418c8033020e0d643728719007a19ac8be96a5136a2d9412a805509fa18d429085470bae3ffc92792e727e100f6055800f000a286c31184a9007a2d6405a822f27be3cea05ac2cd16ed00f6055800f13222ddc59584a9000a286c01c80330c460b34167822f2c660b5c2778b6503f60c745b7400f8072003c01981cb007a45f41cb962d0526137201ec0330072003c2e380ab0066072c002803d016a0dec3fd8bfd01f62fa205ac0ab000a072c01e81e30aba3cec06580bd22f625da01ec62314b628ec1bd86d50c8e10cc3bf86e1076a0f1452a85970e7245ea007c03d015600e40198005001e19ac1cb96a5016a03540f180ef07060c1c38489e913b632144f840ef875a56a430589f11842320a06ac95f04f2296c532805981923d02007c0ab007a) (q (ReplayFast.packedGroup 6 0x90c1548b8304bd084e00481470049082e6208c8108ae32da0d1c0a9001200940f691fd05c2028c20e803703462d9464b86270d0e0b1c1c183892c5a276a0d1c037191e07b48fe80a3083a122407a85e90db23d4429083e907d63b2461b40f58aae4daa012c0f5004a0014244824109e2068c1e88c8918ce308c9908c4c834744643cb873102be30c462b8f6d18e5057e44f8151937e11f460540f5801202a42e3800501ea324c5af89b913b103d6054800905c258cc00293ef116e190410994911afe05443388635181e03d469185d3119901060af8cb2804b02a4108800901520014170963327de009402081a3292203d4a488641042605441278f0120ae26dc1ce90ad081a539c6a941a389e2169c2f481a31dd21f3c36c832b07062a42020c2e12c660014b528d7f0346190410989eb05c6073c02089c8834745546598c9302bf30f463e89ed197614841979450804b002401280a881eb0014066862b181e057c07a8c3082bf18ac7cc93811961033664989ed17fe0c7465340a980120334054812b80c64ea2072cb71126a0d4465940cd8152002400282e102be03340728a4f071204ac7d391b30ba61e1448f412b9966324c20e838681cb122427c85a7116a3b744df9054819b002417084f90152056c110827300d248b488284bf05822a5c2f480150b4e03945f881a30db102a600480a9025613d4071820b03da028c62880cc841700149f7820b1966324c4f68b7d1282148411f420b800a248c88c879f0eb245543e7887d147104ae05480091562226446040a98256002417082730152051e03393a88153038c27a8221000a0c644e780a91b7e15e41098a4f1b660e7c153820b0d761b5c16d8fdf011a33ea095c12b001228dc1f582e1000a051c31590551246446427c85a70f3a3b343b483d7067232bcb52883901e9051e0048a371132051a19cc62b06720d444d68b78867324fc9c1893c865f125c3db87b90e621cfc25890dd2d2509861d38260861f174c2eb8d4f19790b46820864e83ff07fc46742b39882325c6408f6d18bd0abe36c85e91bb907fe48a80e318a201ac64e88a08157004426f80aa833b0abc536403585a229c2004c2b3001200d40ff819d065e0c3a0cec35303390c3e40c88aa8567002401a81ff14960acc3358be9158a2cf41c081df0c4e001461e82d50f1e3c14332825504ae310cb0985d32a2907fe0ff8009006a0ce431786450f2a1cec002826f061e4814832896705f60e5c54a919309ca1e8219cca41069e2cc2187c035001207fc002826f0b5e455483289672966050a137cff7148907fe0048ac5167a0e0401a8a4b03be189c6128005187a30dc16a875b1e0a1e3c3db82550d9e45f45f49501188634c4b094035806a09bc0048b3529522af201ac035061e09bc004915520ca07fc4b3432f8cd641948aa4035861e09bc0048035065e45548328967070251041cb92b916622ce409c83df16650cbe55c933915810cae5af933916f10c3e002800904de2cdc3158abf04f30e04810426f801230dc0048b3d001209bc01a8009158a0e0413c826f0c4e190c620829318860c3ca318be8861f15342ee83810c4e47c2149c557188218cc2ee88cd0d0e147c20e865b185d09ee8bb8c2484f3002459e82790012189c5628c25006a0e048bb8c4084f30024137c005187909262cc834f06a222ca11ec4a70b5508de52b834f16a507fe32181432a1a155c89a823d04f2028a0d1c35102d506662ab800a82ab08dc5a3413f89c20d3c6f9412b89f208aa07acc0f08c503562a691ee818303248f240ad8932403a050c3b51f3900f687b912080130014060822100120d3c056859916e200f43599155152a042201ecb67007a2d448aa911902120bec33583ae807b00f41f38b5d27021acc02a82112a42006c05040ad81aa002423f80c1069e0d4c00280ad01ea04ac23f822110da11fc31584932232146c290879d0f3e2a0c3898759094e1504a1681b307a64ac41fd83b5005e0cbc2ea412b90da2a2207ac6c1152a1152056c47f069e21b40568a8481df47f405140d581aa002423f80c1069e0d4c11080f501de06648e8829281df00140779351092503d60028be103323c4447140d5801211fc060834f0442035407a84ef01de068c0ea80a281eb11fc5ae849281ab143c056c51f092500260608005015a4da40048cb316ee2bdc0ef838105aa3c143ad82550efe54542e985d72c2632e2004c0ad018203d406a800508fe0c3c09587e31b8a2a54004412ba6d2345423f8fe125aa47ec57281b30ba6175c335890b1605035623f936901aa0b542fe877f0f0e1d642a081b31a2a09ecb6287e3080e264207ac0c1015a03d423f936902560b5468a85fd0fc60e043c3866b16ca4e6c5ac412b951e2b6c57784990a3e308429c89790ea6072c39887451e7103d623f80d505aa499c13d851f16dd0356547834d119d02b606080ad04420abc0028cb316ee189c57b82d5070204ac252803d01ea21d46819193083a1ea417d80d4825700f465083e710ea1e446318c8d08e210743a18f5507fe3bc207ac13f01e902b6060812b015a340c0608221025602b401e84a5000a11fc187867102aa464c1e782fb29e205420aac47f044216bc09f848919be05543f18dc5145a00220aacd150f862c0209fc2210b5e30aa056c47f0442001416894bb156e) (ReplayFast.packedGroup 6 0x50c5c7837d23e107be1138bd883af07940afc06f1631055e3ad889b0f4d055601b855700ee4a9c2088ad704ca42f49c941518ba6175c2ee8bd91a9e2f5a0a5c51f1fd104fe23c825c826711f47f0410d83b20a6a07fc5d717b103e6467825711fd039631386470d5208fc5dd94fe81830004a9940b180de2dda04bc341179d02263cb87950e8a3bdc4a840418f8e577c0444035ad2e233a004c46d20cd001630396228007347c6b8400180de000c01a8009000a010400080f90cfe07e42b8404180020104957800903f20012020c003008200d400b8f71012d00d60048005016200d42aa856f03de0302058c0090002001405881f9255d02c60028041001215b405880c1879e008410940b18fa20ea488240038006010406080b0819b005c00a92ae818300440ab40b1808203940018097819e11ba001c005006a002409f80b10082000c009832c800700240008041000a039409980b1091213c40ad8003073e0e9407f81d709ee38ac7498e071a7e08d4086400380020024002804101ca00d409980c1016213c40ad814b0756122418c80ff2b8a075c19a844509ee16342c48e2b1d4e381c69f8edf1a02025c81682b700063f1a060c48909e2030429680cd1a8a3b6c08c84f6816300140048035016204fe0fc92b48163001401a85550082071400081cd01fe06cc0048133054603341d383a904c20cd412782150b1202c40bc808b082635ba066c0cd01823c64460413385460672072c00502a2002201ac00504160022002c0e5008200040028133006a083c7b885b108fe08441e884891d7e04fc21e40e580820004004800502aa00d410784f101ca04cc0e585b104323b041df82330482057c626423380d245ec4138013257d086641983d0841f09bc61e4155800a000401a80410b8e0022020c15500820004004820f043200840fc801d002e23f4150420f82aa038c020820f00120004109821983f246b2109c4fb001200040fc84890146005c20e8dd31c9634fc18482331435083e10780410aaa4db4004420f80120104105c0010b5e07e48d690fd0ae2086400e86132a1a56aa0f7c1f928e106760fc83cd00ce051a0aac00900820546000813a828f427cad5413b83f226ea066c2490339030648f8c62816b147c7bb91fe8083010400080050266030406680b5006a039433580051afe45543ad89ed187a1dfc3e18c1f275632ec1878c5c819b00040028d0300690306002800102660304066413394d232ca066c13b000a02d46bf80cc81cb08dc63e40cda2aa329c5ff89ed18fa126414540c180820004002803507ce13bc0e38132806b2f8401a4041800200140208a6914be1484aaf826e80834fbc0008005192632cc5be89ed0706148406080cd18fa010491180c918ba230c187844e819b00049f780050182324c0028cb3000214844f68b7d070600d49f79223131e3172060c00502760332012c1ef10b100060608009000207b40a380a280030304002802501ca0554105815b04420024170866b2c5a0e2431091190f2e00045b886d517f100060a882732232124c7d3879f0a4614942f087590a8244643ce8665000217f442a88571f75082e072821102ab0014060802501ca19ac10940e581820014315820f000a082c004822104e65a94072400188fa18ac32284930f2e1e743cf85230001039607281550c564154322821308e61e5c3ce879f02b6000639086650eb20002109cd7f22a9082e002862b0416083e10785d701ca415423f92c50c89083e7ad893e8417002417082c1000a0394315905508fe3e64322851f0f3e1d642a081b307560e242cf89df037224b2060c009004a030438093a90416116c3358271003a361a105c1472752122420e806303da0db4107820b18a213ec0718dd284174ea438081ed0c862adc13883cf136a006441241ef9eea47fa060c025098208840028319018232cc5be8c5d08fa07bc10589ed0132041c07c81cb06b612244bb83d10dc637fc714868b2dc5082e63e8cb30706307c61e41ef800a03046598c5d08fa00245be93ef004a340c0f7820b197a312c2eb8ca7152a2ffc1bd91fa84170014b528bff06f600146598c5d08fa21fc440822104e6092a0f7d3ef16fa27b41c187a70eb225040d1c1b90a810306002800905c200949f78cb316fa068c0f7963308b619ac1088bff18fa27b40608ca724d2022c03086c705c609c4011924283df0014004802527de32cc5be81a318fa0b844a0820b00d2441416081d92a7232f40d9860f0bae0dec5ff9491152a50640f7420b800a32cc0d1894118fa0b844f68383041632f4610860f0bae182c0ec95f123dd082e0028cb3128227b40dc96a5047a1a920d1cd03000a30f41708941034623bc4f641a3870606e49d84153a20a028a054c2552ad10096109820b034613c40048025006e07b4054822104e6090c2f4815322321e5477b879d0cca32540b6886918d1054e88c87951dee054c9e4424383da47e405142138416068c2789369001200940f68c6b184a2d94646847f042612246278e4b077e0c2418285848427323401b8c9703da17748fc85e91caa0c143e1420b83460024012821309e207b4051841d091200dc10586d90bd23b7a105c4f103da028c20e8489006e0ca46c38ec5076a082c0f083d7186d054e2ee93a71dd2146c72a8389020e09cc17081531d3a))) (q (q (ReplayFast.packedGroup 6 0x32ec2ab87a70e6e1d2c31b8367195631041598921094e0ffc08943678a3e4e7445788cc86cb0d4c6408b0100de2e041c0862706c631bc97884d086a701bc5c0800117ae1c2c1a9436380de2e040008bd704220d4a079c63701e50d7612a835983b2078c14d82e114e905e60d98627027201340bc89ef07064c5a1abc06f17010d4e1a18942867f189c36a411988fe553c5d9878102321c441fe433d80020d0c5db4339934203245db433594aa2d340ef8acc865f000448c432d8a424ffc54d432b869e2c32194c461211242f416482e286330d041a48b64861f29941a28a0e85c737c46b0429389fa14b2147d3a718bd08260d28a8e824f073404541138dfe1442076d65501da594c62c8a8e81db29c4b298afc81bf0cf46e289908087584c8908f1f2d9500ee000806f022609ac01d804301da037a021c06f022609ac0008043024e1fbc5624127824e00ec60881130c4e0e0461b820907560a2e0d995ce8413044c1c08627007610741678874824f00ec20e8389008601bc089826b024e2b1401b82c71881049e1c48043022600045d0806f04d6189c1c0863723da470c14540518b4a44d2021c03b1822044c0008ba105da01bc13581550c4e010c61e863704120a4c5628051071230dc0f2862708fa1c143c49001185e3d8c28d8521061a09c405e8fb5236230746ad89c080a330f4089862702aa01bc135803b0002010c5d0863704120a4c56281e518220bb42448c37083a1e3cae587890eca1edc7b1830d017a049c0288c430ace53f41da89771a6a09c2093ce430e0a008c6178ea1297625da028c1e500022e8418f904318820e4431b82ed10a621440aa81070c4e11f43c795cb0f121b3c33287b71ec6277418680bd024e095417182cf0d7217ec147864b00a23f1c7b942e38ab20eac3cd81cf1bc5049e0938a8d13820134a56429385c21e3c3b78b8504aa099c149420980022e8431b806f04d605541c1838113822b140e582e107560e2410481eb0535082612a82670b2900ee037811304d60554000820901be00ec1c1838113822b1412dc1cb04b500ee08980010412037c5d082ed187a010c037826b02aa189c01d8c1d186e1e3c3c487a70eb61dbc7b1874b0f6e0b8c18680bd03a609c4a7e8a9b1886174c4b88c2f05163a1c86c42e383b2079456282e105364b6c12a8293abf2310a13dc2552bf100ee0aa806f04d600ec0648211138100ee31385030f1e032c56281d905c24b6c01d4209841218ac000811304120d1413d89950706408213dc001022608241a2806f04d6054ca548a92841301bc089826b02aa189c1048c9b158a0e043ad87b704f60a4c171427b986e09ec171d1c3188109ee9d3827b0a3e2c74617429383960eac1c485b48413044c4e0838305c60824562811300de09ac61b870104aa00dc62086270f1e1dbcab4829284130b8c1048c1d1382044c064838300022e84176806f04d6189c61b87171ec60c340ec8fa318820c3c149c29318850c3e17683830192189c38b8f63061a1e3c3b792272ad248c424a849904fa0ffc61787a526750b8e13880011742082460e84971382044c06482ed00de09ac28584b103b21cbc7d18ef71882514461b420980de044c13582d702ab0004817800117420d0c487411380de00045838b3d06920d2c06f8631141223541718b39022625fc0e5815302aa0b5c0378b2f167a2cd48108f8d20ca1e5c0a187310e8a1f1c104415580de2cf440a8b2d166a25247c6411380de2cf41718b3900022c1c1a48a0901be18840ad8155022607b453e90530eb61e3c3bf8725165a2cd44b58c472a9e06841ff85d305fb448402a415580de2cf40008b07069623541a48a0901be0b5c0378b3d0002037c583834914120b8c59c8621165e3e343cb87990e621dcc38b8a7d0e020954ab4805502aa361c8c38b3285c701bc59a806f167a000458383491412037c1a5806f006e29f42aa88d5160e18c431088150c8a1e5c39887452d8a25fc0e5870b165e4084832894902862cb4503820885b7132419090188583177431b8ef70e5a4d9c18f87ae835f06bc8cc42a7893e149c85c42a392aa427a145c5dd1881054e17081ed02a503ce079838b267d09c60378b3100022e541a28c2484df035c412426b84d6097e000825e84d70d3c0008a1c84c30004583425f9742292c1a08b3c84bb28bc65a8a1a84af2d341a08baa8497071c9da4243871623fa085c9270216141a0a8c0231b9501b6000806c814f42841ba404182a22f3c1218bd500822edcadb8ba080830f2c12180a71342104402042438b260f245db83b5044e174c2ab806f1632090c4d0838301921612121c06f176e2f3c3e387e104862f0419f863f05fa187a053cbd5179e10440ad81510486095c896911f014e146c1da824b0b42405c5eb855921b21f0431f85ab04ce0dc42e142578c461d943b1878f0e2e0dfc55088ed171d092e83d85cf17aa15645eb82498ab64e9a053d12d223e06a428d84112b063d4c9218471014e022c2c8966517ad090e25284a7176e2f042908a9b0fc21ef41da875922123d4a11fd1250c3601e211ec625200108de1e08d732452159a119cbd904ae175c5d0837d179e11fc2fb85d70efe1df437787731dee57dc8bf94fd0c1a146c28f8bc106d6509c5e44215a0f634a413542138c4e0e0c3c7420f870a07ea105cbd91542) (ReplayFast.packedGroup 6 0x151c2eb95f904aa48b41de889d02a907ae0d9810b00022f5458c80b704ba188c1cb80c307061e3c323876f0d5205d402682b105c235a45ec95f904aa07ac14c42b180020e5c58c80c30472357208bc0010f462462085c06f016e0ccc1de8489007611fc08582b1078e005e00b80211ba5005e08b80171a7d0f1e1e784fa8563000485282b1078e0044480869d09ae13e21e3c3c71d7636542128ed4878f13e426b869d00264b22158d41f1bca13e427d84cf09b215cc811410b8076122405b83bd0562004400b90a50026042ca0f92c91bc90ac624480b7077a0ac4010803b091202dc852869d283e006421043bd80022c241a88baa866702dc0bc825c856f55b41e48332816f01bc00088fb0f4623d41de9154813f18d429084970c4a50847a08fe10f4e2334800818d013e1d0422682b7016e13221dec001114e01bc46883830702224c0a988be876f055459e433d867a2d621d7c001299a2d321cfcc51206d097600088a729620004453825c873b076471f4397872e0d0c1a5806f13210e5e00089a106a201bc4bd43958002229c473883111f5024e04880931c490e36131839906ed0dbe01881b086db1264044436b8c5e3d3ca07847107fe3d521b2c645000218c446843638822019421f435d93b60f5c4e04359893245121abc06305390d4e3c19314864b00045d7806f16a20d1463c409796ee025c53642b39cde3b942bd8ec6855f0dbca4e428b972614b20dfc09d037d093e31187908283151c034923708e2050211ec0010f4508562088214820700040818a2882f307cca384147879a164a089c4fb01c6314415740af881e41bc890403183f247e488283a922f603c403487d114b205340a3400fa9b22e12005c0310226002c007847100de2e044f783830c4e00045eb834114ea0b841d58cb703664b52007c00f180200c40bc8263049e044c00580af047a27bc0008bd700de2e043138cb707060d0c4a187911dee0eac3cd81cf01161b6431b864d07d2147c9348caa82f3093c0378b810062044c0078c0106ee0a740bc83aa849f00c40008bd700de2e041708352847b43e413395e31fce0ddc2338f21110502be057800b18be01bc5c0862713de0e0c3c88ef70f1e199465b847d0062003c6008113045632fc139800117ae22140b686d90bd218dc8ae89dd0bf638bc1c8839303760d04369422b84ce578c7f38467040f3c845c240af801601bc5c089ef0706317c313828b196d002e089800f180200c4005826305ba0ddc05781130062002c16e83aa8017044c0078c0100623104005808702920ddc65b869504ce11fc2f68031001e3004089814906ee099c0008ef5196e0dd430e8bd70db239c475683251c1606b488d8ee30a3e32aa005c113001e30040188207197e43e4133861b0015081e1158113001e30040188cb7249a32ac83f814d0c3a3b3c1278207223508ae089800f180200c40008bd707fe3f9c7ea8cbf1956100c62f939308e232dc0fdc6370a3e3ffa089c00f180200c40008bd707120e6431b8113197607ec65f86d922ba1eec3328cb7275631020fdc2670331044e0078c0107320e240378b81006200045eb811304ce0d6400586190a86186c1bc813903f630ec0a68cb70046007c65584bd1e8e32020fdc06f170227bc1c183ac8227003c0008bd70c6e0e240378b81197e1b648ae87b70ec24e8c07ad15d0f7619949b7968b0b5a4a12012c1b90049003e007811301ea27bc1bf800117ae18dc1c582b323da191c2e986f32372584a089c62706ad03d61ab8031001e044c64080f500022f5c1bd86270565044e1bd862700022f5c159800f0062044c655800117ae0e2c31b837b047a0fa40fc8dce822700045eb837b0c4e044a007c06f17020dec65d800f1956188c0008bd70227038465b400f9976003c640862300022f5c0378b8106f6245a007c357001e32ec1bd82ff0c4600045eb86470de6044c80a80bd2a565a42089c37b197600045eb82f5022600c2007ccbb06f612ac311800117ae0bd4018800f0c8e044e37086f3061a0d74b3340e18c6e0e2c382403180022f5c0898cb70062038462f847d00de2e043138b0113de317c0298385247a0ed41a189431882547c85d8c9681c300c408989ef196e00045eb80e1197601bc5c082ed18de188c58083850f261e247b18343061a250c05e90bb104a325c6558afb1881038601883c91602044c4f78cb7070a03842c98cab0a3e01bc5c08c410c4e2222070c00117ae18dc5808031022627bc1c286d919d20384037822b1702189c466834307d213bc4a140e180622c0408989ef070a29d40fd862701c22e02018c03106ad076e3d380c503723cc2018cc810226003c0188c9722e21a5c312811313de1c5c58040318226003c0008bd705da320431289ef196e2c041c2888502da0d8c65f96c50f121dfc7b1830d03b631042c28c21076e127432c847f276217642fe91fb036a00c21b1c3651976044c0078c8113de32dc580838506c6317c60f8c4086c7155c0008bd70c4a044c4f78b01070a1e241b1865b19550d96089800f00022f5c17682ff190218944f78b01070a31bc858436389320bb47b1869711ca0c342a9954886a70d0453a42b38c6e0e2c36c91ec82272c040008bd706a632040898cbf02864864600411386a63204580806f17020e04313836318be32dc0008bd706ca)) (q (ReplayFast.packedGroup 6 0x2a00bc06f075e041c1db8b7708f200e45be848901d203d419e84fb002e4c8207ac5550b4a0f3c2b740e988f200040378b190c6e002c2ee95251766046428d851f03720efc5b7839726220cf201cc1070aba03d404c803909f2531446040398002041c02e80e901ea157404c806f076e00e42d383af16ee11f41e086ab00aa188c6ae923f072e156408c85d3121a043c09c814d06e22dbc2e8851f07fe559a087c4a3122503d60378b7701d20004083805d1aba188c58c80f516de06c41cb80df03725b1432387530f6e1aa4a8e811116c903d608380f500de2ddc00084fd0a3e043c7a283971ebe073402f94af030a004c14440f580de2ddc0748001020e01746ae8623163203d41cb80df03725b1432387530f6e1aa4a8e8b65021e2dbc088c4a7022201542eb9263142e4fda088c971082241cc6288c1a821f01bc5bb8001020e01746ae86232d8a1d4c33740f596ee00046ae814303622dbc28f80f50ab2287c0a488a281eb188c0008b190c6e002c2ee86cd0582043c46640e9800201bc58c8b2b071601743f181070c4618dc5bb870516de093c80087f30d6a146c2158b6480bb01bc083810b16fa0b84139882b105a000458c822116ee01741cb81b901ea0eac90a8f43026a0954088826700aa4cd42a380e90bae0f1c21d832107222d9428f852316de0e4c28d915f295e4d946fb808d0da504d60378107021603d402e82e107563d0c90a839716ee4fbc14e90df28362cac90583b681eb01741c4806f072e042c9f78b7d00022c6431b8221026a01542eb968d01e904d6037810b16fa017409a8389072e2ddc9f782e100022c6431b829b053a076402686cd00161564b4485cf0ba617941ff968d0c9e2cac3db90a10e421b1c87483ae826b0e24037810b16fa000458c825501d201541338111965612a4b33810d8dda093a074c00100de2c6431b916e80bb0b8400080e9039a01741d581810203405c14e40e980de03a4595806f16ee042c5be82e100022c64080800b05821774366877d03b2553c086410180de2ddc083810b16fa0b841db810100aa151c2eb8187113a0764086d105075d040696d8d692c1e076403485d3046e0eba074c06f16ee041c0858001163218dc1c580e902020edc23f87bf0d362dbc2e98d4f2d12026413286bf1ad50406083810b0016169c07240e980de042c5be805500022c641c58b7705c218dc8ae85d70f764dbc3328255245a553c1d7403980de02dc1a5834301ca002c000810d075e00e408080e9016202dc1a58001076e11fc088819f01f9044625181350222004c19b41358c7e4ef484183e509d9044670481111a85040601c8101094605dc09a801317ca04d20bbc0b7069601bc0588001007204341d78101076e11fc251817709ae0cdc01080fd0d2a004c34e417780023b7434a80fc8203000427c8100807301bc05b834b021a0ebc1a18b7d0162343401c4101820222c201cc0b7069601bc1a1833d016200e40d985410ea6492459e4039816e0d2c037834301ca002c05881eb007205dc167926683d702dc1a580b1072e31440718daa80730d2c0378343000205dc16782e10bfa35743bf88291656147c01c417787560e2431b869b250a1efc2e980551a9e2dba086c06f016e0d2c072800b021a02c41a1847d083e2df40bb80b7069601bc058847d022a107c1db84890782375c0108ebe82ef1224716410d816206cc6bc8753083e1224058847d016e0d2c1a181b31af21d5c33285fd1766174c9f780010eb604346ae8281050a393c00d8d96821b11f45a580550ab243fc59583a707163aaa074cb65084e03a427c8e0e821700043f740e58af202c405b834b00de177407283b708fe0b1a072c0b7069601bc1a18b3d016e0d0c1a5838b16560c7c19083890162000423f80e5295e0ddc77a8e7509f618a42b98b6f0a3e39da072ce1106523822058c0b701ca0d0c1a580b081cb000449d943900de237a05bc001016e03945e7800106a201bc58840e582160394037811681cb02dc037825d0442000458c810b021a002c3198bd50c4620fc41e81eb15420b842ee8177140245dc466820b06122f0428f839701ca2f22105c623140247ec0ec847d220a2eaa0f5c00100de2c640858bd5021a002c2a281d707020eb2086c06f021600045ea8623016e097458c81eb041608cc550810d072e06e41c1919b07bd08ce31183810eb61d4c1ef81150471043600082e107560e240868b8f073635a402e8332821b0dec36a86470ea61b8437983df21260454086420b80022c6412e862317b2151c2eb8233022a06e41cb820b05c20a645c7837b0c8e47cc370810d84aa04343474299875600045ec85d707360e6414c806900ba0ef4045847d18960cb45e48bc1055f14a48d84299853a0abc0c0423380022f6458c829907b608ca14cc00117b2175c2a3862304160ac2119c5d723e6095431186470d52000458c829904b907ae085800117aa2c6405b825d0c4606cc0f58b8f06f61b5498a86470ea61dbc35483df17b208ccafc8aa104aa0a661708299072e030c60a817487bf0004ae7885917560f760208bc883d706cc085800117aa2c6431180b703d607340e283dd1aba050c1c08559143e573c1de43dd80022c641998bd905320f6e182818702a90f1e29095c88533000458c86230f1e1dbc14c4333a16a583a14cc25d05c2) (ReplayFast.packedGroup 6 0x4541c0830506f606ec4cd8b8f05062f745ec41158c4e4b547f491fb10ea06f40db81150a460aac11c86d282ab026c08381548217026c1a8810700ba10140858281070200ec31380010f862f3a202c1070af2169c05b409b820e02dc10a8001140a101458a809b160d101608385a5022e005a04dc3930002026c4bd80170c5a19143cf87590345026e10a8001140a041c05b8017022e054c2d28b07162a3c4423f809a842b041c10a43b18e0204d21cacfff0bae18149d7438f8c6e4a12080c10107550c76031831c870f0e9414d431d9ee20a0c25194b905410a0e170813483df2f546598ca701c22ffa0f0c3810bd506ee08b8280834711fc0d141b5897612320d4c2d5194506660cc8229045a33fa0ccccfd046a37b20c8c37d0f4d05c61bf85210332488c1bf8199083e11f419685e10bbe130431a852103c207bc296848f09fa05c40dc81bb036a0a0c03d853519aa06a40d6838b198e0644662428388ca11a466c8cd7009600b41d8888c82e313040f7852d09fa066420f848f0c060dfc23e832d0bc2177c31a852103c2056c29e8ccb0ea61d543a890c905061a8c390873f1dee1194234810721de194459d8cd919ae0e3c01683b108161c6c38e8fd90d0a05c47e884c883df066420f847d0a42111a0f0c5b30bae23340f0848f24d633820f0cce30bde33720ccc19903c207bc1bf9205080a1edca7e8cbd195a188c18e419983c206641bf92050a4218d41c386232b9623343a9951d072a263c2c5439580de0dfc1c395cb0ea6547431185210c6a23342eb824f0dda1fcc0f08055263e027c0008bb4870f07840f7839508fe0a641c3838b00022f4a0f0c19903c207bc1bf9205001610842088d4f0ba6354c238832c88430dfc9028521080a1d4c3db8b3b081e188c18e9561185d103e0008bd4880b0dfc90287452b96582465341e183de0dfc3d981e1072907be0cc837f240a14841fd838b000200ec23f8299065a14e42e987530e8a58240f78bc887f70e1c1fbc47f00750fce23f8fe083330dfc902841d070e0e2c0008baa801f155c007819881cb0534072432b80020cac5e043e591fe00041f288e882e3013c0dd817087db0174085832e87cb0d141f243e98a3e4faa1f3c15507cb01bc0bf43df8716564a0f0c47f03c106fe0c681be804b0314012426b85fe09aa1edcbbf0c71001e2f2800687a7011445c43cf800256121e3c06f04d628221decd2b045a399a1dbc47d10e90e560378b3700022e6c1a28c3c87270e54160839316e62ddc000867d16210e565bb80010f462dc41ca8055047a099c38089b287272ddc00087a316e20e4c11e43998cca1c943b2925307821f721cac001047a0e545b88b770732284c01b870116e60ebe12a8d6287334e645bb43958f462dda1acd18124010916398874506b108f65bb809b8d660e645b985dd0c5a0004588834b11be072c1d780010d662c441a588df039608f45b8809b13660e645b98395213e42949e4824529dd0ebe31091ed2206294a1ccc3af00020e6404d90a50b4a26ca1d7c23d16e1026e04d8399a2aa0e562cd81090286262204dc6b3076a18ac04d8b45079219148aa879702121cc40d89522813718ac20f809b072a584a1cbc0011365026e1cb80a30ada0ed45a2862b166a25ac78892b116e60f4c04d9282872f2d142ab862b0b920e562e98f6f16690e4e01b89b282f7129441292430bb605ec89643658c4e0e043d340c18182005a19ec1b318310cde085805c865307e415142c180022e2c0378b23068a2ff215bcc1313b50ac623d8d510782490421842998bae0cb2140c0011ab9095e0008bc881d303a45504233861a000417688fa82ff017447388d511be11fca5e805522321e6414088e10c4208cc12b817f079222446c382b684af0a0412b88e0846708cc470828111cd08ce47388d50c56236414c88d708f60efc1198f6f297a1c1c22a85d300aa355c629429985620a620bfc21502fe2292158c2b111cd0ade38b88bc8563235431588df08fe3e64a5e851b0a3e015433488dc8533236c31a937d11be23547cc88e6850b175c79b42818aba045a12ec78d2b65095e46f88d704ae553c3c0879906c9095e46b85d30c4208cc44888d506ca1e5c3ce962b0cca234c22a91c91aae0152119c8d702b61f1446f894906c905fe46a83650f2e1e7439887450cca05fc46c82330ba605ac2ab82270b9223741ff92d721c60ed409c84cd0ae908ce2fb847f11bd05fe1e482b702fe530a10ac22100b905de0008a7702ee015204acd9300a60252105c06f00a907ae1a08b6e83af34f44a2419f84ae29520bbc34117b1057e19c8b18828300045ec413580de017602e839482332454b2088a08223002c53283d71495043e4d0834112bd03d6850837281d3075c5ea40e59f8a0de2058c5d7028100e6000815e802f041c00b803880bb041c01cc06f04b9005e037810700722df400b80b100ba03a42d2800b0bba0edc0008b190c6e2ddc23f95250bee147c3c38b6f0eb206c40d18396816300040378b1916560e2c17a8017020e0edc01c8b7d00ba357431b80f50162039423f800b0f7e26bc5b79369042a485c02a40f580de000458c838b00722df408383b70b4a002c163847f16ed005e083806f076e00e45be800116320ebc00b8b2b071611ec07485a5058e002a074c10700de00e45be80e52386))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0bf83810c4e044e0a18c5100e5038e037817f0702189ca1d40bf80de05fc4678381004e251431380bf028603e42c585be817f233c013806f18a2038c1cf80bf022607fc8278083082e36b413a8dbc822701bc62888cf004e05fc0b68437036e00d40ef85771176169408941b780de05fc1c0862700e502fe037839f18a2233c0bf8381017e05b421b81b720fa08ca0dbc027128a233c037817f0702189c01a81bb0ae905b603780e318a213ec6e840bf80de038c628802703fe0204041826d082e36e2039c6dd0465009e0378027128201cc0f9805c80e701cc49d40bb80de0cda039c0271282427c1da807300de05fc05f83e506f6155c313819b122a44ac0b6407380de05fc05f83e506f6009c4a085570c4e24ec0db89150062233c1b2833f0e961edc039891d07ce1f0c23f800b23f6174c05d41b780de05fc3138027128202fc1f2837b1276066c00088fb0f221bb45dc84cc833711f484f83b5246604666e691fa817f01bc0bf8627127606dc4508e0304261dfc367872500ba01bc0bf88a10706009c4a080bf122a011c0cd88cf023207646238a6f051906de05f800111f6009c4a0891500de05fc3139175119e0e041b2878f06821c9c33288bb03e6066e2ab909f076a254c1f340bf800223ec31b8027128224ec8fc88cf00de05fc1c08341117602fc2c983b507921f1c0b6c91d18a2161205fc06f02fe189c3d3874b0eb61edc01389410aae24ccacd8367274e24744d7800a804f01bc0bf8027122a02fc1c0838306f6233c45083e502ab01a46b483a5084502fe022806f02fe189c3e68155114205b40f681b72b961e24370877f0f6e1d8c11981e1017e2334327819b07ce0ee48fd83ad0bf2120c23a854b05523f320f6c06f0aba00d40ec817f03c622ec17092db07ca05b40aa88a10c4e5a340a3416d82aa228401389150aba01bc0bf86270ba613a46a790d90ab224cc1ff85cb04aa1e243b1816d006a099c6fd83e482db24cc0db86e100de05fc3138233017a31442b18f3b0c160ed478792c718c9055601389152b96093c3db874300e624740b6855903c205542e980bb1275078631b814682ab009c48a806f02aa05fc31388cd0a36447cacd893a82db0114037817f0c4e1e243b195cb0f6e1dfc3b587cd001613a49b385450c665094343857f274e078411185f882ab125401389152b961edc039891d00de05fc31387890d2e529448740bb9a9e172405d893280e701bc0bf8627127601cc499959b274e002c9fa849509463c3c49483ff12ba2a6a039c41100e5009e022806f02fe1f340aa838107060dec46788a107ca099c0008c3b215223ec0ec816d0016410c1018027127505b61338559066604548b4415580de05fc313878f07320f9a03bc55900ed051e00088fa8263091417b8753221103065a6899100a62a3a025c3d507b209c2024cb5925ae2dba023c1ed0545011602280470c8a0302023c62b0181011600080c10f46011441b80c100de0d14411404582621e5c113872100de011402a91f91036055440b4045808a04c43cb8047009200dc0608345069e1fc2024c00f0bd1011e377931f01820d14417400f84ce003a022c04902621e5c11386ef008a011a024c0c1026201bc3cb82270f3a1da42a185570aaa20ec0b685dd2b621fd49d481ed0032051a023c06f008e012402a880f1aae439440940458f2e1c843778799018218840258045263e08f4874823905020e0c3c44239806208e487f885a85031fa46ab87d6847b21dc6ab82c0844f1dcc0258049224504c63cb87730096012489180c1026220ec0378b6c828f028c0a392cb10c5051e02580470e8a438c43786ef0d46011402a828110960dbc3f4413181821e8c09888070f2e1d14023804b028e200488b8802828f1e5c39081470ffe43bc4014131844e01bc09842278702454c060413181821e8c3cb87450e421b2c023804b008a0124411813103b20a341c2837d0fa6204c11e90e910361f1c88b881e8263155c3ce86650f2e1d1406080470096028c098881d102e438c40f82270ba617dc23f823c8503015498f8844847300c442090ef0581085617f809a8377150c89b41b78c46191a0aac04b008a4cda08acd8f021b099c4d240c1822a012c02380c110f621c488b851f0e9a1d2c37987bd263e2124086888b000220fc31b95970c9a0e242e995e306ca202a086c04b2301042e037809a8183012c024806f105a042c44580c110924c7c378876f22450306085888b01821fac43d8143152a20fc31b814d008e012c02280490bae05549b8885f071201a47ea8377143235ea085c06f105a03043f5887b021605343e3885f21de1c9c1b2880b04ce30ec00d89368217042c440806f105a212498f837b0219042e037882d01821fac0238049036e45d408541b781821fac037882d0c4e21ec025804510160e040db88490362217c7e090e8836f011c0248c6c82ab012c022804921d21c7c89140c181820456037882c8183011c02286270706045440586470f4e4cec35486d10e4e219c0b980c121c104561c186271f82189c43d804b008a0124874885f022a442c4454115808e0124476810b98da2122060c3b5009601140248a8d1102511c1e4885e816f3ea484b409b81360d0c1a580168137026c1a88001020e017405b810b001616945ea883f107a055410a80c108fe) (q (ReplayFast.packedGroup 6 0x2e605c80438076038c0148221011202840dd80cb000200e4313847f2b162a840eb804313423dc40c5404388fe189c1c1804283af30a40eb40439756312c5ec91fb0d0e174c005863f0085032e110800102062f5412f803903c603ec5db8f7113420e0c065909d1e75032e08180390002032c5ea408981c6088400081bb01120d3c0cf8b291e9e06dc1f89395161502260718221005206ec28e8001007202240f08d45046a08b474c901d1ce5078600a80131ca20c246ec4089898214b2014c0e3044200040448341069e09ac0dd802903c2028424f847f05320cb45d68dcd17b10786277818b868200041a78bb7044209ac31381e08113062c11080890b61056631e83932b9a14e4190815881130884071818b033e0e4c04480a109e206dc01c849f03da47f42b581ea83db0884071849f017611e41968bad0ba60ffc20182fc836f00040818f4f06d606da0cfc22100022c1c1a4825e8113062c1c984ef033e038c110800103da0d2458584990b5e11fc04481ffa97a0152044c555011244620f6c18b072613bc0cf80e3044200e45ac84990b5e15540f5c47f0c6e147c0fd8bad0a7201541ff87510fca17220cfc2210b61062e0c5802981c600ec11081030002067c1a08b7d012e11fc07d8b5909de2d9424f851d0c7a55c4a838539251e1fb43a98755045e0b4c16c84530ec21cfc1dc85630992152c014419f8442040c00080970442040c0008bd500724fbc23f80fb176e13bc05085f32ae20e0c09c83011341062e07182210002062c27793690172097c04b819f06822edc0f0c47f2b162a840eb8d2d1755075e0008bb70062057c05a419f831613bc05c822104be088401c8001012e067c1da90a50ade05dc2aa800b04ba468a0cfc47f01c6012439887ca817308841cb834900020d3c5838b0b01c6147c083862b0c8a444c3cb879f0e621d143ac91ff2b2a14e40ae80b903121204356418b81c60884000818b033e0d3c58380a1000213c41cb8c2b1e9e06de23c87de833f062c0db82210142097c00080e3093e08845e784f10a5a30ac0cf8bab23be11e41968bad0ba6100cb098bd8831706dc07182210142127c000834106922cf42788097185602ec23c852d033e0cb45d691df0ba6100c0c541bb80020e5c5e741b78442028429380e2833f39dc112819f1cad038e0db834900de038a0dbc00117920d3c0378b0e833f00540d3419180020d3c1a28a2482db040c51741478676286a089c0e314cd03e60008a2a81cb0f3c50640e3800207ac5e440bf80022e3c5958341147502ee000819e8143028418c830e814300041958a2280e7026c01340358bae27c2013c06f02fe009c03980350142129405d838306f622841f29311277e324205dc035265a009c4a2806f02fe189ca8240a1927600d448a8027128a312c4994035804e2514037817f0c4e162c05d8941006a22841c191fb1a1e0284931403581762504013858b128a01bc0588143006a03e451a40bb804e2514037817f0c4e02ec01888cf02860f9417791cd0486051a05dc027128a24ec039806f02fe189c4508ce90706380c32380bd0efe1b841f3823323460764395800a80e7009c4a28073119e01bc0bf80bf11420e0c628893b0c4e5b14323877f0dc208cc0ec803503be22ec7d183e72346002a039c06f02fe02fc450838318a2189c05d81d900e502ee037817f017e22841c18c51004e251431380bb1282191c370823303c622ec170829b04aa162c8f940bf81c6009c4a2814301f20f94467806f02fe0e0405f83ff123a24ec313819118da1cdc3a5813901ca24cc27f811303661412089c06f02fe009c4a280e3119e050c1f280f9127631b405f862707fe0e0409c80e5126613fc0c887590a75039628a851b0d124912071c0bf07fe009c03780e30062075c2c5811304aa03941f2814d1e963f52072c0bf07fe24ec037817f0c4e0dec6368d8b027241cc49440e3817e247449d8027128a250407185b72b6e243a071c0e300de01a405f83ff08821f440d9939308e224ec4a0817f0c4e03941f2837b25a903969c984711276009c4a280e5126657e49988f2881cb01a42208021229d038e4a08273017e0ffc48e8027128a01bc0bf8915265a075c1e280e301ca0f94648814d1b0a4c94253838d29ce5d3c27a891081cb02fc1ff891d00de05fc313837b18da1e2409c869720e603ac49440e38a8e056c1ff862704aa16dc07283e506f6096419f891b247a1dfc0f187b10bf502fe037805d004e25140718255017e2474037817f02da1dd43bc876f0ec61c9c10988a1036e4ea44a0925b121d06de49d804d21d25a9a0b6c027128a439cab48941006e002a071c0bf00de05fc07181d902da25040f189e7117505b61d880be81c702fc03780e302271c0402e40e3817e2474013894500de05fc4a08547026a0b840718383114248b448a83c5053a0134a2a40e3804e251448e806f02fe189c32387670dc22454119922d18a102fe013894500de05fc31388cf070202fc07180f904fa044a071c06f02fe233c1c08027128a038c037817f02da009c4a288cf0702189c89b854d00ba3e8c005416d804e233c037817f0702189c0ec811303b202fc02688cf00de05fc1c0862707ca191c63686e1027208cc05e818318a1038e9a38940817f233c0138945017e07640b680f901c505b60ec8027119e) (ReplayFast.packedGroup 6 0x1332022c045013d01f60228c68808701147e44041808a0eca01cc0450cad00ae022807c80530114369401599e204bc013401380de004c1108001203a005401c8347008205fc00080290396034c7b895210756416408296be805300e41a480410442000400991df0052010c5c2802a8087175c2ee8055005f5a24005402b808200e41a48a8f05aa000400989910052334c10740298442567a00ac03b00820e4c01480390692010400a4029807601041c9847f0442000400991df1f56407410b83ab059206ccb0985412a5e015200ac0b916b1004e01c8347008201bc0bf80150712004c110800100560e4c01d80290b5e16c423f85550c6e0e3cae680550a361a6c2e985cb202e457a015c04100de0e4c03780150712088401d87fd0141005601c8349068e009c00a8221002600ac02185b10aaa03346cc812e80570ea401c8349068e009c00a83ab005604b4279402b802a00e40cc8323064200aa00ac06f002900ae68d82351cb9005600a822100720d1c020817f005200ac07b808d002616c41c9803b08fe00ba046c48924d257149de83aa805f00e4017812503f2047a017cea7063e39aa015c039068e01040bf802900760e4c1108001231a04140d6869525da0284278847f0a423b6a00ac039068e01040bf8029007600e4020802b04420d240178a8f059e0e4c118847f0bfa00543bf8e63199a0e2cb628b2b029a2642015c02b00720d1c020817f011a134c8af8028811b0104110802f00760e4c118847f1cd6005601c822d044a0c7c72180151a4d010e11085ae805f00e4020834702fe0eac09081230f6900ae01c8347008205fc1108001020a35643cd4013807200bc112831f0026010c0158015077900ae015802f1a4a08a401c83231bea06ac00080fd024a3a6a015c02f044a00e418f8013008608b411082bd1ab224141d182e92012023405280b319de007c017822d1a2200e41a3804119f2059c0158d0b03123302015c02f045a350c688803906463424100802b068e00048c694af218a04dc0d383e309ae063c49c83d28087088473084091c8a0af47cf4013807200bc1918225069201041108001012639842048deb20f2004c18b804300220a7a021cdb11c3e29440218d80812709cc01c802f06460c7c1148347008200040558291052a34947448df51b1a41e400980931b82058480b8e16815701bc0558d2500220a72055c3a500720104017831f04520d2400082e3077a3a2483c8013052e389c6e38d9100870614055402f808600bc69280e307523882071c06f044200e41a48043005e38e469280e301f60b9409f83bd00820e2c09a8b2a827f49dc03794b303f903ee021802f1a4a38e409f8273052e03ec6c1413f808600bc69282211c720ad417480390692010c0178d250442038c15f8dfd027e38e409a8e5b00820564b09910f03f905668879498827f0afc30d8d5529b21b6209ad0f322660dca07dc043005e038c1de818d007238e41a38679003e36d2071c043005e0e94692404380de34840088d83007201041a480150086004c71081851b6a02ae0b38990809327b4659858f17fd010e2048e61007200041d1907905c500e603780390082098201cc03900830d3c0204039844201bc0dd847f026a010c0838049000200e440686210c561914a5e87970f3a1e5402a86651dee557c29080a1094e44e43ef8f6f144e2524b1585d314f2355c58240498442000403781031632010617f82210002025c000834104420d3447d82ff008601245db825f0c4e010423f80e3075606cc0e5854113420ce43a983830db61cc4055822f2781038e23f82ff0c4e000416780ab07060dec4d080bf0396101a055d3532a0a02ac5d5404187120d040008221069a23ec17f804300922edc12f804108fe03ec3fe8bd5014241cc8af83ff0a3614e4ae687530ea2181c39887731dee12bc42783b5077e2f642c98baa819742d419982c32d1102260ef81a8808304e40008341069a20f43138041134205345c7837b01122f5423f958b154200c45d593532446573c29285231f9631b2020c00106820d3447d8049176e0bfc1108627070611fc065851b0a420284253851107fe54145ec804117560efc91940cb88fe4d72055c04117b101261a0800100921c2c4d0404981b2088412f834100020e0c0248bd50113078c0ca8bd900823fd45d540498442000406c80970706097c1a08627094a035c25e83b5079204fc5d5402981c608840218341033e00a4050849f0726147423f81588053010c1a0819f0692038c110802913223dc45ac8393011202ac05d83bf08f2012439a87130cca0ff411a8d04815700c41988a8e81130e4c5ac80b9033d00a60148089172e010c1a0834916b2067c1c980ab017303ec5be40ab8052010c044815b01c60f3405c834107260d245ac86370a3e163c59580ab0712565c7a386810f6e057463d40b9a78a0ab41d040ab8682067c110800106ee0dd48ef861b0aea15bc00f801500361ed46be8eb7063e23e2044c22100860d2401480bb0682067c1c980e302b6163c5958089151e030405580df072611e424482d519864d4a044c47906920d0404487bb0cca07ecb1a8d7300aa256400540898a3e18dc1a482212b2e19341c485d32bc607ec0bb40438052088404480a10376032c01d804308fe02e425181d501de122476e856d096d))) (q (q (ReplayFast.packedGroup 6 0x1bc050806f0fbe01b402e80ef0aae18ac009803b1ede58d42e980f9224203ac1ff859d0ada09bc63b800c820301bc04d80e50c5619143cf875900ba01b401d839709de30a43ef94e30a3e0874786800c81cb004c072409b80de18ac322879f0f2a3bdc036855700760e5c1b6939b001a028425391390fbe0efc10e406d80de1e8c197806f013604040368103068a1e8c75292051779040e68181028227008485d410380da0d1403787a3013604047529469176104061088107013601b43d1810102b618ac8aa8381100a2b2c3e48af08137026c080c7a300da0d144dc899c813701b4037815b0f46026c08183ed068a096c41a8bcb174e18ac3e4406d80de00ec089811f0f462c4c31886450f3a199441082210f2a3bdc139807d00aa0b843cf87590f2e1c841c9847f1f32150428d85210a3e06cc5af800d094e457c88f851102022d1c1ff806c823f1e8c0378b130c6200ec322879f0eb21e7433287970c420e4c23f94bd1e2217dc02a8b790ba6047c812800c823f2a24b62898b1a9e2d1c6bc81b30eb6101c802411380de040a075d59f14e503460c08369053901b6026842c80cb40648b180ea801b003403680010f4618ac032806f01a22c3c5e2815304f22a62068c06500de00043d1806d068a2da40a98a8522aa0df459081430127155c0494065802606440378a10801b01b40068065194e188c03780d10002044c04d8bc905c2009c0e583ab071218dc08f91ed0ba617742eb800b195a038c86c90030829047e0008bc900de044c068809b004e01b40e582e1075632845b78065194e0dec1828bf70d9a002c0718cad01eb061c01d40d180de2dbc0328ca715de0e040068c550c461e243b1803b07824a7a059c3c1007501960378065001a315403680b322ea32b4650847d01a200dc054800b0ee61dfc0d040d180ca01b40599175195a175c0068c55194211f41398a672a5a1dfc3c0877d0f0e1c8439887111dee1d64a7e8c87063a31c401d83bf15762ecc98c8431096a149433c40b382262dbc5fb837b0f5a01940068c55016632b42ab8d8700760ed40ab40b380ca2dbc5fb837b0f5a1e443a780a880cb2bbc0068c55007611ec03787ad16de0e0403286870015019603791c3022500360068ca700ca01b4018814300ca32b42eb806d001a329c0188aef17ee00040798bc880cb01b40068ca700ca155c0188aef000201bc6508bc90f5a2dbc1c080751752329203ac03b0f86002a032c00d079a329a006c00d0ec201945fb80d101660ed42b085670a86076403a845115dd02ce068806517ee01b407a8aef00d24a946b480b3011d03d601d800d0ec201b403a8567078631c4a4a809b0422009a068c06517ee01b40ac8cac80cb00343b9806d00ca32b413f80b115dd019600686ef0db61d84036803b00ca2bbc1be80750ace0ed41e18c71292a2dbc32f8001013602f45e480272a56405203ac1e501e9019603a80f503b2078c0328a6680eb01b403480d10ac6159c5b78543076a1a3c097811e80cb01b403493e8801b1dfc0368065001a02c42cb92a5195a11c42fb802f04ca007c81d400d801a2fdc3db862315de01bc5b782ef00ea095c90b83df005e32b203acbf715de0df4311825500022f24847966680cb00345fb83b500ca095403a8aef01ea0df494f875f00021bb4b338bc880eb01b4011910501a20b840894065876a1dfc036806515de01a4058829d195a0b3c01785f880cb00345fb87b7050a32b401783df04ad00363bf806d00ea019400640f580de2dba006c15d02fe01b491b8cad030a48e40068269031a022a006c06d02ba05fc91b8cad247206141f78aef0aba00bc2fc82cf031a03d4006808b0c36169c2f385ca830b01b40e68efc82ff0ed42388f152a5a17dc0f38cad0ba64364005415d80da165c5778143031209a40bf85d30bba002c86c815d086a01bc5b78381031a3f747c88185017a140a0c6c1c527b505760ae806c82ff05fc036418980da00bc0bfc5f708e205760328442805f174c2ee802e80eb01b43bf88091f520194266802308e201d40a493fb088217dc7ee85d30bba5884017406d800200ec0bf815d179201bc5b787ad00da328423f83431fc2009c6818c8682bb05fc0ae8ca718e201b40bcd20d00750576037817f022605fc0ae8c5502f200ec0bf85a500160624650418b8bba5a320c4c06f0f5a01b43e1415d82fe057457789e100de1eb40368ca108fa1e3c91f8665076a00ecb1a91e7001505763f7815d02ff01b48aa4167878a15941434161983e00ea0aec01314cd01b603788ad02c205740b3838316de01b45b4818900aa05fc5b58bc314220ebc380417f806e05fa0c4c62b1aae47e42e98b431ede00ea0bfc0131421059e4f0800113320d144c3416186f64d620aec9a707062c820acc0b1028504fe2ac80070b96477ca6e41378bae320a09ac3c3007504c62eb8c0281db040c076412f84ca536414e412583ea0b2a091c2f921e60de41c481391e8d046e062811a8243147c098411f817a40ea07ec4890c4e338407dd575072503de2eb80f681a7034c0e140f78eea1ee4a2d95f8815300dc38080a90015038e08685591b1d024e0f98092819b14740388f410173057490f40b787ba2f62055c903078d028e5ff81e51655027e0e6807f2b8a02da015c18d055206fc358802a812751ac051408d829a) (ReplayFast.packedGroup 6 0x5740a1831113e22c0c251810b004e13bc32386e103a602f418681e5000607546308ac3096d0576105806d1932050c188862702af0fcc01d4153894e054ca24901482a70dec10540ff80da03fa097c06d0bae2c0a090c6270f121a5c7b18585073a4f0208fc06d000604d42c2411ba32a0942081c06d00f903e6252800c8057027401540818ab2020404282691bc503c617295c52142053c1bb40ef8cd20032036c00100d90346412800c818b019c21f40ad8a22003204dd2ed0019024e8d8800c80935aac4c84025877e00ea00bcbd918962eaa001c10305fe01cc00b800317fe040c1bd8627000207ba00bccb3004a324c0018bff002e05c44f64025800600045ea802500920034253809300062ffc1c5810306f6026c2888ba50a2d024e0008bd5004a000c024800d012631f44f68bff007632cc081837b183e317204dc3ff00062ffc1c5810306f610443008cbc8127129c2608107297e28c2012c00317fe040c1bd8627002e07ba001c10300022f540498afd0006005c4f68025094e0bfc056926906ca0d043538a71018a31f4064809b082244b469d8bd102721d249a48c188137000c00b89ed018a31f4064800117aa024c57e82ff015a0d0453881172d8a1edc1b286a7004a49a431b8cbd01364fdc8ae851b0712457c1d581390679031603e8d030049024e012807d012619ac5ea40938006005c4f68025094e18dc03793ef16fa02b4062838324d232f43c7875b0ede1edc2eb864d22ba146c1c4915f0a22053c1ff95c52246220c8c1400380fa01bc5be800313da0e0c0068093197a00943358bd505da4fbc31b8d031bd231f424c80ee8007024c012866b17aa00347b881cb18fa12640a18de9197a003400193f701e21edc09c95e68127003401280931ee231f424c81cb0cd62f540688fa9187503466f48b7d27de18dc08d8afc8127009400689ed1a0631f424c8c7d18422df2012c0931926009424b849f18fa00344b880f9015900960688025022e2bf44f68385012600045ea8c930c6a047c0068cb30a421e2446685d300de2df40569039110d047e01289ed1926149c0688afd070a024c31a87911e1e2334800874307fe174c1c496cd02722b641ba4025812600045ea80d115fa324c31a8017001a4a1c24f802512823dec9f78b7d02370bb41c0800d1e1e23340c98f0a804b324c00b800d093e4a1c0008bd501a232cc012929308e253a423e8c5c81df3c3c82888cc8127034457e806f16fa0e0408b809301de045e6d193ef01f3036403e40ef992632cc29080d115fa005c4f683852b8e32f2068c0d1197a324c65980db81de00ea068c06f16fa4fbc649800117aa0bb4062800d04ce18d465980d10ba617341ff90ff0a860a9a068c49f153618443db81390e8a1f9c11f40c591da02b6039801713da2df41c18c5d196602b40b08c7c815b041c00b89ed16fa0e0c9f78c5d1966531409994be80fb042c013401780fa32cc00b8bff029a01bc03981cb248901f6056806f00f902b603780730002004c12d8a7080fb32cc5be93ef18ba01cc03e80ad022e2ffa056c1cb19660dec98a87910e4a1bb40098a7105c20eac1c4960701a204e40268ad50a2d01f66598c5d08fa129c649807d17fe0dec7f0407d822e32ca00bcafd000201f43138da327de036400b894080fb2f5431b838b06fa0d7c0f881ef0fe6400409c94e11925009657e807d13da31f406281b9070a368c08d8025025e191c649800d0a361aa4a2e915e80fb01f40568bfe80fb036c07c807c815b036c63e8da315fa0d7c1be878f0f221dbc77b811f024200346f480ac8243368c20881211fd211c41b141218a3614848668c92823f32f429885d729fa448c8bf8c9307fe146c8668de881b7317463e8da315fa036c4f68053070a076a06dc0db0a42324c6f4851b1b462bf40908bff22be04e40f8840e81b7317463e8da315fa04bc4f680db001a047c1be80f917fd036e57e8da3025e27b462e80db17fe0df4911412f870a544a06dcc5d1b46036c91141218a3614846f491b11925047e24c84da81f3147c63e8da3023e317407c80ac823f147c23e9319016a1d4c3a88b7d0e8a3bdc000959517aa04e4aa68f7c822f317423e814d021232f414c8c93236241cc28d83ff072904260a6826706ee42a467b90a081b72bf41c08b7d01b602348ac40f981f22bf41c0810380de2df207cc0f9020301a4006818d029a0e3476780f101160e9c2068fd481f331f4012812113d903be23f8298818f2f641c58c02816b031c05a40e587262644595960916c901ce08b807281370b9c3a482df2142053c7b2409398c632f4ae38c9280fb06c4006406d812601b404d862b00de00ec81080e504e600dc0a98701223209543ce87950cca3bdc03e8055068a267a03ec0131ac652f403e847f10e5039600980ef02860392077c3f5193e11fca5e40e58212434c23f834503fd024e04d809300d9026e037809b0c5601b401d86450f32039407789d3068a0e5c00986212abe146c29093b901420ca48d889f50e2e252a077c06d00de039402a862b0136004c01d83972abe147c290851b001a028419491b121ae4082072c06f00760394a5e409b80de18ac01d809b0c8a1e7433289d32a5a039623f8396813701bc315806d007619143cb879d0e8a199404d80e50202028407783c902f600340db839681df)) (q (ReplayFast.packedGroup 6 0x11fcb32800b0ab2093c006841100ee12942c8912d0f8218fc751424f807611fc9f78fe9007611fcb32800b01be00040d586371ea2174c86c83ff175a12549fa40f3806606b407980a4846f3e8c005401184ce004401795cb049e1edc3a1807907fe142409c912506ee0bec1c49593035501e603c8fe70ab20e249b3800a8457036428f81630eee00cc078c0f1035905960528163006618dc0b29175006206b40e9838b08fa1efa0b2c0d902ca163c0d641d5a51a00ea0b2c0f10066058e01d847f000207ec0d540f18a3e099c0088001005e06ac31b864d0f6e1eecae58665000647e4aa781d28023097c133802f000206ac31b8011001a04242ac807907fe03c43db864d0a3e0e4a084c2e125b6076413387010006002c0b1822a81e31d14008800d18ee0784078831d03524e741c940f18e8a1c84008800d04ce03641c99117027205948928377071a43a430d839b03a6363c363808a802323b40084093953619340f0851b0a3e024a060c47b113a35cc3be8ef707821aac019823703b2150c20f8059035a0f7c052c0010355016613392db1b1e03c461940198c4e0304661401183aa0fbc084801125b6029400c826700b2363ca6c808b029e506c12e837680b3016402683290006156400582b10075075608481d503b20ca4001805921fe174c11b803a83ab076419480030c36156487c81630015044eafb918522b9016602c806f03a501660db82ff0c4e0e0c000810b0176075c01382ed0226076c06487891ec61e44186874f03b201640ea82e125b600cc054800304f6279a02cc1db01920bb41c186270f123d8c18681e5000607643ad87b700b2129c138803304eb427c1da858484e30d9435383830c4e175c9fb851b0a26144409c83ff109609f42df41138706189c0df811302ae070a089c1131f6908e62908a9b29fa08e42e9960f006509be00981ba84db496c01d426ba1b2002a134c189061909860d3838b030d062617782ed0311097e00980c684bb42b400a4259818605dc3f9815284af067c1a0819080db004c03a40598706070c02c81da809301b4024425180da5a6200bc06d002d04de0368136822f01b408b400380da000a072c06d01c900be036802e826301b4098424580da353205bc06d016d028e03680a2815301b405440c180da030205fc06d017d090e036943e817701b405d410f80da043a00ac06d0029057e036815e806b01b401a414780da051a013c06d004d03a603680e8848301b415b409580da025204bc06d012d08260368208822301b4088423d80da0d7211dc06d0671002e036800a847301b4147423580da0cd2119c06d1a6508c603687e2845f01b412041a580da069206fc06d01bd08b603684a8813301b404c422980da5ad2113c06d17190896036841c844701b44bb421d80da1b62107c06d0475082e0368f8a840701b4a76420180da20f20ffc06d06b507d60368c6a83df01b45e041ed80da2fd20f5c06d191907860368b6483b701b462441d780da2eaa0eac06d1599074e0368b4c838701b462741bf80da316a0ddc06d12bd06de03689ca836301b44f441ad80da2caa0d5c06d163106a60368b58834f01b45db419f80da29b20ccc06d0fed06560368ada832701b457b419180da2f3a0c7c06d17dd06360368ab2831301b45c7418780da2fca0c2c06d108d05fe0368aa082f701b44d8417780da28ea0b7c06d14a905760368ae482a701b4532414180da2a3a06ec06d140503660368990818f01b450d40c380da28ba05cc06d13b501f603689a080eb01b452d405580da2752019c06d00fa003403a803319724e4402a8c61007611e4a398c83063a122464c852d1db655c421784f880ab01b4037817700ea2ab4019c06d197201b4037805513e2031c313838300fa00cc31b800d0a3e1c141c480b900da01bc02a862713e20e0c03a86470dc21aa406382ed061a05dc0ec82e107560ae49f4403380da01bc02a89f1070601f403a80c70c6e189c006803319721c14323838902ee1aa4170934902dd00ce036806f00aa00cc4f883830c4e01f43c887430186009c05e800d197240c40e98c98818f01b40a0408d8e863bdc1818f7c80fb01b403e806d011a031c64189f102a6000c0378055070605e2063c06d011a27c40a980030c46036402a8383197200ec1f98d031931023603680c700ea053454a8cb9071a3b3c5ec808d054a018c35b8ecb00aa06348a6897d0116037401382af19063d9c64c415380da01d400080130fde29da063c06d02ba031c60189f106fe320c31287911dee1bb40008bd91676146c0a98312818f01b40ae8c830c4a300c0bf806f00ea01a4018805506f61e4437680c702f505fe036815d1972320c3128c0318c211f408181cb00de01541bd87910dda05ec0268025247905ee036837b030204e480a814082bb01b4601807502ba01bc18e8cb900aa0c4c313837b02f6488c630417b80ea058603780312d8e01ca0aec06d180627c41bf800117b201bc4b480550c4e1e42063c1cb00e501d6036806f00aa189c581807518060df40ae8c99062618d400080c720010576000806d17b218dc03a80c700de01543138b0318060df480081f10a36509c9c8407580da32e4000820b00da05740a18311006601b45ec82ed0c4e2c0c3c483411ec629dc18681d903ca000c7d1807482bb01b45ec82ed0c4e) (ReplayFast.packedGroup 6 0xddc30d96b880634914010c1c5024d005e00b81010062000c01080330a8e005c0628623071a510476780690392015c1c4808f035e068c28d84950c3a26a41bc8255024a4dbc00782ed01fd023e02b8017018a0e34767806900624284232809b045d015e00b80c506ea187402b4021802e0314133823f06ee053c0864017811e008404780310006038c01985d7002e06fc2018165180e498c0f58775063a1d8c34b8227064a384caa481d9017a0c2c8ac800e802f00cc2eb80310006151c311851f189604540e1831d03b6126400b82550876575498681d6802f147c1bb837907120bac17d89a90c6e005a08acc4b093e18d411c87b70ee61e2c2a895f681c7023c133912506ee186c08a408f8062000c09c80e30026067c170811d037e023c019826706ad023e2a382050bae100c1019261011d04760718013033e0b84018800302aa05849168033064a095409a814481c700c400181390002038c01981590066147c00b8c4b0bae4fdc30887b703861d1418e959503b5038e28f81490272099c0718fe72bc60ffc2e991170e961ef43268633001642a419940e3871200c40018c3b01c60764b17800a811f0c741924057871a3b3c0d1800d00ae11940c090a127e60dda034c0c100c60032010c06903063b3c0fb84c30042023a018c031018a0a5c0b68465034618741ba81f9023905b614b80c5071a3b3c03190c92489018e06d80eb011500c6018822502da0a4c18e803122ea00cc893800f00c6100c0df81db0bae02d4013866b03ae18dc151406382da0a4c18e9175006207fc28d81d522fa510413181492e9e086c22f81f91db2018c10e41d580660a940ea8c4b0649075601290b721ea51120b6d175006600c40b6831d000212241128203054a100c0ea8ed6854b089415242a7803a4ea20b6c2a900160a9c8be81f900c700c48ba803300c605b415042a780620aa4005803722ea449c02e81cb12ca08942448033054a0a9c01285fe855300c48ba8579043a17a41558489044a0aa2155d1750af20874019854d0062000438093a904aa013411285bd0ef20a943939290855315e42d78ee4854f0c940fd81a6854b06fc0fd81d6852f03140068619052d0a8e28d82251ea10a5e0fc8ecb0ae905b616782550bae17e43bf877d0ee63bdcafc912322fe000c1ff851b1e7a0894007816d037e40fc28f81af036d05b63b982551e1240fc0d781b1065a02e4060869106e205b20d7c0c5035d083624b84b2824308342e5411f8242047a14ac3ff08590a460798140828f051c0dd428f818202b20ffc46503fd09160d4819503be01d2072c1c901ca0624330849f048a07aa142c00303c6003c07642838272068a140d23f032509fe07c84b884f702cc91f40f382d603ca13cc0f9015909c62e9816b0bba002c0b190d884cb058c0d7403b87f200ea12ec3f10075093e1eb803a843713f429941ff89fa10620eac4fd08350036289800c835f145400641a38a2e00320b6c519001905a6206800c82c71044006414f882600320a6c14f001903ae294800c81b714ac00640c5829a0032060c4a7001902c6000816c812f000404b40a581d6086a04fc01303fd0256139809480ef188c500400f814a05ac03b800f000600cc93183ff0a8e4fbc3c7876f0eb61edc04f8001035618dc9fb83df0a3606b48578112814b01dc00793ef0f1e027c001803b0732074c060841123f611c4062409f8726003403b800f27de058c28f80330eb61edc9d3800b013e174c46686370149027e00793ef2c1e06b407080a480ef003c0018077001a027c0e9839302c6147c23e803300760e643ab8538813f01dc006800f00060e4c0b1851f0066004406d4077801e000c04f81d301620e4c008807701b707540d440b1813e074c00780030066036c058822c81b700cc04f81d302d2361406d81e124d25714033896f0046110206dc0db072505a61c980c1001e000c1ff8c070ede1eec54d81e102d2457ca20851b27ee06aa0b4c40d07fe000c0a795c51b1203c60ec896e8183174c2ee816b1a9e002a04fc41f02d203c411680c10ba605acb44826521b2104c04f8c090115027e209809e8183003c060800282d3074c00780030016177406040f183a6003c00180f10183030401d40f18ba6583c0b5400f81e2003a0b2c4030a4e0d62078c03704bd003e0b280f103a6003c0198169018e0e4c005854d0bba198c5a581ab0efe1df417d953082d300cc0e983930c7602a20b2c165045a004c09580c682cb05a40b280f103a64da43c886ed0eb61edc1c981ad08fa3f840f0800103560e2c60b4169835a0e4c0b4831d03c20fec1c580a482d30e4c07881d308fa05940d680d902e2078400081ab007612244b4838b0ea21e440d18cd5004e0e948018faf09de2e140d78b7e82cb00340b2839281e303c48e980d7020503c68fc816b00660e4c07881a907ee00c406c93ad02ca003425387312cb254b43c387590a8214e40b4851b09621444305888e81e306a41c981e1065a1f8423883b521d500461c9801100ef146c28f8521001a19a40f0401180760e4c00883c90b2600340b2814106aa002c94789af05aa031a008c393007611fc00193ef2cca002c03b824f001a03c40f0849f07e61ff4ab8801106c206b2078c39300020c740d580d9062a03c2127c5590822129447687c1063a411a03bc3930076)))) (q (q (ReplayFast.packedGroup 6 0x5541c191fb07ee025a0aac1b101720fdc196414581821a4208fc033002e002c2a68633023e002c01985d70c4e06842fc82cf0536095402f838307ee06c2099c267070e43e202dc2672bc63f9c233837700b604cc0a680671e5904ce13395e31fce119c1998206823f1dfc3be87731dee044a08ec62323da181c09a84b2807b009401e40d580661e9c353800b00be047413e908a813f189c3c48f63061a076413a405182c610e201ec001028a04cc17f80df0c4e046408f83650f221e2439b8ef71ec600f404f803301aa033c186860905da0554028819082ab233428f819081ab0bfc0ec81e50006427c1da9549048a3e8c00593a70a3e0c9204fc145013e047a01ec11f00260514099803d0066027e2eb80d4807b0bfc06f86270f223bdc1b28737023216cc01c81d903ca000c84f809f01fe0ed40dd819f0c6e28f401e8234813f079400181d902aa18cc11b40398c4e1e247b1830d02160bb417882f30402069c05b809f03ae50d437283bb0071055631381d903ca000c01e8fa3029f08940a1c6870015047e009814502660bfc06f8119032a03740a185dd023e002a0a1c19305fe037c3138142807b03bc0b1851b0079051609982ff01be04640d2815f028a00cc0a78341028d053e08c82510c4e01440a1414b83b603240db405186ca1d2c08c85d30bba002c028800303ca543c1d682230c1643641ff923502c501462ac8050828b04cc08c825105fe057c06f85d70c4e1d6c31b877f0ea647b41c483f70bf60b3c1d581b30a810356099862705fe037c3ad87b70f221d3c0a480d5028a002a0a4c60d05d6182408941458266189c17f80df0f123d8c009830d03b20794001813305fe037c3138fa3033e050e1fb91fa81ab04cc31382ff01be1e247b187910e9e1d6c3db877f01aa4d6c319854d05d6044a099c06f0266046406c80df02824da43d38759072606e4013866b035618dc0a181270a71050e9b4878f0cca1e4477b81b30a6e147c0a28271028648fc0e94145a222193a0a1d36902d609c411481d300e2000a099c0df072604649b487a70eb20fdc2a0412787ee0e4a08cc24d09de040a07fc17f03be030a067c30d00260bb406140938462005406f405f8016017c019408facce0f7c12a802e80e31e3c0cd872503b2311c53781c080af0a040df403f82f603240c3403183ae05bc1a081d2804b00fc0128093006200840378057018e0e4c16a851f07ee499a02bc0210702009402b803f012601c4000803101fe005406783f704ad00960008031007e03fc010806f044a023c012838104ae034e312814a804b074c0128392819f04e431280ce811f089400a8071006200fc07f86250042015c04781390702033e08c93d080e3005c0a1405f843a035201fc001021900560678031002a080c1498133007e084415d403f802e050c000803f05fe000c01081e5019e0054018829304060e0402b813900e203fc093918d0292091c2d3857d000e02040e6805f01a60a240134133819e00c4010803f07020054101800300ae04e403880ff02920a4c00b81e50286395c2d3857d000e020402f80d309f23942093c1fd0b62395a086c10b0219033e0938003004200fc1c080150002188c06781d7026607ba067c03f002a000406741278002064401f8015019f0d0c086822e818b0bfc04b403f819e00fcaae8392807f005401f806f03c100fe01f80cf018a0004086849f0a3a01bc0d59575252504363858026819f00fc00a800300de078411481a903a63d34398875310fa0e4a01fc01702860044049806f04bd00460378010802b01bc039810d044200040ad81071ee2072c04980cf007e005410c82250912088c8628e291d7a5b04697410d802e040c1088225021904962ee800a823b178c31980d5153e47b2010c021002e04561fb81928043005c0c980310a3e00840ca938d00ad009628f802528dd043603785b1091203b40fe8e4e8043005c01080c5041e043408a800a818b031407c8912822b005c1938192821b005c0a1800102fe18dc010870b004e083c0c9803100ae147c09c951102ba24341b8802f1ea1008600b8143032600c41fb83270016020400380211569040600980dc81ff03fc080800a81ff18cc07f4101802e050c2ac810100de06a2080c031064a147c00b8143032a189c1c087911dee04041ff85c90ba6193432995d10c6e0e2409c8699034d040600b819500620d943a58325222e04e402b40ff864a00c428f8017032a17749d387bb0cca545403a806f011e4da41c088cc81c70ffc4ae409380ae04e4047806f26d2005c0a180310002024c0c98191064a0d941c0863705da12643a5878906861e3c3998509004e19942a183ff039617242e785d323122a72049c0310a3e005c0a180010272023c03793690126069c0ca863706ca0e043a588cd222e174c2ee83ff04d5024e018851f002e050c00081490272478c3a3874b0d2e1ef41b2869f274e05fc013800b1e8e072c2be83891345023e0378017028600c40a081a90726023c28f8057027205248f1874b0f7a4e9c005857d000e073402f82e704363ea410884fb29f100c60628030811f01bc0d484990726147c0e9847d002e050c00081ab0c6e074498c8bad00161d441ff85591dee17242e9809280af49140e581028063005c0a180570062053c0d781a308da33b202bd62106f2) (q (ReplayFast.packedGroup 6 0x5c00e837b06be03c403b401d8c4e0dec01b800b07ee1a1a00bc00d06f6189c00b8037029d005e1bd835f002e076403b401780060dec00b817903b5005e00682e10006189c1bd87910dda1d6c3db847d23f600740008016803b05e409b40178542023c0268d48801b0014313837b0c8e1b843d387370f221bb43ad87b705fe029c0ec800d003a11f400b8003050a01240ee814700ea06646a482870162013c303849b202a0f7c4ee85e10279005e1bd8627002e0a6c16783b6802f0dec313819b002d007617f80ba802f09541bd835f0c4e017c0a892ac801b0dec17f80050c4e191c37080a703b21e3c3b78017003a09546368139004237ec060800d0346036c07583ff02c6571401982a10b824d1c21b8543026500861af8020803b0dec17f80050c4e191c37080a7003a06ec142961300660fdca82401d86f60bfc00286270c8e1b8405381d9053e013414d82dd0d8e004c313837b000a1e9c35387910e860bfc0a380750d2605cc09c8068802f0dec17f80050c4e191c37080a703b21d6c3bf85d3002e0a6c16783f70bf5005e1bd82ff06be001431386470dc2029c0ec87910dda0954162909318da0e2409c80170496007404180691bf600860dd819d05090076ae291ca802f0b142e9837b05fe001431386470dc2029c0ec846d002e0b3c1a9401786f6189c15080610116036cb1980ef07ee034a00ac00505fe0654104917102b9001600a801d0256005400b8021030e0b0400e82e1000600ac0c780930086009c0e583ab071201940f683c5000a146c02e851f07fe0a3a02ec3c50c4e1dc491987230ec61a5c1f040058a720014ae640438006005400b8021030e00ac0c783c501260b0405a929b0e6a1cc4392875308524c641ff851b051e090a015c015155a0072010c01d002a0bfc09580210002096c03940218c4e005400b801d06f604ac00187910dda0b841108273013201dc11183d1044a122443a81cb03ba343c714809d0d8a225c1d5401d802a005c31382ff002601d40cf817702160dec19f80f50f2200043db80a10dda030c07080f6802b009400a862705fe00740198001002602fc0c480c3242e037200ec01d017a005431382ff0002004c05f805d01ba030c0e594c903e1007600a80210c4e0bfc015801d0002004c05f809701fe04ec06e402b802a008431382ff003a025c05d81d9033603b2010c2ff04620e040104015802a010c019802b05de189c1fb8115242e00040c84015802a189c01282ff0462470c0a140438056189c17f802504621e44376875b0f6e000405683f70085023e04781a6815b023c0c840438c4e0bfc0128231002a52cc2d281428057189c17f802504621d6c3bf87a70eb2056c0c382c1030a0fdc96a853901a6146c2918243018202b41ff802b0066058c10a8043031d00ae313875b0efe175c30085fb042a00aa049ce7d0581005617f8093002a053403bc00300ee002c313878f0eca480c2b18567006618143068135044600040c3826101de04720a6c00303ca065417f809302f1051601280de81ef030407b413b85ea0e2c31b80e103e2047409c811e81ef405407b8b3a826715d4001412582f2000a091c03304aa05f4005411f82c609940d186190dfd044e31b8113024a47b2074c1d904e6122c074823701fd044e31b879123da1bb42e985d70226599a08ec1630ab243642e785d304aa0b42089cce5006503de09c851b001903d63f9804481df069c0708324819f032410640a78002004c0a380ce8123146c28f80ee80ff076c0a58f4080cf14bc0d14063837e089413d4059844a47ea01dcf331e2610e201ac001002e00d40aa801700fa06c401a80330232015402c8063007609543128017249a147c24c81230b72019a031c033002e00d402c825502320154312807d0006151c031851f0932048c033d3f71ec208aa031c0330012076407a800280b3005c03e80410ee61dfc1fb85f6808357e400183f703f600ee0fc8008803b189c32386e10002033a004c009029a01fc04380a70c3a00ec170839b06ee099c019825503d2003c30d9441010a005c0d1800d00c60ffc28d81c9054200742ba800321ce4d1c3b783830f7600d4326403b80120e6c0a6837704ce00cc043933504aa07a4007807f014e186c30b861d2882021400b81a3001a018c1ff803b0006151c87393470eea0e0c3b180490ac500ee48392512d95002600482dd04c60a6a004cf3d001e005c07b861b05f6010402c803b0012186c02080590c3a0a6c1b881128013186c30b861d05c20b94ae2901d00ce000c31380ad0a365d3c03180090121019e001803307fe4eeca0f85a3043a16a403392628227068c9df800c81230f6c10e85a9119a019e72c83830091010630e896f00ce571414f816906e2068a01dc61b26da186c2ba803300760a9c483403b8c3608942ba83b505f6003c31380170af23e8c09d95052a5a0e0c3bf87810efa1e1c0d8807d036e015439087310e223bdc3ac93f7071e10c42578d790a4a0e440488041007503de79e800f026600cc00b85d7023e0514001811301ee04740aa40f78bae06ec02493a3146a1d8c12a80f722fa18dc03e411d802e046402a949100fa18dc07b876304d9044e2a385d70c4e005c1c182130f121d6c8f9876f0d2e1edc12a811322fa0dcc31b81c90712046411d811d034d05163138fa3028a) (ReplayFast.packedGroup 6 0x70c0df81d70fe6063a00bc005023207841c981ad0fe606aa00ac0050232070c7f081be8017040c00a85e9043a002c00b802080470e0c01a4017802a002c011821d0bd2009400b806f01fa00043f780df00b1002e002801705ae008c00a821d004a00cc00b800b00de000c9f78027001e0b84af982130069009e06f8277022a47ea011c017002a01bc011802700064fbc0008211043a001408c800b0066153411687a70f22498c3a583ff01ca03e4033402785ae0012011c015043a17a400b806f004603f400087ef04620162011c015043a17a4010c489044a169c772401d823203e40b1828b004100560818001002e001400e82d702320fac2d380030016001408c8023002a080c1498ed104ba092200ac0050b66046407c811f02c602dc010918d0516005423685cd043e405c17140238006002c0028119004614041498f2300a20ed40f340238016001408c802104065992010c16304f1007600082250912001408c83eb003a005c005806f00420b84173870b00d600a2010c00502320894244801707d60074005806f0042008c0e580270b4e1fbc7eb802981be00643434027844a1224005800502323b1c127823d03c20e0c2ee82cc8047005c002811907d6007404380050232035c082890880430894244800502320fac005802100460eac844807b004e3bd480b82b30136169c7969120804f002c090867b0565008e00b800502320fac00e81cf038e04a409690c90116009c06880290b4e008c129402996f6046a010c00502320fac00e8021039e071c864808b004e03e4b34827e804f0894244800502323cb41018d2901cd00861128489000a04641f5800b075601ec010957b1d8e093c0f54021a11200142d381212242405c2c1401d802e0884005806f000a046401384f9000212241128ec519b600b4025824f03c2070c0f581ef03a217745d9851b0406149476f8059058e06cc0de827908ce3c841c083910052388a00bc017000a04642d783eb003a004c00585af000a04642ee811101563b4c0da8ec6803b00146158102802f01bc0058003000a046400980a1012e0444357400d801a064a00ac0851f010036290815c800b01bc0068015028a00540378017000a078431a81a926d20e4c012875b0a423f8406c87b70c9a03ec0668270802f003401e8015801a01bc1188005035a05040799369000206ac31b838b0f2247b437691b9005d0036002806f001d001600b8021001a00540c682e1030e00140bd803f05fe08b4313802b0eb6191c0ec87b70d524fa4026817503660eac1c49367001600dc0924017801a007400ac017060e0054002838300720b841374039802a00d40028267005e000403e863700aa0a7496d805b03b20e241cd864f0f6e1d8439883410376011c08480030196059c36381b6802f0054000862705fe1e3c32387890ede1b8434b8039002e0c940c882ed012e0c3417081d900124b6c24c954900662394054855f000500e600286270eb61dfc00a8001008601041338039047600bc31b88cd23da02441c4814b00b611f48ee8d688073005402086270c8e1b843ad87b700720bb418681d900120fbc02d83892b2d00e600980410b66189c3c486970f221d0c3ad87b7002a00040d380c300f20b841ff92db273a00e2020c6270c8e1b84354878f0ede1d6c3db8045002a00040198149006a001400481d9061a032411d8013008218dc03a825522ba0b841c4820b053a0c6c1d540458c4e1d6c3db878f0ede1e4428f80330bae0fa4ae8948522fd010e02180330c4e191c370878f0ede1d6c3db80150002072401a814929fa175c0fa88cd0192147c18681d90011010e00286270f121a5c3ad87b7002a00042d98267039200bc54d88cd03ea02e428f80c9001200e60ec8038802b0084002862705fe037c01e886100290086010806d0042003417f80bf04e6010c01082ff007a0282021c001092e00840028c21021d008602181e5000607640108273007a0e04002862706ca1d6c39b87b7008a0124019804f00ba53f40d8405d809e09cc010803d008607640f2800306ca1cdc1c08627008a012406480cf076a45e406a404f84e6008401e804303b20794001800506ca1cdc1c08627008a012405c80c91f460352024c005213e0ed437e8f4d01710116313832503ea45dc11b4043804209cc01e8381000a189c021832500aa07d41b287170eb61d2c7b187b722ee53f454d800b0066174ca488559034e0bb4186804521b20ffc7798162808b001410987250d9e0e0417f809500fe43a4932828c808700141398021007a010c05c849703620e0431383650eb608543a087b70c6a148416d804480870e0431380c906ca1c5c39b8f63278100861c0802100570034002803f0c4e1e247b1800104d1008600682c10c4e0e0417f80a303b20fdc7d18142803b0bfc05f400d86f60014313800d00021e44376875b0f6e06c40c886370039005e0028250801b040c006862706f61e44376875b0f6e0bbc1af8017032a000413091cd011e00ca00bc001000a005c1bd862700fa0e2c0894017801a189c1bd86470dc21e3c3b782ef01920c3400080170066175cb4680e902fd005e17780c906f6027c092400d820e189c1bd80050f221bb43ad87b7001a005c07a80b9000207240f7801d8716062c1ef966722ba048a00bc05502e207d2006c00d05c2))) (q (q (ReplayFast.packedGroup 5 0x36004800100de003c313800b001a000c01b8028801b01bc0078627001200040068021044a02cc91e8f3b002601340ec93e9004d00360058005001a001e003801c801b01bc007862700121e443a786470de61e240008189000a03e4019854729a207640f1802705c20a6c12a91f30b8204c41ff828321e10026005806f000a00340078009002a004401980050c4e006c395800308021e3a00dc03303b207e4ad48002802b15641338d8f0d8e309a004c06f001a003c01280050232002c004960f0ba600541c18154802b0024006800b2c1e174c0028025115201bc0078627023200040e480050232233410180f929710026037800d001e00040198009002301bc0068023001d002631387910e9e001408c81c90bae233428d820304f200241ff8c0703f2000a006c03100360094008806f01be00bc3d387270066001408c80010392001408c80150bae0554466851b0406003413c8053052900c60088224805f0044112801b002201bc01280df001600bc00a80310b4a42941da802b8056001408c8fe1048248f2017c011004a007a015c0570361006e008802500de00ba008c06f000a006c31380110055006e000800b00de001400d83930076095c4d78002803701bc01280df02ae009403780df0036000c002811903c205740f28f3b007e0ed405e803c8037001400d8615001652e4395402b82d6049c015401b80de000400d800327de00e401d8005004a037c08c8041017a00fc1fb8034808301bc000801b00064fbc01c803b000a009406f83cb007900fe03793ef000a000c1fb91fb0a0600440b5403d800a0464068820307ee3fa201dc005004a037c08c83930322064c0f2950f0a060eb43c883b5017a182c25e80d10c3a080c046403980360094112801f80de4fbc06f8039003e005201cc06f27de000c0c980630361007e03793ef01be001408c8039003e3f8405c4039800a046401acfe102b9007e03793ef000602cc51e401b803607cc00d8fa30015006e037802501be00040058005023200c400d800301da16c4ad480331e76020409f8007076a085c01d909880370014018806f004a037c000800b02321554395801f1fca006c6748fd3015e004405284711d86189cb3d403180de0094000802d005f189c08b80fb005e3f5c2448018805f05ac015402d806200b406f8101000a046401781e1072603646c5807102d500be3ad87b70c8e1b44002811904ae043c044807102a653f4019402d81be000cae5877f017604040fe80ed005a031c5138392805b0314513847d046616c46c092fb1c9d00ae002811903c20cb41c940298026009e002811904b2067a010c0050232) (ReplayFast.packedGroup 3 0x24019400d872606ac0938cf280130cb40719506800f001408c80030012002c16081ed07ee0cb4a8385d320c204c2001c0090002002c0378005001a08c40078011000e00cc148818900260ed41e48d0f0005004e00280070c4e191c370803301f2034405e830d03b2019c39583ff0006498c0f2812e8023003c004806f001a08c400280f90002002c24482251fb6006432380210dc2005c016818900560ed4068801f032e45e2007c001021a0012006c00501f20024005806f0232003c006822d06f653c400882c103da39f40c78243076a0cb429c81310ea6004c3908fb0802703e408c82792ce60a2a008c1610009)) (q (ReplayFast.packedGroup 1 0x1408c80010006001c00481e103d607bc313837b01c1002600380050232000c10180010392002c037800d0c4e0dec00481911ffa2cea004c3f70532) (ReplayFast.packedGroup 0 0xde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44522 : (runProg 6 (evenMask 217) (s44522,get4 s44522 0) p44522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s44522 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4223,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z922,Z5069,Z922,Z922⟩,⟨Z1874,(R Z5579 u124 124),Z1874,Z1874⟩,⟨(R u57 Z2935 57),(R Z7270 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4687 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1087,Z5198,Z1087,Z1087⟩,⟨Z2048,(R Z5781 u124 124),Z2048,Z2048⟩,⟨Z3386,Z7679,Z3386,Z3386⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z4838 u100 100),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨(R u28 Z1289 28),(R Z5305 u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2313,Z6757,Z2313,Z2313⟩,Z3635⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4941,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),(R Z5410 u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2638 u52 52),(R Z6957 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3828⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4289,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z970,Z5092,Z970,Z970⟩,⟨Z1925,(R (R Z5673 u100 100) u112 112),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7421 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4749 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5220 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2099 57),(R (R Z5821 u112 112) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3451,Z7771,Z3451,Z3451⟩⟩,⟨⟨Z577,(R Z4869 u112 112),Z577,Z577⟩,⟨(R u28 Z1347 28),Z5332,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u63 Z2407 63),(R Z6816 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3672⟩,⟨⟨(R u71 Z739 71),(R Z4964 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),(R (R Z5452 u100 100) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2664,Z7038,Z2664,Z2664⟩,Z3866⟩⟩,⟨⟨⟨Z184,Z4379,Z184,Z184⟩,⟨Z1003,(R Z5129 u100 100),Z1003,Z1003⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5700 u100 100) u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3059 121),(R Z7520 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z450,Z4770,Z450,Z450⟩,⟨(R u71 Z1167 71),(R Z5253 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z6029,Z2189,Z2189⟩,⟨Z3506,(R (R Z7813 u44 44) u52 52),Z3506,Z3506⟩⟩,⟨⟨Z615,(R Z4892 u124 124),Z615,Z615⟩,⟨(R u28 Z1396 28),Z5364,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6875,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3722⟩,⟨⟨(R Z783 u32 32),(R (R Z5000 u100 100) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1724,(R Z5479 u124 124),Z1724,Z1724⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7126 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3981⟩⟩,⟨⟨⟨Z289,Z4571,Z289,Z289⟩,⟨Z1049,Z5160,Z1049,Z1049⟩,⟨(R u71 Z2013 71),(R Z5748 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3327,(R Z7586 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u66 Z486 66),Z4793,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨(R u96 Z1219 96),Z5279,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2233,Z6685,Z2233,Z2233⟩,⟨Z3570,(R Z7846 u52 52),Z3570,Z3570⟩⟩,⟨⟨Z657,Z4921,Z657,Z657⟩,⟨Z1450,Z5385,Z1450,Z1450⟩,⟨(R (R Z2581 u52 52) u54 54),Z6894,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3776⟩,⟨⟨Z877,(R Z5034 u124 124),Z877,Z877⟩,⟨Z1790,(R Z5524 u100 100),Z1790,Z1790⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7172 u52 52),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4093 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4235,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z941,(R Z5076 u100 100),Z941,Z941⟩,⟨Z1895,(R (R Z5656 u100 100) u112 112),Z1895,Z1895⟩,⟨(R u57 Z2941 57),(R Z7285 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4713 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1098 u54 54),Z5202,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z5796 u112 112),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3415,(R Z7703 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z547,(R Z4843 u100 100),Z547,Z547⟩,⟨(R u28 Z1302 28),Z5316,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6762 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R Z4945 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z5421,Z1553,Z1553⟩,⟨Z2646,Z6987,Z2646,Z2646⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4299,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z975 28),Z5096,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5681 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3018,Z7463,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),Z4754,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z5226,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5828,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3458,Z7788,Z3458,Z3458⟩⟩,⟨⟨Z585,(R Z4874 u124 124),Z585,Z585⟩,⟨Z1379,Z5336,Z1379,Z1379⟩,⟨Z2438,(R Z6852 u44 44),Z2438,Z2438⟩,Z3689⟩,⟨⟨(R u71 Z746 71),(R Z4972 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5459,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7078 u44 44),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4415 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1015,(R Z5134 u100 100),Z1015,Z1015⟩,⟨(R u7 Z1984 7),(R Z5715 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z3228 63),(R Z7553 u44 44),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z459,Z4776,Z459,Z459⟩,⟨(R u71 Z1174 71),(R Z5261 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2212 u44 44),Z6281,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3524,Z7826,Z3524,Z3524⟩⟩,⟨⟨Z628,Z4905,Z628,Z628⟩,⟨(R u28 Z1403 28),Z5368,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u57 Z2515 57),(R Z6880 u44 44),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3738⟩,⟨⟨Z795,Z5008,Z795,Z795⟩,⟨Z1755,(R Z5486 u124 124),Z1755,Z1755⟩,⟨(R (R Z2766 u118 118) u125 125),Z7144,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3991⟩⟩,⟨⟨⟨Z293,Z4601,Z293,Z293⟩,⟨Z1064,(R Z5172 u112 112),Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z5757,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,(R Z7608 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z503,Z4799,Z503,Z503⟩,⟨(R Z1231 u120 120),Z5286,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2239,Z6725,Z2239,Z2239⟩,⟨Z3585,(R (R Z7851 u44 44) u52 52),Z3585,Z3585⟩⟩,⟨⟨Z664,Z4926,Z664,Z664⟩,⟨(R Z1471 u61 61),Z5391,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2589,Z6898,Z2589,Z2589⟩,Z3784⟩,⟨⟨Z901,(R (R Z5040 u112 112) u124 124),Z901,Z901⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R Z5530 u100 100) u124 124),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7211 u44 44),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4257,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z950,Z5080,Z950,Z950⟩,⟨Z1905,(R (R Z5661 u100 100) u124 124),Z1905,Z1905⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7292 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4735,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5208,Z1103,Z1103⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z5803,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3427,(R Z7719 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u28 Z554 28),(R Z4852 u112 112),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5320 u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6791 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3654⟩,⟨⟨(R u7 Z716 7),(R Z4950 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1571 63),(R Z5443 u100 100),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2655,(R Z7007 u52 52),Z2655,Z2655⟩,Z3840⟩⟩,⟨⟨⟨Z160,(R Z4323 u100 100),Z160,Z160⟩,⟨Z982,(R Z5103 u100 100),Z982,Z982⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5687 u100 100) u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),(R Z7483 u44 44),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4759,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),Z5231,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5839 u112 112),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3472,(R (R Z7792 u44 44) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z595 u92 92),Z4879,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1386,(R Z5354 u100 100),Z1386,Z1386⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6859 u44 44),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3708⟩,⟨⟨Z754,(R Z4977 u124 124),Z754,Z754⟩,⟨(R u1 Z1672 1),Z5467,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z7093 u52 52),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z3879⟩⟩,⟨⟨⟨Z263,(R (R Z4505 u100 100) u124 124),Z263,Z263⟩,⟨(R Z1021 u92 92),Z5142,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1992 7),(R Z5725 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7561 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z478,Z4784,Z478,Z478⟩,⟨(R u56 Z1186 56),Z5269,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2220,Z6473,Z2220,Z2220⟩,⟨Z3534,(R Z7830 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4910,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R u28 Z1410 28),(R Z5375 u112 112),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u57 Z2524 57),Z6885,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3758⟩,⟨⟨(R Z806 u112 112),Z5016,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5494,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R Z2771 u125 125),(R Z7159 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4643 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z5181 u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2030,(R Z5766 u124 124),Z2030,Z2030⟩,⟨Z3359,Z7626,Z3359,Z3359⟩⟩,⟨⟨Z518,Z4805,Z518,Z518⟩,⟨(R u57 Z1244 57),(R Z5292 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6731,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3594⟩,⟨⟨(R Z676 u46 46),(R Z4930 u112 112),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1490,(R Z5397 u112 112),Z1490,Z1490⟩,⟨(R (R Z2608 u118 118) u122 122),Z6911,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3801⟩,⟨⟨Z905,(R Z5052 u124 124),Z905,Z905⟩,⟨Z1819,Z5542,Z1819,Z1819⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7225 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4269,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z966 u67 67) u81 81),Z5084,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R Z1921 u69 69),(R Z5667 u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2961 121),(R Z7366 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4740,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z5214,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5812 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3441,(R Z7727 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u28 Z563 28),Z4862,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1341,(R Z5325 u124 124),Z1341,Z1341⟩,⟨(R Z2347 u125 125),(R Z6804 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),Z4958,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1581 96),(R (R Z5447 u100 100) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2660,(R Z7031 u44 44),Z2660,Z2660⟩,Z3860⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4351,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z997,Z5110,Z997,Z997⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5693 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3032 57),(R Z7499 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4764,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z5249 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5848 u112 112) u124 124),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3500,Z7803,Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z4885 u112 112),Z599,Z599⟩,⟨(R Z1390 u92 92),(R Z5358 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6867 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3715⟩,⟨⟨Z771,(R Z4994 u100 100),Z771,Z771⟩,⟨Z1715,Z5473,Z1715,Z1715⟩,⟨Z2738,Z7112,Z2738,Z2738⟩,Z3883⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4535,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1038,Z5153,Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z5734 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R Z7566 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z482,Z4789,Z482,Z482⟩,⟨(R u56 Z1201 56),Z5273,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2225,Z6653,Z2225,Z2225⟩,⟨Z3550,Z7836,Z3550,Z3550⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4915,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5380 u124 124),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u121 Z2544 121),Z6889,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3762⟩,⟨⟨Z864,Z5023,Z864,Z864⟩,⟨Z1782,(R Z5504 u124 124),Z1782,Z1782⟩,⟨(R u56 Z2828 56),(R Z7167 u44 44),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4077⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4665 u112 112) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5193,Z1079,Z1079⟩,⟨Z2041,(R (R Z5772 u112 112) u124 124),Z2041,Z2041⟩,⟨Z3376,(R Z7632 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z529,Z4809,Z529,Z529⟩,⟨(R u121 Z1268 121),Z5298,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z6746 u52 52),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3610⟩,⟨⟨Z680,(R Z4935 u124 124),Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),Z5403,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2613,(R Z6928 u44 44),Z2613,Z2613⟩,Z3808⟩,⟨⟨(R u66 Z909 66),(R Z5061 u100 100),(R u66 Z909 66),(R u66 Z909 66)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5566 u112 112),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7261 u44 44),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4183 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4227 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z5071 u124 124),Z926,Z926⟩,⟨Z1879,(R Z5582 u124 124),Z1879,Z1879⟩,⟨(R u57 Z2936 57),Z7278,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4695,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5199,Z1088,Z1088⟩,⟨(R u56 Z2049 56),(R Z5784 u124 124),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3388,(R (R Z7683 u44 44) u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z544 u67 67),(R Z4839 u100 100),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u28 Z1291 28),(R Z5308 u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6759,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4942,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),(R Z5413 u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2642,(R Z6969 u52 52),Z2642,Z2642⟩,Z3829⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4291,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z971,Z5093,Z971,Z971⟩,⟨Z1928,(R Z5674 u100 100),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7440 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4751,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5223 u100 100),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5823,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3452,(R Z7778 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z579,Z4870,Z579,Z579⟩,⟨(R u28 Z1349 28),(R Z5333 u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u63 Z2409 63),(R Z6835 u44 44),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3674⟩,⟨⟨(R u71 Z740 71),(R Z4967 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1640 96),Z5454,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2665,Z7048,Z2665,Z2665⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4403,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1006,(R (R Z5131 u100 100) u112 112),Z1006,Z1006⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5703 u100 100) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z3060 121),Z7534,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z452,(R Z4772 u100 100),Z452,Z452⟩,⟨(R u71 Z1169 71),(R Z5254 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,Z6081,Z2200,Z2200⟩,⟨Z3509,(R Z7815 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z620,(R Z4896 u124 124),Z620,Z620⟩,⟨(R u28 Z1397 28),Z5365,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2507,(R Z6876 u52 52),Z2507,Z2507⟩,Z3733⟩,⟨⟨Z785,Z5003,Z785,Z785⟩,⟨Z1726,(R Z5481 u112 112),Z1726,Z1726⟩,⟨Z2758,Z7127,Z2758,Z2758⟩,Z3983⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4575,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1051,Z5161,Z1051,Z1051⟩,⟨(R u71 Z2016 71),Z5753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,Z7600,Z3328,Z3328⟩⟩,⟨⟨(R Z489 u73 73),Z4794,(R Z489 u73 73),(R Z489 u73 73)⟩,⟨Z1220,Z5281,Z1220,Z1220⟩,⟨Z2236,Z6705,Z2236,Z2236⟩,⟨Z3581,Z7847,Z3581,Z3581⟩⟩,⟨⟨Z658,Z4922,Z658,Z658⟩,⟨Z1461,Z5386,Z1461,Z1461⟩,⟨(R (R Z2582 u52 52) u54 54),Z6895,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3778⟩,⟨⟨Z879,(R Z5036 u112 112),Z879,Z879⟩,⟨Z1791,(R (R Z5525 u100 100) u112 112),Z1791,Z1791⟩,⟨(R u63 Z2836 63),(R Z7198 u44 44),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4247 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z5077,Z942,Z942⟩,⟨Z1897,(R Z5657 u100 100),Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z7286,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4715 u124 124),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1099 u54 54),Z5203,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5797 u112 112),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3422,(R Z7708 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u28 Z549 28),(R Z4844 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1305,Z5317,Z1305,Z1305⟩,⟨Z2334,(R Z6777 u52 52),Z2334,Z2334⟩,Z3649⟩,⟨⟨(R u7 Z710 7),Z4946,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1566 63),(R Z5424 u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2648,(R Z6988 u44 44),Z2648,Z2648⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4305 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,Z5097,Z976,Z976⟩,⟨(R Z1946 u46 46),(R Z5682 u100 100),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7479 u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4756 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5228 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5830 u124 124),Z2136,Z2136⟩,⟨Z3469,(R Z7789 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z587,(R Z4876 u112 112),Z587,Z587⟩,⟨Z1381,(R Z5338 u124 124),Z1381,Z1381⟩,⟨Z2440,(R Z6854 u52 52),Z2440,Z2440⟩,Z3691⟩,⟨⟨(R u71 Z748 71),Z4973,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5462 u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R Z2715 u100 100) u120 120),(R Z7080 u52 52),(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4487 u100 100) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),(R (R Z5136 u100 100) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1986 7),(R Z5718 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z3231 63),(R Z7557 u44 44),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z461 u2 2),(R Z4777 u112 112),(R Z461 u2 2),(R Z461 u2 2)⟩,⟨(R u71 Z1175 71),Z5262,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2215,Z6329,Z2215,Z2215⟩,⟨Z3528,(R Z7827 u44 44),Z3528,Z3528⟩⟩,⟨⟨Z629,Z4906,Z629,Z629⟩,⟨(R u28 Z1404 28),Z5369,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u57 Z2516 57),(R Z6881 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3739⟩,⟨⟨(R u96 Z796 96),(R Z5010 u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u66 Z1756 66),(R Z5488 u112 112),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7146,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4031⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4603,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z5173 u112 112),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u71 Z2022 71),(R Z5759 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3353,(R Z7623 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4801 u100 100),Z514,Z514⟩,⟨Z1235,Z5287,Z1235,Z1235⟩,⟨Z2240,Z6726,Z2240,Z2240⟩,⟨Z3586,(R Z7852 u52 52),Z3586,Z3586⟩⟩,⟨⟨Z669,Z4927,Z669,Z669⟩,⟨(R Z1472 u61 61),Z5392,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2590,(R Z6899 u52 52),Z2590,Z2590⟩,Z3786⟩,⟨⟨(R u66 Z902 66),Z5043,(R u66 Z902 66),(R u66 Z902 66)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z5533,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7213 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4259,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z952,(R Z5081 u112 112),Z952,Z952⟩,⟨Z1911,(R Z5664 u100 100),Z1911,Z1911⟩,⟨(R u121 Z2955 121),(R Z7303 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4736,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5210 u100 100),Z1105,Z1105⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z5805 u124 124),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3428,(R Z7723 u44 44),Z3428,Z3428⟩⟩,⟨⟨Z557,Z4853,Z557,Z557⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5321,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6801,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3656⟩,⟨⟨(R u7 Z719 7),Z4952,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1572 63),(R Z5444 u100 100),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2657,(R Z7018 u44 44),Z2657,Z2657⟩,Z3854⟩⟩,⟨⟨⟨Z161,Z4329,Z161,Z161⟩,⟨(R u28 Z984 28),Z5104,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1951,(R (R Z5688 u100 100) u112 112),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7484 u44 44) u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4761 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5233 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),(R (R Z5841 u112 112) u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3489,(R Z7793 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R Z596 u92 92),(R Z4881 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1387,(R Z5355 u100 100),Z1387,Z1387⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6861 u52 52),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3710⟩,⟨⟨Z758,(R Z4991 u100 100),Z758,Z758⟩,⟨(R u1 Z1674 1),Z5468,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,(R Z7103 u44 44),Z2719,Z2719⟩,Z3880⟩⟩,⟨⟨⟨Z267,(R (R Z4507 u100 100) u124 124),Z267,Z267⟩,⟨(R Z1022 u92 92),Z5144,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1993 7),Z5727,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7562 u44 44) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z479,Z4785,Z479,Z479⟩,⟨(R u56 Z1189 56),(R Z5270 u112 112),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2222,Z6529,Z2222,Z2222⟩,⟨Z3545,(R Z7832 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4911,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u28 Z1414 28),Z5376,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u57 Z2525 57),Z6886,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3759⟩,⟨⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨Z2825,(R Z7163 u44 44),Z2825,Z2825⟩,Z4059⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4653 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z5183,Z1076,Z1076⟩,⟨Z2035,(R Z5768 u112 112),Z2035,Z2035⟩,⟨Z3372,(R Z7627 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z519,(R Z4806 u112 112),Z519,Z519⟩,⟨(R u57 Z1245 57),(R Z5293 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6733,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3596⟩,⟨⟨(R Z677 u46 46),Z4931,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5398 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2610 u122 122),Z6912,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3803⟩,⟨⟨(R u66 Z906 66),Z5057,(R u66 Z906 66),(R u66 Z906 66)⟩,⟨Z1822,(R Z5549 u124 124),Z1822,Z1822⟩,⟨(R Z2877 u127 127),(R Z7244 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4143 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4271,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R (R Z967 u67 67) u81 81),(R Z5086 u124 124),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5668 u100 100),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u121 Z2962 121),(R (R Z7393 u44 44) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4741,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5215 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),(R Z5817 u112 112),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3443,(R (R Z7728 u44 44) u52 52),Z3443,Z3443⟩⟩,⟨⟨(R Z568 u44 44),Z4864,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨(R u28 Z1342 28),(R Z5328 u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2401,Z6809,Z2401,Z2401⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R Z4959 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1582 96),(R Z5448 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2661,(R (R Z7032 u44 44) u52 52),Z2661,Z2661⟩,Z3861⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4355,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z999,(R Z5113 u124 124),Z999,Z999⟩,⟨(R Z1972 u110 110),(R Z5694 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3033 57),(R Z7508 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4766 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5250 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u122 122),(R Z5855 u124 124),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3501,(R Z7808 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z602,(R (R Z4887 u112 112) u124 124),Z602,Z602⟩,⟨(R Z1391 u92 92),(R Z5359 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6869,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3716⟩,⟨⟨Z773,(R (R Z4995 u100 100) u112 112),Z773,Z773⟩,⟨Z1717,(R Z5474 u112 112),Z1717,Z1717⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7114 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4539,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1044,(R Z5155 u124 124),Z1044,Z1044⟩,⟨(R u71 Z2007 71),(R (R Z5736 u112 112) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3323,(R Z7576 u52 52),Z3323,Z3323⟩⟩,⟨⟨(R u66 Z483 66),Z4790,(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R Z1203 u32 32),(R Z5275 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2226,(R Z6673 u44 44),Z2226,Z2226⟩,⟨Z3564,(R Z7843 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z652,Z4916,Z652,Z652⟩,⟨(R (R u28 Z1419 28) u32 32),Z5382,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2556 u81 81) u97 97),Z6890,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3763⟩,⟨⟨Z869,(R Z5027 u124 124),Z869,Z869⟩,⟨Z1787,(R Z5521 u100 100),Z1787,Z1787⟩,⟨(R u56 Z2829 56),(R (R Z7168 u44 44) u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z4079⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z4667 u112 112) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1081,Z5194,Z1081,Z1081⟩,⟨(R u56 Z2042 56),Z5775,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3382,(R Z7639 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z538,(R Z4811 u124 124),Z538,Z538⟩,⟨(R u121 Z1274 121),Z5299,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6749,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3611⟩,⟨⟨Z683,Z4937,Z683,Z683⟩,⟨(R u62 Z1507 62),Z5404,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2632,Z6931,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R u66 Z910 66),Z5063,(R u66 Z910 66),(R u66 Z910 66)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5567 u112 112),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7263 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4189⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4229,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,Z5073,Z938,Z938⟩,⟨Z1893,(R Z5654 u100 100),Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z7281 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4701 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1090,Z5200,Z1090,Z1090⟩,⟨(R u56 Z2050 56),Z5790,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3390,(R Z7687 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z4840 u100 100),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨(R u28 Z1299 28),Z5313,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6760 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4943,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1520 62),(R Z5419 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2643,(R Z6978 u44 44),Z2643,Z2643⟩,Z3830⟩⟩,⟨⟨⟨(R u66 Z87 66),Z4295,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u28 Z972 28),Z5094,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1931,(R (R Z5678 u100 100) u124 124),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7442 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4752,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5224,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),Z5824,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3454,(R Z7783 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z581,Z4871,Z581,Z581⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨(R u63 Z2411 63),(R Z6837 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3675⟩,⟨⟨(R u71 Z742 71),Z4968,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5457 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2696,(R Z7049 u44 44),Z2696,Z2696⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4407,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1009,(R Z5132 u100 100),Z1009,Z1009⟩,⟨Z1977,(R Z5710 u112 112),Z1977,Z1977⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7537 u52 52),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z453,Z4773,Z453,Z453⟩,⟨(R u71 Z1171 71),(R (R Z5256 u100 100) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6213,Z2207,Z2207⟩,⟨Z3517,(R Z7823 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z621,(R Z4899 u124 124),Z621,Z621⟩,⟨(R u28 Z1398 28),(R Z5366 u112 112),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u57 Z2509 57),(R Z6878 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R u96 Z787 96),(R Z5005 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨Z2761,(R Z7141 u44 44),Z2761,Z2761⟩,Z3985⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z4581 u124 124),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1053,(R Z5163 u124 124),Z1053,Z1053⟩,⟨(R u71 Z2018 71),(R Z5754 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z7601 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z493,Z4795,Z493,Z493⟩,⟨(R u96 Z1222 96),(R Z5283 u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,Z6713,Z2237,Z2237⟩,⟨Z3582,(R Z7848 u52 52),Z3582,Z3582⟩⟩,⟨⟨Z660,Z4923,Z660,Z660⟩,⟨(R Z1469 u61 61),(R Z5388 u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2585 u54 54),Z6896,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3780⟩,⟨⟨Z882,(R Z5037 u112 112),Z882,Z882⟩,⟨Z1808,(R Z5526 u100 100),Z1808,Z1808⟩,⟨Z2863,Z7199,Z2863,Z2863⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4253,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5078,Z943,Z943⟩,⟨Z1899,(R Z5658 u100 100),Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7287 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,Z4733,Z334,Z334⟩,⟨(R Z1101 u54 54),Z5204,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5800 u112 112) u124 124),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3424,(R Z7710 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z4845 u100 100),Z551,Z551⟩,⟨Z1313,Z5318,Z1313,Z1313⟩,⟨Z2336,(R Z6789 u44 44),Z2336,Z2336⟩,Z3651⟩,⟨⟨(R u7 Z713 7),Z4947,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1568 63),Z5425,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2649,(R Z6990 u52 52),Z2649,Z2649⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4307 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),Z5098,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5683 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7481 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4757,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),Z5229,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z5833 u124 124),Z2145,Z2145⟩,⟨Z3470,Z7790,Z3470,Z3470⟩⟩,⟨⟨Z590,Z4877,Z590,Z590⟩,⟨Z1384,(R Z5352 u100 100),Z1384,Z1384⟩,⟨(R (R Z2448 u112 112) u127 127),Z6857,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3696⟩,⟨⟨(R u71 Z749 71),Z4974,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5465,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2716 u100 100) u124 124),Z7089,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3877⟩⟩,⟨⟨⟨Z247,(R Z4495 u100 100),Z247,Z247⟩,⟨(R Z1018 u92 92),Z5138,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u7 Z1987 7),Z5719,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7558,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z466 u2 2),Z4780,(R Z466 u2 2),(R Z466 u2 2)⟩,⟨Z1177,(R Z5266 u124 124),Z1177,Z1177⟩,⟨Z2217,Z6429,Z2217,Z2217⟩,⟨Z3530,(R (R Z7828 u44 44) u52 52),Z3530,Z3530⟩⟩,⟨⟨Z635,Z4907,Z635,Z635⟩,⟨(R u28 Z1408 28),(R Z5371 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u57 Z2518 57),(R Z6883 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3741⟩,⟨⟨(R u96 Z798 96),(R Z5014 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u66 Z1757 66),(R Z5490 u112 112),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7147,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4041 u124 124)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4631,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z5176 u112 112) u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R u71 Z2023 71),(R Z5761 u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3355,Z7624,Z3355,Z3355⟩⟩,⟨⟨Z515,Z4802,Z515,Z515⟩,⟨(R u57 Z1239 57),Z5288,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R Z6727 u44 44),Z2241,Z2241⟩,Z3589⟩,⟨⟨(R Z674 u46 46),Z4928,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1473 u61 61),Z5393,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2602,Z6900,Z2602,Z2602⟩,Z3787⟩,⟨⟨Z903,(R Z5045 u124 124),Z903,Z903⟩,⟨(R (R Z1816 u67 67) u100 100),Z5538,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R Z2874 u120 120),Z7216,(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z4265 u100 100),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z961,Z5082,Z961,Z961⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z5665 u100 100) u112 112),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u121 Z2956 121),Z7304,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4737,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨Z2083,Z5807,Z2083,Z2083⟩,⟨Z3430,Z7724,Z3430,Z3430⟩⟩,⟨⟨(R u28 Z558 28),(R Z4857 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5322,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6802 u44 44),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3658⟩,⟨⟨(R u7 Z720 7),(R Z4954 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u32 32),(R Z5445 u100 100),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2658,(R Z7027 u44 44),Z2658,Z2658⟩,Z3858⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4345,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u28 Z987 28),Z5105,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,(R (R Z5689 u100 100) u112 112),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7496,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z386,Z4762,Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5247 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5843 u112 112),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3495,(R Z7799 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R Z597 u92 92),(R Z4883 u112 112),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1388 u92 92),(R (R Z5356 u100 100) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6864,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3712⟩,⟨⟨Z762,(R Z4992 u100 100),Z762,Z762⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨Z2731,(R Z7105 u52 52),Z2731,Z2731⟩,Z3881⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4529,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1023,(R Z5146 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5730 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7563 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u66 Z480 66),(R Z4787 u100 100),(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R u56 Z1195 56),Z5271,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2223,Z6581,Z2223,Z2223⟩,⟨Z3546,(R Z7833 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R Z649 u69 69),Z4913,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5377,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨(R u1 Z817 1),(R Z5019 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z5497 u124 124),Z1771,Z1771⟩,⟨(R u56 Z2826 56),Z7164,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4065⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4655 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1077,(R Z5185 u124 124),Z1077,Z1077⟩,⟨(R u56 Z2036 56),(R Z5769 u112 112),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3373,(R (R Z7628 u44 44) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z525,Z4807,Z525,Z525⟩,⟨(R u57 Z1248 57),(R Z5294 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6743,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3603⟩,⟨⟨(R Z678 u46 46),Z4932,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5399 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6913 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3805⟩,⟨⟨(R u66 Z907 66),Z5058,(R u66 Z907 66),(R u66 Z907 66)⟩,⟨Z1825,(R Z5557 u124 124),Z1825,Z1825⟩,⟨(R u56 Z2888 56),(R Z7246 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4275,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R Z968 u67 67),(R Z5090 u100 100),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5670 u100 100) u124 124),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u121 Z2963 121),(R Z7397 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4744 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5216,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z5818 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3445,(R Z7729 u44 44),Z3445,Z3445⟩⟩,⟨⟨Z573,(R Z4866 u124 124),Z573,Z573⟩,⟨(R u28 Z1344 28),Z5329,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2402,Z6813,Z2402,Z2402⟩,Z3670⟩,⟨⟨(R u71 Z733 71),Z4960,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1584 96),(R Z5449 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2662,(R Z7033 u44 44),Z2662,Z2662⟩,Z3862⟩⟩,⟨⟨⟨Z166,(R Z4361 u124 124),Z166,Z166⟩,⟨Z1000,(R Z5127 u100 100),Z1000,Z1000⟩,⟨(R Z1973 u118 118),(R (R Z5696 u100 100) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3034 57),(R Z7510 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,Z4768,Z440,Z440⟩,⟨(R u71 Z1163 71),(R (R Z5251 u100 100) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5858 u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3503,Z7809,Z3503,Z3503⟩⟩,⟨⟨Z605,Z4889,Z605,Z605⟩,⟨(R Z1392 u92 92),(R (R Z5361 u100 100) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6872 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3718⟩,⟨⟨Z776,(R Z4996 u100 100),Z776,Z776⟩,⟨Z1720,Z5475,Z1720,Z1720⟩,⟨(R (R Z2741 u54 54) u61 61),Z7122,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3885⟩⟩,⟨⟨⟨Z287,(R Z4545 u124 124),Z287,Z287⟩,⟨Z1046,Z5157,Z1046,Z1046⟩,⟨(R u71 Z2010 71),(R Z5741 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3325,Z7579,Z3325,Z3325⟩⟩,⟨⟨(R u66 Z484 66),Z4791,(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R u96 Z1210 96),Z5277,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2228,Z6677,Z2228,Z2228⟩,⟨Z3566,(R (R Z7844 u44 44) u52 52),Z3566,Z3566⟩⟩,⟨⟨Z653,Z4917,Z653,Z653⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5383 u112 112),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2560,Z6892,Z2560,Z2560⟩,Z3764⟩,⟨⟨Z873,(R Z5029 u112 112),Z873,Z873⟩,⟨Z1788,(R Z5522 u100 100),Z1788,Z1788⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7169 u44 44),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4081⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4675,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R Z5196 u100 100),Z1082,Z1082⟩,⟨(R u56 Z2044 56),(R Z5777 u124 124),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3384,(R Z7641 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z4814 u100 100),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R (R Z1282 u73 73) u81 81),(R Z5301 u124 124),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2295,Z6751,Z2295,Z2295⟩,Z3613⟩,⟨⟨Z689,Z4938,Z689,Z689⟩,⟨(R u62 Z1509 62),(R Z5406 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2634 u52 52),(R Z6942 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3826⟩,⟨⟨(R Z912 u81 81),(R Z5066 u112 112),(R Z912 u81 81),(R Z912 u81 81)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5570 u112 112) u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7266,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4231,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,Z5074,Z940,Z940⟩,⟨Z1894,(R Z5655 u100 100),Z1894,Z1894⟩,⟨(R u57 Z2940 57),(R Z7283 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4703 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1093,(R Z5201 u112 112),Z1093,Z1093⟩,⟨Z2052,(R Z5794 u124 124),Z2052,Z2052⟩,⟨Z3413,(R Z7701 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z546,(R (R Z4842 u100 100) u112 112),Z546,Z546⟩,⟨(R u28 Z1300 28),(R Z5315 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6761,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3645⟩,⟨⟨Z705,Z4944,Z705,Z705⟩,⟨(R Z1521 u32 32),Z5420,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2645,(R Z6980 u52 52),Z2645,Z2645⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4297,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R Z5095 u112 112),Z973,Z973⟩,⟨Z1937,(R (R Z5680 u100 100) u112 112),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7459 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4753,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5225,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R Z5826 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3456,(R Z7787 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z583,Z4872,Z583,Z583⟩,⟨Z1378,Z5335,Z1378,Z1378⟩,⟨(R u63 Z2413 63),Z6851,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3677⟩,⟨⟨(R u71 Z745 71),Z4971,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5458,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7064 u44 44),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4413 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1012,(R Z5133 u100 100),Z1012,Z1012⟩,⟨(R u7 Z1981 7),Z5713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7548 u44 44),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z456,Z4774,Z456,Z456⟩,⟨(R u71 Z1172 71),Z5260,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u44 44),Z6273,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3519,(R Z7825 u52 52),Z3519,Z3519⟩⟩,⟨⟨Z625,Z4904,Z625,Z625⟩,⟨(R u28 Z1402 28),Z5367,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u57 Z2512 57),(R (R Z6879 u44 44) u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨(R u96 Z790 96),Z5006,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1734 u2 2),Z5484,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2764,(R Z7143 u52 52),Z2764,Z2764⟩,Z3989⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z4583 u124 124),(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1058,(R Z5170 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z5755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3337,(R Z7603 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z500,(R Z4797 u124 124),Z500,Z500⟩,⟨(R u96 Z1225 96),(R Z5285 u112 112),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2238,Z6723,Z2238,Z2238⟩,⟨Z3583,(R (R Z7849 u44 44) u52 52),Z3583,Z3583⟩⟩,⟨⟨Z663,(R Z4925 u100 100),Z663,Z663⟩,⟨(R Z1470 u61 61),(R Z5390 u112 112),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6897 u44 44),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3782⟩,⟨⟨(R Z887 u2 2),(R Z5038 u112 112),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R Z5528 u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨Z2864,(R Z7200 u52 52),Z2864,Z2864⟩,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4255,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z948,Z5079,Z948,Z948⟩,⟨Z1900,(R Z5659 u100 100),Z1900,Z1900⟩,⟨(R u57 Z2947 57),(R (R Z7288 u44 44) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4734,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1102 u54 54),(R Z5206 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R (R Z2080 u112 112) u120 120),Z5802,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3425,(R Z7714 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4847 u100 100) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1322,Z5319,Z1322,Z1322⟩,⟨Z2339,Z6790,Z2339,Z2339⟩,Z3653⟩,⟨⟨(R u7 Z714 7),Z4948,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1569 63),(R Z5429 u124 124),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2652,(R Z7005 u44 44),Z2652,Z2652⟩,Z3839⟩⟩,⟨⟨⟨Z141,Z4315,Z141,Z141⟩,⟨(R u28 Z981 28),(R Z5100 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5685 u100 100) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3021 57),Z7482,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4758,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z5230,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5838 u112 112),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3471,(R Z7791 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R Z593 u92 92),Z4878,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1385,(R Z5353 u100 100),Z1385,Z1385⟩,⟨(R Z2449 u112 112),Z6858,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3707⟩,⟨⟨(R u71 Z751 71),Z4975,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),(R Z5466 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z7091 u44 44),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z3878⟩⟩,⟨⟨⟨Z262,(R Z4497 u100 100),Z262,Z262⟩,⟨(R Z1020 u92 92),(R Z5141 u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),(R Z5723 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7559 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u66 Z477 66),(R Z4782 u124 124),(R u66 Z477 66),(R u66 Z477 66)⟩,⟨Z1182,Z5268,Z1182,Z1182⟩,⟨Z2219,Z6449,Z2219,Z2219⟩,⟨Z3531,(R Z7829 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z641,(R Z4909 u100 100),Z641,Z641⟩,⟨(R u28 Z1409 28),Z5374,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u57 Z2522 57),Z6884,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3756⟩,⟨⟨(R u96 Z801 96),Z5015,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u66 Z1758 66),(R (R Z5492 u112 112) u124 124),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7158,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4053⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4635,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1074 u69 69) u81 81),Z5179,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2024,Z5764,Z2024,Z2024⟩,⟨Z3357,(R Z7625 u52 52),Z3357,Z3357⟩⟩,⟨⟨Z517,Z4803,Z517,Z517⟩,⟨(R u57 Z1242 57),(R Z5290 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2272,(R Z6729 u52 52),Z2272,Z2272⟩,Z3591⟩,⟨⟨(R Z675 u46 46),Z4929,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1487,(R Z5395 u124 124),Z1487,Z1487⟩,⟨(R (R Z2607 u118 118) u122 122),Z6909,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3789⟩,⟨⟨(R u66 Z904 66),(R Z5049 u124 124),(R u66 Z904 66),(R u66 Z904 66)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z5540 u124 124),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7223 u44 44),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z4267 u100 100),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R (R Z964 u67 67) u81 81),Z5083,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5666 u100 100),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u121 Z2957 121),(R Z7351 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4739 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5212,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5809 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3437,(R Z7725 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u28 Z560 28),(R Z4861 u112 112),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5323,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6803,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),Z4955,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1580 96),(R Z5446 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2659,(R Z7029 u52 52),Z2659,Z2659⟩,Z3859⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4347,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z993 u52 52),Z5109,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1957,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7497 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4763,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5248 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5845 u112 112) u124 124),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3498,(R Z7801 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R Z598 u92 92),(R Z4884 u112 112),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5357 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2463,(R Z6865 u44 44),Z2463,Z2463⟩,Z3713⟩,⟨⟨Z765,(R Z4993 u100 100),Z765,Z765⟩,⟨Z1714,(R Z5471 u124 124),Z1714,Z1714⟩,⟨Z2735,Z7106,Z2735,Z2735⟩,Z3882⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4531,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1032,Z5151,Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5732 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,(R Z7564 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u66 Z481 66),Z4788,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R u56 Z1198 56),Z5272,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2224,Z6633,Z2224,Z2224⟩,⟨Z3547,Z7834,Z3547,Z3547⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z4914 u112 112),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R (R u28 Z1416 28) u32 32),Z5378,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u121 Z2538 121),Z6888,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3761⟩,⟨⟨(R u1 Z823 1),(R Z5022 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z5501 u124 124),Z1773,Z1773⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7165 u52 52),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4659 u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1078,(R Z5188 u124 124),Z1078,Z1078⟩,⟨(R u56 Z2038 56),(R Z5770 u112 112),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3375,(R Z7630 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z526,Z4808,Z526,Z526⟩,⟨(R u121 Z1265 121),(R (R Z5296 u112 112) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6744 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3606⟩,⟨⟨Z679,Z4933,Z679,Z679⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5401 u112 112) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6920,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3806⟩,⟨⟨Z908,Z5059,Z908,Z908⟩,⟨Z1831,(R Z5564 u124 124),Z1831,Z1831⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7247,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4181 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4283,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R (R Z969 u67 67) u81 81),Z5091,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨Z1924,(R Z5672 u100 100),Z1924,Z1924⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7409 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4745,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5218,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5819 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3446,(R Z7730 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z576,Z4868,Z576,Z576⟩,⟨(R u28 Z1346 28),Z5330,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u63 Z2404 63),(R Z6814 u44 44),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3671⟩,⟨⟨(R u71 Z736 71),Z4962,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1585 96),(R Z5450 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2663,(R Z7034 u52 52),Z2663,Z2663⟩,Z3863⟩⟩,⟨⟨⟨(R u66 Z181 66),(R Z4363 u124 124),(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1002,(R Z5128 u100 100),Z1002,Z1002⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5698 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z3058 121),(R Z7518 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z446,Z4769,Z446,Z446⟩,⟨(R u71 Z1165 71),(R Z5252 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5864 u124 124),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3505,(R Z7810 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z609,Z4890,Z609,Z609⟩,⟨Z1393,Z5363,Z1393,Z1393⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6874 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3719⟩,⟨⟨(R Z779 u32 32),(R Z4998 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1723,Z5476,Z1723,Z1723⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7124 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3979⟩⟩,⟨⟨⟨Z288,(R Z4547 u124 124),Z288,Z288⟩,⟨Z1047,Z5159,Z1047,Z1047⟩,⟨(R u71 Z2012 71),(R Z5745 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,(R Z7584 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z485,(R Z4792 u112 112),Z485,Z485⟩,⟨(R u96 Z1213 96),(R Z5278 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,(R Z6681 u52 52),Z2230,Z2230⟩,⟨Z3568,(R Z7845 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z654,(R Z4919 u124 124),Z654,Z654⟩,⟨Z1447,Z5384,Z1447,Z1447⟩,⟨Z2570,Z6893,Z2570,Z2570⟩,Z3775⟩,⟨⟨Z875,Z5030,Z875,Z875⟩,⟨Z1789,(R Z5523 u100 100),Z1789,Z1789⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7170 u52 52),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z4083⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4685 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1084,Z5197,Z1084,Z1084⟩,⟨(R u56 Z2047 56),Z5779,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3385,(R Z7678 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),(R Z4824 u124 124),(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1288,Z5303,Z1288,Z1288⟩,⟨Z2310,Z6753,Z2310,Z2310⟩,Z3620⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4940 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1510 62),Z5408,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2635 u52 52),(R Z6955 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3827⟩,⟨⟨Z917,Z5067,Z917,Z917⟩,⟨Z1871,(R Z5575 u124 124),Z1871,Z1871⟩,⟨(R u57 Z2933 57),Z7267,(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44522 ok44522)
