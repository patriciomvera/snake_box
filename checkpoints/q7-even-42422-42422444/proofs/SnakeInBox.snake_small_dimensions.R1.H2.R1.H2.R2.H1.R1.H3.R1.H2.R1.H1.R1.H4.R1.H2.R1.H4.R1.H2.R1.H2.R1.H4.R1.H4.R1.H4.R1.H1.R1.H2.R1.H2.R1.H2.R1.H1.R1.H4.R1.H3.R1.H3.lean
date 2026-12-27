import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s21747 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008889887468552216) (lf 57349) (lf 57349)) (node (lf 88859811120685952419553286) (lf 6051198665889813790732) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14966972619) (lf 3326217)) (node (node (lf 221195) (lf 112158239719468) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 747680008495218710) (lf 7449485359) (lf 7449485359)) (lf 6510157849) (lf 3293511)) (node (node (lf 14161191059) (lf 112158239719496) (lf 14161191059) (lf 14161191059)) (lf 1405189058061467672) (lf 61029808136231) (lf 83571943637016)) (node (node (lf 18143888236557) (lf 1080992561483350122) (lf 18143888236557) (lf 18143888236557)) (lf 40136939708425) (lf 62129856716849) (lf 1080976068271767559))) (node (node (node (lf 1204359) (lf 116556286296092) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 7010438364923710062604) (lf 26940786663433) (lf 26940786663433)) (lf 132506252353743) (lf 3375389)) (node (node (lf 253969) (lf 954863182198407222) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 6494001601647080685604) (lf 16040583343) (lf 16040583343)) (lf 999919527894007962) (lf 3277145)) (node (node (lf 116558434312338) (lf 139646433280072) (lf 116558434312338) (lf 116558434312338)) (lf 12819292319) (lf 1925227) (lf 6845333515)) (node (node (lf 6375858207) (lf 7305577260705321746440) (lf 6375858207) (lf 6375858207)) (lf 7047028745) (lf 2023635) (lf 1144037459983581280))) (node (node (node (lf 10000343173) (lf 819747499211669544) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 8781415867995595816972) (lf 92919941079177) (lf 92919941079177)) (lf 14295916691) (lf 3375405)) (node (node (lf 1433735) (lf 9371900852629469298742) (lf 1433735) (lf 1433735)) (node (lf 450611) (lf 792724800862027814) (lf 450611) (lf 450611)) (lf 9371954918371161129118) (lf 3391851)) (node (node (lf 18143619768329) (lf 1080976068808933452) (lf 18143619768329) (lf 18143619768329)) (lf 13356277955) (lf 1071985919098699946) (lf 1144006673658003496)) (node (node (lf 10625756950164884619280) (lf 7305649318299359805448) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 8634058124478159274122) (lf 17114783927) (lf 1053925882802176024))) (node (node (node (lf 1630343) (lf 1080956277599633448) (lf 1630343) (lf 1630343)) (node (lf 1053937981793255562) (lf 7305631310497920057364) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 12618104422855913029654) (lf 3359035)) (node (node (lf 10805715085) (lf 8053653562) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 7674737351848366751806) (lf 105015642841239) (lf 105015642841239)) (lf 6913024067) (lf 3473779)) (node (node (lf 88520954912905) (lf 119854821326938) (lf 88520954912905) (lf 88520954912905)) (lf 14295802051) (lf 140203907735787) (lf 119856096297018)) (node (node (lf 12013838499) (lf 8781415865796572561416) (lf 12013838499) (lf 12013838499)) (lf 1695823) (lf 140204243271902) (lf 83570937249816)))) (node (node (node (node (lf 548869) (lf 1143997876692516888) (lf 548869) (lf 548869)) (node (lf 100617059377319) (lf 7010429357724455305228) (lf 100617059377319) (lf 100617059377319)) (lf 16040845519) (lf 3244303)) (node (node (lf 1269899) (lf 1053965465221333036) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 7453340372176197894166) (lf 4228243495) (lf 4228243495)) (lf 52232909840411) (lf 3244363)) (node (node (lf 12013756563) (lf 116556286296136) (lf 12013756563) (lf 12013756563)) (lf 11585104751532957909034) (lf 66528037642343) (lf 819738704125280280)) (node (node (lf 1279038238836817932) (lf 936825696562053132) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 7047028807) (lf 13577312605488510795824) (lf 116557561659476))) (node (node (node (lf 1597579) (lf 8053899292) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 6272586616372495335436) (lf 57727112241161) (lf 57727112241161)) (lf 132506252353681) (lf 3211553)) (node (node (lf 647199) (lf 1053942375476953142) (lf 647199) (lf 647199)) (node (lf 11215841098488869093392) (lf 7305676355290286866468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 69825498701855) (lf 3473755)) (node (node (lf 1237015) (lf 131949449314376) (lf 1237015) (lf 1237015)) (lf 140200551833775) (lf 109412288176133265261609034) (lf 92368305225768)) (node (node (lf 14966595743) (lf 6272568599774962565128) (lf 14966595743) (lf 14966595743)) (lf 58829979623499) (lf 1728691) (lf 9329115238))) (node (node (node (lf 11074117765) (lf 92365822427176) (lf 11074117765) (lf 11074117765)) (node (lf 96768366002340) (lf 8191246158425383026700) (lf 96768366002340) (lf 96768366002340)) (lf 1531270608053633044) (lf 3178801)) (node (node (lf 1695919) (lf 9371927874227233570870) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 7674737338654227218470) (lf 12282388627) (lf 12282388627)) (lf 6510338129) (lf 3539307)) (node (node (lf 1677910025) (lf 1080980466318491732) (lf 1677910025) (lf 1677910025)) (lf 13624729795) (lf 7584194637) (lf 128652189450284)) (node (node (lf 15100813471) (lf 6272640657369000624136) (lf 15100813471) (lf 15100813471)) (lf 42336231399437) (lf 1007723) (lf 756688305114120216))) (node (node (node (lf 79791760533807327459983364) (lf 100063611633708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 7453376399873705295892) (lf 26941055131661) (lf 26941055131661)) (lf 696345) (lf 3522875)) (node (node (lf 11879456905) (lf 1053962166686400570) (lf 11879456905) (lf 11879456905)) (node (lf 135801968320663) (lf 7674755370644922777670) (lf 135801968320663) (lf 135801968320663)) (lf 1859747) (lf 3219847)) (node (node (lf 87971199107208) (lf 9371999951612480929882) (lf 87971199107208) (lf 87971199107208)) (lf 954875284410613892) (lf 140203907735727) (lf 9329115194)) (node (node (lf 15235080355) (lf 7305793433487435923464) (lf 15235080355) (lf 15235080355)) (lf 7449747535) (lf 1148553160883421374) (lf 1008889885857742872)))) (node (node (node (node (lf 286739) (lf 8053424156) (lf 286739) (lf 286739)) (node (lf 819750800968704134) (lf 7674512144379207122956) (lf 819750800968704134) (lf 819750800968704134)) (lf 62127843418185) (lf 3195157)) (node (node (lf 42334217805837) (lf 128650914381868) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 6125039693076896153626) (lf 11879702695) (lf 11879702695)) (lf 12765696389844702937114) (lf 3490125)) (node (node (lf 1946361877) (lf 1144034160575987784) (lf 1946361877) (lf 1946361877)) (lf 1564735) (lf 57731273269289) (lf 83571944390680)) (node (node (lf 2214846487) (lf 5903588682303826657288) (lf 2214846487) (lf 2214846487)) (lf 57729796874309) (lf 16175186096) (lf 1144034160575987719))) (node (node (node (lf 7158066364012550996100) (lf 819747494782402600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 7305631306099873546252) (lf 2751766537) (lf 2751766537)) (lf 1080987069898670224) (lf 3211559)) (node (node (lf 1187975) (lf 7822338321638029361206) (lf 1187975) (lf 1187975)) (node (lf 11879702697) (lf 7305703376888051138596) (lf 11879702697) (lf 11879702697)) (lf 123710025195679) (lf 3514795)) (node (node (lf 100615985504407) (lf 954875279242330188) (lf 100615985504407) (lf 100615985504407)) (lf 1564833) (lf 131407411962059) (lf 1008898684836642856)) (node (node (lf 12819095703) (lf 6272586614173472079880) (lf 12819095703) (lf 12819095703)) (lf 129206509478091) (lf 8121147495) (lf 131950724448368))) (node (node (node (lf 13221798021) (lf 954855488033030184) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 7305586274501646270484) (lf 1400875) (lf 1400875)) (lf 117112082825364) (lf 3309873)) (node (node (lf 3288473613) (lf 1008906380142968886) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 7305703380186586021930) (lf 1499191) (lf 1499191)) (lf 123710025113761) (lf 3342703)) (node (node (lf 1677893641) (lf 1053958869091172436) (lf 1677893641) (lf 1677893641)) (lf 15235375299) (lf 62129856929895) (lf 954863185889493046)) (node (node (lf 15100813457) (lf 747672311913824264) (lf 15100813457) (lf 15100813457)) (lf 12249124497688531337228) (lf 2089087) (lf 83567715909656))) (node (node (node (lf 92919001391241) (lf 123151745351724) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068532859376786292772) (lf 6125012669280108625942) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 991305) (lf 3309887)) (node (node (lf 14027202705) (lf 8053899322) (lf 14027202705) (lf 14027202705)) (lf 1107986125593821334) (lf 1851556) (lf 3441021)) (node (node (lf 50031738740763) (lf 123153356210272) (lf 50031738740763) (lf 50031738740763)) (lf 113263053914246) (lf 1144046262788374702) (lf 123154362794056)) (node (node (lf 3020234789) (lf 891787499989942280) (lf 3020234789) (lf 3020234789)) (lf 6375989319) (lf 3252619) (lf 918817894920978456)))) (node (node (node (node (lf 1138821) (lf 4832313372) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 6051207673089068548108) (lf 2751782949) (lf 2751782949)) (lf 101553901283135817486237712) (lf 3277079)) (node (node (lf 918813498284261508) (lf 1008906378532044854) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819226795) (lf 855768598575562778) (lf 12819226795) (lf 12819226795)) (lf 122060489244874) (lf 3342673)) (node (node (lf 83418980732527781374738436) (lf 1144037459110920264) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11732696719070832476190) (lf 13282160193960348811304) (lf 9328721948)) (node (node (lf 4228112411) (lf 7305541231908302716936) (lf 4228112411) (lf 4228112411)) (lf 57729259970569) (lf 811091) (lf 123154362990688))) (node (node (node (lf 4630585349) (lf 7822239234749645635624) (lf 4630585349) (lf 4630585349)) (node (lf 7046832169) (lf 8781388846397831544844) (lf 7046832169) (lf 7046832169)) (lf 6107603027) (lf 3326247)) (node (node (lf 1302667) (lf 8265096208204882935862) (lf 1302667) (lf 1302667)) (node (lf 16174686377) (lf 7010528451209908797478) (lf 16174686377) (lf 16174686377)) (lf 140202699612319) (lf 3228009)) (node (node (lf 819742003734659206) (lf 1008918474770874444) (lf 819742003734659206) (lf 819742003734659206)) (lf 1597507) (lf 130857656139978) (lf 1080956277062172683)) (node (node (lf 1318945) (lf 693629116385280008) (lf 1318945) (lf 1318945)) (lf 129207314768067) (lf 8523800631) (lf 83566776254488))) (node (node (node (lf 581639) (lf 8634085125178692206632) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 693635713455046676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 581655) (lf 3522869)) (node (node (lf 3288604689) (lf 1080963974181027894) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 8781541985277836836906) (lf 34638307680295) (lf 34638307680295)) (lf 123709957996704) (lf 3482023)) (node (node (lf 270361) (lf 1144030862041350228) (lf 270361) (lf 270361)) (lf 11953832472922519257092) (lf 69826438324303) (lf 1053942377691824182)) (node (node (lf 2885984291) (lf 7305676339897124077576) (lf 2885984291) (lf 2885984291)) (lf 936861435992506508) (lf 14093884496544902398014) (lf 8264961083723387158552))) (node (node (node (lf 756688309476966532) (lf 954875276826345516) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 6493992586751244533782) (lf 1433647) (lf 1433647)) (lf 8120967253) (lf 3227973)) (node (node (lf 1812111379) (lf 981896874993221704) (lf 1812111379) (lf 1812111379)) (lf 991287) (lf 61029942616135) (lf 3359103)) (node (node (lf 119857371897994) (lf 1144037459111116896) (lf 119857371897994) (lf 119857371897994)) (lf 113263053914246) (lf 1144045712696787118) (lf 128652189450312)) (node (node (lf 1368103) (lf 1071931485487693832) (lf 1368103) (lf 1368103)) (lf 14027448519) (lf 3178761) (lf 9371900836136794882072))))) (node (node (node (node (node (lf 90117) (lf 83570937610264) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 6124985642184786214924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16040714443) (lf 3195149)) (node (node (lf 352267) (lf 1053958868151468076) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 6494019608349008805910) (lf 3154468903) (lf 3154468903)) (lf 8120770585) (lf 3342663)) (node (node (lf 10403111059) (lf 1008922871206674504) (lf 10403111059) (lf 10403111059)) (lf 34638576115755) (lf 65427854647335) (lf 83572212072472)) (node (node (lf 15944730714125) (lf 1144042956669255786) (lf 15944730714125) (lf 15944730714125)) (lf 5436416071) (lf 62129454063665) (lf 112159515148364))) (node (node (node (lf 1335431) (lf 119853613269020) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 7674521151578461880332) (lf 57727649128487) (lf 57727649128487)) (lf 132506252353741) (lf 3490077)) (node (node (lf 385041) (lf 981884780365283382) (lf 385041) (lf 385041)) (node (lf 8781505959783715651750) (lf 7305658340891777351716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1826911) (lf 3359067)) (node (node (lf 954846693886673028) (lf 1080992560946430024) (lf 954846693886673028) (lf 954846693886673028)) (lf 17114325175) (lf 59930564976683) (lf 128652189450268)) (node (node (lf 10805829787) (lf 666607518621007880) (lf 10805829787) (lf 10805829787)) (lf 1663051) (lf 2023603) (lf 128649974824971))) (node (node (node (lf 11074084997) (lf 92367030272040) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 792710507210866700) (lf 97318121824393) (lf 97318121824393)) (lf 14698569923) (lf 3440941)) (node (node (lf 1695879) (lf 8265123229802647207990) (lf 1695879) (lf 1695879)) (node (lf 483379) (lf 7305766428382346068006) (lf 483379) (lf 483379)) (lf 1144037465621381278) (lf 3441003)) (node (node (lf 2214797335) (lf 981901275053113428) (lf 2214797335) (lf 2214797335)) (lf 13624713411) (lf 7584194667) (lf 100064886702124)) (node (node (lf 10625756950164750401552) (lf 7453223270889304653832) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1679437) (lf 17047675062) (lf 83570937004056))) (node (node (node (lf 1122313) (lf 1144006672785539112) (lf 1122313) (lf 1122313)) (node (lf 128654538793098) (lf 8781370836397368541204) (lf 128654538793098) (lf 128654538793098)) (lf 794709) (lf 3391803)) (node (node (lf 11879456909) (lf 139646433034298) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 7674737355146901635140) (lf 105015642742935) (lf 105015642742935)) (lf 6913024035) (lf 3252619)) (node (node (lf 720660063086346376) (lf 1144034160576086106) (lf 720660063086346376) (lf 720660063086346376)) (lf 14295867589) (lf 132507192090831) (lf 123154631229498)) (node (node (lf 15235063971) (lf 7305703361494888349704) (lf 15235063971) (lf 15235063971)) (lf 5436465227) (lf 140204243271870) (lf 918817891968155672)))) (node (node (node (node (lf 155659) (lf 819747494782369820) (lf 155659) (lf 155659)) (node (lf 6715398561535624495238) (lf 7231790286609372577804) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8781650092566125297862) (lf 3260687)) (node (node (lf 1400971) (lf 123153356161068) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 855766399552307222) (lf 7449468967) (lf 7449468967)) (lf 50033349713947) (lf 3342667)) (node (node (lf 14161240211) (lf 1144030862041055304) (lf 14161240211) (lf 14161240211)) (lf 11585104751532957909018) (lf 62129454243913) (lf 83571943997464)) (node (node (lf 1279039888305586188) (lf 936857582399258694) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 4899528713) (lf 13577312604388730732592) (lf 1008926172627337306))) (node (node (node (lf 1335443) (lf 128650914381852) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 7305604284502109274124) (lf 3288670245) (lf 3288670245)) (lf 1080987069898670284) (lf 3244321)) (node (node (lf 647215) (lf 1080963973643829302) (lf 647215) (lf 647215)) (node (lf 11216124826914795126824) (lf 7453250307880231714852) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8523604059) (lf 3490139)) (node (node (lf 84022336846697872777953286) (lf 1144046255204073544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 140200551833759) (lf 109412288176133265261609002) (lf 92368305340456)) (node (node (lf 10671579287) (lf 6493929528659879837704) (lf 10671579287) (lf 10671579287)) (lf 99740291179273090748661770) (lf 135255098540210) (lf 139646433280011))) (node (node (node (lf 13221601413) (lf 1080956277062434856) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 891789699013197836) (lf 792726454291169416) (lf 792726454291169416)) (lf 117112149942421) (lf 3211569)) (node (node (lf 7600842271574581133446) (lf 1008906378935009334) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 100067571941522) (lf 909818391173873702) (lf 100067571941522) (lf 100067571941522)) (lf 6510338081) (lf 3162479)) (node (node (lf 204823) (lf 116556286443604) (lf 204823) (lf 204823)) (lf 14161600707) (lf 7584194605) (lf 131950724382764)) (node (node (lf 10805780625) (lf 6494001586253917896712) (lf 10805780625) (lf 10805780625)) (lf 44535388872717) (lf 1007707) (lf 7822176175558769311768))) (node (node (node (lf 79791760605864921497911300) (lf 8053538860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 8191246162823429537812) (lf 24741897609229) (lf 24741897609229)) (lf 794697) (lf 3162431)) (node (node (lf 14026940553) (lf 119854821228602) (lf 14026940553) (lf 14026940553)) (node (lf 855784546461073558) (lf 936857581124190278) (lf 855784546461073558) (lf 855784546461073558)) (lf 15772442819) (lf 3375485)) (node (node (lf 87971199090824) (lf 1080983765390327898) (lf 87971199090824) (lf 87971199090824)) (lf 6912811079) (lf 140203773485263) (lf 112159514787912)) (node (node (lf 12013887651) (lf 7674728314962298044424) (lf 12013887651) (lf 12013887651)) (lf 5302214727) (lf 3162371) (lf 1053925882802536472)))) (node (node (node (node (lf 548899) (lf 100060390408220) (lf 548899) (lf 548899)) (node (lf 819750800901554310) (lf 8191020978444014092300) (lf 819750800901554310) (lf 819750800901554310)) (lf 62128917192781) (lf 3227925)) (node (node (lf 80999653353768227677749252) (lf 131949449314348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 6272613645666841002010) (lf 12819243183) (lf 12819243183)) (lf 12765696388194831515674) (lf 3178833)) (node (node (lf 5704458261) (lf 123152148201544) (lf 5704458261) (lf 5704458261)) (lf 69823216705591) (lf 66528037642281) (lf 83572212826136)) (node (node (lf 4228128799) (lf 6051162634893771505672) (lf 4228128799) (lf 4228128799)) (lf 44535120437257) (lf 132507124760752) (lf 123154362843232))) (node (node (node (lf 1089541) (lf 92367030157352) (lf 1089541) (lf 1089541)) (node (lf 7046766629) (lf 6272631652368769122316) (lf 7046766629) (lf 7046766629)) (lf 1080987069898653840) (lf 3227943)) (node (node (lf 1302673) (lf 8265060179407863906358) (lf 1302673) (lf 1302673)) (node (lf 132503030849705) (lf 7453277329477995986980) (lf 132503030849705) (lf 132503030849705)) (lf 140202833862863) (lf 3408231)) (node (node (lf 6715326495144419672198) (lf 8634058123372137234508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819243169) (lf 131407411962027) (lf 92368305700904)) (node (node (lf 14966579351) (lf 6493947543058389352456) (lf 14966579351) (lf 14966579351)) (lf 129206375243971) (lf 991351) (lf 139647305891960))) (node (node (node (lf 73735) (lf 981877084589342760) (lf 73735) (lf 73735)) (node (lf 25841543503907) (lf 6125012668180596998164) (lf 25841543503907) (lf 25841543503907)) (lf 14295793812) (lf 3326257)) (node (node (lf 2214731785) (lf 100063612026934) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 8781442906086034505770) (lf 4228309031) (lf 4228309031)) (lf 15101313232) (lf 3375473)) (node (node (lf 204821) (lf 9371999948313946046548) (lf 204821) (lf 204821)) (lf 8338874188302428700867) (lf 69826572574827) (lf 981884783653765174)) (node (node (lf 1008894837821472912) (lf 8781397851398063046664) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 114912724082885) (lf 69826438225983) (lf 83570937135128))) (node (node (node (lf 6198790635083801870468) (lf 6845693996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11068532859376786292748) (lf 7010456384819777716246) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 598041) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 1144042956669141050) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1107989974220062870) (lf 15168209060) (lf 3473789)) (node (node (lf 85232590957989897410068490) (lf 1053965466160939104) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 113263053914246) (lf 1080995317913600174) (lf 123151745351691)) (node (node (lf 11342749859) (lf 909801898499457032) (lf 11342749859) (lf 11342749859)) (lf 7449731143) (lf 3260675) (lf 8634031073187070640152)))) (node (node (node (node (lf 1204357) (lf 8053538844) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 6124994649384040972300) (lf 22542605918217) (lf 22542605918217)) (lf 101553901350691461298454544) (lf 3293463)) (node (node (lf 112159850864778) (lf 1053942375476838454) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040452267) (lf 891797395594592282) (lf 16040452267) (lf 16040452267)) (lf 122060489244826) (lf 3424597)) (node (node (lf 117108257235091) (lf 128649974825032) (lf 117108257235091) (lf 117108257235091)) (lf 11732696719070564040734) (lf 13282196222757367775272) (lf 116557561364508)) (node (node (lf 6375596059) (lf 5534689829625983565832) (lf 6375596059) (lf 6375596059)) (lf 7047094345) (lf 811059) (lf 123153356161035))) (node (node (node (lf 1409392645) (lf 8043600163634562908200) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 7010528436916257636364) (lf 57727649128457) (lf 57727649128457)) (lf 745555) (lf 3195179)) (node (node (lf 1433739) (lf 8634031089679745056822) (lf 1433739) (lf 1433739)) (node (lf 132503030800529) (lf 765703203097755686) (lf 132503030800529) (lf 132503030800529)) (lf 1144037465621479630) (lf 3309929)) (node (node (lf 1253401) (lf 112158239932492) (lf 1253401) (lf 1253401)) (lf 4765294659) (lf 130857656139946) (lf 1080956278874701864)) (node (node (lf 18143888220177) (lf 6125057697579801018376) (lf 18143888220177) (lf 18143888220177)) (lf 8043708269824413548682) (lf 974951) (lf 83567715778584))) (node (node (node (lf 1122439) (lf 1008898683561574440) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8781343814799604269076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6376022087) (lf 3178809)) (node (node (lf 5436088337) (lf 116553870278714) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 8781587021274110623786) (lf 34638307581975) (lf 34638307581975)) (lf 15101198496) (lf 3359091)) (node (node (lf 88520954929301) (lf 1008926170144309338) (lf 88520954929301) (lf 88520954929301)) (lf 11953868501719538221060) (lf 110620845065368920025317422) (lf 100064618807350)) (node (node (lf 2886000675) (lf 7453250292487068925960) (lf 2886000675) (lf 2886000675)) (lf 114362968260748) (lf 140204310388959) (lf 819738703118647320))) (node (node (node (lf 756688309946753158) (lf 1008918473160097836) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288719403) (lf 7010501420816051503126) (lf 3288719403) (lf 3288719403)) (lf 8120868937) (lf 3162439)) (node (node (lf 1812127763) (lf 1008918473160097864) (lf 1812127763) (lf 1812127763)) (lf 335897) (lf 61029942616103) (lf 3383707)) (node (node (lf 119857170497674) (lf 128650914381926) (lf 119857170497674) (lf 119857170497674)) (lf 44535120453701) (lf 1974385) (lf 9060679752)) (node (node (lf 88858040197222780681601030) (lf 5534689831825006821388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14966989007) (lf 3227913) (lf 981868288496320536))))) (node (node (node (node (node (lf 155653) (lf 1053925883742339096) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 6272559594774731063308) (lf 96218610196643) (lf 96218610196643)) (lf 14966972615) (lf 3162383)) (node (node (lf 614411) (lf 116556286296108) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 7305703369191469744150) (lf 4228243499) (lf 4228243499)) (lf 12691900407449651839000) (lf 3162443)) (node (node (lf 12013723795) (lf 1053958868151468104) (lf 12013723795) (lf 12013723795)) (lf 34638576050203) (lf 108203214782563847118798918) (lf 756688309341978648)) (node (node (lf 18143888187405) (lf 1144046255204139120) (lf 18143888187405) (lf 18143888187405)) (lf 57729796874311) (lf 13577312605488510992464) (lf 1008922874092453972))) (node (node (node (lf 1204363) (lf 119854821228572) (lf 1204363) (lf 1204363)) (node (lf 2751782921) (lf 675616916899020812) (lf 2751782921) (lf 2751782921)) (lf 123709085556881) (lf 3522845)) (node (node (lf 647185) (lf 1008906378532159542) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8191102056431446442020) (lf 1450033) (lf 1450033)) (lf 6510338139) (lf 3391835)) (node (node (lf 116558232961156) (lf 128650914381896) (lf 116558232961156) (lf 116558232961156)) (lf 17114325167) (lf 61030076604459) (lf 131950724382748)) (node (node (lf 10805829783) (lf 5682272789415183171592) (lf 10805829783) (lf 10805829783)) (lf 50033081294923) (lf 1859795) (lf 131948912361483))) (node (node (node (lf 13221568645) (lf 954855485617012776) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 7305793435686459179020) (lf 97318121808009) (lf 97318121808009)) (lf 981901281160872082) (lf 3457325)) (node (node (lf 1433759) (lf 8855419040162426601526) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 7453340380972290916390) (lf 3959873587) (lf 3959873587)) (lf 1144036915530023070) (lf 3457387)) (node (node (lf 2214797335) (lf 1008922872817385556) (lf 2214797335) (lf 2214797335)) (lf 14161584323) (lf 7315742797) (lf 9328721964)) (node (node (lf 10805829785) (lf 8191093033839028895752) (lf 10805829785) (lf 10805829785)) (lf 44535388921925) (lf 991337) (lf 756688303235072024))) (node (node (node (lf 40133852209157) (lf 100060390408236) (lf 40133852209157) (lf 40133852209157)) (node (lf 128654337392778) (lf 747678908983590932) (lf 128654337392778) (lf 128654337392778)) (lf 696393) (lf 3473723)) (node (node (lf 14026940557) (lf 112158239719482) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322663) (lf 891820485338775620) (lf 135802505322663) (lf 135802505322663)) (lf 1925347) (lf 3449251)) (node (node (lf 87971199107220) (lf 8855491117547673960538) (lf 87971199107220) (lf 87971199107220)) (lf 13758931077) (lf 132507192090799) (lf 6845579275)) (node (node (lf 11476983971) (lf 7453277314084833198088) (lf 11476983971) (lf 11476983971)) (lf 5436465223) (lf 140204243140798) (lf 954846689523990552)))) (node (node (node (node (lf 286731) (lf 92362869375004) (lf 286731) (lf 286731)) (node (lf 783718705347707014) (lf 7305577262904345001996) (lf 783718705347707014) (lf 783718705347707014)) (lf 1712209) (lf 3293455)) (node (node (lf 1663115) (lf 8053899308) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 7674737329858134196246) (lf 7449600047) (lf 7449600047)) (lf 12765696389844703002698) (lf 3375437)) (node (node (lf 1220629) (lf 1008926169741606984) (lf 1220629) (lf 1220629)) (lf 11585104751532957843482) (lf 62129454243881) (lf 83572212432920)) (node (node (lf 1302559) (lf 5460866824533992112136) (lf 1302559) (lf 1302559)) (lf 57729259986953) (lf 132507191877809) (lf 119853613269003))) (node (node (node (lf 1597587) (lf 131949449314332) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 6125039685380314759180) (lf 26940786647049) (lf 26940786647049)) (lf 1008921229322190992) (lf 3277089)) (node (node (lf 81605370723245044590002182) (lf 100063611781174) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 7674611236765148987428) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 123710025195727) (lf 3539291)) (node (node (lf 87421443301523) (lf 139646433427528) (lf 87421443301523) (lf 87421443301523)) (lf 1144019320927797406) (lf 109412288176133265261412394) (lf 92368305455144)) (node (node (lf 12819095707) (lf 5903651732698609958920) (lf 12819095707) (lf 12819095707)) (lf 99740291233317385788735498) (lf 2023543) (lf 1080992562758418538))) (node (node (node (lf 11074183301) (lf 92367030386728) (lf 11074183301) (lf 11074183301)) (node (lf 96768366002312) (lf 1071933684510949388) (lf 96768366002312) (lf 96768366002312)) (lf 14295908548) (lf 3244337)) (node (node (lf 1187857) (lf 8634085132875273601078) (lf 1187857) (lf 1187857)) (node (lf 303125) (lf 999890383721447462) (lf 303125) (lf 303125)) (lf 53332689952801) (lf 3285391)) (node (node (lf 18143619751945) (lf 1144030862041202772) (lf 18143619751945) (lf 18143619751945)) (lf 15235342531) (lf 7315497005) (lf 9329115180)) (node (node (lf 123705863905425) (lf 7453232278088559411208) (lf 123705863905425) (lf 123705863905425)) (lf 12249124497688531386380) (lf 1007675) (lf 756688308335345688))) (node (node (node (lf 79791760605869319544422404) (lf 112155286896684) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403964965) (lf 7674755343157132083220) (lf 59926403964965) (lf 59926403964965)) (lf 991329) (lf 3244351)) (node (node (lf 11879587985) (lf 1144034160575987770) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974220161190) (lf 8781650087062056714310) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15772442787) (lf 3391869)) (node (node (lf 1269787) (lf 9372026973210245202010) (lf 1269787) (lf 1269787)) (lf 6912794691) (lf 140203773485231) (lf 119856096297032)) (node (node (lf 15235113123) (lf 882780300735184904) (lf 15235113123) (lf 15235113123)) (lf 6375989323) (lf 3187075) (lf 1080947480969412632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963973643681820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 666609717644263436) (lf 1384489) (lf 1384489)) (lf 62128917192777) (lf 3162391)) (node (node (lf 81000833945388945089052676) (lf 139646433427500) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 7305631313796454940698) (lf 16040468655) (lf 16040468655)) (lf 122610245066907) (lf 3244369)) (node (node (lf 1946329093) (lf 1080987063388209224) (lf 1946329093) (lf 1946329093)) (lf 11732412989545260630046) (lf 62129453998121) (lf 9328492572)) (node (node (lf 6375612447) (lf 6272523563778688778248) (lf 6375612447) (lf 6375612447)) (lf 7047028805) (lf 132507124760752) (lf 1080987064931844192))) (node (node (node (lf 872488965) (lf 819747495050919976) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 7305649320498383061004) (lf 57727112224777) (lf 57727112224777)) (lf 1728595) (lf 3260711)) (node (node (lf 1433745) (lf 8855355989767643299894) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 8191147092427720228900) (lf 16174686383) (lf 16174686383)) (lf 140202833862815) (lf 3457383)) (node (node (lf 711652314142883974) (lf 981896877006602316) (lf 711652314142883974) (lf 711652314142883974)) (lf 1450145) (lf 131407411765419) (lf 1053934681110429736)) (node (node (lf 14966841503) (lf 7010456377123196321800) (lf 14966841503) (lf 14966841503)) (lf 129207314784459) (lf 8523800679) (lf 756688302966538264))) (node (node (node (lf 188423) (lf 981877085797302312) (lf 188423) (lf 188423)) (node (lf 58827026571307) (lf 6272586620770541846548) (lf 58827026571307) (lf 58827026571307)) (lf 778311) (lf 3375413)) (node (node (lf 3288473609) (lf 8855491097756464660534) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 8781505956480817807402) (lf 4228309015) (lf 4228309015)) (lf 15101313184) (lf 3408241)) (node (node (lf 2214797321) (lf 1080980466855444564) (lf 2214797321) (lf 2214797321)) (lf 1613893) (lf 69826572574823) (lf 1008906381149601846)) (node (node (lf 1335331) (lf 6494019600652427411464) (lf 1335331) (lf 1335331)) (lf 114912724033677) (lf 14093884496544902529118) (lf 819738698957897752))) (node (node (node (lf 684626317392527492) (lf 128649974579244) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532857727317475340) (lf 6125057705276382412822) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 991257) (lf 3547567)) (node (node (lf 1204243) (lf 131949449314362) (lf 1204243) (lf 1204243)) (lf 450601) (lf 15168209060) (lf 3506557)) (node (node (lf 86871821664394) (lf 1080987063925211232) (lf 86871821664394) (lf 86871821664394)) (lf 13356253318) (lf 9372026984762365821102) (lf 9060532296)) (node (node (lf 11342749829) (lf 936823496263729160) (lf 11342749829) (lf 11342749829)) (lf 7449862223) (lf 3318163) (lf 8855392002071987912728)))) (node (node (node (node (lf 1335429) (lf 8053653532) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 6272568601973985820684) (lf 57727112241189) (lf 57727112241189)) (lf 123709085573325) (lf 3195163)) (node (node (lf 112159649513604) (lf 100063611666486) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819226791) (lf 8781559990880253329434) (lf 12819226791) (lf 12819226791)) (lf 122060489179290) (lf 3424599)) (node (node (lf 117108257235077) (lf 131948912361544) (lf 117108257235077) (lf 117108257235077)) (lf 96114251522628260181950494) (lf 108807751488355205487591464) (lf 119856096296988)) (node (node (lf 4228112407) (lf 5682263782215928414216) (lf 4228112407) (lf 4228112407)) (lf 5436416009) (lf 13651140118577370775602) (lf 123154631426144))) (node (node (node (lf 2483134469) (lf 8264961092519480180776) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 7453250294686092181516) (lf 7046766601) (lf 7046766601)) (lf 14698586323) (lf 3244331)) (node (node (lf 1695883) (lf 8855392018564662329398) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 8781415882289246978086) (lf 16174686353) (lf 16174686353)) (lf 1008928926708908190) (lf 3342697)) (node (node (lf 18143619768341) (lf 8855491109851092566092) (lf 18143619768341) (lf 18143619768341)) (lf 5033730115) (lf 130857655943338) (lf 92368037412904)) (node (node (lf 10625473221738958618640) (lf 6272631650169745866760) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8634004080183119200394) (lf 7986798647) (lf 918817891967795224))) (node (node (node (lf 1237127) (lf 92367030632488) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 6125039689778361270292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 7986733127) (lf 3227961)) (node (node (lf 5436219409) (lf 119852807815226) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161703) (lf 8191246178216592326704) (lf 65425170161703) (lf 65425170161703)) (lf 1859683) (lf 3391859)) (node (node (lf 84122774184073) (lf 8855446081551400173658) (lf 84122774184073) (lf 84122774184073)) (lf 117111747289283) (lf 110621361578709332299202606) (lf 100064887242806)) (node (node (lf 11208532131) (lf 8191120055436793167880) (lf 11208532131) (lf 11208532131)) (lf 112713499443340) (lf 140204310388927) (lf 9371765728147973521432))) (node (node (node (lf 1138699) (lf 1053954470104891436) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 738672809240461334) (lf 3288719399) (lf 3288719399)) (lf 8120868889) (lf 3227975)) (node (node (lf 10134659219) (lf 112157031759944) (lf 10134659219) (lf 10134659219)) (lf 991273) (lf 57731273252903) (lf 3408255)) (node (node (lf 981871590588432522) (lf 131949449314406) (lf 981871590588432522) (lf 981871590588432522)) (lf 4899528773) (lf 62129856913489) (lf 9329115208)) (node (node (lf 88859811084653856798556166) (lf 5682263784414951669772) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16040730831) (lf 3260681) (lf 8855419023669752184856))))) (node (node (node (node (node (lf 286725) (lf 1080947481506611224) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 6493920523659648335884) (lf 100616656707747) (lf 100616656707747)) (lf 16040714439) (lf 3211535)) (node (node (lf 1155211) (lf 119854821228588) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 7305766419586253045782) (lf 7449468971) (lf 7449468971)) (lf 1794139) (lf 3195211)) (node (node (lf 14161207443) (lf 1080980466318344264) (lf 14161207443) (lf 14161207443)) (lf 32439015923739) (lf 108203214782563847118798886) (lf 756688309610414104)) (node (node (lf 1279039888305635348) (lf 666609718919331852) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 44535120453641) (lf 13577312605488510992432) (lf 116555078336523))) (node (node (node (lf 1335435) (lf 123153356161052) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 6125012663782550487052) (lf 7046766631) (lf 7046766631)) (lf 132505178579089) (lf 3178785)) (node (node (lf 385055) (lf 100062403821622) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 747687705076613156) (lf 62125695672361) (lf 62125695672361)) (lf 8523620447) (lf 3440987)) (node (node (lf 116558434312324) (lf 1144042956669141064) (lf 116558434312324) (lf 116558434312324)) (lf 17114325151) (lf 58830516477995) (lf 9329115164)) (node (node (lf 12819112095) (lf 5903633718300100444168) (lf 12819112095) (lf 12819112095)) (lf 50032947060803) (lf 1859763) (lf 8053899275))) (node (node (node (lf 10000375941) (lf 1008898681950765096) (lf 10000375941) (lf 10000375941)) (node (lf 792726454291169416) (lf 7674737324360576057356) (lf 792726454291169416) (lf 792726454291169416)) (lf 1744981) (lf 3522861)) (node (node (lf 1695903) (lf 981884782378696758) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 8781505954281794551846) (lf 12282388643) (lf 12282388643)) (lf 1843297) (lf 3506539)) (node (node (lf 1677910025) (lf 1053958868151615572) (lf 1677910025) (lf 1677910025)) (lf 15235326147) (lf 7315742765) (lf 6845464587)) (node (node (lf 123705863954585) (lf 738665112659066888) (lf 123705863954585) (lf 123705863954585)) (lf 44535388921869) (lf 1040507) (lf 6715371531134182948888))) (node (node (node (lf 79790579942186610048679940) (lf 1080963973643681836) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 7305676346494193844244) (lf 26941055131685) (lf 26941055131685)) (lf 991317) (lf 3506491)) (node (node (lf 10805715081) (lf 116556286296122) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322647) (lf 936856481612562500) (lf 135802505322647) (lf 135802505322647)) (lf 1859779) (lf 3187075)) (node (node (lf 84122707067016) (lf 1053962167626055770) (lf 84122707067016) (lf 84122707067016)) (lf 14295801989) (lf 140203907735759) (lf 128652189450298)) (node (node (lf 12013854883) (lf 792708308187611144) (lf 12013854883) (lf 12013854883)) (lf 6376005711) (lf 140203706269886) (lf 981868287690866712)))) (node (node (node (node (lf 548875) (lf 92367030124572) (lf 548875) (lf 548875)) (node (lf 819747502366670982) (lf 7453151215494289850380) (lf 819747502366670982) (lf 819747502366670982)) (lf 53331750395977) (lf 3326223)) (node (node (lf 1155085) (lf 1080992560946429996) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 891795196571336726) (lf 11879702699) (lf 11879702699)) (lf 12765696389844703002650) (lf 3457357)) (node (node (lf 1946329107) (lf 119854821228616) (lf 1946329107) (lf 1946329107)) (lf 11585104749883086422042) (lf 66527500754985) (lf 954846692946640920)) (node (node (lf 2214846491) (lf 5682227753418909384712) (lf 2214846491) (lf 2214846491)) (lf 5436416069) (lf 16175186128) (lf 119856096542810))) (node (node (node (lf 1597603) (lf 139646433427484) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 6272613637970259607564) (lf 57727649128485) (lf 57727649128485)) (lf 1080978823360118928) (lf 3162407)) (node (node (lf 1187979) (lf 1144014369366540342) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795094032) (lf 8781415881189735350308) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 140202833862875) (lf 3318163)) (node (node (lf 100615582834835) (lf 8634031101774372962380) (lf 100615582834835) (lf 100615582834835)) (lf 1564849) (lf 109412288167125515646877738) (lf 1008898684568207400)) (node (node (lf 14966579355) (lf 6051225685288554807304) (lf 14966579355) (lf 14966579355)) (lf 120410416455883) (lf 8523817079) (lf 128652189565034))) (node (node (node (lf 13221666949) (lf 918826691014000680) (lf 13221666949) (lf 13221666949)) (node (lf 96768365985928) (lf 5903633724897170210836) (lf 96768365985928) (lf 96768365985928)) (lf 14295908500) (lf 3260721)) (node (node (lf 2214731789) (lf 8855446061760190873654) (lf 2214731789) (lf 2214731789)) (node (lf 169328146415636) (lf 1071947978162110502) (lf 169328146415636) (lf 169328146415636)) (lf 6510223393) (lf 3309935)) (node (node (lf 2214797333) (lf 8855491114249139077204) (lf 2214797333) (lf 2214797333)) (lf 14161633475) (lf 1957999) (lf 100064886734902)) (node (node (lf 15100813465) (lf 8191102041038283653128) (lf 15100813465) (lf 15100813465)) (lf 12249124496039062568972) (lf 25502367852) (lf 9371702677753190219800))) (node (node (node (lf 79791760605869320014209030) (lf 116553870278700) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 1071938082557460500) (lf 26941055082509) (lf 26941055082509)) (lf 794649) (lf 3277119)) (node (node (lf 14027071633) (lf 123153356161082) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161174) (lf 1071965570348154950) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1851588) (lf 3416479)) (node (node (lf 50031738724379) (lf 1144034160576233562) (lf 50031738724379) (lf 50031738724379)) (lf 98531217785703672605851654) (lf 1144046262788374734) (lf 123151745351687)) (node (node (lf 1351717) (lf 7674737322161552801800) (lf 1351717) (lf 1351717)) (lf 7449731147) (lf 3227907) (lf 83570937364504)))) (node (node (node (node (lf 1106053) (lf 100063611633692) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 8781316788803793485836) (lf 26940786663461) (lf 26940786663461)) (lf 101553310987325458780586000) (lf 3227927)) (node (node (lf 79174300680324) (lf 100060390441014) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452199) (lf 7305658335394219212826) (lf 11745452199) (lf 11745452199)) (lf 122610245001371) (lf 3293521)) (node (node (lf 5704491029) (lf 123153356161096) (lf 5704491029) (lf 5704491029)) (lf 11732696719070832541726) (lf 13282196226605860044872) (lf 100064886702108)) (node (node (lf 2080595991) (lf 6493884492663606050824) (lf 2080595991) (lf 2080595991)) (lf 4899512329) (lf 16174940336) (lf 123153356161031))) (node (node (node (lf 2483101701) (lf 819747495990444072) (lf 2483101701) (lf 2483101701)) (node (lf 3288670217) (lf 7453223273088327909388) (lf 3288670217) (lf 3288670217)) (lf 696403) (lf 3309863)) (node (node (lf 1695889) (lf 918834387595395126) (lf 1695889) (lf 1695889)) (node (lf 11879653521) (lf 792723701350400036) (lf 11879653521) (lf 11879653521)) (lf 140202699612367) (lf 3178857)) (node (node (lf 819742003801809030) (lf 8634085144969901506636) (lf 819742003801809030) (lf 819742003801809030)) (lf 12752126112) (lf 129207851638955) (lf 1080956277062172679)) (node (node (lf 8191210140627843104918) (lf 7305604282303086018568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 129207314800843) (lf 1040503) (lf 83565836730392))) (node (node (node (lf 319495) (lf 1008898682353614888) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 7305604288900155785236) (lf 58827831877675) (lf 58827831877675)) (lf 778263) (lf 3424565)) (node (node (lf 5435957257) (lf 1053942376416755766) (lf 5435957257) (lf 5435957257)) (node (lf 3691307031) (lf 8191246174918057443370) (lf 3691307031) (lf 3691307031)) (lf 123709957996704) (lf 3457393)) (node (node (lf 2214797321) (lf 9372026969911710318676) (lf 2214797321) (lf 2214797321)) (lf 46734412161093) (lf 69826438324327) (lf 100062403674123)) (node (node (lf 2617548835) (lf 7010528434717234380808) (lf 2617548835) (lf 2617548835)) (lf 114362968260804) (lf 14093884496544902529086) (lf 819738699897421848))) (node (node (node (lf 756683911430455428) (lf 8053653548) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068532859376786243596) (lf 6272631657866327261206) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 6510256201) (lf 3195205)) (node (node (lf 1543675923) (lf 139646433427514) (lf 1543675923) (lf 1543675923)) (lf 450585) (lf 1605796) (lf 3539325)) (node (node (lf 981871590588432522) (lf 9372026976508780085344) (lf 981871590588432522) (lf 981871590588432522)) (lf 13826056326) (lf 1144046262788145326) (lf 6845693963)) (node (node (lf 92370051022980) (lf 999873891047030792) (lf 92370051022980) (lf 92370051022980)) (lf 14027448523) (lf 3482023) (lf 954846691940007960)))) (node (node (node (node (lf 1597573) (lf 112158239719452) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 6493929530858903093260) (lf 3288670247) (lf 3288670247)) (lf 132505178595533) (lf 3277083)) (node (node (lf 139275) (lf 918834384642572342) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 6272640672762163413028) (lf 16040452263) (lf 16040452263)) (lf 120410617757850) (lf 3227993)) (node (node (lf 83572884127876) (lf 8053899336) (lf 83572884127876) (lf 83572884127876)) (lf 12819292335) (lf 13282196226605859799080) (lf 123154631229468)) (node (node (lf 6375596055) (lf 5903624711100845686792) (lf 6375596055) (lf 6375596055)) (lf 57729796874249) (lf 2023651) (lf 1144037459715145824))) (node (node (node (lf 9463472261) (lf 8855256902879259574312) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 7674611223571009454092) (lf 97318121824421) (lf 97318121824421)) (lf 14295916739) (lf 3309867)) (node (node (lf 1302663) (lf 954863184614424630) (lf 1302663) (lf 1302663)) (node (lf 1080961229026295952) (lf 7305703377987562766374) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1144037465621479582) (lf 3359083)) (node (node (lf 1677910037) (lf 1053954471044661324) (lf 1677910037) (lf 1677910037)) (lf 5033746499) (lf 129207784521898) (lf 92368305848360)) (node (node (lf 10625756950164884652048) (lf 6493992579054663139336) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 8634058123378647646346) (lf 974903) (lf 981868287690506264))) (node (node (node (lf 1368199) (lf 1053934679835361320) (lf 1368199) (lf 1368199)) (node (lf 95668988559498) (lf 6272613642368306118676) (lf 95668988559498) (lf 95668988559498)) (lf 6375923735) (lf 3277113)) (node (node (lf 9731940489) (lf 123151745351738) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 1071953475720249392) (lf 105015642841255) (lf 105015642841255)) (lf 7181492323) (lf 3424627)) (node (node (lf 88520954929289) (lf 1008926171352268890) (lf 88520954929289) (lf 88520954929289)) (lf 13758931139) (lf 110621361574202983892762670) (lf 9328721978)) (node (node (lf 11476967587) (lf 765686710423339016) (lf 11476967587) (lf 11476967587)) (lf 114362968211596) (lf 140203773386943) (lf 83567716024344))) (node (node (node (lf 106507) (lf 1080976068271767596) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 7453232285785140805654) (lf 4228259887) (lf 4228259887)) (lf 8120967241) (lf 3260743)) (node (node (lf 10403094675) (lf 1053954470104891464) (lf 10403094675) (lf 10403094675)) (lf 991257) (lf 56631493189671) (lf 9329115143)) (node (node (lf 18143888236565) (lf 139646433427558) (lf 18143888236565) (lf 18143888236565)) (lf 57729259987013) (lf 62129856913457) (lf 112157031759883)) (node (node (lf 88859811120682653817520134) (lf 5903624713299868942348) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 13893198023) (lf 3293449) (lf 981868289704280088))))))
set_option maxRecDepth 524288 in
private def p21747 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x173a370c6f30b9d1b6e37885ce8b3b1b842ce45f38db6167200ac5f3002917be2f780148bd717ac00a41bd81a6014c0de4bf5860a0664142831497af015c5eb4b7381f601545b94bab8b962eaa59fc08b167d2d060458b409673022c59c4b0b80c22c2a1ddc08d07750276043809c8417017c10543bd811a0ef21dfc08d077d084e02f8212841f017c107420d80be0832108c05f0421097e045825e84c3022c13042638116098a581c08b16050996045826482670174099413780ba04da09cc05d027101ee02d807a8133021c04c409b810e026a09ac05d026905de044817682eb02240ba417b811205ea1bac06106e90dde030837686e30d241b84af580be2bd25f9c2a1172d2fc62738352837b06f40334b69834a01740ad8b688c8b1b643224bef81c2025e043809697db01740d2815f02652fae13f8be981b20aa25c0c2d316b518ee5c0863a975b066402b82db17590dce010802d06e52f9e0d484c4977708845dd4bbd8ac2179a338c6af0ce12eee06a8bbc96b70a2402b8199177618cc5ad463785ae18da336c28903320c145ad831d0c6718cc371866c94ff0b4c16a8a7e8d1719cc3454be580fe0344137803d01252f8e04481af0c2d01de02d8076963f010c58f4be1834a032a303c60704b92c160458b04961f0114587448b89162c1a305c0e700e902b630580ac97bb03c41fc80ca8c2f03c4304c3fb0195181602980ad00a6181430486e70dc617e430b806717ba04aa5efc58108312f7610a82d104152f6e5b685f8974f2e9c0e04bd9867e2f0a317c62f01592f5e1418b5a97ab03c45e9496392c60dac48846878dd21a1a5e9c08b051e032a598c053015a181437385f900d6001c5ae467b966219ea1e0c08d07812f4602f829101952f3e263841a979b0fec2624bcb85b618da5e4c551124d2f1e1f18053067e0e1c1b74bc5978a02b2349c69308312f1630485fb00d5183e30780ac978714941d64bc184ce0aa25dfc60501592d765ae81fc977b051c31b46dd8dde1b742ce4bbb860a0c525dcc5fb0c992ede0a080d3044209f431b4bb580a600e41cc806896cf133420d463780a62e0c357863703f600440038b669707014c2ff861b170518be31782008cdf1b343374b6b815a2dac0e0463f8d5e18fa5d9c2950af12ec602e81b3026919e637186788d0719cc3414b9183be07da0decb9103792ebe02681dd03ed2eb607d812a84b30c1412c4bab887612942474b5380be2d4a5d4c08304b1198e37e86ef0cc52e9e5be862a974b016c02080e900ed2dee04380e316f52e8e0e784da80e702cc05f807296a70a445a946a58dfa1bbc352460d8c1a02b25d0c20905d92e7e0d6832c973b0b14189830a973703845aa4b9982be01e25cbc3fd0195037e0208078807f037c01f4607815a181c31d4b9583b614041014b938dc618ca5c8c62b0bf71b8c2fd46618df619825c7c63b17020ab2301c6e90c052e1e5ac82ac960f16742e78b070db5176637c85d896932d2437cc5cf160e1be25bdc049012d2dde374863a8c5f2dec31945f580ae2e1a01fc087007e025a2f6c62f0c6e17b42fa85f90d022dda5c6c60901592dde5bb806a8cfb1b8c33e4b8b8c6e1abc3404b89880213125c3c1db03f92e160a38b56965b010459645f180aa035411b8147015a181430485ed0be217e430b8b8380ce00140954b818dd2192a039c04100e52dfe04683f701952de65bc80ac96fb1b8c30b4b7b8dc618225bcc60b165604aa328c5f50ca12dde004836e96ab021c5aa46158dce18525bac055006e034c0a08b5780ce02b45ab85f88c3f1b3430f4b6396c618ba5b9c197025501d602d807496e31b9c3174b6f80b601ca30ec6e90c392db6373867a8c0f1ba43034b6b96ae189a0bcc08902f12da607e81328c331864366863496cf04ac0338b658c2a2d8e37385f88c2318a43748610965302345944b618bea18da5afc6fd0d831bbc3604b5d8c6e02b42fa860c96b7076c0fd4b59815a19245abc6e70c092d56023809696a70774105407980b601e236bc5870bef17dc36b4b51803e00bc0fb4b4f808a2c5a0bec08902f9079e0f381e90b552d360388168969705bc0c34b498b5e171c2ec46df8dbe167234dc6e50d352d1e35586b10ccd1a8e37d86a2968b123c2ce86a70dca1b7a32bc6e50cad2d0e15e82b501952d0614c825e967f0a5c1304b3d86c60f5a369c3b507ad10ce2e385d50b0a1be437d86d2885710ac05b84329677006c01683689673077c12f4b37811a0ffc1a483c0965f2cbc4fa838913dd2cd61568b338c5e2cc637386488cd71b9c3354b2f87360e0c4f84b2d80b6039c0b0807496571b3430c41e3817a030c01841e183c2078c2d5437180c20ffc1b84b2988020f021bcc06106f12c9e2c78597052a2c9620480ca964706a425e4b2181ce06940af81d2963f016c074824500ed2c7633d86e70d252c6e14a8576961b02341a18b0c96330fe425fc06106820dca25dc4bf018e12ea58bc05b01d601da58ac1a909a22c4e1fd84c09623016c5854b0f80b603ac03a4b0d87a60fdc1dd4b0b87f20dc2584c48d0b9e1a8c583c6fb0dd52c1614d82629607079412f4b018b9615141d4852c95ff09c457ec5cf0c8a1b643794afb8b960ea42494af98df61be20bbc10b02ed2bde21f844100612bd60f2829704252bce236847111492bc620884151271) (ReplayFast.packedGroup 6 0x28bc0c0818314bd28be52a8087011628140bf8a2e996f0234044843d093d32d637085f70b0932ce2e68bfd061d2a4e2a38257061e14ac36286648daf1b5c3704a55810e022c0448a291526061452a4c438d8a14aa3d6c3eb18851d5e3ab852a8baf1be42eb474b8dc217dc2c447498e961eb42a587488e97150c2a3874a982317346084cb18a921bc2657c08d0116151c3accbf70eb132b61528588984f02e46134cab852e07941064ca996ca04aa653c29103ba08fc1064c118a8e095c60841eb83d607b42d54ca5810609ec30645eb80ae075c2f54ca3810a0fb43584ca1851206845c64c9f81da32760d380ca993703b40d480ca9933101c1bb4c95851e2ce24f3cc9513ce08945604c9781ce010c5b74c958472087c11b89d09927155449443c7878e0f145054149829227ea352c6a5091d324620385e0991f03bc0708a10991b14945c74123809a048a645c08b0532032a644c0f701f627f212dc27b03b2099c12d4c8787e613e41b74c85819202dc641c20d1903007403b4c7f8b020aba63ec1ab020604e256ac2570aa62b52093c0ff02e90486093801b024131ee2a985d698f316942774c77887a113263ac29b1671162e37085f70b1531ce1a183688f4f167c278430d861a1e9a3d5c43d089d1e8e21e84508eff10f41b184508eef129c2ea47478492139414f85788e430ae42c8430d8e421dfc186877709e10c3618687ab0b8e01fc04181ef0e8e15343c3cafd04e91dde18687ab0b8e021404184dd09ca1e8c2a2852f8dc21b1429743458b4a13c42778051068a0da2390c7210eee11ec3c38c7186c6114a637c42318db0ae42cb4c6b876a127a562c36309e91d9621184da8e43043404080830eca1c84562862098d3139429c4c67876a1262632c6230de1318e27480308e43020403f872098c318940c4472183121c8262fc41318bb15241e64c3589d230d262dc43d093131560d681748f4b15a4065478d835a30ba3abc6c50dc10c363b2874718aa1d5c0408085010615342a3854b0efe1e8c3d284e50ac214e42f085e309460c441da830d0f1a199c355849098b30a6459c4c5789ca13c262ac08101061d94629c5cd0dd62b161618661061d2a26161830e94ff2a2453f82d715891d5e3d385c105f21d5a628c3fb0852032a5cfc299173d313e02b86810cfa2d845c68c4d801a07f2625c08507de1ac2624c01b03ed311e2838c458d6a167218ec3050639310e19f838d18830dbc5ed806a987f06a40778608987b00e406a823b073201aa61dc2950b1a0ff42b94a8994fe2a225f6c10317d912560d5810302e905de24a8176987315f427c855a986f0b540954c3589ce00c2619c0ff034605d2618c39b0b8a1472617c17502f2042c24c4b8f84ce07645c74bad857e032421746fb8506076c18282db0df50d361a6834b0b55181e0418285060a181a30cc2db175a18640fd4c2d844a2f5a37dc6fb04b930ae2b385e09827063c6094c29880e0de2613c025027130960718b54984701740d880ca9843180434c841a983f13942774c1d85a62f5a5f0c05d17c12c960da8b249837158c0654c1981fa04e25f9c1b100ba2fca60bc02906f130560218076982700d40c081bc98232ff41844c0f83fa004c1b74c038812300a606c405097d302e17382e10b55302613e84fb0afe156a592c2a11649301e2028376980b10141bc4c038bbe2fea600c2d716e52ffe1618308802b2cac00a4bfd8cc21baa59acbf90bfd19de13e84fb0afe2cd40fe435b83fa18c431c86770d7a0d6c233851a8d271ac43494bfb854215da5fcc651055d2fde272853e97bb17ec0354bd9880e12fa37dc6fb0c792f0e1508bbf880e032a5c7c27b171e096a1eac2d717ae18645b9409981ca0f5404c4bb796ca019a5cec347068a16aa5cac06716ca2dca5c5c6f90ba92dd6077842c96cf03f409a4b5d8d221bc25a4c04300e91bee5c98bd68b4705045b942f381ca025a175c2eb0b460bca37bc20117160dba37ac5c50601181602f86048de7015c5ae462f80ae18ba2ecc5c70bb117b602c85ec8ddf06445ba466d80ae19b212cc08304b11bb61f38b668dd309fc15746e7810a2f0a372c08517b11b8e02c8b948dbf171c5a446d980c22f72368c191176d1b3e2e68b9c80d7014c035406780a6019a036c05300d901a6029806880df014c037452d8b9214b2297c5c90a5d14ae2e4852a8a53172429444918b961242246c5cb091907ee02b81fa84b7020c12d4173810205ca1b7c05906dd024e03f8092875702141d541ff80ae07fa101c057040507f602b81fc8403015c100412b80aa04aa04ac07f01290976041825c875b02141d645d58b8e1752184c5cd0611124e2e58492891f172c247430f8b9a0c3a186c5cd06190c2e2e6830a8baf171c2eb46cd8dca1b7a34ec6e50d391b2e37786ec8bdf1b8c2f746b98dc61ae234fc6e30d3d1976371865c8c271b8c30946b18dce2efa2f5c6e70bd51a1637386ca8ceb1b9c34246698cea19a232cc6750cb1191e33a86468c4b19d431246ab8d621aaa348c6b10d21188e35886228d8b1b6436246b58db21ad2347c6d90d1d17ce37d85f28d7f1bec35f46738ce61b4235ec6730d791a6633986988d5f1abc36746bb8d5e1aea350c6cd0d41197e366865e8c5b1b3431646778dd219da2e7c6f70b9d1bc637a85ce8ddb1bb42e746eb8dd6)) (q (ReplayFast.packedGroup 6 0x251423889029b2f119448b4d9588d624226c9c13505d5364626f85510a55363e15283369b1b10245914d8b88ea11c43f44d89816e12f26c3c4110eb136162e585c912cd352e6a583dc9b070a3c1304afb8dd61a8c57d4d8186c635fe1a183bc90ff154c4d6487d90fa15142a3854310fd223e44785470a86224a6becd7d0a8a151c4404d7d9122153449f4d7b85f223126bcc3fd0861232617c88c89aef07840fb49698b8e172c4b44d75882602441e6493d86a213ba447c9810a96224243ec87d127a15344474d7386860efa43ec5490a9621f26b8c43b091935be1cd839507122b8a459c2f9116535b627481f309e135ae086844e9acf10f46acc051009a11425afcd5916be359a6b4c10d059d359e2ab85b50ba9359622f8a129ac71aec34045f38b4217922dec2c10b7a17ca6b0c4df0aae33da5d9cbb30b1d318e27b84f106ca318a5d9cbb30b2d1b1e31186c69abf0aec15980ca9abb012404e4d5b839e135266cc34f19b1356626f85570a510f3e04883ce9aaf0da427a4d55881a134a531cd3b0779296e52d8a630302285a69dc3f71a75354e1fb83bc9aa30f4c1fb844d087e10f41e04d4f816e0f026a6c3f709a520fe17c82fd107d352e1e083f707bd352607f811e9a8f30cc26a4b47968e0c3a6a2c3510781350e35484929a830d441a184ee917b0be445e494f81de10c24a3c94f0aaa251a69fc5530aae24724a4c5530aae2522349c0dd0d2534f620f8d3b8806165268fcd1f02d125362a8894c99ef0dac282492399ee248a69cc465124934de416811712a914be2e4852e9a6b0be417f82fd0f8d34ce14d859098c3045c6304d31836604e2303c1990c0d06f60aa81bc99ff16d467f4cef84fe33ba31bc2250c6d338613f8ce09a07037463f4ca180ae328218ec285063930e61f98c388c330a2430c4677844619da5ddc27d17752f262068bc881f303e46814c41871a310266fc19b19bd327e1498c9e986f067461b4259850a0962376c0db0dd91ba606c86e88dcb0fac37246e3850e1b8a260c1af098132960d78ca482b706940ad474f8a861d3a697c29f042505de0d7817696070a5c5814d2d8a0217b2695c4090536032a694cafd04e5349e1918ce29a4b0a44108420f83ba083a691c141179534862d482f096a708fc5a94d1f826e30640b54beb81ca026a55fc26717d517b655f85ec9a3b075c10c81fa8407076c1014d1b809a04922d9c5bb0b6616dc4bf4bc9870e341a490ccf71792248267bc5550aa6246a289ccf70a12144c4244cf7909a143448f4b2f965e0e2c67b4d1983ae0a240fd4d17887a126a68ac1af024d1f763ee82f910112cfe0f28b3e949f0a24169862e8437293c110821a9a27055406980668983100424b84c09a2313ac1d98538837b064c0de457183ba084a2b7c56f019215c2687c2910419343602580969a1711a4237847512893426022807499d31404674421783ae085a652c49702f92ea65d4863f1949341e683839307322baa683cae3073e2b92682c28b05062b6210dc21b1561340e01d8183023134062d2845098830e1462046d185b61b4267fc5550a0933f60ed86f28beb0a0c2fa4217842e33b267dc26904de26f267cc26b13a933de1ce83a115d531061bf89ea97970a245e54a9598822a540c18a30988306140bf8a2a935b16bc2ea499f876a14e24c8c12502c5263e4c7899f131a06044ce498f931e26440c189ac931f06140bf898e957f004c0038c40827f017402d813e95470dac3c94a4f954608b455f413f82a204fc0a789a78286266a09fc05d02a2016c4d3813f133d05460aa8151028e293a67ac05f19ea08dc1188aa099eb017c02d89cb045626ea679c05f00ba0c8c1754cf1803a082a677c21f055d33b613e86f28c6f051c31b45ed8bda07f2675c1d719d30a2c0fe4bdd97ba1a52344c04500f119e633c868899cf078c1bc4ce586860eea671c5c10bc5338611c82ae99bf12240b94cdd80aa067c3064cdb833a03dc09f8c3699b30d442d5415b82b604d2101c2830405335e1b3804d09e933360e88ccc99ab100c29883510779334e0b683a30939334633386ab091d1aa636286a8999f05bc5494ccd884a135a665c05d026a00940654cc980be083401380ca968b172c162816f1689331e2e083230bc9331621e84d1093630cc3d54cb9834e322a659c4e517ee31d429c4caf876a0f72639c4f109de01446394ad58a9a02443acc6e10d1e0f423a7c55109be14a23a1c04b01391c5e38b876905f21d3a38bccaf0e861c5c05e80bb0172022c3a687270eb2297c3d88cb30f1e295465f832d0f6615d456a87ae99671d3452f87b10a961c9c162816f197e32e43d74759811a022c3c180911966095c3ac4cb3984e02ec05c8087011602245148a1d02de0b543c78a3b14aa0cb2657c7170e860b14657808d01161d643a6854704ae32dc3c78cb302de1c9a661c5bd09be2c1a657c7170ebb1e743c484770ef91d665fb87ae8ea70c4c6084751882216123a1c75d0e2f1d0c17c87170ea6119c3a84753996e1d4c0b78caf011a022c1618cb304ae1d62660c1cf02c932fe046808b17ed2b561898ad48e470234045854717ee1c8a5d5c16f175532f625e85e69977153c18885e28e870be43a14c6198c2173a65cc2571965297e046808708460f6a517c257145d29560468089095e1272517c08b14aa) (q (ReplayFast.packedGroup 6 0x29ec532c181007a0252397cb4f00b60cdc39781b514fe2ae418f844102720592094c1b91a1204ec00884db169e13541fd805b098e0ae4094842f03820f4c0c9818f0aea057455c8a728e5f2d3c1fd805b066e06d453f8ab90c1210f40b28c2706461312094c62b172606e468484db169e085426a83fb008a016c15c8245085e0d741e98b0b025215d40ae811b15720bac38b872f006207540ff81fb09fa0a24543472f94fa3464545457589b613541fd81650f56113c0d984c50b4a041c5e9853f027230ec69341298c56197409d86f515022a9c0ae82cd14c900460dc8d090252136c5a781650236064410a84d507f6016c26381c10c5618a43138b7d172615d45b9812b0016004455c833704860ae415882eb085e2f8c38b835d07a638345858b1b152e01540f6872f08b2341254bc459152d1cbe0fd86b10e5e2a5a55cc44b036a049c53fc1b507f629fc1e98ab894ff06d41fd8a7f1573127c2628e0f0bbe2a76693871694ff0fec217808d164a1c822bacd090252136c5a781650236112c26a83fb00b60b442ba8337036a1c5c68a8e0d164a29fc1e98721085d29fe24f84c48e5f0fac1f98a9c8aeb0b443438129169e0fec02d824305720ac421783c306ba0f4c38b8e0d0c12032c53f8b0b0e5e0cfc1f583ab0a4237e42ba82d705aa2ae42928ac68e5f0b5c3974b1383662c4a712c01b1731388e0f28297041501ce07e8073026537be0818dee9c4313ec67586390d7a1462627cc4f06de003c00986f29c3f0d0c441455f87ea157a6e9c4af0935353614f8210988b12b46a6849888330f8c20c43518b4a126c24f8351110511e62778dd307a611e2282cc450a0933ce57b844c8ac7158c29d4c2d838a2f7e19083368e8f0ae42cb859109e20ff43a34bc580a237a2576c0dd17bd2b0e0298bc495470b5c616460981d6016c0da8608951f022c14b80ca83db098c12f81ed0a711e7e272853a8f330354035477b85ee1d6a060c0c10ef611b4060477b88d61dea3cac169023d1e4e29d825115111dc602f805d05d51c2617c82ff0e111d56161830a8e5f0b5456140c387022b9a060c79301821e643aa40c180be016c70f872f049a1dc406180bf19e60ae43cf84c30f2a030c06080610af615542bb845708b22bb23ccc2f90f311dc65518e1f0e5e017c02d824d00c2017454782b90ee21e4c285879495472a8c3b84e1f85fa1e6270ecd0109e9386e14d81eb04c1340e1408d02863b066418e4bbb85ae2eea476c5c711d923ce2e388f282b703f40ad4cc38b92330a245c5cb09152de602a8b789c330b4c68c4ce184fe18343288ce09c2f0e4c01c80689c2b22a423888d69c2712d426b4e1181de2e5a3d2c5670f49326e14a8c9a9c1f0c9c19280ca9c1b073c26d84d507f612d409c8169169e01c406583251c170ac419b47cb85fe0bf43e54575818a031c2ba4e09810e02341ee4e078112023424f4e05853e1642701c36309dd36861b28da09c03139c1b084ee9bff0d9c6d04dfd85d608fc27885a70b3e0bba555c4a309a911e62728c73155511de23c84769bf710f4220817c9bcb12ac253895e9bbf13a46ab427184ae09c25afc04d03ed184642e8b5f10bd0466308811891e717342e488f291db172c2e688ec95670d8421f84509557377c6f24a37946e2acc1348aaa9bd302346f44df9851e098a6fbcd41077937d614782950a7537ce147825e8613095c1844da38166368a6f8cdcd1b9537be0d581349bdb01442774deb83be0992624c02b189137a61a180309bcf0d0c69d83ba877f0efc273834309e9379663484e51ba6355e00e802f1aad1f3e17e82ff0f9d0d3e1a783ba9bc706c445cc107027111e645c847f08f136c60598db09bc30a741064d9b9b36127a6eac2a10af122566ea88949bbf1394634853f03be374a6eec883093d376e21d8437128511e645088a508f222b26e5c5971b9616426eccdd318d1362e2368d8a9baf041c2d54dd59306095c47b4dd38a7e37462b2825e9b930b1c6e44099809602626e7c1b302d1373605a80b70af1372e1fe842c9b930b240184dc787f610b24f3c29f041924762d482ec88ef11dc45f484b93ce08f411c82271395144e16482ec8a1f144c425891d0a1e24a26dfc2c3058222626dec1db0c0d241622183bc8867154c21947f588ea1fd23f9cdbf08d236f2241c48308f611f43f54483920a120c3f94dc588e211d43e8486f88ce11c44374dc388ce11c44824dc188721a926dfc7f708e624226dec4650fdd36ee17a82f70f9936e617c889e9b6f12ac43f4db586820dd26d9c24d1692092267bc5c70b92254a4b4c55119ed1a964b486ea8bab16dc255843b0d4a17526d8c0b709891aa625985e68a53109420e80ca892314a435484909b5f160c5c34afb8b922bea6d6c35d08a12ea613d8ba88ffb0bdc3fe4dab8aa616dc5c549658b9617244b24da98d5214a25dfc061177d369e1a683789b4b02dc2614da3818e10b24b4c6a3091d24ce2e585c9126524de1d4874e925f171c2e48982910710041de487990f215342a2888290f324bc2a38878911317244b4487b911215142a3887a911324dc2a688889b4307d427b4d9f89d207cc27a484785fa211a23bc8d108ee22b26cec2f9107922e645c847b1149366e20084c29b33365c6cac46308da3652685cd9708c611b468587f69b2f240c2338d969207) (ReplayFast.packedGroup 6 0x209c08b89448b3310a42cc411382262082380c02b04251bde2b485908d430acc104824c8b33073426d411981ba0462248c49107522c042cc8d42892315141d484908d3f0b0c187c257061d19e62dc85c70626175a289c2eb0a262ec2314c43d089e189e24f8d150931184e023809c8c070d8c22645ef8812326a2f5c50b12d10aa601e822d055113b6616832319c60cdc0e587a486b30cf41d5867906b1112e027844c820303fc080849a830b0b4c225417f830a05fc5134469900611a44a5444b85120802223c5a112390e9e27e82890ded0e961f98d2c869f171442742538ade15cc20485e484370a6c13041c387f20dda0dfc1bf047208cc1138aa0837f06fc10c822b158106fe55b821f154d060670785e482af134c07784d482a313f42808a6e8127024c506406980d2280a0a7c2430df503e6437874c812b03ac5858029003e032c03b831f1c15024e530818114ad01a6529818114b900f601b86a0807708ec0374035806e01a2000c15900010046316864e800306e4067801102a200ec07c84c7038618ac314860302ae06fc10d84db09aa0fec31385fb1a2a00f4086814f000208540b487b90f6e0b0c1678bf70caa1f0433082571512304c1294001829e06e4067801102a200ec07c84c7038618ac314860302ae06fc10d84db09aa0fec31385fb1a2a00f404a834f04f20e941d38093006a00040c789ae874f0e9c4df838b15610e9e1348cfb07162aa21d2c04f037231243ca434f829e06e4067801102a200ec07c84c7038618ac314860302ae06fc10d84db09aa0fec31385fb1a2a00f404a844b093e023c19b804f036a05a43df811f0e061c043db8c490a5228dc3de83a917ee1f02129c9d90712277a0a7c1b9019e00440a8803b01f20254027814e800301fc00080350d6227041f589c2829f05a419b811f029b00ac5a0409589b603c426a83fb0d3e0ae40b487c305fa1ed201ec03d012602541e1814d01e210bc15c816903e21ed20a6c03d01262f9403f8253029e05344d989e513c62c0c07d833f0bd6272a0a7c26b03de053c581838b15a1094e4d5838b1509086e0dc8b1909b506fe06780f9037200440b481510f75055e0a881b90076135426d804f011a0f4c5868a71096212bc0ab870107f6047c0158145066e2d043cf8b2508522fea0a2c4e50289055e0dc80cf01f200440b4414f807a29f4033838b043503e60dc803b09aa136c225804f02a2033c008805d01fa06cc07c808d07a60d0c6f48a7109da30646e485ab05ce0cdc0a2cdf50c2d03e626a81b3089603e4093849e81f3136c26a81b301fa0174206804f01f20cdc152811f029e05142a782950c2e1c7438a87250b961c8c3a5414583660fec0a28d1e829f06cc02e83fb1686163438b814599c6131207cc4db09aa06cc07e83fb009e047c07c8145063e30620a6c03d17ca33e4049414589aa06cc02e84db07f6032c68f83231b6103e6057870b0e2d03de09d8134807705140a780cf002205440a28447098e03dc01d81b902d6070c315861301f213543e889b7134900ee26380cf028a00ec0dc801102d605440a681c30c5617ec03382fd0f8505160dc84db019e00440a881b902d6055c0a281550f7505160dc84d5136e266c0a287ba82af06e43e88b190372033c008816b02a201fc263872f031e06fc31586290c4e180c4d189a1006a025404981571a2e29ac586899d14d1055e1e18053031e0fec4db844f0f5629441a7815701f629a43df83a7074a17bc35881d504a609e412f8a669347033c008838b0712268a4dbc1b3089e26d62208134933b12240aa87be8e5f2c644ce42a997720aa20a8c1511442033c00881b9136a135468a818116321cbc4db83a1153526e65be8c36936b28840a881850302033c0088b19136a26764ce8a57071a29624dac1b90fa313540bb844e8e5f0e2c1c489b88d4308b403344858c5a07020a8c1b902a2135402780cf0022345435084848e1706cc191831f0e5e308a350c1810276047c07e8a7a890b12140678011030206e40a884d51a2a288426386a114fa17f431681c1031a064c38585c515311c2e26a8d1507f6112c027870b023605a402e8c1906460b84173831f098a1cbc5ce85ab0a5200c427683508e171c343e8870b0a520be418f87d68d4312140678011030206e40a884d51a2a17144dc469f86c610ba242c0cf002206040dc815109aa3454263844714ea04ec242869f0d4218ac2fe81c1032629f44da832f136621dc134826f136231644d74a7d806a01a253ac04f0302047c07e8a7514f7055c0a289a494eb0d8c3e84151819e00440dc816b06c606140c0815094e702cc063842e82a305443e8c7e301221f42538c3f71afd29964948dab125928860dc84da943702443e9430b858a0c2a0a8c15502a237bc4ce49a7835e05d20a8c1b902a2269a397c0bd196e131237dc2e3066d00460dc801101d6136a08cc28116b2340a07bc0f7023104f650489fb13fa280c37d8a048233064409e8185007604640e04129832204a22bac191028604a65d3812a802306e468484d50022125468a8164813309ec15740118372342409d801109b62d3c26a83fb00b6131c397824305720ac41228129085e026416883c307a615d438b815d1572032c0c681c10c52180c5108a1b14e629941698a7094e70b4c53a4a1b85a6286a510ca731442)))) (q (q (ReplayFast.packedGroup 6 0x9fc3584a6d871a08f41b78bdb00dd299e0ba89fc94b3020c1428b8c812b04c402e813b05a20f8404a898d14ce29b450683eb07e629645078a171406023414f80ca94db0f841bb4a6b87e20fb44d84a6984fa0a0c5038bd5140902560af8a5b1422025450482e105ce29a450683f308d311a41508a1694d30d345854a6794ba05ac0758a6194b6284252ecc8f14b70f941f189b19362283204ac09501d605aa04ac09502d5296605280ab07c20e2c1f583f3141e285c04680cb05360a545028a0703b608840fd8b6300dd0256097813100ba0b441f08095141a0fac1f883f3141e284c50b808d01960a7c14d829514062814503821f16b632944fe4a5785c6280a529c3851429272627e8a1493570e0c02c8a0701ba08b401b806b0bf22dc44d58a0304fa075c4e481fb142e0b4420484031426283c651819f033627ec63e89fc93570e0c50380dd045a00dc03585ff0ca226ac528ca1f142d26ae503822d01ba0a044d5858119560ab41338a04948300dc3d64a37827227ea516cc81134f02dc4b4451783ba0904106446987e2269c5094455834a057c712813486db06a46b2401381ae01aa007c00f14160cec28b400f80fa011428b800f00260cfc507846908060db4073805b07ca116422a89fb142606940af8b991bde332c2f78b25042a27f414f8a071412066450180dd19d911a650b84f90b8a11644fd81a502be04d4083844f08d1279622c89fa8a2f0e0c4f28a1709f2321c2be86810d76171428b49e581ce0e0c1f289e506de13f422c8455140627ec509829f034a057c2048cca93cb01f4073838300b60f94340867d16c21a5450f8a2d140e27945104a2d81ce016c14a85ef17c228a65098a2788be27ea510c0dd0b06106a50fc4091433115450949e58992284c0d480cb04f20a6c14f8a051406076c27e822303f9278e678807693c313e4505837f190e358c28c49dd82620bba4edc33d123a282a4ecc08319f9275e0418085140a283c1fb8c8a93a728541c48a150afe275428083f30b8a147435b8b6d16e2274a4eac2231429274e1b7801319d1274619c8a14939303741458221070e0e921e9c3d314e1085e06c8195042d270e02d80eb164a270603e8a14934f0fac1f28a0f14220234304455b934e28142fa86390ce6156c2908525141e125c59b49a7880a06d402d8c8b01ce27fc0c8849513f526960ea81db140a0a6413042638afe088c03e827d18120fa41fa8a111426098c00381db140a0a6430489a71319098e2bf84fb044609f44d281fc842f15fc27d822304fa085c041800d140a07f414c863904c619cc290855a842f09f4379821703b628044decc59140926de1a48b0a93670dc450649b186e2283a4d7c08507c62cc2329cbbb13f50ce619c82391a050ce627c83850502160406e83e50c9a1924329867d0d0a1a646438c390aba2bb420d8339067e129c29083c3141e220c50949ab940e0a042c0821501ba0e1c50a8bf913531a042ff8c87001201aa4d3cb3500d526965c9864d055d268e1c48a1493430e3450a499d963e0864500499b80fa15f42bf8a11140e0a4c36c499787d2035c11b8581184201ba4cac127089d0f2e2e483ca91d323a41358267143d23a650c826914f10f2e2e585cd11d10f161e28a6d079228421e2c3cb078a283a4c9c0d717ba10620f4c1e91aad25a60178378928b0f9426783830835013e027812488330f1420c491d808a01da471c3f50ddd20e641c8aa7047a26ea41cc231046627423e8c1c709a91f266fa87c18aca16423dec5c70b9a238a1bdc38706f627b23dcc33509ad1ede2a28afa8497084c12547b5839e0cda3c2c46708da1e123b3c091022e062a3b0c4bd198d1c6e65b84670e351cd608b8a5a8d93095c0468087011602240488a3d14520ea40b787668d8732fc39a407d8b8a01f2323c3631c1112362e585cd0ec106fe1d485451b52123203ec07d017a305a03ec07d037e1d343b482c300c61ea43e082b9049e07bc65f87210f5e153c2a384df04ae2a4c29586c30d92195c3238727059e060c13a43d181220f423d8c5770a791bfe1c68d06837f01f411e873e81a310ec247407d8176009c3de807d041a1cfc3dc81be80fb1ef43a687a9197e1ebc37f8717017a02ec046808700fa022c044876904ae1ec43db89b1132a276c4ec89d501a213e41f589e10af215cc3da857b033233823d8c7bd0e9a32fc3d787170ed2095c3d480bd0176021c04587c904821f442b987b10aa22b4c520826f155d1f463a384f109ee165c2e083230b4e2c3c19b815f05dd1f263de874d197e1ebc38b876904ae02f405d87c90e42165c2bc8cc706460cdc17584d116411f263d48cbf0f5e02f405d808b0ae61ec42a887c915b11ef665f80bd0176022c3de82b90f5e1ea43b485730f621d3412b855113c22b6412187c989fa2af23e0c7a90f62142c3be47bf830628b23deccbf0f5e009c05d820d0ed21d3412b874d0e7e0064045802703ee07c41138a9e8f73006401381f68f6f276427e89c881272a5404947958f2a1edc4c98267132d1ede134826b137d1ed604589d713c20b8c2ef89a908be2772395c9c90a4a274a394c7350e52095c3954795932a26f413789d4859700bc01682ca8e5f0d8c6808ac48e4b127c4d3849882530b5c0944723899a06540e0471d880e2f8238ac2fd10711c2e17e87c88e07) (ReplayFast.packedGroup 6 0x2fe466e4605836a284c1fa81ad13fa32240c680c7018a263406980bf08be181450640bf817e2852108c2d1018a084238eccab140919b64c6823d14120b543368a17131a034c38e8a01006e2e544fe81af1426117c471cc991419196e0d78a128553196c50082a904ce1e0657a8a048cdb2634069866d13fa06bc05f823d14120b545048a130ba6034c0c68b830e4719c418d471d8372329c19b466d941202fc3368a0d07e603ea35dc1dd140119b650480bf01f60fbc3368a0e8d7315fc157466d86922a6a32dc1b916a60cda07dc0fb0102063416a8b78817f031c05980c5017e26340518287051a0a045028a09140e079465c81b1035a27fc4fd89fd028232545008037046a2e5416882128c0b0204302863b80722a7a254c525136e283a20dc28b04520f8420283f907fe15745098a11141e0e7c06b89af0952106a305c1a7036a27fc4718a128a3301dc4c64457805e30a435b445584f600d450343d5836204e21d3c07d074e28241ea8a050156028c13c80f117a21b641fe83f7141a285c50784f9067e11544c684571c462d4c10a8a411401115e17189fb028e29b222ac1e506b50e9e13f828d074d0f5613d8287074f281c50b80f107fa2f421adc2431a1d0d3e5088b0b14190c5e01b839f002617fc35d8a1f142e15f427c85188557035c0aa872284c715f450a41d994160cec4f0413d83ae27240ff40dd8312188457c866115120c5418b828d1359003e007813d0482037427b414b85aa27ea06ec0dd141a2794305413d942a04f42e280dd141a003c22c89fb173200744f3885d09f2285a06ec0dd027b085450a80e70466305450040dd801e285403e80e701ba06940af860b141604f4503824305222f4436c83ff07b20f141a7413d81ce285403e800f01ba052c50b815f0c161ae4504857f04c6076409e4263942a285c2bf827f054a282c1f0840507f20ffc5098a110b26283c1ec83c503420e4404287810d250766007824114021ae4504827f034a285403e80e700b6032c5478209140a2fb413381d913fa0aac31d825882970a7c38e413d88aa037600786b9141228544fd813d1426101406e800f00b6039c0d48a1500fa032c14f8a1717a2281c13c86b914121974326865b0cd606a40ce82d50636340c2e88a1109a2130a09ec45713f504de5588b1081bb0b540a586f4801f098c1ad82151406285403e80e700b62a2c5058395001e28441fe83d5141a0cec06e8a0519720a6c5048c3f17c2284c4fd83f105b60e9a06eca03142a0f545068263001e28441ad821500fa039c02d80dd018a0a8414a8a09140e2af422c89fb026e37bc1688b5b13f90376501825107fa04f4708400f84c60d6c10a8a03142a01f4073805b001e28342038a97140a0374065813d97c2069c0d189fb141227f409e82db0cda14842e8857881bb098c1ad82151406285415082951412281c06e858305a633bc5998bd687ab098c203835b142a01f407383d513f6057c5f08b49052a09221eac26301ce0f5454a807487ab280c1318a97140a101c1ad8215142a01f409d8abd140e0f5414a89fd034629d2545c263142a2a2c508800f17b22832545c60b02be27ec58c86b788b22832131ca150d6e098c1cd8389134b284428ecb191419098e50a86b70c161714501815f13f60d6c50b84fb042a098c5008ceb0c721af422c851d141a15f41a08aae8c1701143054263942a280c50b84fb05160d6c10a8245140e15fc13146b7942a280c50b84fb05160d6c10a8a0b15520e5455b8245140e098e2e2851d0d6e2dc4342818503fa2a2c50489a50a42098a554ca0b142a280c27d835b042a15fc5038245140233ac31c86bd0a370e542e2851a86b7280c073835b142e01ec50a84fb0516057c4fd82270b8a0b5c10086390d7a2b045a78aa914212b0627d8a0b072a146a55bce2114010d6e50180e7156e281c1ad8a0d152e281403d8abd83b609f450a82230276057c4fd82d703f618d455cc65f0de90d6e1ad89e582be27921adca150446003c5088b4f14160cec1c484fd04fa039c5b78c97006628040eb835a956f280c55c8333156d2ae650a833314120b4c11385c510812ade22a82ea94f329e4558c01f00ed2abe5858a108d730a7450a86b9141a01f402d800f142230fc50c46b980b6039c0d3807d053a032c1fc8a11080e285c2be840514260f841998a07047203742e2839b0992106c28fc6950d72147a554c57d18612a9e1cc8a9f86f20d045054a9b818e0de254ccc29142d2a5e20380e700b6022c14d80cb17c206a44fd845714252a5600f8c28952701f427e84fb141a2f0c50b4a8b81b227fc10f80dd1422028c066805b0bea0804502808b05a60b5c50489fb19722fcc1fc8a1713a62832543c30502e51a4e2c08692950b06440c98a8193f629fe1718a088ddf04146eb403581e2284452d80cd01d2263407689ff14fe280c04180b7016a00d450689a7041a084c10a86ef050a282416fc2df05ca369a01ac0ed13fe03a44c681410322020c02980f11422033405b80b3070e117c01a8a130bf218042fd86b10d3229641438a09142e300c2ef857b179e130a53fc191050618da099c13b028204cc4fd4a3788be28da4d5c19f033606544fd89fd13fe2fb44d5898c94fb18dc5014a7b8a42098253ccc8506f129d602d80e9019529c60408a668387070c5064a6f8326)) (q (ReplayFast.packedGroup 6 0x6ae203809f052a270453a418d941a286409d8099030b284406b8a03141a075c67486390d32003c4ff82631289054614a8b96801318e45b886830bf20dbc004806c8287020c1338b86813303ac1fd8c07141a003c4ff805b013e285403e83890196050c50380d902a2270c14f829b1412280c502819301b613f42fa8635172618b432681c10132131c4f04151940e28540758a0d142e15fc0a88b4f182a280411781d882a328545068a1709f2281c02d80eb013e05445478241140a2804133887282a3283450b8a0713a6280a0a1c05b07f603ac04f8a1500fa032c5068bd1052a280c0a880db0562212209ec29d066d04a604f8279050229d450340db843a088c5008b1f140d035e06b80db08ad027e04f8a0d018e0dda05fc2250bd9027e04f89fb0366286204fc0bf14220f9404f8a0300ae06341b689ff01b6117c50981b5035e28244fe8c8905120b6c0408b8d16f22e4c09d8141131a027c50180b3169201ec50082151a3102fe04f8a03142a089c0a18129140e02fc4c6809f1406031c58f8a011c3228240d889fb05ae04f430d4143817e263400789ff018e18d4595818513f6050c0d58a1308be186a0c2ca15013e280c06381b11412061427e861a8353097c50241858c6a197c31c8a15017e263404f8a03030a2c3c09d82d30de9061635e851b142904a605f898d001e27fc06c8a15013e280c111818d018e02cc11f8431098e132c09d81a9090a04a450481c10c56197416981850a120c02094c13b098e003c4ff80d9013e280c0d881ad13f6322409444858276003c4ff80d9031a121431a44cb816602fc4c68b0f169213da11fc57b0353027c50180bf131a2854111823f03520a94124423f801e27fc06c809f140609f40c680b3169204ec157864d0c9e2df431681c10356132c50941ab836a26e450441a9817e263405981a7969e305427b41a38346283a05fc0bf1429068e1a48c28817f027c5018229017e034c4ff81a50346069c4fd89fd14120b6c302880d0c322cac00385fd136102fe0d4809f140608a40c680bf141a13f41c68c4f051226dc50440bf8c0a0dc4507809f140608a405f8a13035206ac5da82119632282a0d5c085013e280c2fc85fb0c2a328450481b1035a27ec60089fc8353027c5018229014a02fc5358a12817f027c501818d036606d40d489fb1412348c4ff409f813e02fc4ff800f034a05244c6414b87320e3428e40bf813e08440dc80bf131a090c0a189fb03620cda05fc155013f08440c689af0c2a1aec5038243142a263404f860b00a608fc5048a130bfa17ec316814b13fe034c0e0866d0556131c4fd8a11035627f404089690b1a285c05f83f5171925a606380b30861052e0d2814b10191aee35d863d81b2035422bc9ff001e263204fc63d042206c44fd809f142e115c69746bb8d7619342fd823f131a278c4b48a0c93c7003c15289b7066d27862bd8430937306cc0d789fb191230da4b4c63d018e03144b482128d7718f435d89b914022bd4502827b178126e60ee8d2f142a1ae450b49b7836206d451449af8c7a084435d85f90c9208fc4c6800f048609044ff8a0714022bd4502827b04ce2fa228dc51b14151ae614086b8847f285410886bb135e281c11f8a01006e26c24d7c0c701aa30f401d8a0b071a269625f8a0c8c7b084431e898d135e08fc5038a1501aa26dc2fc8c3d0076282c1cf838d134926de10889af047e0b4430a880d17bd26be31e898d0d76280401b8a15136226bc2fc49b180ce01b406b8399071a284428ec51d141526be31e8a01142a263401b82d10d76185440689ff1a262ae42fe480d834a068c4fd8b7313f918f6108800f04862f7a30dc37714190846108861b131a26bc09880b300f5186e10881a513fe055430d8211034a27fc06980530366284c0d88a090d76063405980c500ce17f42ff85fb0c5a197c328863d0416388c0ee8a0514022afc52c8a0707ea0f9c15f8a170b1a284231ec211034a27fc0d98a130d7606341688131060207042538cc70f9d186e06280371402077410642118422186a136c14713190846059801d00ee27ec4c6826d042227ea136c1470c3627fc0d38a09034632244fe86bb130e07540ee81e514022814182880d031618942e7826d04b226e431e42118422285c22b861a842326340a080d3031a03ec10889b10006001401b8b7914020a041438a07192a28124d8c1410d760844069818d1362019c0058ca89363181402986bb031a034c1088b9516ae27f414681ad141126be05980c513c51aee35d865a847308e450346bb842a02cc0628c828cb7285411e898c8c370314106460b836606d40d489fb0cda27fa302c15513fe06940a440fb87e60fbc4d8409f842a027c0d381ad036a27fc4fe8a130c0a02040a089ad1319027e10a818d14120a3404f800f048627fc50a8a07028615fc06c82d5055e19343248b7d0cd62dcc18d89fd0ba6196a04fca09042a263407d80810006002c04f89fd034627fc0a080670bf2185461b40fb931a051c4c68a09051a182c4ff81a3035227f450983f50c3600dc500823f01f60354503461b8352284c2e983f5034632244fe828d042a01540c68b5701aa281c16a8c370c3619c418e8a0503ca37ca305c66d142918160d681b513fa284c04089ad131a02fc302860b0d7526b61fa8243142a281c140857f01b2) (q (ReplayFast.packedGroup 6 0x280c0a681a91406034c05f8a0503b60f8408189fd0102029c06a8a0d080a101c5098a1703361bcc27d8a1481ab035450881a91406034c05f8a0503b60f8402b810313fa020405380f5130e06ec50b84090806284c507819b09120cfc056860f0de6187c34584ff0a06337c1d6830708b6148c58341bb83b60f8408189fd014e33a4280863913b21a0c0cd825914260cfc2008a0e81ab034c05f8a0507c202dc1018a090352280c08189fd014e00941fc8bf307f6283450b8a130a02066c4ec40d3840628240d48a030206041c06b828d14220fec1fb84a1029a06ec4c680d501a6281c19989fe837727f406b8a1107ee283c1fd8a130912285c00789ff01b2281c50180d714220fe450685011046214c0dd82450ff60634500414d93aa281c112899d131902fe1f081a91406040c4fe80a7029a066c0c78a1313fe102420283fb001e285c5068a11131a14041c180be829b0f840d48a0300ae040c4fe8081014e183430786af0d16053450b821b07fe0fdc5068a1105ba148461c8a1485bb00ac130425987c20e0c1b7421b820627f404080a707c206a450180570c1e1a2c0a6802b18d209820a6c3e10056101c2048403141a284c5078489067e0532101c1a91406015c08189fd0102029c07a802b0332080c14683010c3e09641f084070812100c3078a0d1426283c345848919be0cfc182821b07590b6604f82230452281c53a898c84b30094010809f01960c0430f8203051a040c4fe81990352280c083810501ea00b401582c9074e0964507834f04c22ca45028487150d09660168203074e30a4506828d020627f404080a7033206a45018057020a041c0128021013e032c164860f0d16183431f83010cde187c07a802b067e0ba41308579140a17442ed81db060a0c7412c85ab0c0e05cc16e82d909ba151c24542e980ae027c29083ad090e12142d5853305d112162ed84c4874f080c146810313fa020405381990352280c02b802d020a041c0128021013e032c164860f0d160c0430f80f50056284c1d38a0f0912337c1828a0504c2115e29083ad067e0aea1d3c9fd069e0d6e24d83c0869f015c290853505d336f450242c985d20b2450942e9813e30a450683e514220ba41f58a0e85d30ba4213842911061584261430184060a3408189fd033206a450180570102029c0568a5b005a04140838203020627f40cc8081014e06a45018057051a02b40128021013e0f8406582c91426193c508861701d6281c4c68221055e15ec6148a0d07d6283c174c5730aee14c42ed85aa85930fc415dcc2914190a360108025013e033406b80cb07fa2842101c021004a027c10180cd01ae032c50883f907f60a1e50c8a0c843714841308a048407285c08189fd0102029c0cc81a91406015c07d860d0d5e2d8401682871426080c28083751419080e2e981a91406029c015855f0a420984502820305a2086a143c1a91406015c08189fd0102029c0cc80fb0c1a2d840168c05141a14041698a4f1a3a27541128a01140e2c7c4c6421b820627f40d48a03014e00ac1308a0505a6086a141c3e907e60d3a10dc19900ae02041828203113618d45c9866f171a156418e41a98506283438082e314120ba408189fd020e0084012809f0352033406b80cb14220fdc1fe83fb141e128450b8a130bd212242e9896283530a0c5068059020627f438082e314120664082810705d216ac1688081014e06a450b828714220f94306867100562fd4502853304350a1e08189fd0e020b441718a09050628340d48a170042009404f8e1107fa032c07886fa835301640cc8081014e00ac1f9860d0ce22fd40d44283820627f438082e31412066408382e905a20204053802d18520dc41bc8a17141e0f841fc84051422284c25085e901ae12242e987910e4618320a6ca7b0759042e32886b8814f00ac13c814d04260b440858a1705762834141814d014e028c13c80f50056083410a8287140e09fc50482e313f60a344c6824118ad0a360a3812b165617f44d0806e850f027c65382431402263450a81bd074e2842085c2bb141a053405580a304f200ac14682811412281c0858a0f067e084c17189fb041a090c4c68a15028e13e4536410b829a09e4015821305060a1c50285370502281c1468a09029a028c13c802b05a20b2417182e50b5627ec08589fd041a329c10a82431402263401b814717290aee0a680a7014609e407a802b05760b441808a0905c627ec22b8a17050e0a045028a07192a2804106835b042a26340a38037176e04aa22bc02d18510c06016828d15310aee0a682790e010a0e0a68283142e0a1c59f8a0485070a0c2038409141a284c513802b029a09e4109810705d20b8c5048e1b06010a0e0a6827900420094015809f01960984502827b140e15cc15d820c829b280c1448a0905060534502441b8516285c04f83fd14d10f662f0859f0a710e2627d828b045207f431c86990ce6106a02ac05500ae295c4fd414b93fe0334503806301e605040c882d1013e08dc1c4812b165617f4037814b14290e2607a8175191106f610a809f142a01f40de82b717a10c061428a04837b101c18b8a0c81bb17f432f862d0bf219ac0ce8141037a0aac06e830086db0fa41468b8c847f08843cc421d801e27fc267840d094613641b8840d080e283c1bc834114160f641e3838f11f5) (ReplayFast.packedGroup 6 0xa7c5cb421b941a086c4fd82111422085411f830d043908fe1f880991425087600789ff043a282413f805901d618f450a8a6f0c92079435c857b1af2285a10ec05901d618f450a807d001e27fc02d809f13ae2fcc50b84f90afe0a041f981e50c96192434386850d6215740ca818f0ba2284c4fe8b1307f613042438c8b141e1b94502421b854a003c19b800f13fe06441088a1101d618f410a8a1500b6027c4eb821b1406106c27e82d713a611a4317421b813e016c07589d7042a285403e800f13fe0a7430480cb14260ff44d68a168423066400789ff142a160c31e8215073617141088a0d0a3e2512108ca150736103400789ff180e284c26c83e7032a08743b9876f0407046450b41e58c7a0aba0f1c27d07ca0e1427e8a210d2a19f45c98c0e826f03ac09b41bd8c7a07020ddc00f13fe06540d4ca1302b202620cdc403052a29d20ccc00f099e27fa0a7ca0d13a229420a1c2a5142e100c50784091426294c19f808503aa016406b83e1014e027c4c381f903ba07945008a0504f6099c0a781430c1a2e345d485830c7e19f412d836f0a4e28dc22e845b08be311c4fd830314fd053e0b989aa8067281c2c1863d080e0ffc50b8a0f006607740f28a01140a08bc646403387fe283c04284051426101c50b863d014e084c106821502e600cc4c6800f13fe26b40a789fa80670e7c0194173833e0684540403380a6021414083e10d262b0c1e380330682078a0b8cca7140200dc0b8840707fe285c5078a15073e08d42be89931b6a282a0b8c9c102a3027c01a8bd08297329c50040dd8bf218545b98102806b03b44ff8155194e280401b80ed13fe03c450880cd014e03746928af5042a06f45028067142a285c01a8601073e098c4fd86990dda34c450940dd942a03c450880ed13fe2a146538a0100a60334053809f046a0e7c03785fd0bf618b406e89fb05c628241558a7114260db45d88a17012a06f452c871c81bb03340788a11073e329c500823500de17e430a80ed13fe0b4401b803516e6281406e81e5168228220a4c0a7013e11644fd82e30271041e27284f4814b194c4c6406380ba018c31e8a0701ae284404f807d00da1b6430b8286801301f431e8a0701ae284404f806300da1b64506838d014a028c4fd814908be284c30b805f047a280c27e82d700120802036c98d0c7a281c05280a7013e0a54148828f142e280c50284fb045217d40368a0d071a002409d8135029101b64c6863d140e0a445018229052a285c27d828f140a17d45b885f901ae2844083814b02760e8403680390421052e053809f0269041e4fd863d140e0a445018229052a285c27d828f140a17d45b885f90c6a2cac1498a0901ae28440a38c37000a01b41cc8210820731544fe40d5813e017c2ff865100fa032c5e8829f140e285c31e823b0d7102b607881508157263405280a901560354081809f015a0a5430b4103814e009c00c8029011a283c1f58ce71419035602f8a7c815b27fc4c68a07015a0f8404f80cb01aa280c081814b131a050405280ab0551040e4ff898d07c2027c05685df0986027c6288c0281ab029405480ab0c6d02b614f82a114061b4450440a7815a27ec05386b681a70fe450840a7805a0de405382d1015a27ec01580c904260b5c50140a786e6101450980ad13f60f840cf83f91422035c07a80a707fe283c0428b79027602dc00d807504d902fe110823f000e07ea056c02d015a285c15d80bf015a285c14a8a07053e280c10f82a114120a6c5028c1d017e02b450b829f1406015c08189fd0542282414d8a05060a076c14a8a070c7a034c0648081014e03d4016863117262ddc30e8b8d04ba05cc1f5852101a902b60838631017e02b4503829114060a4c504828f140a05c450682d30dc505c605f80c906e5041e08189fd017e02b4503829314120a3c50283050522280c0ed80d30192029c07a802d16ee187412e81730a42149406ac4870782283a056c0bf019200b410d80f5020627f405f80d514060a745048297140a0c14069863d0102029c083898d00a60fcc056861f02e6121c3378237054a0c6408c85d10ba6284419b8b151425041e05f80d514060a740078d8e81ab02fc05a801b01aa0854110851881ab00b414180570c7a034c05f810313fa0204053802d0c1a2d8406a8a0901a6040c4fe8081017e03240168379141a140452740d581920a6450281db19d2086a069c0bf019202d408189fd014e00b401080250142066c0c78199142627fc5048b25001e327c14e8a17131a281c501822106f228341c583a4817f00b405f821b01a6285c0dd80250042027c05f80cb019a06a4501810313fa029c28083f301aa27fc0c7825881ab03340078c8f07060e944c640d383760094010809f017e032c0668203141206a45018057020627f40408107020a029c01680d5051a148416e8a0f01a60b242d58533065a281416881db17ae18c45c98b770d0e2e3412e817108ad034e04f820301a6282216ec53101a616aa146c0d5017e080c6ea8a0884b3268c62740d583760094010809f017e032c0668203141206a45018057020627f40408107020a029c01685dd0bbe16ac509819b01aa283c1f68ca30912183c324868b08ae15cc2bd8b43055e281a10dc379141906ee01281a9140602fc16c8a1481ab14c41ad40d38bba0b9c19640bf8352))))) (q (q (q (ReplayFast.packedGroup 6 0x27c145805917a6032c502806d0bea2dc42fc8063141a0fcc02b4063801e2634553800f131a18ec0354059851601f4007898d013e03241f0800900ae283436c8a110afa0e240ed8a05192a075c5004057871a17b2004c00f131a018c004405580fa003c4c6809f015a0a5450880cb01ae0f842038403081228345078a13178e0214340867d16c200443d680371402329c5018ca10bea26f45044011801e263411482350296280a007c057141a285403e80591406003c05a80b701d203ac16c8a07142206640f1400f80ae283450a8059140613f402a8a1700fa003c4ff805b013e00440508a07015a0a540cd8a110196283c1f2838508120cfc509836f163a1bb2050ca0300ae015450b8a1500fa016c04f80a101960ff40a78a10814328541118057141a13f402a8a17001e27fc14d82a1140a28242fa8b330dd1004602b8a0d142a016450184fd00aa285c03e800f00b6027c0088a070b0628441fe80cb05420cda008c057141a015450b8011142a01f400789ff00b6027c0568295033628440658a0f01ae0f941c28409067e284c1b78195099a19fc33e862d0d2a070420b813b078e01145b7405980aa285c008800f13fe0a7c6a68cab13ce145c5428a05003a280403b808300ae283402c8a15019a03a40758a07142209ec133822f07ca36ba02bc055142e004402b80a11406269c4f340a1942a015450b81ab140e015c0758a110b0609f411180a10d2e19440f240a1942a015450b81ab140e015c0758a110b0618f4203837906820d245058a0f0722106202bc055142e101c50a807d00b6027c065800f13fe015450b82a11412064c14d8a05010606ac5038a15053e280c111805704f218f400881371422160c37486490d620f8c0d14055942a015427c8a0d09f6280c00880a1016a269c10640a1942a004402a84f9141a13ec53c8a028133099c15640558132284450a8055141a00445a78a0b06fe00440758a15182a28041198848813301545068a150672281c074857d00222c7c48e8a010466076202ac055142a026400880db190a280a04cc00f13fe101450983f91422133400884d710ad015650a80550472015450a807d013e03a45e880db1405015650a807d013e02845018055140e03a45e84055802202845018a2d001e27fc0518a1300aa28240c9809914220fa408c4099802203ac03d813b0131046650a857f054a153c0088a110b261ce439b811880ab28542bf82a50a9e004403e800f13fe0a74304820b1422164c542805507d204f2051ca150afe0a9403e81290a9e004400789ff00b6027c1fa81950146282414e80cb041603ac02a8a110b2604f639c811881470fd42e986e90aba1a1432440a1942a01f4094800f13fe02845098195027a28240be8a070c7a15fc05186e882fb0284509813d1412174c00789ff032a0fd450a807d0252016c04f80e917a628142fa89d90c72035c3398a110952157a09ec3f5142a01f400789ff013e085c503829314e9028650a807d0252003c4ff809f014202a40c9818f141227f44cd855a8143285403e81290142281c31e857f03ca028e02b8a1500fa016c053864d0c922e4c62581fd19d6283c0ea8a010692010c01840a1942a01f402d809f01d22f4c53a8a050526282416985f50c621a1c0748011014e027c5ad89fd02fa121c24b8a0f07de276c3734011942a01f400789ff00b6027c10a8011140e09141218a01140604f405180a101ae28440568a1709f633ac31a866f030a1b641498a0905a60c6c2e981a8830b0044503809f142a01f40c282b114e9061650682150022281c1228a010486027c50a807d00b604f406b8a11015a285c05383fb1426117c4fd818d026904f60088a07048a28041218a0303ae03a410a8a1500fa016c053809f027a29d41f0818508360a2c1448a11142e28240d5819b08122a4c5068a0f14260e1419f836f0d022d840ff82d1146d061650a807d013e0044503813d14ea0f841218a03042a003c4ff805b030a285c05681ab081228445068a13070a13f40ca8c4e830b285403e809f0022281c09e8a7507c2090c5018057048a280410a800f13fe13ec6758b9303762e340ca8a1307f610140c241bb942a280c27d830c827b004450382431406085450a800f13fe09e414a8293051e285c5048a0509f6064c07d89d88023085450a807d00b6027c31e8211142203ac00883f9019609e40de8a17027a0904501805709f606ec60386b91426193432883f517263134306413d942a06f450b807d00b6084450880eb013e00441fc80cb054a08540078a01043604f4501421b942a15fc13c863d001e27fc27d81d703fa19dc5c982670c9a28143748299141106f650a807d00b6084450880eb013e00441fc80cb0542282414f8a030536281410a80a71702299a008c211142203ac31e8215142a01f400789ff00b6029c04f8a0d043a004450b83fd01960a7c14d82a114062814504808303b6064c67683eb07e2283c5098ca5170227f2008c21b141a08445088215142a003c4ff857f05020764587813b0132284c0ca81e5002206f210dc2111422283410e863d042a2854263821b02762c3c505837f067608fc50b86b90cf6321a11fca15098e0874075863d00fa016c04f83fd019609e414f829b140628142fa8b930c9a2784157421d81d6285403e805b013e13f427c8a03142e) (ReplayFast.packedGroup 6 0x3e04b80b501ca1b4c130400d87ae0bcc1ee400b8b963702004c5a70b3e0bb2003c2a1193900162b78577080614fa001c00505a2002c501800d13f6000c004800716a6280422a8a05056e388a003c00505a2002c5018003140e09ec3c04005801a27ec007898d000e27fc0a08003001203340538011140e09fc0028a09141a28541c680dd0075004600580111405002e00180a705122824081800d13f6000c00480b108362844005800f131a001c4ff8141019a300459585fd00de0e7c50a400b801e196a003c003001203b4503827f141209f4501800502922832002c00304fe282413d8a0504fa280c00480b705be2bd2001c00900062974001800f001600240798005141e001c4d94005801a27ec00783ef07da0012005c003001203c45304007801a27ec004800f07ca0fcc1f88a11191e001650b80ab1425000e007898d0006280c0028215046e08c45038a0103ba343a002c00d13f6003c4c68147000a00344fd819713fa002c0538c54800b002c0018a03000e00344fd8009019a003c4c6805316ae001401b8b7914020b4401c4007814e02040814003801e263400689fb028e002c00180290bf1000e0a68009019a003c4c680670026000c00340298c2a00344fd80a71802040a009c009001a27ec0c889ff191e067c50980cd001e263470b806f14160e0c6068a0c800f053400480cd016e003c4c680530d622e345ab85f91726001c03781fd06d6186a005c00d13f60024066800f131a28240ce800b140e03b44ff81410026280c5e582291429004e0058011140d002e019800f131a002c1168221007a28040ee8a0280170024066800f131a014c00689fb141206740058b8d17262df435885f9006602dc0098a0b006a280c16d8bcb017e00a40328063134900d6019800f131a00d401b8a010073077400480b5042500d600689fb14120674007898d00a60024066800b1709004e007898d0072004a005c033141200344fd80090162003c4c680a701060214001800b140a283c01a8a0103be2f14505803d002617e430a8147186d00f600480b5001e263410a82210416280a009c009019a003c4c680a7013e004c0338c8f00a900d6504800f131a00344fd8147001e2634005800d13f6067400480cd05aa00d2019c033141100d60958b65007900ce019808113fa029c04f8174805300344fd8009001e2634053809f191e00a2019c00d13f60674007898d05a200cc2f88a0680670024066800f131a014c00689fb033a2e345be82d1014e027c076802993fe168c53340118012003c01a898c801b029c04f81350012003c0068c8f02d50036053809f026a00240078011001a281a008c00f081a029c04f813500120a940e580f2801b03b40b54009801e26340048029141a01445088011080a101c5098a17001a0e742648996801b00340148a0d00221014509819f13f6029c04f80f6802300a4506800f131a0044501800d006627ec0ce8a09013e01846458a0500ae17e45b88aa28067014450880330052283403080090022280c13e800f131a0884053809f02720b4402b85f916e22f5c0fd8201140a001c0458371097e032c5078a0b0536016450b405780a228440148a0d001e26340048011140608840098a9e801b014450880330052283403080090022280c13e800f131a088431e809f00ae28140368a0b00720e4c0098ac30bf202140068b71141e07ec1ff8c8b05a62822036c029141a0d040148a0d06f2003c4c68053001218f40088a0304fa00a450683ff141e08842028a13194619240288a11080e31fc50b405780a228440198029141a00240088a0304fa003c4c682210c7a014c0418b8d0bf6004c50583411852080a009c0390726004a028c029038500ce07d8a1711c600a6053809f006602a40148135012a04e2019c01114062724007898d0012088413e863d00ae2852014c0090022280c00780a480230024014829f142e00cc508801113a22832008c033142200a414b8a05053e285c064800f131a12fc50583710022283a019c029052e281414f8a17001218f4007898d142a08ec2bf803314022e3c03685210a4a193450785fb07a630f45054033801200a450a8033001e263411d829f142e18f41b88a0d0d720e3432889a880670774004800f131a00a414b8a05053e285c06480bb00be029c507852501aa30f4505805100620d041a38a0d0a820e3427c891a80530024007898d0052283411b8098805300cc508805f013e0fe4065802916150266007898d134200cc508805f142a002431e800f131a027c03e80cb07fa285c08589a88067017c004863d054a003c4c68053013e285403e823b0b06032c1f08033141a0ce450b81430812100c1098a13141e05cc042845f13f60b8c6708a0880db09ec04c40098012281a031c387002501662068393078a264c19e80130aa217e433a83aa80ab04cc4ff40118a4a10341f7803907260f141ac4009942a003c4c6809f00fa002400880551406017c0a88ca71402018c50684f9142e02b402c4063801e26340b880d280ab002403e809f09f613f450b8a0d052a2efa004c009001e26340308a0d071a1dd2004c00f131a08f403e800f131a027c02a8a0302a20a446538a010012018c50686d902e22842035c1e70419018e007898d006e1eb450783f700b30c5c508405580aa285c03e800f131a)) (q (ReplayFast.packedGroup 6 0x5fc3df8a9080a312ac028433d8572093c1268e050ae10ba60e482e8839b073406542239b46088a19dc33b10da151443a433b8a8e153447f43398dfe31044f4839113dd0cce12b809114790cae17c832a865b0ae42cb8dcb1b461c841fe80b5065a0a4a195c2ff0f8d0c7617c883682430484001431b85f222d2100c2010b2d0c6619589dc862f0ca42b48ce2861b110401843078df204da182c2570d3e334c296403183ea07cc0184005800a1e7a181c16b169e136a180c31f05d50bc627782d918e10bb606280b3057d0b662cf85a70b4a01ac07e8135018a06c416c42e98962135a16fc40909ad0b7635080ca85b732ac4f3853a85b313a4106800885130c8414442c9825e08ba154c5a705510aee27284788087010c34484f6856708344f382b50b210abe1b18c790c050aa62cf82a8855b00c411782ab86be13ba03ec07d042313dc1af821085530bc417781a983523782150ce0106c631c4277829f89d203ba14ec427083e032a122c5c10656091214dc4290b2d0806100833682b7111c175815b089d0a6668b8401051d07b60f6853c852f05940b48041162d0a4e2168b7501e20cda147c43d0c4d0a360598da4851710f42d5428982620baa143c1c702d10a0e225844e8503119c23a87f884ff06d4065427d998e102469340a78a9a029a13dc2b7066d09e617c847680ab128c02a4187839e1d92000c1870002062213bc4ab0205052e0b7814a84df095c13741eb83d609920d6c1ad1a2d09c617b87ee81c3170466380e1097207f4116426f875210ec0b78b47092509b625a87d084cf05bc44b4263856e0ac4065425d8646349c056833684b7094c2f14259887a1eac6e984af1a8d008e01182ea82f70ccc0bd422986461c5c1144245896a1792120c5e51b1a178a11fc2cb1b4d066615e8198847716342f3419983fa088435440e381c6026a00bc017033105f600b817c82f7005c0bd40ef802e03ba026c017009908e600b8d5e80af005c02b4235802e2dfa119c017178902b600b80ac845f005c61a422d802e13b20c0c0170301051600b81448453005c7074223802e3842110c0170f49087600b8de88437005c2944217802e3722108c01718c5082e00b8bd28407005c6284201802e30fa0ffc017164907f600b8b4283f7005c59340cb802e032a018c0170061079e00b8af683cb1b0435941e3895e319a0ecc4af1ba6241424e40cd8886354a003c4af000e03342d08c4483af0bfc17c87d683ab0d9c66b8450837b02743a18049020d04fe1da878d0939001e00b84af14aa001c07bc4af0bc100ce12880328183173447085cd0f7a030466382f9112d03062e585cd11ba1ef4257846d11bd017e25784d480bb172c584405b86ba1132011c6ef0269008626f85ea802f008c00b802103c6047c02f805d0e1203dc22781d48047005c01081e3023e078c388802300be017409f833305d61dea011c02300be016c06081d7037a093439e41bd80b604a402f824d0379075e0608021002e075c08f41bd85fe1c12011c2fd042a008c17a81bd03b21d6a0f1c1d70181076e11882251549076619787708047005c01181f6837b06f41128cf483af017402d81cf02d1075623a84670e1d070e24383ba8383151c66141bd80b633d410c8133843e26fa061c13313ea030c57541bb957608944ef4133979204cc4f840e781ce247422941ab8a921d420d4c4e903ba13c20d1c16f18a5067e17c88aa833b1784196419b948e2ba41e48ae281b303642ba419995ee11420cbc4e50149001e2f284d5000e134a0cacd1b009e13d20c8c09f11dd063e2148594831b171c2e688f6830b119c3fa417d811634aa0bdc5e30bde17920b9cd8b122e11bc3f740b1817e02c20b8c1771a2a113a0afc3db1a1a0f5a0abc6030b4a2b120a8c81902221f7a0a7ccd1061500ee01d829d01ed053659d804e822705340888112829b1fdc08b87c282972ff4367414989ea041c1a8414389ca13c46398cb2828304141ea413d9bca25ba077c11b023a00c2003c0ef000d02ae2da80aa826f16dc3bb4133870a0dea095c54704e104a60e7816a80e7057403941238ba216ca051c0a30fe5046617c8dba82170d041a5845082072444253890c81f7071419b404d809a00c4091836119e503de2d08d2080cf167c2d3806681db083465384e909e1038625b8c2a81bb22e460c844e81b705bc35240d78a961b6a003c3fd000d012e0258bee81ab0cd42ca40d3887e007c6d640cd82ae10bc26940bf817e25f42ab8980817f154c2aa897a816325fc4c28551130502ae26f85570a0d02a6617849c814f024457e8276814b14fc29c829b0aed028e238847508ce1f9204ac09511d22872050cc491a35027e16182ce80d70bbc178829d00d5018e2518d1680c3018c030400f89ca00440838caf03be0124007409982ea05ec0d78498812b023c4748a7704de2a0a042c0e10135020e0af82ea8103095c01b407983962d32037c4ef183e139c6a5406d98ca2d2a033c34d06e901966f2897880c7089c41c40619072089410c89c68087010c03c405985661bda02bc5651835015620684d880a7104465a401f805a007c08f4051894e256a01ec95d094e25b201dc5a10b520bba01cc54d01221e1a01bc5431b2100d62cd84dd06c62b1422881ef1ad100ce2a7879e8053152c2e74013836a130a008c3b50a7d) (q (ReplayFast.packedGroup 6 0x78e2388338832b13dc6da84f105520d3416441498dbe11c4081412990f611fc19d407998ae014447981291b321d1c0038c570b8a01e42418281030a16bc2a98cb503c60e0a03cc1cf09b613541fd842f01d601e437d8246825336640038c57026a073c26d84d5052e0fec24a812f04260d440ca8149169e04a2129c2950572094a1e7c32f071f13c4076800886e7356c5d180f118760fec693842f1bee0ae41a980ed05110dbe6d884d686d3136c210821286bf13d416c8e1c86b330b40e78d5b17460fec1a982131c3e31da1a9cd5b174618a45e6432b9a7637da194c083048d0aa615484f084b7167c2d383230652096a035c49500d500f62d985d7007a1b7a041c083066d0c6e1ac813c85c3302c0b4427988ea0b82133c47506bd04d63e5847d08f61c2a022c33705d6073c0e48134800f001c02282f908ce1c52125c4711089057617e8d9c808b001c02282fd05f211b441e4045800e092c0228ba3039e0a5c5a7815d08a5092e17e832b1ab6073c1cd423b81d201ec48e824b00ed06660cc8e13096a08ea125c11d08a5084e26a8337036a13120cec1c906a501660e8805680ab2e8c5398d5b07f610bc07581cf1a3d011634480df1c39001e0ce800709ee13c46ef874705720164273824b008a0da2003c19d04f2067400388bd08f6067a003cc5710fa06742e280070426030417c86cb0b9e22bc4548813113e228443286fd0c4a154c3b3887f196a06e402a421388f633dc17c86cb118222c41b788ba800f001c10982f9116211ec44f421388e20be470a88a31142204c21c82670f6d06760ce8747057201646b68212833b067418d82f9119e11fc455431b833a315c23c831b10fa259437082f90d1e235440a8867115623141e7809107520e3c1e6419d98ae21f41b9819d08ee315c43e8373033a11a4093c7ab18ee0d84093419d833a11e621e87ab188a31dc6c0828e833b22240ce82f90d961bf423888af1b6e228a1b9c37308b911de459847f1b7111a623485c90dc21b1423783a90e9e0be4465847f114d11be17c88c308fe228a234c2f9119a11fc454437398ae21f4003846912661bac0ce847111f223f41b9889e88d306742e486e10d8a0be423888a3126e229a1e7c3cf07a20ea420688c517461ff222fc01f024d117617c8af288b311c423a87ec834b07140e5845882cf05ac0b381a50271116e1da899f014a0f141fe815e80a30cec23d8878807b01442aa803c869b02f40578077069a0ce220fc257083d116665f830e88af0d443928175018e0ef2059c0b31b1111560428beb09b5112e3ff83a90fe1110e1fe83fb0bcd1106407884f012220ca187c56d0ad6032a162c2c5061d10b612b8c1119760a4220fc16f0921106e128841987462fda072c77f01c90f5e1eb88810a92224a20bc36b12590c662e0831887ff252c1b58908874b0e946ec439d87b603241ce43f9840e08241ed43f58a7e14e42b68b3885df17041778bb10bc90fce4428931012220821ebc54d0a962502023cd4b008e0bcc04b83d7016e35121f8c24504410fbe02b853a86f7119c1bd43298b820ca45d043eb881202920f1c4a31aa904fe25781e3027e17ca1f4cdcd031d0f9e20484c487cb2014403855310110f8e68b8ce485372d2458f829a8737373c68f424987361352109c21304910e464a8839111cd0ee61dc8949128d0f1605a80b70aed0ee64ab894d12a50e0e2e38b8a86fb35bc1be8ae707062b921bec38f06fa2baa0a3caf1078902563ca8147012900b601683b887c3172c2e688ea87bb1e143ae43db84be00121dcc3b90e490f262db85d8827b366c24d406580ca129409e43a197b22cba112c257103501a64c7822500d10e6e1fd842e8733032405b82be872f0e6442f4395872e0e841ca839b13d50f1e0ff8594873b33940524397873a0e5c1c789f4873b27b41ce8ae6878b24a44808413122d0f061b88c9918d10e962b183ba87171ffc255880882e70e2c0b9439388e20e921c3c393070d0e2e6c5838a875b27dc1128acc874f08644e7435383a2088219cc7790ed61d7c3a287190d921db2067c0cf16d508f664c8352844f34e44a841bb83760e9c1138338837708f411281bb159e149456543ab844a2b3a13bc23704620894550410384ee040c2528918872724841c943398e562732061c33901850e9e4f989df0a4a27e21d2c4730f990e7e0788bac871711ac2398800807b0e2c01e4399909e0ea442a43939a7e24aa1c8c25711090e362078940807b25dc255803c8717129401e438988220d5c1e843879246249a0ecc47508e21c32072c72f06c62acc6a58049012e02dc07283c1167903de12285c1095e03dc0548403077a07640168174868710f41b68343093d0e16323872f158a046c08e822e86df1b541b7437f88e2236a1bdc471120d0dce26f843b0b790dbe2a981aa8607114c1b780e706050dbe227816b02ce11040e3813886db10f46ee8d1686bf11c43f142e188e21eea0f4c1dd03d10aae27382aa82830b840a0435b8182299206dc5cd01b50a462e4875680db173403640ed852203b21accdfb13290a662a68d74828b32fc0a240218b760082093c28f077a031c0938298869f0ff4217434d885e2cba1a4cdf904910d1e238846712150d0622780a2867f10ec25580da8363347c0d88168833b0be470a417f87f60ff40ce406980d2) (ReplayFast.packedGroup 6 0x19c6b682b90e8e1c842cb8add03ea0b2c1798ad704d2292216dc4df052103ee19080fb0512329c1c742cb9ba22c12016c2b90e420d342cb8dcb07fa00b414980eb05ca0932100c31705720c8c1008cc682b70d8c0374035806a0bf40ad421f870a001a0adc15b1b3107ae17d87d282b700d428a82150af611ac115888b03e20a9c0ad843d043e170414688ef005a0e144b981eb028e10ac12b8aac843f08ac44582a70a9625e42e3821e82b7222c2a5857b12be172c0ad89790b161bac6f2840d028e1a8c59e83a31ae1087e2bd821f05950a3621e82da843f08541b1838518e2307c5d7821e84fb0a3413e403588d600d4238885a806b11c401a423d89ca0d8c1c28d9f03ea079c00b823d01dd00d6235888b0a963664171843d006a0a362e0802d0516049a01ac57b12f2171c4b886cb0db6142c146836b0d66195c0a3803519fd0b8e171827d8646331c13e8339164606cc6fe8bde85c725e403285b7065225c216dcd671aed0a2e1b18c76842f139422d415780b6055c186860280a310f463b828306c2085c02841dd84ae2b62033c0671b6a13ba0edc1dd05b500b621e84e5051600b40ea8216803b3784171801d00562642099c13303b60e9a10fc56f01622b3c1d5821f13f22c7c1b9c56f01622b7a1b4c2ed18590d7e16185b70b8e05bc21d85d51756153c35386ad0d9a19a426e879282fb20ac08b895080d705f463585a70b3e01aa1aec11710a10d6e442811710210bbe17d880684ef0bec3f7422b85f6200210cc4a301b504ce0ed89c48217042c13b81331375042e11582190462272a00fc01f02150b1e01582c705dd0d6605e80bb011a022c3d8435182de1d521a6c2b9067737c439041ed8246175a017c0c7018a15dc0f683bb005e13ac1ed433984fa1d82195c1c909621352054c4ad075e02a20afc0b7076210740af431b866e2f7c18f821b09ae0dbc18d43298aaa0e0a18cc35b12490a760e7821d04c613143da84d7063e086a146c5c70aaa32d2143c5c70aaa0c1a098c131050d06be14e80cb1a7a057a0a3c14712ea0e34494417d98ce267c0088c6b051a06bc0be42e9882e25fa165c1470b15096e246846d0ec61e2c38f833f0f41008e693832304fa091412d83f100450b2617e82ff0f89092e17e824a85670b2c1644207843a073c26a8ba307f6081a11ac347043b0c8c13e82450427098c3da4207839e084c2628289026208d2070c0e102b70c8c13e8cc7164612f4174827d198e056c25e82c705660a220adc27d198e0c6425e411b8f56046c21e828318ee056c3148289040e0872078c0f10196108415f431b9712057a125c46704950c1606280c70af108f61ae8d11076608f2178c3eb0a710ba6176833685970ed431442c997463544314424384860cda02cc1c900b10a7e2e386da82b30be43ea415382b2054c0c5427b8876036a011c0230195096e0e8827a80470c8c2e08d270ada082412d802285030adc15880cb085e0ba2129c0eb085d0926015826484870adc15887170195063e0c785e7066e13442ca418f831e16542108228805b10f4016405b887e016a116c36305e107e62a3830483c7172c35241978192065a073cb2d01cd06fe26f843b037d07663a18beb010a184c04d87a306dd06762aa81aa830b03ac6e54151859633620a4c46706fd03de25683b718b501e6238877880a316ac14f844e807b0ee423d8386800f001c01e8d270b820c8c62b805100f2366407b825304fa331c1768127097903de0038c57007a0c8c13e80511b32331c19b8127164501e6003803d1a4e17041918c57029201446c5800718ae01446cc803d04fa37dc116862903c501460038c57007a014407b8cc70946349c2a785c1064617140a8825300f1054643e87b51b8a09e4133845901220f2c2e78cb50c4a103420884db0372062c08881510fd6107c3f34051848a331c69385c106460c5c02887b50293094c1c7405183b2067410184da807b05246c58c570292014401e8007030a0ae415b82b1085615bc09384bb03c613dc0fc80cb051204c40e28235848605a20fccdb51ae6102a0c2c007079e00f20a4c051007a0a9462b80070b8a0dcc03c82b908f221f4444826708b21b5c2c58411070d01e61e7800680a300f41528c570b8a014403c8483050217240a48185057204d203ccd99007a073c03c82b9056e09245d1407998ae014401e834718ae370c47982a50b8a01e41bd81498aa61b5a03cc007007a073c6ef82bd056a08341448ba309aa0a5c2108235068a04bc39284c4807b00f46c5803d18ae171422a88f304f23714133854d012201e43a384590b9e18940a48cb508e20e1a0a4c56f081a104426d8387037228e4166818a825307245ef4079807a315c6e2827904ce024447984550b8a01e422c856f09ee290c52683550b022b5203cc03d000e315c03c8dc504f2099c048854d11e60cac314835f06d20d54094840d0eb104a6269859508122f9a01ec07918ae001c616835911e604a419c81490e8e10ac2b7815b097600f40f18311066e0efc0e583290412032c205819580ce36d427a415b887a0c6a0a4c00718ae01e40ca800718ae01e41ac8339025223cc2e2832b0c520524164831103f2056c19b433988da11c448c42c98d960bf435982c90156212423f8856859311b442c419589ee0d841b384f1055206542d2812f08ad)))) (q (q (ReplayFast.packedGroup 6 0x540048187003b005401b8009005600b41eb8369039e06340d08049003a00ec1cc8b1b057e2f44105831f05d61e7c1c7849503222c7c02980a100d100ee1eb803a803b073c1eb80b706ee00ec1cf80e9008602840a6838f01860074030884c8087010c024cd5d0e8613da021c0b706ee073c0c683d7034206ac01d839f01d2135c0b184a3092a024c174819d02460ca201dc18d0f6a050c18880b103da0642016c015006e0024015802d008600ec0508211025e0aa2021c09700360124108403b802a00240e78037005600b40338369007602a410b80cb111e15bc0588191063e1ed41c78bd10416312458f8447020205d4392849b00d20e8c25186108077073c015802d00ce0aac1b4818d00de0d9448e8163025e0844222822f172200ec152839916360afc6fa84c5111e02c426b812b081a1d2a01dcc0b0f6900b66668db10946085c44780b10322048c1c1402b86d2073c5d18d5b07f613141598051073e0a5c17387b48013028c01b8015005600b402182bd00f607641978037002a00ec00484b11a2e37bc055400981c208ec15e807b018e0ddc03e80d50b1a3804076838f077600241758447189232546348def03aa047c0dd80691055035626b81b3015703b4175407d8f9a203c42e884f109a0dac048807c807700dc01d407b88460d8c1ef8b7b16aa1cba021c129066e0c7c02181d9012a10a4079807b01be1a243d14095819610841e384d680f710a41b74043866e0c7c0948363035e0c6c00783e8805b00ac01b80ab00f608b4197802d0086014c0d4884a80a7171c42e8861109e014c426407b866e0bb401dc337071e03b46248d9280570cd41988037002a07240ed81d100f603540ec811101c200ec16c8b6719ae0bac08f8cab175e00ac1f78795012a083422f8231046e0e2c06484c5156900ee00a81d10392165c21080cb089e26d401d411181c21f344078111109e02440018331066a2d9c1758cab175e025206ac1d108460d8c1ef80d516aa03920edc01503a200dc01680ab03d6074407082ef054e01ec13b8515066a0dcc42584e503b6315a0f5c5c71086203c19f8855198a213403d81e5165d0356211805980b203520f2cc0706e20dd41a5849883bb108416e41a1903a20a4416882f103e014e285855500a500de00a8037057204a410087210b2e108421480570196375410487b51b65056e08f8b6700560452080c81d105620a440d8101102100fe01f80e31aba093a01bc015006e04dc10e818d02b60f5c0d0892908ca25520d0c1a1125a11944ac41ab9252224c416897d1a6e25044aa836b01220d5c001814d14890686091819d0aaa05520cec91f08ca252a0adc21d031a04f40588191111e056a0c8c0b1031a2614496897f12b223dc4c182e90b66142c21b82c309be14120adc12302aa224c4be898112aa23d426f8257086e0b0c621859c82ab073c37083830bae17dc251831109ae1ed42068cac827b0874272815f08b60fe4144829c826f073c5d18d5b02ae081c256843d00a20a04129859f05c21ed201bc0a3002a00dc1eb811b111d00de00a8023006e24b4239880880fb28c40aa8998806f008c03e8037125211cc40340378246171c10a82d10b9e1b8433486b50d8a17dc09b813d01620e0c2eb84a3034200dc0ad88f112f612ac0fc896082b7142c4708081124900de01b891f035624ea01bc037124a067449f413d89ca315c6b6813d07b602d45a4413790ee2204446850b033901f6011836301a6367c0c6837502360394058856f04ca04ac03e892d12fe22541b58ad880fb048c03e412b9252224c4be88f5130204061b581dc80fb0e0c2518ccd16aa0f7c6a5840d020232d4018807c82370d8c6cf802309ca0f6c08a80c516ce114a081c09f0fc103860f58832815700cc177854b03d500ce430854b106500b643182fb1011005600a802d006611b44234033802a00b4426891710ee09dc05580e1123e16cc49684a7020624940198d988207155c2a383828067245c496881d109a07c406081031202153418380330071040e48b892d103a0a2c470835f121d02ae00a8877005a21340f880c112520a9c2a586cb15fe1b8436a82510c8a238409589250f3e153c2878586805b00b40814037815600dc0c8863317ad040e0f28137002a0bfc3f48913122a056c48c85550b6221c42a583831b32046c08141e588da04de00a8137122d0646040803704aa0c5209bc02d026e056e13e8d98827b0f6c1fc8df5049904de00a892d1252247c43b854b050d04561fc830107b5043e497888f0d961bf4058813701f7260c44a82db12fd00b6100802c802b11c400a406b9ada3684156400589ca001201ac363183d00b66b682b90e42165c1fe802d057615e46e68dd504121a840418db2805b1d1c0fa82b90b2e0bcc0168e010e4235b4165815b069a13941d24015806a11ac4ba80150402216c070822a802b11ac01a8975002a043c42d822b1b3225c442d851106d625e42db888b11de01ac4b985470aae095c26f8d6103ca14aa035c43d1116216c0f88827078201ac0de893901f6024409e8a35189205d2087cd99005b0a2c016401588d6257c21d8065006a25d44bc85b7104e171c445879b0f2e25c41b5826910b607c447782c302de123c35386ad0cae1a7436686690322118427084e30eaa043c08a801519b509a625d80651116) (q (ReplayFast.packedGroup 6 0x177c6ea407d8b2e2c7c278407983de315a01dc2b90b2e372c075833c8023004448f846b12e100460088961087620a400488d3111a23c401d893b0a9a0bdc40182191ab500ee00488d30f520bd442e81570339004603c84e500fa057c1da8011027e00ec052407d833a223449d854d0012234c47882f71006356c12c84a312fe0c4c1e440798012234c03e819d056601e203ec127033901ee1288419092501e617b880280df0e841ca4067902e045c45f405387f609fa028c0ad05bd00de0ff81b50852130a007c06100120194007803705f2001c432889f03de204c2a480c1012200e4370868f0bee0144206841317462292028c2510a9231741d18bf70b8a22a42928584806f21dc033800f120200244568061018200dc16a806f0856051c658862300a20cdc0dc8085103a024456a876714460d544848b6908a501460608061001e24042a4803700de245c37085f719621aac0a3842b00ce1df402882a50b12162c2a78053125a179c03c881d01c6098c56a891f180e10041aa84f9033501e62f3881d11c212e45d5890e80df019c3be8009115a003c0288065039e1ed415b88e1062624b4034842f1c26098a034c44309661ee201bc06700c2003c4808549001222b4160877d00a2019406088e1103a024437086eb18221a3c330892517fe0c2c01b825102de0e8c3cf890f18be100c48b82810f69019e030800f1202152400488ad058203041888067122e21dc40e8cb10dd60244348866118be0e8c470803798222ffc01b892480cf019418880090efa019c4968325064e073c26d8d5b0c12347a033c061001e24042a48009115a03042dc80530bad003e0338009001e0be423388a0801f019c3be805100ca01846cc81cf09b621dc26a83fb084a152c251800f063209b41148212801f019c6cc8065039e135425188e110ee242421b881d022e01842a5881d0182035c06d869b121e11241aa800e80cf0144323815680cb00240eb800904e222b2030c9290012067a029cc93123d00ee01d8c5680a30144026c0090099014617e80090639013645682f51099012617a88b68087010c04685970b1e100c66a84ef19ca1ee425881fc808b32542c840438012011460f83f709ca315c6728c73087a010c68b8049007a170a024c5ab03c2042411940459aa60f4c49e404389ca023402180450f92080a022c3f70525010e1fb8c1f19ca12c46d1403d807a2ef42b08401183e163c2c88ce50972051201ecd41077a220c20185e68077077c12f8c950f8237aa01bc25117ed00be11f8378805b1f4c12b87e080570bd446840258166371a00fc01f06e900766f583488013002400e8cbf004a021c00c808b004e00ac0fb802d14be001c3c187690f5e1cfc393874d0122095c0f88a32805b009400480bd017202bc05d8cc90032009c0fb83dd001202f405c80af0032191c65b80070672131403b873f00ca04ca015c009003a32fc01280bd017602e404685731a4e00ac0e78353049600ba015c009003a32fc05d80bd0ae6349c01280af003201dc0154025801200b465f8025017a02ec69383230ae60ae43da4025801232fc01681cf017a02ec05c808d0af20d4c3908037005e009400c812501f21c6c03c8a2f029100de05e80b9098a1352017c0250032049405e80bb0af2021c04487b30f1202fc39a8726805b002405c802d067232dc1ee402d87ba02f465f80bb0af21c843a48cb704b6043c3ce402b815e02f421880bb0ae602e466480190116009c01686c30e661cec3a087310e5a1ca42ab841515b5007600480af003200745b780bd017202ec664802719960bac01581f7065e042a016c2bf03ee042a015c70705fe1cfa00ec01d001232fc05e80bb017202bc6938323198e15cc15c8597066e13440e9401d801202ec05e8cbf0af21c840b980a3015e02f405c8647196e10bc26284d2802b0dac5254009805e007400480150056092c5d1842900860ad4024402b803a00bc1b48015039e00b400a801d005e0024015824a805f005400e802f0572165c2148042805f005400e821d001216cc09b81cf005e001c1a3886f06f6171c2a58037007a055201bc1f309ca04541ed83f9025e0c7c15880831a3605aa017c015003a087400485b3026e073c2e2813d046a21bc1bd8dc309b613542a5840d094610ca00ec015005e008c6938323003a331a017c009005e00dc3e785c70592099c13c854d0122173c31281530e160bf41c94037801200bc1168134805f0054004802f057204a401b80070b2e0a6c21481dc806f0054637802f814600540048037005e001c09381f309ca03dc1fc83db050202d46d9402f814600540048037000e23b40f981f51aba07bc2e284c705a2079c017887d1b8a0d0413382790b9e043402680a70122189407a80fd144a03640c5402f89ca00bc1ce815b08a100de00a8037065602a413182170ade00ec19b831f0436136a01dc26303a20cc40658209008a09241514037802a028c1b1811b01a6352c0728c2517360c6a004c015006e00241228d270646331c00e81cf005b09745d1401d8b820b1c4f38512801300740048037002a00b401d8043056a0124029828901e2007400a80090076010c01b802d056a0124029828900a1014e0f4820c80a3073c0fd84d680932e8c11d813101e1010e0e781290f6a0c7c04a403b803a00542cc8008805b) (ReplayFast.packedGroup 6 0x25402b81cf05fa002417c883b1062202c41a843b0a962aac06d40498076002438b8049009a015e23680d8808b1584022404d8076002438b8049009700ac235804c8093073c0cc83368083002405b4019901e20cc00c8397006e0ccc42140358012227417a88428033002400c402d81aa03b200dc0090e2e00ec016801b039601040f284f10b3e179425b80348083002460a8c490142059a01ac03b0036072c02f85e300d6253c007806f123a0df2016c03b0036017c0048cb701ce072c01685e50bc605ec03584b71a9a253c007808b10960a34061804b019e087c0a3844100ca291a016c01b007607140e5843d196e00b405d830f0bb6126c24c8c33017d00b601d859f003607140e58cb70bce12dc065833500120124278820f17220a8a00dc03b00120cdc38b801b006a0a541cd802c806b00241cd85e680370cdc07480770082006c004871702ca04e406284b9005b17cc016849b18fa05a45d28164805b12dc25c8a75073500a60538001823e000421e80630746316c08c849e80030004400802d100e02143f88029100a15142e480970dc21a3c02b8c5e805b1f0c0148805006a00a440287d3005a02143f88029100a15142e48039052207c42a787210f990216157811e80c700a4402802d005220143e985470a5e00d626f80108003000402b8029006a025c3f888050a8a1724003880701be10445ae83cc806b00d40038806806b017c4048029100a154c00087f10a8a015c047816d006a02142db80b500c60e0a047c00100ae1f4c3f887c3005220142a285c90b9e1894370868f18c206243fb810d087a11441aa80df082203ca01ac05f101200a4402855300021fc42a285b70706128c24d849d019a135a000c0f70fa6000402f80e4800300d43e980a301a61f0c01488050ffe05bc34f86670c460624000808f1a95039601488050a8e202400383e5023500d6014810d01ca044a014c0f7023a07bc01a81130052027a01ac11d03de1f0c07b85cd006a201c08187f10fa6015c00a8801021200e434882510832317a081c1030053196407b85cd006a201c01487d28207034c1b1811d03de1c4c081810d00760c34228411d823a041c1aa80f70b9a00d4403811f06c6037c3f880571b0d047e08587f6823b00d4403854b0fa5046e33c811a806b001c40080350fe2037c207803b09ca00d43f8872109de15843e983551012153402b85c70eb100d601a80071a15046e00487da803b2cfc00e411982ee0a0c6a4844e822b10f45e6411186e2326429c410f878a0d3a085c46501bd03866ad8ba3179a0d4c6a88126811b11c4070800908b9016e02d80e506c6047463b808c8213173406b41018af611ac00740f986d6037a07bc7e100120562078c0c701e1033e32382a080ff01fc06740f58b8e0c1a079c54d07a103c6064817e81db025443040e1800e003a06fc0df0012003c00388ad08da229206fc2f9009a003c06f82f9000e118c48b40df801e0bdc17c800700121df43f7890905720a846e58071067901160228c5681b300240ae40d78a961bc206ac00905ea2362060c00911320be447740bf9b021e8a02fc4af09a6017c0e78cc5014502ee25b840318b502e605c83390e2d02962028c9080eb15241c4406b8ace088425c8180808710ac4c44037801201d2003c043000e01ac05d8499095e001c03580bb0086126425684b11c0e016405282390b2e164401b8336814b0164003804300d602ec24c8009014a10a40d3839b00290296003806b0176010c24c84ad0149010e6a08042817710f41a2404380d6016402188831aa6135a05bc2f5118d025e2258804810717940a085aa809337b42784007800e009e02c84d4803301244274007800e020c2c840078572006404b800700b2009c2c781b3052e005200cc0970086006204bc007012e063c04b808380b2010c04183368153163419b40a580862eca013cdb1179a07ea00cc30507cd001e05e80b9098a2a7405e80b9098a009c0578019094607dc0034097896612d40fe407590be0bd446b406b8eca01660e78014800f010c2a7822114be001c00887af0f0606fc3c7403b8076025a021ccbf0086108c02c87650087315c0218cb280af1fc450d87c2808701ac2c88cbf0b2e10a402b84e50f9213bc0218c731bce014c0d6406b80d60cbc021406b89ca315c64a853e808b01143cf406580220dac426404783be09846c18d32807704ec052401f802a0024023801f05fe234200fc01f008e005400480a50076019200fc01f00cb011c240800e803f011c00480a5057236842cb8427003d011e00480150fb211b43ed40158012029c03287db014e01943e18009014e019400a87f1012e31bc16080750fba1c4c035801b1ada0aac05480a318e2380c1b181e701fe374c02340a989ca380c05140758fc2173440387d30a9617442dc831302961ffc10b88050612198c63d401580ca029c3e98065014e046400a88070572024403283c3007e02d400480a8803f01d419e401582320f0c01f809100ca029c00880b50fde007c285801480cb11c403240b582260482055c009013e2272053c2ff014d02a619e8dff0b2e10a403a40a785ee002423988ac814b0bdc0048d3505f6210204bc0091a6a04643ed4095801220fa046cd4b012e353c006408b847e30a2044cd6b10a100ae015885a810f0b0c66740838812))) (q (ReplayFast.packedGroup 6 0x1b3c0048066805f02ec69482510f3e011a000c02d00460adc013805f015602cc0868033000209b407382630966029404c80bf0136024a011c02d004e017c05580b3017604343da831100de02e400c80330002008c19383510876039c0b780670cca053c34784a309a602642f0840d01e22fac12980a9019a00bc079898f01be28aa05cc02700de02ec0628077000e02e400480670043008433c40c58a96001c05c40998002134c66685e5083a08a2016c027001e031404c4027804e043406e803b1746113c016811481bb12d40868009007603746604031801200c2075c057089d03a601480e901d9007606c801c81ab015c0b8844d1c3e0392069c56b01aa034c1ec40df8702037a074c51101bd039e2438178803b127400e40e5893e007206cc3b5003903561db801c81a712dc00e4051818e014205eccbf0479014e1b0805280a302f4028408d8aa20042045c07701160c4c037403f87860e8c1d4801d051e00fa023c08d008d034604687028043023401040cd811a0fca033c08d00cd0316046835c80cb02340324011811a0042061c08d01f502fe04683fe817702341ad40b9811a34da05bc08d028d02d604683d68167023408940b1811a02c2057c08d1af902b60468796815702343c440a9811a24c2051c08d116d02860468940813b023449c4099811a203a04bc08d104d0256046882c811f0234408408b811a22fa044c08d10b5021e0468862810b02344424083811a224a03ec08d111501ee046897480f302344684077811a256203ac08d11c901ce046886a80e3023447a406f811a239a036c08d10d101ae046881a80d302344174063811a213a030c08d102d017e046882080b702344aa4041811a089c0468041000e017a020c08d0076260402d893f008204044b940418012010202fc02b12e5015e21e801c809b170c0a8404b9ab235da024c4990039011e1ad8391022e08940be403f86861e8a017c407005d00ce02f801c8063001c196402d9ab606cc66040298a16037a010c5550021007e20880de803b0024046802d011a00a4046801d126a0084443854b118e20940678943022e23ac018801f00020f8416086db0cae0b3c0f78c57002200cc4b340318a960b0414f87530cae259c03c82ce803b02344438825004215ec1e180910062257c20983e108562b541aa88eb110e307c01f801d12ce095c51f404580ea037a020c3c300a900c604683c3004215ec02a8028804300844b5800712be00ae23580de804300ac003846e800302340148d99000232fc01885db0ad615b4020802109ad01060008d9900be01140208bf6808b0004018859f0a6a0fd462b40319b32000402f8c69006201065868c1e80632e8c6cc4021838e0732000c08d00423664003800108ca0182010cd9900be361401888911b32017c6ed80110b8221a426f85ad05821b74359802110ed00c66cc805f002217040188e15118e154400884df0b82205c043889c8063366402f8ddb0022000416081c11a7100066cc805f0b8216b4003808d0022376c4a188bf12aa172c160800112a2137c36e86b300422422000c08d0b8222fc6cc82f510a2017c4a187891bb6167c41088e7006e195417b8001039e1e9c0f783f5013e04340208d41006100f621d8036806b07cc102824680630054005833700620adc1588b1f00d2032c25a80348077029c00d4035825a06dc07f81628047087401140338582137c0e08035087223aa00cc019004b001c6cc4019808a012c1b18361004a16842cf84f1006600641b6803d0132316c62485db0e4100ce2788007163e061403e4019804a167c278800700960d8c0228d73008e0d9c04e803300ae0062019c5c106790096022804b06c6049c025800706c601340318049004a0c8c1938033057a165c0758323067a06c401d403381960884078858e804b012c00383630bca00940194063996e02e2026c04d015e02f465b8229048101360bd85910b2e15a4111403d94c60cbc01e404b98ee0134191804b00c613dc2b3822909de169407584e908a20cf45af4063809a012c2b3800701720c9c0fe859680a710fc5f8404d809a001c120804b015200ca026c59f09dd012e277859f0bc2178c1938d270e2e001c02480b300a607ea00cc00f0031012606280c9064a15a465e404189ca07cc5a083270f3e0c3c0d285df0bba01c40b18de3010500de33086a302de01ec544400f85fa0bd400482fb0fb60854004800f15e6012a007c009039e001c007847108ca22fc6ad8ba306060e6c0398296806b151c161842c806731b4005402b801235ea00fc96f0012232200dc01f05f20002005c00b003601340168009006e1294015402d80822152005c049009a00b4004801b0e2e00d400585e700223534019850d00c60bb41cc829514ea0eb2031c337037201aa019c855101e00cc13d400b809a00d400d8049005a018c0dc806b10aa203c019816f01b601b40058435011101ae004804105ea21a440b854b01b601b421a810d089e019a031c01b009200dc19b82ed073212f201bc049009a00ec00d8009039e0cdc38b803505da018c251806b10aa21044078833087616fc0b78b4501a213743568669058a2a2401b8251174602b429d406b894600d401d800900820bd4434881703e205bc06886a70cae02ac086830300cd018e2f380ad09ad0136024803b0036) (q (ReplayFast.packedGroup 5 0x9a009c0070002002c007800306b200ec00981cb038a032c00e80eb01de058401a401d8006070c0cb4013801e000c19b801300062fec000879f183e31a45cf83e2801f001c001803080170004275800b0222014a005c3b30006002402640078016001c007802b0111002e005801d18ae15bc0588195002203a407c8aee803b002c5a883750036003c00880e9005e019402c8aef021e2baa00dc2af0001002e00080031c060d8c2d2859f009613da000c001021601ba000c02500363654000800b001200740108068803b3654000800900160074085808a803b006c2e682c31b2a000400586eb0cc200942bd83510eaa05b4019801f0612007402040338b9a006c375866117fe0b0c2e786591b2a000416781ef003e0c241358041037a0144083400180020342005c03d0006006c2e686eb0cc200ec019803f0876026413684a30966017406d800b0746023c1888036807f006c2e686f10c461bac33086a3007604ec6ca8903015a025c21c8b4b034605bc1a881e30926064c1428c6107da01fa019cd950066365a01ec03b1b2a073c6cb400b8012090c00540218042018201bc2c317fe30441288bf70081007606c801d01ca1694178401b80360096012810b00b5006e2a5801e800700ac00c8003014201ec019801b058610ec0418095012205bc13780010312010401b8620800700f4001401f82160212001c01b0012007c020805f013a01f46df807904ae010c04680970122000c13a86430c82195c33086bf013e2a2429680d102da00fa001c0910082095c0f782cd008a0a946fc80e304e628ec001864105aa1afc50e852d0a56125407e84dd09e600fc0274045866e06e4008818b0d8e0202021c01f0082006c18883090cca1b140408010803f007c01ec009008d007e00d809d00fa025c0488043003e00f4346404380fa027404b8091003206f4069801106ee008a01cc0b7005232d2011c42b016e03e4523401f803e03cc62e835507460ea40208bf7020e31d4634401b80320024053801b0046015406040238046017c03a801900e232c4348804300e601ac14c83a900720102021c02300be0064019807100e6030403a80d70d2201ac14c83a300720114037805701aa0122011c5c9008206f40358023003201c403a85cb00660304209804280bf006405a405981da007c0314051829a000a016c02d00c1011e00c8055002900e63708c570d1e07bc14c841b007100be0768555010d00b603680910145008e0118072804f04142d54023812201d2000c0590216009c01680bb018a000403b85c700be008c15c82a500de011c0c1802f00a22c6a023c027017603142e385cf0cd2) (ReplayFast.packedGroup 3 0x1400d800700020ae400c800b0675000601d80010012033c0014009800e003c00083630c8e0e146cf81f5002e03bc004804d0019003e0058005016201042e48011015e030c01c80f500f5002e002800700020054007801b0015003e00a8d5b00320ae43da81b501c1001601d8007000202f4007803b000a002e0048054800b00240078011000a00a4015807a800b003c05b842b00160dd40038011000a0a9415b80b5013603e401180131316162a009c0830142024404a40058006170c00780b70856002c1ba80110026032406384e5037a001457a80f900462b2401682d705a62a3457083d51172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21747 : (runProg 6 (evenMask 217) (s21747,get4 s21747 0) p21747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h44 h46 h64 h94 h96 h100 h107 h114 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s21747 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4887 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z942,Z6887,Z942,Z942⟩,(R u71 Z2018 71),Z3359⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5266 u86 86) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z7225 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u44 Z2260 44),Z3649⟩,⟨⟨(R u65 Z422 65),(R (R Z5661 u100 100) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R u28 Z1419 28) u32 32),Z2632,(R Z3974 u78 78)⟩,⟨⟨Z654,(R Z5869 u124 124),Z654,Z654⟩,Z1822,Z2888,Z4541⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5019 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z6908,Z976,Z976⟩,Z2064,Z3451⟩,⟨⟨(R u7 Z304 7),(R Z5444 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z7490,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2347 u125 125),Z3729⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z5701 u100 100) u115 115),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,(R u96 Z1585 96),Z2719,(R (R Z4103 u78 78) u115 115)⟩,⟨⟨(R u7 Z725 7),Z6741,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u44 Z1838 44),(R u121 Z2956 121),Z4672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5100 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z999,Z6981,Z999,Z999⟩,(R u121 Z2119 121),Z3527⟩,⟨⟨(R u71 Z328 71),Z5472,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7586 u116 116),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2451,Z3803⟩,⟨⟨Z551,(R Z5750 u124 124),Z551,Z551⟩,(R u65 Z1689 65),(R Z2771 u125 125),Z4188⟩,⟨⟨(R Z783 u32 32),Z6799,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1923,(R u121 Z3057 121),(R Z4747 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5190 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u86 86),Z7075,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u43 Z2215 43),Z3589⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,Z7777,Z1379,Z1379⟩,(R u57 Z2521 57),Z3839⟩,⟨⟨Z583,(R (R Z5830 u115 115) u124 124),Z583,Z583⟩,(R u114 Z1746 114),Z2853,(R Z4392 u93 93)⟩,⟨⟨(R u65 Z845 65),Z6828,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1977,(R (R Z3258 u125 125) u128 128),(R (R Z4824 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4903 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z948,Z6892,Z948,Z948⟩,(R u71 Z2023 71),Z3385⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5294 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z7259,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2310,Z3665⟩,⟨⟨(R u65 Z430 65),(R (R Z5670 u100 100) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1469 u30 30),Z2671,Z3990⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6083,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u44 Z1826 44),(R Z2902 u64 64),(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5049 u78 78) u115 115) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,Z6920,Z980,Z980⟩,Z2076,Z3470⟩,⟨⟨(R u7 Z315 7),(R Z5450 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u32 32),Z7505,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2411,Z3738⟩,⟨⟨Z493,(R (R Z5705 u100 100) u124 124),Z493,Z493⟩,Z1597,Z2740,(R Z4124 u86 86)⟩,⟨⟨(R u71 Z740 71),Z6752,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1879,(R u121 Z2963 121),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5133 u100 100) u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1018 u92 92) u116 116),Z7019,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R Z2161 u46 46) u58 58),Z3545⟩,⟨⟨(R u71 Z332 71),Z5487,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z7613,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u44 Z2459 44),Z3809⟩,⟨⟨(R u44 Z555 44),(R Z5780 u115 115),(R u44 Z555 44),(R u44 Z555 44)⟩,(R u65 Z1698 65),(R u62 Z2786 62),(R Z4240 u86 86)⟩,⟨⟨(R u96 Z794 96),Z6806,(R u96 Z794 96),(R u96 Z794 96)⟩,Z1931,(R u62 (R u57 Z3129 57) 62),(R Z4756 u100 100)⟩⟩,⟨⟨⟨Z163,(R (R Z5220 u86 86) u124 124),Z163,Z163⟩,⟨Z1079,Z7152,Z1079,Z1079⟩,(R u44 (R u43 Z2246 43) 44),Z3596⟩,⟨⟨(R u71 Z366 71),(R Z5562 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1387,Z7818,Z1387,Z1387⟩,(R u121 (R u114 Z2542 114) 121),Z3868⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5834,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R Z1760 u100 100),Z2860,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u65 Z853 65),Z6856,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1987 7),(R Z3263 u125 125),(R Z4842 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4935 u78 78) u86 86) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u115 115),Z6896,(R Z968 u115 115),(R Z968 u115 115)⟩,Z2042,Z3413⟩,⟨⟨Z267,(R (R Z5308 u86 86) u124 124),Z267,Z267⟩,⟨(R u71 Z1161 71),Z7294,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2319 u46 46),Z3677⟩,⟨⟨(R u26 Z452 26),(R Z5686 u100 100),(R u26 Z452 26),(R u26 Z452 26)⟩,Z1553,Z2676,(R Z4042 u124 124)⟩,⟨⟨(R u7 Z710 7),Z6716,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1830,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4645⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5058 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u28 Z984 28),Z6939,(R u28 Z984 28),(R u28 Z984 28)⟩,(R Z2081 u100 100),Z3500⟩,⟨⟨(R u71 Z319 71),Z5454,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1213 96),Z7515,(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2431,Z3763⟩,⟨⟨Z525,(R Z5715 u124 124),Z525,Z525⟩,(R u96 (R u94 Z1635 94) 96),Z2757,Z4164⟩,⟨⟨(R u71 Z748 71),Z6767,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1900,(R u57 Z3020 57),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5155 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z7046,Z1023,Z1023⟩,(R (R Z2187 u110 110) u122 122),Z3550⟩,⟨⟨(R u7 Z337 7),(R Z5492 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z7636,Z1341,Z1341⟩,Z2489,Z3825⟩,⟨⟨(R u28 Z560 28),(R Z5784 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u65 Z1704 65),Z2826,Z4332⟩,⟨⟨(R u96 Z804 96),(R Z6816 u116 116),(R u96 Z804 96),(R u96 Z804 96)⟩,(R Z1950 u46 46),Z3211,(R (R Z4772 u86 86) u100 100)⟩⟩,⟨⟨⟨Z184,(R (R Z5251 u86 86) u100 100),Z184,Z184⟩,⟨(R Z1098 u30 30),Z7175,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u44 (R u43 Z2250 43) 44),Z3611⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1391 u92 92),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),Z3876⟩,⟨⟨Z615,(R (R Z5845 u115 115) u124 124),Z615,Z615⟩,(R (R Z1813 u100 100) u107 107),(R Z2873 u115 115),(R Z4486 u100 100)⟩,⟨⟨(R u26 Z875 26),(R Z6867 u116 116),(R u26 Z875 26),(R u26 Z875 26)⟩,(R u7 Z1995 7),Z3322,(R Z4857 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4967 u78 78) u93 93) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z972 28),Z6903,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2053,Z3427⟩,⟨⟨(R Z295 u78 78),(R Z5424 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1169 71),(R Z7368 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2342 u110 110) u125 125),Z3696⟩,⟨⟨Z462,(R Z5692 u100 100),Z462,Z462⟩,(R Z1577 u32 32),(R Z2689 u50 50),(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u7 Z719 7),Z6724,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1834,(R u57 Z2945 57),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5092,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z988 28),Z6958,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u57 Z2089 57),Z3506⟩,⟨⟨(R u71 Z324 71),Z5466,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1226 96),Z7569,(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2443,Z3795⟩,⟨⟨(R Z545 u107 107),(R Z5736 u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,Z1659,(R (R Z2766 u118 118) u125 125),Z4179⟩,⟨⟨Z758,(R Z6777 u116 116),Z758,Z758⟩,Z1914,(R u57 Z3031 57),(R (R Z4737 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5174,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z7066 u116 116),Z1044,Z1044⟩,(R u44 (R u43 Z2198 43) 44),Z3570⟩,⟨⟨(R u7 Z342 7),(R Z5506 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,Z7672,Z1352,Z1352⟩,(R (R Z2505 u108 108) u128 128),Z3830⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R Z5788 u124 124),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,(R Z1735 u50 50),Z2839,Z4356⟩,⟨⟨(R u1 Z817 1),Z6822,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1973 u118 118),(R Z3234 u64 64),Z4806⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5258 u86 86),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1129,Z7204,Z1129,Z1129⟩,(R u44 Z2254 44),Z3635⟩,⟨⟨(R u1 Z392 1),(R Z5655 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u28 (R u26 Z1398 26) 28),Z2619,Z3880⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5852 u124 124),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R (R Z1817 u107 107) u115 115),(R Z2877 u115 115),(R Z4500 u100 100)⟩,⟨⟨Z917,(R Z6883 u116 116),Z917,Z917⟩,(R u71 Z2010 71),Z3351,Z4867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4896 u115 115) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z6888,Z943,Z943⟩,(R u71 Z2019 71),Z3373⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5273 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z7227,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u44 Z2262 44),Z3651⟩,⟨⟨(R u65 Z424 65),(R Z5665 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1458,Z2633,(R Z3976 u78 78)⟩,⟨⟨Z657,(R Z5871 u124 124),Z657,Z657⟩,(R u44 Z1823 44),Z2897,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5031 u78 78) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z6912,Z977,Z977⟩,Z2070,Z3456⟩,⟨⟨(R u7 Z305 7),(R Z5446 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1177,Z7494,Z1177,Z1177⟩,Z2401,Z3733⟩,⟨⟨(R Z490 u90 90),(R Z5702 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u96 Z1586 96),Z2729,(R Z4108 u78 78)⟩,⟨⟨(R u71 Z733 71),(R Z6746 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1871,(R u121 Z2957 121),(R Z4695 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5113 u93 93) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,(R Z6990 u116 116),Z1002,Z1002⟩,(R u121 Z2126 121),Z3530⟩,⟨⟨(R u71 Z329 71),Z5481,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z7598,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R Z2452 u107 107),Z3805⟩,⟨⟨(R u28 Z552 28),(R Z5766 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u65 Z1692 65),(R u62 Z2774 62),(R Z4196 u86 86)⟩,⟨⟨(R Z784 u32 32),Z6800,(R Z784 u32 32),(R Z784 u32 32)⟩,Z1924,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R Z4749 u78 78) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5192 u124 124),Z141,Z141⟩,⟨(R (R Z1073 u86 86) u93 93),Z7081,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R u44 (R u43 Z2243 43) 44),Z3591⟩,⟨⟨(R u71 Z363 71),(R (R Z5531 u93 93) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,Z7798,Z1384,Z1384⟩,(R u57 Z2522 57),Z3854⟩,⟨⟨(R Z593 u92 92),(R Z5831 u115 115),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u114 Z1755 114),Z2854,(R Z4396 u93 93)⟩,⟨⟨(R u65 Z847 65),Z6832,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1981 7),(R (R Z3259 u125 125) u128 128),(R Z4838 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4906 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z964,Z6893,Z964,Z964⟩,Z2024,Z3386⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5296 u86 86) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z7263 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2313,Z3670⟩,⟨⟨(R u65 Z431 65),(R Z5671 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1470 u30 30),Z2672,(R Z4002 u100 100)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6635,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R u44 Z1827 44),(R Z2904 u64 64),Z4624⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5052 u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z981 28),Z6925,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2077 u100 100),Z3471⟩,⟨⟨(R u7 Z316 7),(R Z5451 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1204 u32 32),Z7506,(R Z1204 u32 32),(R Z1204 u32 32)⟩,(R u43 Z2413 43),Z3739⟩,⟨⟨Z514,(R Z5706 u100 100),Z514,Z514⟩,Z1598,Z2741,(R Z4136 u93 93)⟩,⟨⟨(R u71 Z742 71),Z6753,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1894,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4707 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5135 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1019 u116 116),(R Z7020 u116 116),(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2171,Z3546⟩,⟨⟨(R u71 Z333 71),(R Z5489 u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z7621 u116 116),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u44 Z2461 44),Z3818⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R (R Z5781 u115 115) u124 124),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,(R u65 Z1700 65),(R u62 Z2787 62),(R Z4244 u86 86)⟩,⟨⟨(R u96 Z801 96),Z6807,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1937,(R u62 (R u57 Z3130 57) 62),Z4758⟩⟩,⟨⟨⟨Z164,(R (R (R Z5233 u86 86) u93 93) u124 124),Z164,Z164⟩,⟨Z1082,Z7155,Z1082,Z1082⟩,(R u44 (R u43 Z2247 43) 44),Z3606⟩,⟨⟨(R u71 Z367 71),(R (R Z5564 u93 93) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1388 u92 92),(R Z7825 u116 116),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u121 Z2550 121),Z3873⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z5835 u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,(R u43 Z1773 43),Z2865,(R Z4472 u100 100)⟩,⟨⟨(R u65 Z854 65),Z6858,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1990 7),Z3317,(R Z4845 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4954 u78 78) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z969 u115 115),Z6898,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2044,Z3415⟩,⟨⟨Z268,(R (R Z5310 u86 86) u124 124),Z268,Z268⟩,⟨(R u71 Z1163 71),Z7295,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2320 u46 46),Z3689⟩,⟨⟨(R u26 Z456 26),(R (R Z5688 u100 100) u115 115),(R u26 Z456 26),(R u26 Z456 26)⟩,Z1566,Z2684,(R Z4044 u124 124)⟩,⟨⟨(R u7 Z713 7),Z6717,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1831,(R (R Z2927 u116 116) u118 118),(R Z4654 u115 115)⟩⟩,⟨⟨⟨Z35,(R (R Z5071 u86 86) u124 124),Z35,Z35⟩,⟨(R u28 Z985 28),Z6947,(R u28 Z985 28),(R u28 Z985 28)⟩,(R Z2082 u100 100),Z3501⟩,⟨⟨(R u71 Z320 71),Z5457,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1215,Z7516,Z1215,Z1215⟩,Z2435,Z3786⟩,⟨⟨Z540,Z5728,Z540,Z540⟩,(R u96 Z1640 96),Z2758,(R Z4172 u115 115)⟩,⟨⟨(R u71 Z749 71),Z6768,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1903,(R u57 (R u43 Z3021 43) 57),(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5167 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1024,Z7055,Z1024,Z1024⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3551⟩,⟨⟨(R u7 Z339 7),(R (R Z5501 u115 115) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),Z7642,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3826⟩,⟨⟨(R u44 (R u28 Z562 28) 44),Z5785,(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,Z1706,Z2827,Z4340⟩,⟨⟨(R Z806 u78 78),Z6817,(R Z806 u78 78),(R Z806 u78 78)⟩,Z1951,Z3231,(R (R Z4782 u86 86) u124 124)⟩⟩,⟨⟨⟨Z188,(R (R (R Z5253 u86 86) u100 100) u115 115),Z188,Z188⟩,⟨(R Z1100 u30 30),Z7179,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u44 (R u43 Z2251 43) 44),Z3613⟩,⟨⟨Z386,(R Z5583 u93 93),Z386,Z386⟩,(R Z1392 u92 92),(R (R (R u114 Z2610 114) u116 116) u122 122),Z3877⟩,⟨⟨Z625,(R Z5848 u124 124),Z625,Z625⟩,(R (R Z1814 u100 100) u115 115),(R Z2874 u115 115),(R Z4487 u100 100)⟩,⟨⟨(R u114 Z894 114),(R Z6872 u116 116),(R u114 Z894 114),(R u114 Z894 114)⟩,(R u7 Z1996 7),Z3323,Z4864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4977 u78 78) u93 93) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z6904,Z973,Z973⟩,Z2055,Z3428⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5427 u93 93),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1171 71),(R Z7381 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2344 u110 110) u125 125),Z3710⟩,⟨⟨Z470,(R (R Z5698 u100 100) u115 115),Z470,Z470⟩,(R Z1578 u32 32),(R Z2690 u50 50),(R Z4084 u78 78)⟩,⟨⟨(R u7 Z720 7),Z6731,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u44 Z1835 44),(R u57 Z2946 57),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5094,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z6973,Z989,Z989⟩,(R u57 (R u43 Z2095 43) 57),Z3519⟩,⟨⟨(R u71 Z325 71),Z5469,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1227,(R Z7576 u116 116),Z1227,Z1227⟩,(R Z2448 u107 107),Z3799⟩,⟨⟨Z546,(R (R Z5745 u115 115) u124 124),Z546,Z546⟩,(R u1 Z1663 1),(R (R Z2767 u118 118) u125 125),Z4180⟩,⟨⟨Z769,Z6793,Z769,Z769⟩,Z1919,(R u57 (R u43 Z3032 43) 57),(R (R Z4739 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5176 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z7067,Z1046,Z1046⟩,(R u43 Z2200 43),Z3581⟩,⟨⟨(R u7 Z343 7),(R (R Z5522 u93 93) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,Z7681,Z1358,Z1358⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3833⟩,⟨⟨Z573,(R Z5818 u115 115),Z573,Z573⟩,(R Z1736 u50 50),Z2848,(R Z4362 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6823,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1974 u110 110) u118 118),Z3254,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z5261 u86 86),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u7 Z1132 7),Z7206,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u44 Z2256 44),Z3642⟩,⟨⟨(R u1 Z398 1),(R Z5656 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 (R u26 Z1408 26) 28),Z2620,Z3881⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5864 u115 115) u124 124),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,Z1819,Z2878,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z938,Z6884,Z938,Z938⟩,(R u71 Z2012 71),Z3353,(R Z4878 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4899 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z944,Z6889,Z944,Z944⟩,(R u71 Z2021 71),Z3382⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5275 u86 86) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z7241,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2268 44),Z3661⟩,⟨⟨(R u65 Z427 65),(R Z5668 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1461,Z2634,Z3978⟩,⟨⟨Z663,(R Z5872 u124 124),Z663,Z663⟩,Z1824,(R Z2899 u64 64),Z4564⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5034 u78 78) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z978 28),(R Z6915 u116 116),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2071,Z3458⟩,⟨⟨(R u7 Z306 7),(R Z5447 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z7498,Z1182,Z1182⟩,(R u43 Z2402 43),Z3735⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5703 u100 100) u124 124),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,(R u96 Z1588 96),Z2735,(R Z4112 u78 78)⟩,⟨⟨(R u71 Z736 71),Z6748,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1873,(R u121 Z2961 121),(R Z4699 u115 115)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5128 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1008,Z7009,Z1008,Z1008⟩,(R Z2131 u107 107),Z3531⟩,⟨⟨(R u71 Z330 71),Z5485,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z7599,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2453 u107 107),Z3806⟩,⟨⟨(R u44 Z553 44),(R Z5772 u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,(R u65 Z1694 65),(R u62 Z2780 62),(R (R Z4208 u86 86) u100 100)⟩,⟨⟨(R u96 Z790 96),Z6803,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1925,(R u44 (R u28 Z3091 28) 44),(R Z4751 u86 86)⟩⟩,⟨⟨⟨Z156,(R (R Z5210 u86 86) u100 100),Z156,Z156⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z7105 u116 116),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R u44 (R u43 Z2244 43) 44),Z3594⟩,⟨⟨(R u71 Z364 71),(R (R Z5540 u93 93) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1385,(R Z7801 u116 116),Z1385,Z1385⟩,(R u121 (R u114 Z2538 114) 121),Z3861⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5832,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u114 Z1757 114),Z2855,(R (R Z4403 u93 93) u115 115)⟩,⟨⟨(R u65 Z849 65),Z6833,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1984 7),(R (R Z3260 u125 125) u128 128),(R Z4839 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4907 u78 78) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u115 115),Z6894,(R Z966 u115 115),(R Z966 u115 115)⟩,Z2030,Z3388⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5305 u86 86) u115 115) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),Z7273,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2316 u46 46),Z3671⟩,⟨⟨Z440,(R Z5680 u100 100),Z440,Z440⟩,(R Z1471 u30 30),Z2673,(R Z4004 u100 100)⟩,⟨⟨Z705,Z6713,Z705,Z705⟩,Z1828,Z2914,(R Z4631 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5054 u78 78) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z6933,Z982,Z982⟩,(R Z2078 u100 100),Z3472⟩,⟨⟨(R u7 Z317 7),(R (R Z5452 u100 100) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,Z7507,Z1205,Z1205⟩,Z2429,Z3741⟩,⟨⟨Z520,(R (R Z5707 u100 100) u124 124),Z520,Z520⟩,(R Z1605 u93 93),Z2743,(R Z4144 u100 100)⟩,⟨⟨(R u71 Z745 71),Z6764,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1897,Z3018,Z4712⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5136 u100 100) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z7036 u116 116),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3547⟩,⟨⟨Z334,Z5490,Z334,Z334⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z7630 u116 116),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,Z2463,Z3823⟩,⟨⟨Z557,(R Z5782 u115 115),Z557,Z557⟩,(R u65 Z1701 65),(R u62 Z2792 62),(R (R Z4248 u86 86) u124 124)⟩,⟨⟨Z802,Z6812,Z802,Z802⟩,(R Z1948 u46 46),(R u62 (R u57 Z3131 57) 62),(R Z4766 u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z5247 u86 86) u100 100),Z165,Z165⟩,⟨Z1083,Z7158,Z1083,Z1083⟩,(R u44 (R u43 Z2248 43) 44),Z3609⟩,⟨⟨(R u71 Z368 71),(R Z5565 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1389 u92 92),Z7831,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 Z2551 121),Z3874⟩,⟨⟨Z599,Z5836,Z599,Z599⟩,(R u43 Z1779 43),Z2866,(R Z4484 u100 100)⟩,⟨⟨(R u65 Z856 65),(R Z6861 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1992 7),Z3318,(R Z4846 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4963 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R Z6899 u116 116),Z970,Z970⟩,Z2047,Z3422⟩,⟨⟨Z269,(R (R Z5312 u86 86) u124 124),Z269,Z269⟩,⟨(R u71 Z1165 71),Z7300,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2334,Z3691⟩,⟨⟨(R u26 Z457 26),(R Z5690 u100 100),(R u26 Z457 26),(R u26 Z457 26)⟩,(R Z1574 u32 32),Z2685,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R u7 Z714 7),Z6719,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u44 Z1832 44),(R (R Z2928 u118 118) u128 128),Z4662⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5088 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,Z6952,Z986,Z986⟩,Z2083,Z3503⟩,⟨⟨(R u71 Z321 71),Z5461,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 Z1217 96),Z7519,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2437,Z3789⟩,⟨⟨(R Z541 u107 107),(R Z5730 u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u96 (R u94 Z1646 94) 96),Z2761,Z4176⟩,⟨⟨(R u71 Z751 71),Z6770,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1905,(R u57 Z3029 57),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5170 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,Z7056,Z1027,Z1027⟩,(R u44 (R u43 Z2194 43) 44),Z3563⟩,⟨⟨(R u7 Z340 7),Z5503,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),Z7659,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3827⟩,⟨⟨(R u28 Z563 28),(R Z5786 u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1712,Z2830,Z4342⟩,⟨⟨Z811,Z6818,Z811,Z811⟩,Z1963,(R Z3232 u64 64),(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5254 u86 86) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1101 u30 30),Z7202,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u44 (R u43 Z2252 43) 44),Z3620⟩,⟨⟨Z387,(R (R Z5584 u93 93) u124 124),Z387,Z387⟩,(R u28 (R u26 Z1396 26) 28),(R (R (R u114 Z2611 114) u118 118) u122 122),Z3878⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5850 u124 124),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),Z2875,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u114 Z906 114),(R Z6876 u116 116),(R u114 Z906 114),(R u114 Z906 114)⟩,(R u7 Z1997 7),Z3326,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z6905,Z974,Z974⟩,Z2058,Z3443⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5429 u93 93) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1172 71),Z7387,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2345 u110 110) u125 125),Z3719⟩,⟨⟨Z481,(R (R Z5699 u100 100) u115 115),Z481,Z481⟩,Z1579,Z2691,(R Z4092 u78 78)⟩,⟨⟨(R u7 Z722 7),Z6732,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u44 Z1836 44),(R (R u57 Z2948 57) u58 58),(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5095,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z990 28),Z6976,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u121 Z2115 121),Z3521⟩,⟨⟨(R u71 Z326 71),Z5470,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1228 96),Z7577,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2449 u107 107),Z3800⟩,⟨⟨Z547,Z5747,Z547,Z547⟩,(R u1 Z1666 1),(R (R Z2769 u118 118) u125 125),(R Z4182 u124 124)⟩,⟨⟨(R Z779 u32 32),Z6794,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1920,(R u57 Z3033 57),(R Z4740 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5185 u115 115) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z7069,Z1049,Z1049⟩,(R u43 Z2206 43),Z3583⟩,⟨⟨(R u7 Z344 7),(R (R Z5524 u93 93) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1359,Z7715,Z1359,Z1359⟩,Z2507,Z3835⟩,⟨⟨Z574,Z5820,Z574,Z574⟩,Z1743,Z2850,(R Z4364 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6826,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1975 u110 110) u118 118),Z3255,Z4812⟩⟩,⟨⟨⟨Z194,(R Z5264 u86 86),Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z7213 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u44 Z2258 44),Z3645⟩,⟨⟨(R u65 Z415 65),(R (R Z5658 u100 100) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 (R u26 Z1409 26) 28),Z2623,Z3882⟩,⟨⟨(R Z651 u93 93),(R (R Z5866 u115 115) u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u44 Z1820 44),Z2884,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨Z940,Z6885,Z940,Z940⟩,(R u71 Z2013 71),Z3355,Z4880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4901 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z6890,Z945,Z945⟩,(R u71 Z2022 71),Z3384⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5290 u86 86) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z7258,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2295,Z3663⟩,⟨⟨(R u65 Z428 65),(R Z5669 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1464,Z2635,Z3980⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6031,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1825,(R Z2900 u64 64),(R Z4571 u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5040 u78 78) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z979 28),Z6919,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2072,Z3469⟩,⟨⟨(R u7 Z314 7),(R (R Z5449 u100 100) u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,(R Z7499 u116 116),Z1195,Z1195⟩,(R u43 Z2407 43),Z3737⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5704 u100 100),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,(R u96 Z1589 96),Z2738,(R (R Z4116 u78 78) u124 124)⟩,⟨⟨(R u71 Z739 71),Z6749,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1876,(R u121 Z2962 121),(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5131 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u92 92),Z7017,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2136,Z3534⟩,⟨⟨(R u71 Z331 71),(R Z5486 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z7604,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2454,Z3808⟩,⟨⟨(R u28 Z554 28),(R Z5779 u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u65 Z1695 65),(R u62 Z2781 62),(R (R Z4235 u86 86) u115 115)⟩,⟨⟨Z791,(R Z6804 u116 116),Z791,Z791⟩,Z1928,(R u62 (R u57 Z3125 57) 62),Z4753⟩⟩,⟨⟨⟨Z162,(R Z5219 u86 86),Z162,Z162⟩,⟨Z1077,Z7111,Z1077,Z1077⟩,(R u44 (R u43 Z2245 43) 44),Z3595⟩,⟨⟨(R u71 Z365 71),(R (R Z5549 u93 93) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1386,(R Z7810 u116 116),Z1386,Z1386⟩,(R u121 (R u114 Z2541 114) 121),Z3866⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z5833 u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u114 Z1758 114),Z2859,(R Z4408 u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z6837 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1986 7),(R (R Z3261 u125 125) u128 128),(R Z4841 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4919 u78 78) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u115 115),Z6895,(R Z967 u115 115),(R Z967 u115 115)⟩,Z2041,Z3390⟩,⟨⟨Z247,(R Z5307 u86 86),Z247,Z247⟩,⟨(R u71 Z1158 71),(R Z7276 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2318 u46 46),Z3675⟩,⟨⟨(R u26 Z446 26),(R (R Z5685 u100 100) u124 124),(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1472 u30 30),Z2675,Z4010⟩,⟨⟨(R u7 Z707 7),Z6715,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u44 Z1829 44),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5056 u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,Z6934,Z983,Z983⟩,(R Z2079 u100 100),Z3498⟩,⟨⟨(R u71 Z318 71),(R Z5453 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u32 32),Z7511,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2430,Z3756⟩,⟨⟨Z522,Z5713,Z522,Z522⟩,(R u96 (R u94 Z1634 94) 96),Z2744,Z4162⟩,⟨⟨(R u71 Z746 71),Z6765,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1899,(R u57 Z3019 57),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5146 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z7038,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3548⟩,⟨⟨(R u7 Z336 7),Z5491,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z7632 u116 116),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,(R u44 Z2472 44),Z3824⟩,⟨⟨(R u28 Z558 28),Z5783,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u65 Z1703 65),Z2825,(R Z4316 u93 93)⟩,⟨⟨(R u96 Z803 96),Z6815,(R u96 Z803 96),(R u96 Z803 96)⟩,(R Z1949 u46 46),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z4767⟩⟩,⟨⟨⟨Z166,(R (R Z5248 u86 86) u100 100),Z166,Z166⟩,⟨Z1088,(R Z7172 u116 116),Z1088,Z1088⟩,(R u44 (R u43 Z2249 43) 44),Z3610⟩,⟨⟨(R u71 Z369 71),(R (R Z5570 u93 93) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1390 u92 92),(R Z7832 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z3875⟩,⟨⟨Z609,(R Z5837 u124 124),Z609,Z609⟩,Z1788,(R Z2872 u115 115),(R Z4485 u100 100)⟩,⟨⟨Z864,Z6864,Z864,Z864⟩,(R u7 Z1993 7),Z3321,(R (R Z4847 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4964 u78 78) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z6900,Z971,Z971⟩,Z2052,Z3425⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5419 u93 93) u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1167 71),Z7325,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2336,Z3694⟩,⟨⟨(R u26 Z459 26),(R (R Z5691 u100 100) u124 124),(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1576 u32 32),(R Z2687 u50 50),(R Z4064 u78 78)⟩,⟨⟨(R u7 Z716 7),Z6720,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u44 Z1833 44),(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4665 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5090 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z987 28),Z6953,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u57 (R u43 Z2086 43) 57),Z3505⟩,⟨⟨(R u71 Z322 71),(R Z5462 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1225 96),(R Z7520 u116 116),(R u96 Z1225 96),(R u96 Z1225 96)⟩,Z2441,Z3793⟩,⟨⟨(R Z544 u107 107),Z5734,(R Z544 u107 107),(R Z544 u107 107)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2764,Z4177⟩,⟨⟨Z754,Z6772,Z754,Z754⟩,Z1911,(R u57 (R u43 Z3030 43) 57),(R (R Z4734 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5173 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z7061,Z1032,Z1032⟩,(R u44 (R u43 Z2196 43) 44),Z3566⟩,⟨⟨(R u7 Z341 7),(R Z5504 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1349 28),Z7670,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2504 u110 110) u128 128),Z3829⟩,⟨⟨(R u44 Z564 44),Z5787,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1723,Z2836,(R Z4351 u115 115)⟩,⟨⟨(R u1 Z814 1),Z6820,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1971 u110 110) u118 118),(R Z3233 u64 64),(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z5256 u86 86) u100 100) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1102 u30 30),Z7203,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u44 Z2253 44),Z3633⟩,⟨⟨(R u1 Z389 1),(R (R Z5586 u93 93) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 (R u26 Z1397 26) 28),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z3879⟩,⟨⟨(R Z647 u78 78),Z5851,(R Z647 u78 78),(R Z647 u78 78)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z2876 u115 115),(R (R Z4495 u100 100) u115 115)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z6881 u116 116),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,(R u71 Z2007 71),Z3335,(R Z4866 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5010 u78 78) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z975 28),Z6906,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2059,Z3446⟩,⟨⟨(R u7 Z302 7),(R Z5443 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),Z7489,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2346 u110 110) u125 125),Z3727⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5700 u100 100) u115 115) u124 124),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u96 Z1584 96),(R Z2692 u50 50),(R Z4096 u78 78)⟩,⟨⟨(R u7 Z723 7),Z6733,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1837,(R u121 Z2955 121),Z4670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5099,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z6977,Z997,Z997⟩,(R u121 Z2117 121),Z3524⟩,⟨⟨(R u71 Z327 71),(R Z5471 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u86 86),Z7581,(R Z1231 u86 86),(R Z1231 u86 86)⟩,(R Z2450 u107 107),Z3801⟩,⟨⟨(R u28 Z549 28),(R Z5748 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,(R u1 Z1672 1),(R (R Z2770 u118 118) u125 125),(R Z4184 u124 124)⟩,⟨⟨(R Z782 u32 32),Z6795,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1922,(R u57 (R u43 Z3034 43) 57),(R Z4743 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5188 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1070 u86 86) u93 93),Z7070,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u43 Z2207 43),Z3585⟩,⟨⟨(R u71 Z361 71),(R (R Z5525 u93 93) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,(R Z7732 u116 116),Z1378,Z1378⟩,(R u57 Z2518 57),Z3837⟩,⟨⟨Z577,(R Z5821 u124 124),Z577,Z577⟩,(R u114 Z1744 114),Z2851,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z6827 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1976 u110 110) u118 118),Z3257,(R (R Z4814 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5265 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z7221,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u44 Z2259 44),Z3647⟩,⟨⟨(R u65 Z418 65),(R Z5659 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 (R u26 Z1410 26) 28),Z2629,(R Z3966 u124 124)⟩,⟨⟨Z653,(R (R Z5868 u115 115) u124 124),Z653,Z653⟩,Z1821,Z2885,(R Z4535 u115 115)⟩,⟨⟨Z941,Z6886,Z941,Z941⟩,(R u71 Z2016 71),Z3357,(R Z4881 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21747 ok21747)
