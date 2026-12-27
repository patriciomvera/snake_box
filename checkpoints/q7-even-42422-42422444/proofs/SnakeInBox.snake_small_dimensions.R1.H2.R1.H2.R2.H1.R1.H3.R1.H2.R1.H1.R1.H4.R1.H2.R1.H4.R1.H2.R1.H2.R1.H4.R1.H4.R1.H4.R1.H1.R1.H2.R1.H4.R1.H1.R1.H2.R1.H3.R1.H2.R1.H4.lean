import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810733704162213916) (lf 57349) (lf 57349)) (node (lf 10805780625) (lf 9150395803058917769260) (lf 10805780625) (lf 10805780625)) (node (lf 16040714443) (lf 1130534359360454692) (lf 16040714443) (lf 16040714443)) (node (lf 7449960495) (lf 8781650066171335786528) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155211) (lf 1080976070084001868) (lf 1155211) (lf 1155211)) (node (lf 33538124898317) (lf 98963160776756) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441649815) (lf 7969669054559328321544) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477928) (lf 8781650096957661364312) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 14161191059) (lf 9150287705672744402968) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 8486511196778003169364) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 6051225687487578062860) (lf 14832804045) (lf 14832804045)) (lf 3522845)) (node (node (lf 84122774184073) (lf 8264916049926136627228) (lf 84122774184073) (lf 84122774184073)) (node (lf 15638143173) (lf 1130493675819008012) (lf 15638143173) (lf 15638143173)) (node (lf 61029808365639) (lf 7453367392674450538516) (lf 61029808365639) (lf 61029808365639)) (lf 3539297))) (node (node (node (lf 1138823) (lf 810742500255236140) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 8265096202707324796972) (lf 15235113123) (lf 15235113123)) (node (lf 15101206733) (lf 1130534359763107882) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074449) (lf 7674638259462424887334) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6346382602072256233604) (lf 117657073041494) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 963886874261880890) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 6272640657369000624136) (lf 53332287348761) (lf 53332287348761)) (lf 25636552798)) (node (node (lf 117110136283283) (lf 8486313005409049673752) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235326147) (lf 1008923971389489238) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 8191075021639542636556) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 50029725442067) (lf 85767947239452) (lf 50029725442067) (lf 50029725442067)) (node (lf 99739700883462732043010058) (lf 1130496974890811412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394310) (lf 8560054944608236683286) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 954862086377865268) (lf 1409392645) (lf 1409392645)) (node (lf 2617548809) (lf 1080958476085968940) (lf 2617548809) (lf 2617548809)) (node (lf 14295916739) (lf 1130534361642156102) (lf 14295916739) (lf 14295916739)) (node (lf 13651122103079349665842) (lf 8781541985277836836906) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695883) (lf 131950724382810) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 8265096220299510841420) (lf 1466531) (lf 1466531)) (node (lf 136903762043033) (lf 8560081958509419560968) (lf 136903762043033) (lf 136903762043033)) (lf 3416479)) (node (node (lf 7822230220957885309060) (lf 9150503878454858579992) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1745093) (lf 1035951066711900256) (lf 1745093) (lf 1745093)) (node (lf 123709890961569) (lf 8191327223218675843084) (lf 123709890961569) (lf 123709890961569)) (lf 3244363)) (node (node (lf 15944730714125) (lf 8265096193911231774748) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928820162629) (lf 1130531059885998102) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145191) (lf 6272613645666841002010) (lf 16175145191) (lf 16175145191)) (lf 3383707))) (node (node (node (lf 319495) (lf 116557561364538) (lf 319495) (lf 319495)) (node (lf 7046832137) (lf 8855355988668131672116) (lf 7046832137) (lf 7046832137)) (node (lf 990909030104334484) (lf 1130531064717836382) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991351) (lf 8781650085962545086532) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 1117019159478976523) (lf 11879456909) (lf 11879456909)) (node (lf 2023575) (lf 1008918473831350348) (lf 2023575) (lf 2023575)) (node (lf 12765570287955624935450) (lf 5903624713299868942348) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3211535)) (node (node (lf 48929945346069) (lf 1116976278525394968) (lf 48929945346069) (lf 48929945346069)) (node (lf 15503909063) (lf 1130493675550572552) (lf 15503909063) (lf 15503909063)) (node (lf 15638225093) (lf 8559982885914686996500) (lf 15638225093) (lf 15638225093)) (lf 3359063)) (node (node (lf 2214846487) (lf 8855446047466539712540) (lf 2214846487) (lf 2214846487)) (node (lf 5436465227) (lf 1130496975696117792) (lf 5436465227) (lf 5436465227)) (node (lf 7584194637) (lf 8191327230915257237530) (lf 7584194637) (lf 7584194637)) (lf 963853892201398296)))) (node (node (node (node (lf 548871) (lf 963856091224653852) (lf 548871) (lf 548871)) (node (lf 1008894837687255184) (lf 1035922479140782124) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8781650092566125297862) (lf 1130514568285077542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131957436235982) (lf 7969741127546529169444) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1155085) (lf 963886877818667092) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1008905279691817012) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976533143) (lf 6125039683181291503624) (lf 122609976533143) (lf 122609976533143)) (lf 892989)) (node (node (lf 14161240211) (lf 7822194189957278826520) (lf 14161240211) (lf 14161240211)) (node (lf 1450145) (lf 1035944469642133588) (lf 1450145) (lf 1450145)) (node (lf 1826911) (lf 7305604284502109274124) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 88520954912905) (lf 9150359765465805717532) (lf 88520954912905) (lf 88520954912905)) (node (lf 14564335753) (lf 1130512367516958732) (lf 14564335753) (lf 14564335753)) (node (lf 108203214782563847118798886) (lf 7674755343157132083220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851))) (node (node (node (lf 1204363) (lf 954857688331354156) (lf 1204363) (lf 1204363)) (node (lf 11611185315) (lf 8265105209906579554348) (lf 11611185315) (lf 11611185315)) (node (lf 123709085556881) (lf 1130517867491098672) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 8781442903887011250214) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7527046286980775231620) (lf 1035945571099918422) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719405) (lf 117653784674362) (lf 3288719405) (lf 3288719405)) (node (lf 66526426865689) (lf 7674593206973476683784) (lf 66526426865689) (lf 66526426865689)) (lf 2105593)) (node (node (lf 99516071190661) (lf 918817891968040984) (lf 99516071190661) (lf 99516071190661)) (node (lf 14161633475) (lf 9150621006130030886998) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 8560027917512914272268) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 85231410240267290920763402) (lf 1080949679992553500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 113813212455107) (lf 1130534358286712852) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266164902) (lf 8560181045397803286550) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 98965375369268) (lf 10000343173) (lf 10000343173)) (node (lf 7046832167) (lf 954862082686664756) (lf 7046832167) (lf 7046832167)) (node (lf 963886882651390098) (lf 1130531063375659082) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023603) (lf 8560262121186212380714) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 4094074901) (lf 9150539935839179931724) (lf 4094074901) (lf 4094074901)) (node (lf 16711885013) (lf 8191246156226359771144) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 8486457120597125791768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 117111747289221) (lf 1117015860944126048) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 7674521155976508391444) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490125)) (node (node (lf 85837127663780156267462668) (lf 9150539909450900865052) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912724082885) (lf 1130494776270176282) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040041) (lf 7674566195271317061658) (lf 2040041) (lf 2040041)) (lf 3506559))) (node (node (node (lf 1368199) (lf 126450682773515) (lf 1368199) (lf 1368199)) (node (lf 58827026571307) (lf 8265096207105371308084) (lf 58827026571307) (lf 58827026571307)) (node (lf 52232775720983) (lf 5460866824533992112136) (lf 52232775720983) (lf 52232775720983)) (node (lf 974935) (lf 8191327255104513048646) (lf 974935) (lf 974935))) (node (node (lf 14026940553) (lf 1117024658043895920) (lf 14026940553) (lf 14026940553)) (node (lf 991285) (lf 8855473095452583051340) (lf 991285) (lf 991285)) (node (lf 6241869909) (lf 6493920523659648335884) (lf 6241869909) (lf 6241869909)) (lf 3326223)) (node (node (lf 1677910025) (lf 9150593950447406153752) (lf 1677910025) (lf 1677910025)) (node (lf 14564253893) (lf 1130512367248523272) (lf 14564253893) (lf 14564253893)) (node (lf 15906709669) (lf 6272613642368306118676) (lf 15906709669) (lf 15906709669)) (lf 3359067)) (node (node (lf 6375596055) (lf 1080949679992946716) (lf 6375596055) (lf 6375596055)) (node (lf 5302214727) (lf 1130517866417356832) (lf 5302214727) (lf 5302214727)) (node (lf 16175177933) (lf 7453250305681208459296) (lf 16175177933) (lf 16175177933)) (lf 1008889888475185176)))) (node (node (node (node (lf 548883) (lf 1008892087766876188) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 7822338316140471222316) (lf 11208532131) (lf 11208532131)) (node (lf 12396716465226540220432) (lf 1130531060959739942) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856913457) (lf 8560054952304818077732) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000834017446539126980612) (lf 1035944471588290644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 8855473082258443518004) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076770979996205891734) (lf 8191075019440519381000) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056429)) (node (node (lf 46731190542357) (lf 8855211858086892765208) (lf 46731190542357) (lf 46731190542357)) (node (lf 17181311136) (lf 1117009263874359380) (lf 17181311136) (lf 17181311136)) (node (lf 6376087639) (lf 6051252709085342334988) (lf 6376087639) (lf 6376087639)) (lf 3408169)) (node (node (lf 720660063086346376) (lf 7896017197248293535772) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 972891882010476680) (lf 1130525561656688652) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407277777063) (lf 8781623037976501747732) (lf 131407277777063) (lf 131407277777063)) (lf 3285391))) (node (node (node (lf 1597587) (lf 1035922481624170540) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 94565114265644) (lf 12148056197) (lf 12148056197)) (node (lf 16174948497) (lf 1130534360165761072) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014896) (lf 8191327237512327004198) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 647185) (lf 117657073172566) (lf 647185) (lf 647185)) (node (lf 11879686289) (lf 123151745499194) (lf 11879686289) (lf 11879686289)) (node (lf 14564384981) (lf 8781397851398063046664) (lf 14564384981) (lf 14564384981)) (lf 3162371)) (node (node (lf 117108525670533) (lf 1008889885857628184) (lf 117108525670533) (lf 117108525670533)) (node (lf 1459208065340948484) (lf 1035951066443415642) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 12986944727638820388896) (lf 7969786150348663422988) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195205)) (node (node (lf 85772310036618) (lf 918820091930968092) (lf 85772310036618) (lf 85772310036618)) (node (lf 113263389532298) (lf 1130494776001740822) (lf 113263389532298) (lf 113263389532298)) (node (lf 7584161895) (lf 8560226081394077073430) (lf 7584161895) (lf 7584161895)) (lf 3375485))) (node (node (node (lf 11074117765) (lf 1035926877187244043) (lf 11074117765) (lf 11074117765)) (node (lf 401445) (lf 1035926877187293236) (lf 401445) (lf 401445)) (node (lf 102762974726248130400632852) (lf 1130525566220091472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 7674755358550294872112) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 1080987065200279648) (lf 2214731785) (lf 2214731785)) (node (lf 12148162708) (lf 8855401037858544992332) (lf 12148162708) (lf 12148162708)) (node (lf 15101272217) (lf 8191327221019652587528) (lf 15101272217) (lf 15101272217)) (lf 3260681)) (node (node (lf 10268893331) (lf 8265105198911463276568) (lf 10268893331) (lf 10268893331)) (node (lf 12027736546106338197510) (lf 9150666050922397696102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746396616225063072) (lf 6051225691885624573972) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3260753)) (node (node (lf 88521223348365) (lf 8855401011470265925660) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912724033677) (lf 1130512368456482842) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164705535475786) (lf 8191120065332397817882) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 702645114081869848))) (node (node (node (lf 10268778629) (lf 136348502523962) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267570048622602) (lf 9150539922645040398388) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232641372183) (lf 5682263782215928414216) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 8560226109981379395658) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638256168252833928) (lf 702645108646051864) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064487979) (lf 963886874530332756) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 7674512144379207122956) (lf 6510321741) (lf 6510321741)) (lf 3277079)) (node (node (lf 2214797333) (lf 1080947480969691160) (lf 2214797333) (lf 2214797333)) (node (lf 15638077639) (lf 1130525561388253192) (lf 15638077639) (lf 15638077639)) (node (lf 129757943185572) (lf 7674566191972782178324) (lf 129757943185572) (lf 129757943185572)) (lf 3490139)) (node (node (lf 10625473221738958618640) (lf 7527082324569524437036) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7449731143) (lf 1130534359092019232) (lf 7449731143) (lf 7449731143)) (node (lf 15906480301) (lf 7969885240535582031904) (lf 15906480301) (lf 15906480301)) (lf 83571944275992)))) (node (node (node (node (lf 1138821) (lf 85771235967004) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 8855355984270085161004) (lf 11476983971) (lf 11476983971)) (node (lf 14027448525) (lf 1130514568553513002) (lf 14027448525) (lf 14027448525)) (node (lf 13577312605488510992464) (lf 7305676356389798494246) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552868493) (lf 1080980468130512980) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 9150666023434607001652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 7674584199774221926408) (lf 53332287348821) (lf 53332287348821)) (lf 1941725)) (node (node (lf 99516071190675) (lf 7822230218754297856024) (lf 99516071190675) (lf 99516071190675)) (node (lf 5033746499) (lf 117654858448982) (lf 5033746499) (lf 5033746499)) (node (lf 15034212566) (lf 7305631306099873546252) (lf 15034212566) (lf 15034212566)) (lf 3457325)) (node (node (lf 972865490711134344) (lf 8855247889082935050268) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1044953874766004360) (lf 1130488178797658132) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 127008828350631) (lf 7969714098252183502870) (lf 127008828350631) (lf 127008828350631)) (lf 3482023))) (node (node (node (lf 872488965) (lf 98965106671668) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 9150593961442522431532) (lf 15503515811) (lf 15503515811)) (node (lf 5839167571) (lf 1130517868967493702) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 8781695105466144456742) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 123154631229530) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 131948912394298) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 8560054936911655288840) (lf 136904298930391) (lf 136904298930391)) (lf 3252619)) (node (node (lf 7822122132367603810436) (lf 918817892907712536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 13758931139) (lf 126450951569498) (lf 13758931139) (lf 13758931139)) (node (lf 123710025179297) (lf 8191264172823892541452) (lf 123710025179297) (lf 123710025179297)) (lf 3260743)) (node (node (lf 1286173) (lf 8855355975473992138780) (lf 1286173) (lf 1286173)) (node (lf 44535388921925) (lf 1130514567211335702) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145191) (lf 8560289131788860375062) (lf 16175145191) (lf 16175145191)) (lf 3473789))) (node (node (node (lf 13221798021) (lf 1080962875944468532) (lf 13221798021) (lf 13221798021)) (node (lf 860197) (lf 7822338320538517733428) (lf 860197) (lf 860197)) (node (lf 121510599237781) (lf 1130531064315183192) (lf 121510599237781) (lf 121510599237781)) (node (lf 991349) (lf 8191327243009885143088) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 126453166194790) (lf 5436088337) (lf 5436088337)) (node (lf 1466519) (lf 112157300310092) (lf 1466519) (lf 1466519)) (node (lf 51133398212635) (lf 8781650052977196253192) (lf 51133398212635) (lf 51133398212635)) (lf 3244301)) (node (node (lf 1253401) (lf 9150548914451132366872) (lf 1253401) (lf 1253401)) (node (lf 14430036163) (lf 1130484879457419272) (lf 14430036163) (lf 14430036163)) (node (lf 1859779) (lf 7305604288900155785236) (lf 1859779) (lf 1859779)) (lf 3424597)) (node (node (lf 990879889489084556) (lf 85769021243420) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8707854109071898132620) (lf 1130525562596212762) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8560181047596826542106) (lf 1941613) (lf 1941613)) (lf 83572212318232))) (node (node (node (lf 106507) (lf 1008918476045942860) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 963869283418030132) (lf 1417261) (lf 1417261)) (node (lf 119311441748119) (lf 8781316786604770230280) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147481) (lf 8191327260602071187536) (lf 8121147481) (lf 8121147481))) (node (node (lf 1812127763) (lf 702645110793535512) (lf 1812127763) (lf 1812127763)) (node (lf 1414163272302936090) (lf 8855401042256591503444) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241755165) (lf 8781316788803793485836) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 48930482233353) (lf 774704901707366428) (lf 48930482233353) (lf 48930482233353)) (node (lf 15637995657) (lf 1130484879725854732) (lf 15637995657) (lf 15637995657)) (node (lf 1892455) (lf 8781370836397368541204) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 123705863938201) (lf 8264952087519248678956) (lf 123705863938201) (lf 123705863938201)) (node (lf 14966989007) (lf 1130512369127571492) (lf 14966989007) (lf 14966989007)) (node (lf 7584211047) (lf 8191291205416773091360) (lf 7584211047) (lf 7584211047)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 90117) (lf 85771235573788) (lf 90117) (lf 90117)) (node (lf 123705863905425) (lf 918828887084318764) (lf 123705863905425) (lf 123705863905425)) (node (lf 14966972615) (lf 1130496976098770982) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058063) (lf 8781695102167609573408) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269899) (lf 1117004866834595916) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 1080962874132348980) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609976631495) (lf 8191029983444245594120) (lf 122609976631495) (lf 122609976631495)) (lf 140754200477912)) (node (node (lf 10403111059) (lf 6641602569237720039448) (lf 10403111059) (lf 10403111059)) (node (lf 4094074925) (lf 1008922871877861460) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 6125012663782550487052) (lf 14832803997) (lf 14832803997)) (lf 3178785)) (node (node (lf 119307280507029) (lf 8486276978811053899804) (lf 119307280507029) (lf 119307280507029)) (node (lf 14564237449) (lf 1130494775330652172) (lf 14564237449) (lf 14564237449)) (node (lf 56631493189671) (lf 7674728321559367811092) (lf 56631493189671) (lf 56631493189671)) (lf 3424615))) (node (node (node (lf 1204359) (lf 94567328596012) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 954857686116761644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16174948557) (lf 1130511270421233712) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074417) (lf 7969786164642314584102) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7526974222789667537028) (lf 1008923973335646294) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 1008922871206674490) (lf 7449468971) (lf 7449468971)) (node (lf 66526426882073) (lf 6494001586253917896712) (lf 66526426882073) (lf 66526426882073)) (lf 25636487262)) (node (node (lf 86321931657349) (lf 810731502924365848) (lf 86321931657349) (lf 86321931657349)) (node (lf 13624729795) (lf 8855446079352376918102) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 8560009903114404757516) (lf 53332690018385) (lf 53332690018385)) (lf 3277113)) (node (node (lf 50031738724379) (lf 1008892084880883740) (lf 50031738724379) (lf 50031738724379)) (node (lf 99740291179273090748661770) (lf 1130500273425743892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394278) (lf 7674638250666331865110) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 963869285364187188) (lf 4630618117) (lf 4630618117)) (node (lf 7046750245) (lf 1116987273641803820) (lf 7046750245) (lf 7046750245)) (node (lf 14295916691) (lf 1130517869235929162) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 8191264189316566958122) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 136348502523994) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 8486457149184428113996) (lf 1466515) (lf 1466515)) (node (lf 15101272277) (lf 8781442887394336833544) (lf 15101272277) (lf 15101272277)) (lf 3449251)) (node (node (lf 1237015) (lf 7896161310237346398232) (lf 1237015) (lf 1237015)) (node (lf 14295801989) (lf 8855473106447699329120) (lf 14295801989) (lf 14295801989)) (node (lf 123709890896033) (lf 8560262104693537964044) (lf 123709890896033) (lf 123709890896033)) (lf 3260747)) (node (node (lf 18143888187405) (lf 8486457122796149047324) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388872717) (lf 1130534358420930582) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016103) (lf 7231844337501482516506) (lf 16712016103) (lf 16712016103)) (lf 3408255))) (node (node (node (lf 581639) (lf 117656804573242) (lf 581639) (lf 581639)) (node (lf 860169) (lf 9150503893848021368884) (lf 860169) (lf 860169)) (node (lf 990910679573102740) (lf 1071978764957499486) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147495) (lf 8560199086184591867974) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 14026940557) (lf 14026940557)) (node (lf 16577257623) (lf 8855446073854818779212) (lf 16577257623) (lf 16577257623)) (node (lf 12765561280206010400794) (lf 6051198665889813790732) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244303)) (node (node (lf 18143619768329) (lf 8486511163792654336024) (lf 18143619768329) (lf 18143619768329)) (node (lf 118211393151171) (lf 1130494775062216712) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638225061) (lf 8781343814799604269076) (lf 15638225061) (lf 15638225061)) (lf 3424599)) (node (node (lf 6375612447) (lf 9150593952646429409308) (lf 6375612447) (lf 6375612447)) (node (lf 5436465223) (lf 1130500274231050272) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 8560262112390119358490) (lf 7584194605) (lf 7584194605)) (lf 963853892469833752)))) (node (node (node (node (lf 155659) (lf 85770967400476) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 94565114003500) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (node (lf 16040902862) (lf 8191102056431446442020) (lf 16040902862) (lf 16040902862))) (node (node (lf 42334217805837) (lf 116557561413716) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 8855446060660679245876) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571270) (lf 6493974564656153624584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 761917)) (node (node (lf 7748434236364146507923) (lf 7895981166252251250712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2105521) (lf 8855473099850629562452) (lf 2105521) (lf 2105521)) (node (lf 53332690034775) (lf 7453178237092054122508) (lf 53332690034775) (lf 53332690034775)) (lf 3227943)) (node (node (lf 119307817394325) (lf 810733698726395932) (lf 119307817394325) (lf 119307817394325)) (node (lf 15638077577) (lf 1130514566540247052) (lf 15638077577) (lf 15638077577)) (node (lf 131407277777123) (lf 8560199058696801173524) (lf 131407277777123) (lf 131407277777123)) (lf 3457387))) (node (node (node (lf 1335435) (lf 963864887586111532) (lf 1335435) (lf 1335435)) (node (lf 12148056227) (lf 9150548925446248644652) (lf 12148056227) (lf 12148056227)) (node (lf 132505178579089) (lf 1130522265537675312) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 8191246172719034187814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 139271) (lf 1035945568885194763) (lf 139271) (lf 139271)) (node (lf 7583703085) (lf 1008923970718318650) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769369) (lf 7969741112153366380552) (lf 66526963769369) (lf 66526963769369)) (lf 17248952545)) (node (node (lf 117108257235077) (lf 954846689523875864) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235375299) (lf 1080981565830152278) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 7453250294686092181516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 1116978477548388380) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 113263389532354) (lf 1130488178931875862) (lf 113263389532354) (lf 113263389532354)) (node (lf 9076870067985174806694) (lf 7674755344256643710998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 1008905281637974068) (lf 11074084997) (lf 11074084997)) (node (lf 319497) (lf 963869282075623476) (lf 319497) (lf 319497)) (node (lf 1744981) (lf 1130534361910591562) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 8781650071668893925418) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 1035951068926492768) (lf 2214731789) (lf 2214731789)) (node (lf 3557072917) (lf 963882476483821644) (lf 3557072917) (lf 3557072917)) (node (lf 14564368537) (lf 8560181037701221892104) (lf 14564368537) (lf 14564368537)) (lf 3178761)) (node (node (lf 10256777027746147745798) (lf 8855392002071987912728) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14295801989) (lf 9150666047623862812768) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005191840) (lf 7969669061156398088212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178833)) (node (node (lf 85837127663781805736230924) (lf 8265105201110486532124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 114912724082829) (lf 1130496975293464602) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712081641) (lf 7969714100451206758426) (lf 16712081641) (lf 16712081641)) (lf 117656804573195))) (node (node (node (lf 1630343) (lf 126453166161978) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 8486457135990288580660) (lf 58827831877675) (lf 58827831877675)) (node (lf 48934106488855) (lf 5682227753418909384712) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 8560262136579375169606) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 1117024658312331376) (lf 11879587985) (lf 11879587985)) (node (lf 8120606745) (lf 1080976068272013388) (lf 8120606745) (lf 8120606745)) (node (lf 6241869901) (lf 7231790286609372577804) (lf 6241869901) (lf 6241869901)) (lf 3162391)) (node (node (lf 48929945346057) (lf 1035911484293300248) (lf 48929945346057) (lf 48929945346057)) (node (lf 15637995717) (lf 1130514566271811592) (lf 15637995717) (lf 15637995717)) (node (lf 15637979301) (lf 7231844334202947633172) (lf 15637979301) (lf 15637979301)) (lf 3391835)) (node (node (lf 1318945) (lf 1116978477548781596) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 1130522264463933472) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 8560081971703559094304) (lf 16175177901) (lf 16175177901)) (lf 1008889888743620632)))) (node (node (node (node (lf 548899) (lf 1035913683047514123) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 8265060173910305767468) (lf 11476967587) (lf 11476967587)) (node (lf 101553901350691461298487312) (lf 1130534359494672422) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856716849) (lf 7969786163542802956324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017453136398098442) (lf 1035944469373550603) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693907620) (lf 9150620987438333214772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061472918) (lf 8560009900915381501960) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056413)) (node (node (lf 46732801155093) (lf 9150359763266782461976) (lf 46732801155093) (lf 46732801155093)) (node (lf 1597507) (lf 9150666041026793046100) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 6125039685380314759180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195179)) (node (node (lf 7969714099905612644488) (lf 810733700873879580) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1044949476048404616) (lf 1130531059214909452) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 135805324288167) (lf 8781650059574266019860) (lf 135805324288167) (lf 135805324288167)) (lf 3375473))) (node (node (node (lf 1597603) (lf 94567328989228) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 1080958476085837868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 132506252353681) (lf 1130525565414785092) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107209818288) (lf 8781623047872106397734) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 385035) (lf 1080981567373705302) (lf 385035) (lf 385035)) (node (lf 16174686381) (lf 1117015860944044090) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043093) (lf 6494019600652427411464) (lf 136903762043093) (lf 136903762043093)) (lf 3187075)) (node (node (lf 117110136348821) (lf 1080947480969297944) (lf 117110136348821) (lf 117110136348821)) (node (lf 13758931139) (lf 123152416637018) (lf 13758931139) (lf 13758931139)) (node (lf 123710025212113) (lf 8560081960708442816524) (lf 123710025212113) (lf 123710025212113)) (lf 3162439)) (node (node (lf 10470252682) (lf 8265060165114212745244) (lf 10470252682) (lf 10470252682)) (node (lf 112163810721930) (lf 1130496975025029142) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121032807) (lf 8191327228716233981974) (lf 8121032807) (lf 8121032807)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 1035926879670681652) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 98963160514612) (lf 3288637449) (lf 3288637449)) (node (lf 102762974726246480931749908) (lf 1130531063778312272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 8560199074089963962416) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 99517749035156) (lf 9150548943038434689100) (lf 99517749035156) (lf 99517749035156)) (node (lf 136904298930329) (lf 8560262102494514708488) (lf 136904298930329) (lf 136904298930329)) (lf 3326217)) (node (node (lf 14429659287) (lf 8486466127796380549144) (lf 14429659287) (lf 14429659287)) (node (lf 12027736550504854511622) (lf 1117024657037197418) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1859683) (lf 6125012668180596998164) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 121506840682645) (lf 9150548916650155622428) (lf 121506840682645) (lf 121506840682645)) (node (lf 8707854109071898132676) (lf 1130514567479771162) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13355938164705535475754) (lf 8560054946807259938842) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 774702708119928856))) (node (node (node (lf 10268844169) (lf 136348770959418) (lf 10268844169) (lf 10268844169)) (node (lf 11544125578) (lf 963869282344288308) (lf 11544125578) (lf 11544125578)) (node (lf 103367511432038939215151174) (lf 5903624711100845686792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023655) (lf 8191327257303536304202) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 7526974227183351070744) (lf 1204243) (lf 1204243)) (node (lf 33539064422427) (lf 8265105231896812109908) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321693) (lf 7969660049559096819724) (lf 6510321693) (lf 6510321693)) (lf 3326231)) (node (node (lf 1677893641) (lf 1116976278525526040) (lf 1677893641) (lf 1677893641)) (node (lf 14027382921) (lf 1130531058946473992) (lf 14027382921) (lf 14027382921)) (node (lf 127558517031076) (lf 7969714097152671875092) (lf 127558517031076) (lf 127558517031076)) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 7822230229749414133804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449862223) (lf 1130494776941264932) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8191246169420499304480) (lf 1957999) (lf 1957999)) (lf 83572212711448)))) (node (node (node (node (lf 1204357) (lf 1080949681804935196) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 9150503889449974857772) (lf 12013854883) (lf 12013854883)) (node (lf 15101206735) (lf 1130517867088445482) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488510992432) (lf 8560054953404329705510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95118293049477) (lf 1117009264881107028) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 1035940071326974010) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 7969732104954111623176) (lf 66526426882133) (lf 66526426882133)) (lf 140754267504860)) (node (node (lf 117108257235091) (lf 7896017195049270280216) (lf 117108257235091) (lf 117108257235091)) (node (lf 13356277955) (lf 1080981565830021206) (lf 13356277955) (lf 13356277955)) (node (lf 15034212558) (lf 7453205258689818394636) (lf 15034212558) (lf 15034212558)) (lf 3522861)) (node (node (lf 972865490711117960) (lf 9150395794262824747036) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1663051) (lf 1130491477332590612) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 8191075027137100775446) (lf 135805726941351) (lf 135805726941351)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 98965375107124) (lf 1409359877) (lf 1409359877)) (node (lf 126455045701766) (lf 1035922479409578028) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 1130522267014070342) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 7969786166841337839658) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 126450683035659) (lf 1187979) (lf 1187979)) (node (lf 1482931) (lf 1117024657037197370) (lf 1482931) (lf 1482931)) (node (lf 123709622509721) (lf 7453277314084833198088) (lf 123709622509721) (lf 123709622509721)) (lf 3285391)) (node (node (lf 7822230220957885309074) (lf 8486421091800106762264) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 14295802051) (lf 1080990361923141722) (lf 14295802051) (lf 14295802051)) (node (lf 141302345490641) (lf 8560199054298754662412) (lf 141302345490641) (lf 141302345490641)) (lf 3293511)) (node (node (lf 18143888236565) (lf 9150503880653881835548) (lf 18143888236565) (lf 18143888236565)) (node (lf 51132727140427) (lf 1130517865746268182) (lf 51132727140427) (lf 51132727140427)) (node (lf 16712016103) (lf 8781650060673777647638) (lf 16712016103) (lf 16712016103)) (lf 3506557))) (node (node (node (lf 7231862348606289805445) (lf 1116991672695062580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046733833) (lf 918833286070501428) (lf 7046733833) (lf 7046733833)) (node (lf 990910679573217476) (lf 1071975466422616152) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 8560262124484747264048) (lf 958549) (lf 958549))) (node (node (lf 5436219409) (lf 1080990361923141643) (lf 5436219409) (lf 5436219409)) (node (lf 12013854871) (lf 1080976068271882316) (lf 12013854871) (lf 12013854871)) (node (lf 52232909840411) (lf 8781695088973470040072) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 18143619768341) (lf 1008889885857890328) (lf 18143619768341) (lf 18143619768341)) (node (lf 15503777987) (lf 1130485978969063432) (lf 15503777987) (lf 15503777987)) (node (lf 1859747) (lf 7453178241490100633620) (lf 1859747) (lf 1859747)) (lf 3473749)) (node (node (lf 990878240020267148) (lf 1080949679992815644) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8707854107422429315212) (lf 1130531060154433562) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194667) (lf 8191264180520473935898) (lf 7584194667) (lf 7584194667)) (lf 918817896196046872))) (node (node (node (lf 221195) (lf 1035940071326973963) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 8855401024664405458996) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881991) (lf 5903633718300100444168) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121032793) (lf 8560262142076933308496) (lf 8121032793) (lf 8121032793))) (node (node (lf 10134659219) (lf 8486204919017992585240) (lf 10134659219) (lf 10134659219)) (node (lf 11584825526706189451290) (lf 9150548947436481200212) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305045) (lf 7674521151578461880332) (lf 15101305045) (lf 15101305045)) (lf 3391773)) (node (node (lf 5972959257) (lf 7527046286976412385308) (lf 5972959257) (lf 5972959257)) (node (lf 14564335813) (lf 1130485979237498892) (lf 14564335813) (lf 14564335813)) (node (lf 61029942616135) (lf 8781388850795878055956) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 10805813393) (lf 8486313016404165951532) (lf 10805813393) (lf 10805813393)) (node (lf 16040730831) (lf 1130514568150859812) (lf 16040730831) (lf 16040730831)) (node (lf 7584210991) (lf 8560226086891635212320) (lf 7584210991) (lf 7584210991)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 155653) (lf 918820095219302428) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 954857684640153644) (lf 15100813465) (lf 15100813465)) (node (lf 16040714439) (lf 1130500274633703462) (lf 16040714439) (lf 16040714439)) (node (lf 16108085478) (lf 6494001601647080685604) (lf 16108085478) (lf 16108085478))) (node (node (lf 1400971) (lf 1117004867103031372) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307651620) (lf 1116991671688183860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609976631447) (lf 8559964864919107715080) (lf 122609976631447) (lf 122609976631447)) (lf 140754200363224)) (node (node (lf 14161207443) (lf 774702702684110872) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 8855446078252865290324) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 6272586616372495335436) (lf 14832738461) (lf 14832738461)) (lf 3211553)) (node (node (lf 88520954929289) (lf 774704904928591900) (lf 88520954929289) (lf 88520954929289)) (node (lf 15637979273) (lf 1130496974353940492) (lf 15637979273) (lf 15637979273)) (node (lf 61029808136231) (lf 8191246162823429537812) (lf 61029808136231) (lf 61029808136231)) (lf 3260777))) (node (node (node (lf 1335431) (lf 918828891043889196) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 14027432081) (lf 1130512369932877872) (lf 14027432081) (lf 14027432081)) (node (lf 141303419363505) (lf 8191147093527231856678) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7527046280383705464964) (lf 1008923970718318603) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1080980466318344250) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 7305658325498614562824) (lf 66526963769429) (lf 66526963769429)) (lf 17249018097)) (node (node (lf 99516339658901) (lf 8855247886883911794712) (lf 99516339658901) (lf 99516339658901)) (node (lf 14161600707) (lf 9150593984532266614870) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 6272631652368769122316) (lf 53332690018337) (lf 53332690018337)) (lf 3359035)) (node (node (lf 50031738740763) (lf 1035913683047759900) (lf 50031738740763) (lf 50031738740763)) (node (lf 99740291233317385855918090) (lf 1130525562193559572) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8781695141208057757862) (lf 8560081966206000955414) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 963869285632622644) (lf 4630683653) (lf 4630683653)) (node (lf 401447) (lf 9150666019036560490540) (lf 401447) (lf 401447)) (node (lf 14430134467) (lf 1130522267282505802) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 8560226092389193351210) (lf 2023651) (lf 2023651))) (node (node (lf 113259362467974) (lf 136348770959450) (lf 113259362467974) (lf 113259362467974)) (node (lf 1482805) (lf 954875278302806092) (lf 1482805) (lf 1482805)) (node (lf 136904298930389) (lf 7674737322161552801800) (lf 136904298930389) (lf 136904298930389)) (lf 3482023)) (node (node (lf 47830836387863) (lf 954846689926742040) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613957) (lf 9150621011627589025888) (lf 1613957) (lf 1613957)) (node (lf 141302345375905) (lf 8781650055176219508748) (lf 141302345375905) (lf 141302345375905)) (lf 3342667)) (node (node (lf 85837127663781805736280084) (lf 954848890023739420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100344827939109294114947084) (lf 1130491477735243802) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081641) (lf 7305631313796454940698) (lf 16712081641) (lf 16712081641)) (lf 3441023))) (node (node (node (lf 1122439) (lf 9328869434) (lf 1122439) (lf 1122439)) (node (lf 10920940892388130586632) (lf 7896161325630509187124) (lf 10920940892388130586632) (lf 10920940892388130586632)) (node (lf 1761367) (lf 1130534363252768862) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8191291226307494019142) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 131950724382826) (lf 10805715081) (lf 10805715081)) (node (lf 135251876954262) (lf 9150593979034708475980) (lf 135251876954262) (lf 135251876954262)) (node (lf 1810525) (lf 6124985642184786214924) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 2214797335) (lf 1008889886529028120) (lf 2214797335) (lf 2214797335)) (node (lf 8486466157489704943750) (lf 1130496974085505032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15235326117) (lf 6051252713483388846100) (lf 15235326117) (lf 15235326117)) (lf 3490135)) (node (node (lf 2080595991) (lf 1035913683316555804) (lf 2080595991) (lf 2080595991)) (node (lf 6376005711) (lf 1130512368859136032) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 8781650062872800903194) (lf 7315497005) (lf 7315497005)) (lf 83571944144920)))) (node (node (node (node (lf 286731) (lf 85771235835932) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 1080958476085575724) (lf 2885984291) (lf 2885984291)) (node (lf 62128917192781) (lf 1130522264866586662) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 1008922873824018516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9150593965840568942644) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191327264458147414166) (lf 7674566185375712411656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1711431637323710524)) (node (node (lf 1220629) (lf 8264916047727113371672) (lf 1220629) (lf 1220629)) (node (lf 2105505) (lf 9150621005030519259220) (lf 2105505) (lf 2105505)) (node (lf 6510338139) (lf 7674539165976971395084) (lf 6510338139) (lf 6510338139)) (lf 3260711)) (node (node (lf 119307280490633) (lf 7527082315773431414812) (lf 119307280490633) (lf 119307280490633)) (node (lf 15638143113) (lf 1130517865075179532) (lf 15638143113) (lf 15638143113)) (node (lf 128108608643239) (lf 8560226080294565445652) (lf 128108608643239) (lf 128108608643239)) (lf 3506539))) (node (node (node (lf 1597579) (lf 94567328858156) (lf 1597579) (lf 1597579)) (node (lf 12148121765) (lf 1008900880974168108) (lf 12148121765) (lf 12148121765)) (node (lf 16175079633) (lf 1130525564072607792) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 8560199068592405823526) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 253969) (lf 1035945571368353878) (lf 253969) (lf 253969)) (node (lf 62125695672337) (lf 117654858416186) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900407449987481624) (lf 8191102041038283653128) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 2105585)) (node (node (lf 117110136316053) (lf 963853888912834584) (lf 117110136316053) (lf 117110136316053)) (node (lf 8338874188302428700867) (lf 1117010363385987158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944728738600517664) (lf 7969759128750899150860) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3547567)) (node (node (lf 85232590957988797898440714) (lf 7822338307344378200092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 927853687049044106) (lf 1130491477466808342) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1908841) (lf 8560199059796312801302) (lf 1908841) (lf 1908841)) (lf 3187075))) (node (node (node (lf 13221568645) (lf 1008905281906409524) (lf 13221568645) (lf 13221568645)) (node (lf 860199) (lf 98962086772788) (lf 860199) (lf 860199)) (node (lf 48933972254741) (lf 1130522267685158992) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 7674737344151785357360) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 123154631311456) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025196665124454420) (lf 8265105227498765598796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762026649) (lf 8560199052099731406856) (lf 136903762026649) (lf 136903762026649)) (lf 3211529)) (node (node (lf 10256777031044749778950) (lf 9150539907251877609496) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1630279) (lf 1080990361923174502) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 8191029990041315360788) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211601)) (node (node (lf 88521223397525) (lf 8486466129995403804700) (lf 88521223397525) (lf 88521223397525)) (node (lf 112713566560397) (lf 1130500273828397082) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930564976683) (lf 8191075029336124031002) (lf 59930564976683) (lf 59930564976683)) (lf 126452897726475))) (node (node (node (lf 1122313) (lf 9329000506) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 954862084163272756) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232641470535) (lf 5903588682303826657288) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 8560289158177139441734) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027071633) (lf 6346382606463792283672) (lf 14027071633) (lf 14027071633)) (node (lf 991257) (lf 1117004865827848268) (lf 991257) (lf 991257)) (node (lf 6241869853) (lf 7305577262904345001996) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 5972893719) (lf 8855473066865280729112) (lf 5972893719) (lf 5972893719)) (node (lf 13356277897) (lf 1130517864806744072) (lf 13356277897) (lf 13356277897)) (node (lf 15906414757) (lf 7305631310497920057364) (lf 15906414757) (lf 15906414757)) (lf 3440987)) (node (node (lf 53328528777241) (lf 9150666010240467468316) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731147) (lf 1130525562998865952) (lf 7449731147) (lf 7449731147)) (node (lf 1941709) (lf 7969876233336327274528) (lf 1941709) (lf 1941709)) (lf 1035911486239457304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913685531148316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 12396716473473078771728) (lf 1130500274902138922) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 8560081973902582349860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95118293082253) (lf 1035944471856726100) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 1080962874132480052) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798001593970114710) (lf 6125057697579801018376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105581)) (node (node (lf 46732801187861) (lf 810731499703140376) (lf 46732801187861) (lf 46732801187861)) (node (lf 4765294659) (lf 1008923970718351446) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 6272613637970259607564) (lf 123710025162959) (lf 123710025162959)) (lf 3375405)) (node (node (lf 972865490711134356) (lf 8264952078723155656732) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1044953874094915720) (lf 1130534357749841932) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 128108608413863) (lf 8559982887014198624278) (lf 128108608413863) (lf 128108608413863)) (lf 3408241))) (node (node (node (lf 7158066364012550996100) (lf 1080958477897957420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912598055) (lf 1116987273641672748) (lf 6912598055) (lf 6912598055)) (node (lf 8855446076609906966672) (lf 1130534361507938372) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9445818463007429755056) (lf 8560289140584953397286) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 647199) (lf 1117010364392734806) (lf 647199) (lf 647199)) (node (lf 16174686353) (lf 126450951569466) (lf 16174686353) (lf 16174686353)) (node (lf 119311441764505) (lf 7305676339897124077576) (lf 119311441764505) (lf 119311441764505)) (lf 3195139)) (node (node (lf 117110136283269) (lf 1116976278525132824) (lf 117110136283269) (lf 117110136283269)) (node (lf 14295802051) (lf 1080987063388209242) (lf 14295802051) (lf 14295802051)) (node (lf 123710025212065) (lf 7674737324360576057356) (lf 123710025212065) (lf 123710025212065)) (lf 3211591)) (node (node (lf 85772310036618) (lf 8486421093999130017820) (lf 85772310036618) (lf 85772310036618)) (node (lf 113263322349706) (lf 1130500273559961622) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121098345) (lf 8560262110191096102934) (lf 8121098345) (lf 8121098345)) (lf 3416479))) (node (node (node (lf 11074183301) (lf 98965107064884) (lf 11074183301) (lf 11074183301)) (node (lf 7046832165) (lf 1080962874132086836) (lf 7046832165) (lf 7046832165)) (node (lf 102762974726248130400518164) (lf 1130534362313244752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 8191291214212866113584) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 1117015862219309152) (lf 5435957257) (lf 5435957257)) (node (lf 12148048020) (lf 1008918473160212556) (lf 12148048020) (lf 12148048020)) (node (lf 16711884953) (lf 8781623031379431981064) (lf 16711884953) (lf 16711884953)) (lf 3178765)) (node (node (lf 14429642899) (lf 963853890255241240) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768159698950) (lf 138004682154094) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181492323) (lf 6272586620770541846548) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 720662262378037388) (lf 1008892084881145884) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8117504253868195217548) (lf 1130517866014703642) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13355938164705535279146) (lf 8781415875692177211418) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 810731504870522904))) (node (node (node (lf 684626317392527492) (lf 954875280517398604) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 94569476931722) (lf 8265105214304626065460) (lf 94569476931722) (lf 94569476931722)) (node (lf 103367511432038939215151126) (lf 7969660047360073564168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023639) (lf 8560262138778398425162) (lf 2023639) (lf 2023639))) (node (node (lf 1543675923) (lf 7822122132363240767512) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 8486466160781729382484) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820749) (lf 8191020978444014092300) (lf 6241820749) (lf 6241820749)) (lf 3195163)) (node (node (lf 5972893717) (lf 9150666008041444212760) (lf 5972893717) (lf 5972893717)) (node (lf 15638143175) (lf 1130534357481406472) (lf 15638143175) (lf 15638143175)) (node (lf 129757540286628) (lf 8191075026037589147668) (lf 129757540286628) (lf 129757540286628)) (lf 3342687)) (node (node (lf 10625756950164884619280) (lf 7896017206044386557996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027448523) (lf 1130496975964553252) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 8560181050895361425440) (lf 62129856929895) (lf 62129856929895)) (lf 1080947482513244184)))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 7896161321232462676012) (lf 15235080355) (lf 15235080355)) (node (lf 16174948559) (lf 1130525563669954602) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488510795824) (lf 8781415882289246978086) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112711552835717) (lf 1117009265149542484) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 112157300195386) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 8191093033839028895752) (lf 48934106603545) (lf 48934106603545)) (lf 210014640652382)) (node (node (lf 99516339626131) (lf 810731501850624024) (lf 99516339626131) (lf 99516339626131)) (node (lf 13624713411) (lf 1117010363385856086) (lf 13624713411) (lf 13624713411)) (node (lf 123160269340878) (lf 7674566187574735667212) (lf 123160269340878) (lf 123160269340878)) (lf 3309873)) (node (node (lf 1269787) (lf 918820090991296540) (lf 1269787) (lf 1269787)) (node (lf 50032947060803) (lf 1130493676355878932) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407143297191) (lf 8560009908611962896406) (lf 131407143297191) (lf 131407143297191)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 918833289358835764) (lf 2483101701) (lf 2483101701)) (node (lf 3288653861) (lf 8855473077860397006892) (lf 3288653861) (lf 3288653861)) (node (lf 6107619411) (lf 1130525565549002822) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8560081977201117233194) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 126453166162010) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 7896161338824648720460) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 7969786148149640167432) (lf 16711885015) (lf 16711885015)) (lf 3318163)) (node (node (lf 7822230218758660702340) (lf 918817893981454360) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 14295867589) (lf 131948912394330) (lf 14295867589) (lf 14295867589)) (node (lf 123710025113761) (lf 8191291194421656813580) (lf 123710025113761) (lf 123710025113761)) (lf 3342663)) (node (node (lf 18143888236557) (lf 7896161312436369653788) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388921869) (lf 1130522263792844822) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908967) (lf 6051252716781923729434) (lf 1908967) (lf 1908967)) (lf 3539325))) (node (node (node (lf 73735) (lf 1116991672963498036) (lf 73735) (lf 73735)) (node (lf 401417) (lf 8265060178308352278580) (lf 401417) (lf 401417)) (node (lf 990910679573217428) (lf 1130534362850115672) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 958517) (lf 8781650074967428808752) (lf 958517) (lf 958517))) (node (node (lf 9731940489) (lf 1080990363735162982) (lf 9731940489) (lf 9731940489)) (node (lf 1368215) (lf 1117004865827717196) (lf 1368215) (lf 1368215)) (node (lf 12765570287955625001034) (lf 5534689831825006821388) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326221)) (node (node (lf 13745439023113) (lf 83569997987864) (lf 13745439023113) (lf 13745439023113)) (node (lf 14430101703) (lf 1130488177992351752) (lf 14430101703) (lf 14430101703)) (node (lf 15504007363) (lf 7674539170375017906196) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 990879889489035404) (lf 1116978477548650524) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8707854109071898083468) (lf 1130534358689366042) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742797) (lf 8191291202118238208026) (lf 7315742797) (lf 7315742797)) (lf 954846692946640920))) (node (node (node (lf 352267) (lf 1035940073810214988) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 9150548929844295155764) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110881943) (lf 6124994647185017716744) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 8781650092559614853200) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10403094675) (lf 702645111867277336) (lf 10403094675) (lf 10403094675)) (node (lf 4094124085) (lf 1008922871206723668) (lf 4094124085) (lf 4094124085)) (node (lf 15101305037) (lf 8559964867118130970636) (lf 15101305037) (lf 15101305037)) (lf 3440925)) (node (node (lf 5972893705) (lf 7822194192156302082076) (lf 5972893705) (lf 5972893705)) (node (lf 15638077637) (lf 1130488178260787212) (lf 15638077637) (lf 15638077637)) (node (lf 61029942616103) (lf 8781397857995132813332) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 123705863938193) (lf 810742498040643628) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893198023) (lf 1130517866685792292) (lf 13893198023) (lf 13893198023)) (node (lf 7449960551) (lf 8191327234213792120864) (lf 7449960551) (lf 7449960551)) (lf 774704907143184412))))) (node (node (node (node (node (lf 548869) (lf 954848892238331932) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 1008900880973905964) (lf 15100813457) (lf 15100813457)) (node (lf 16040845519) (lf 1130512369261789222) (lf 16040845519) (lf 16040845519)) (node (lf 16108085454) (lf 7674593222366639472676) (lf 16108085454) (lf 16108085454))) (node (node (lf 1663115) (lf 963886877550231636) (lf 1663115) (lf 1663115)) (node (lf 90673421238059478307602444) (lf 8486511179185817124916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 135804653068487) (lf 5903651732698609958920) (lf 135804653068487) (lf 135804653068487)) (lf 893021)) (node (node (lf 12013756563) (lf 7527046284777389129752) (lf 12013756563) (lf 12013756563)) (node (lf 4094009373) (lf 9150593983432754987092) (lf 4094009373) (lf 4094009373)) (node (lf 1008927826794610844) (lf 7231817308207136849932) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3244321)) (node (node (lf 119307280507017) (lf 8855211860285916020764) (lf 119307280507017) (lf 119307280507017)) (node (lf 15638143185) (lf 1130500272888872972) (lf 15638143185) (lf 15638143185)) (node (lf 65427854647335) (lf 8560181044298291658772) (lf 65427854647335) (lf 65427854647335)) (lf 3359083))) (node (node (node (lf 1597575) (lf 918828891312324652) (lf 1597575) (lf 1597575)) (node (lf 3557138469) (lf 9150539918246993887276) (lf 3557138469) (lf 3557138469)) (node (lf 132506252353741) (lf 1130514568956166192) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 8560081975002093977638) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7527046286980976582794) (lf 1008923973604081750) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 1117009263874179130) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 7453232278088559411208) (lf 53332287332377) (lf 53332287332377)) (lf 17249018081)) (node (node (lf 117108525703317) (lf 9150395792063801491480) (lf 117108525703317) (lf 117108525703317)) (node (lf 15235342531) (lf 8855473100950141190230) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 7969732107153134878732) (lf 53332689952801) (lf 53332689952801)) (lf 3391803)) (node (node (lf 50031738707987) (lf 85769020981276) (lf 50031738707987) (lf 50031738707987)) (node (lf 99740291233317385788735498) (lf 1130531059751780372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076843046387410583718) (lf 7674737329858134196246) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 98965106933812) (lf 9463472261) (lf 9463472261)) (node (lf 3288653833) (lf 918833285130829876) (lf 3288653833) (lf 3288653833)) (node (lf 14430134419) (lf 1130525565817438282) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 8191327239711350259754) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 3557187605) (lf 8855392030659290234956) (lf 3557187605) (lf 3557187605)) (node (lf 123709622493337) (lf 7969885227341442498568) (lf 123709622493337) (lf 123709622493337)) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 8265096191712208519192) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 14295867589) (lf 1080987063388291168) (lf 14295867589) (lf 14295867589)) (node (lf 9445746397716005191888) (lf 5903633724897170210836) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457357)) (node (node (lf 85837127663781805736280076) (lf 8855392004271011168284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 100344827939107644646129676) (lf 1130493676758532122) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974505) (lf 7453205266386399789082) (lf 1974505) (lf 1974505)) (lf 3473791))) (node (node (node (lf 1237127) (lf 123154631229498) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 954862083089530932) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 1130534363923857512) (lf 52232775721031) (lf 52232775721031)) (node (lf 974951) (lf 8560226107782356140102) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 136348770959466) (lf 11879456905) (lf 11879456905)) (node (lf 434201) (lf 1035940071595622476) (lf 434201) (lf 434201)) (node (lf 6510321755) (lf 6272559594774731063308) (lf 6510321755) (lf 6510321755)) (lf 3293455)) (node (node (lf 48930482233367) (lf 8855446045267516456984) (lf 48930482233367) (lf 48930482233367)) (node (lf 14027382981) (lf 1130500272620437512) (lf 14027382981) (lf 14027382981)) (node (lf 15906709701) (lf 6125039689778361270292) (lf 15906709701) (lf 15906709701)) (lf 3342681)) (node (node (lf 6375596059) (lf 8855473069064303984668) (lf 6375596059) (lf 6375596059)) (node (lf 7449747535) (lf 1130514567882424352) (lf 7449747535) (lf 7449747535)) (node (lf 1974509) (lf 6494001599448057430048) (lf 1974509) (lf 1974509)) (lf 83572212580376)))) (node (node (node (node (lf 548875) (lf 1008892087498440732) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1116987273641410604) (lf 2886000675) (lf 2886000675)) (node (lf 12396644407632502292496) (lf 1130525563401519142) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913489) (lf 7969759141945038684196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000833945388945089052676) (lf 1008922874092453972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1035926877456089140) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061571222) (lf 7969714090555602108424) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2105595)) (node (node (lf 29139004497941) (lf 774702705905336344) (lf 29139004497941) (lf 29139004497941)) (node (lf 17248428193) (lf 1080980466318524500) (lf 17248428193) (lf 17248428193)) (node (lf 6510338135) (lf 7969687071156861091852) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 119307817394313) (lf 7822230220953321111580) (lf 119307817394313) (lf 119307817394313)) (node (lf 1044953874766020804) (lf 1130522263121756172) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 131407277777095) (lf 8191327227616722354196) (lf 131407277777095) (lf 131407277777095)) (lf 3539307))) (node (node (node (lf 1335443) (lf 1008900883859898412) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 1035922479141044268) (lf 11611185285) (lf 11611185285)) (node (lf 15101206673) (lf 1130531061630828592) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014928) (lf 8191291208715307974694) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 385041) (lf 117656804737110) (lf 385041) (lf 385041)) (node (lf 11216124826914795126800) (lf 1117010363385823290) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709622509781) (lf 8560036922513145774088) (lf 123709622509781) (lf 123709622509781)) (lf 2105569)) (node (node (lf 99516339626117) (lf 83568923983896) (lf 99516339626117) (lf 99516339626117)) (node (lf 1613893) (lf 9150666042126304673878) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600452128) (lf 8560054939110678544396) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178821)) (node (node (lf 85232590957989897410068490) (lf 7896125283639350624284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 927853687049044106) (lf 1130493676490096662) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642343) (lf 8191291199919214952470) (lf 66528037642343) (lf 66528037642343)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 1035926879402246196) (lf 10000375941) (lf 10000375941)) (node (lf 7046750217) (lf 1008905279020417076) (lf 7046750217) (lf 7046750217)) (node (lf 102762974726248130400632900) (lf 999913474338046032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 8560181059691454447664) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 1080987064931844192) (lf 5435957261) (lf 5435957261)) (node (lf 12148162724) (lf 963882477557563468) (lf 12148162724) (lf 12148162724)) (node (lf 16711950553) (lf 8191291192222633558024) (lf 16711950553) (lf 16711950553)) (lf 3227913)) (node (node (lf 10256777031044682629126) (lf 963853889181499416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12027664488512300269574) (lf 1117019159479009382) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397715736690848) (lf 8559964871516177481748) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3244369)) (node (node (lf 88521223397517) (lf 963856089278496796) (lf 88521223397517) (lf 88521223397517)) (node (lf 121509793849485) (lf 1130511268944838682) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076604459) (lf 8560009910810986151962) (lf 61030076604459) (lf 61030076604459)) (lf 702645113813434392))) (node (node (node (lf 9739988966106397196292) (lf 131950724382778) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 8855392017465150701620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834326425623) (lf 5534689829625983565832) (lf 47834326425623) (lf 47834326425623)) (node (lf 2040055) (lf 8781650087062056714310) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 6641530511643681980440) (lf 14027202705) (lf 14027202705)) (node (lf 171531867422744) (lf 9150666036628746534988) (lf 171531867422744) (lf 171531867422744)) (node (lf 6510321749) (lf 7453151215494289850380) (lf 6510321749) (lf 6510321749)) (lf 3227927)) (node (node (lf 18143619751945) (lf 9150620972045170425880) (lf 18143619751945) (lf 18143619751945)) (node (lf 14564335815) (lf 1130522262853320712) (lf 14564335815) (lf 14564335815)) (node (lf 129757943185604) (lf 7453205263087864905748) (lf 129757943185604) (lf 129757943185604)) (lf 3473755)) (node (node (lf 53328528777233) (lf 810742494819418156) (lf 53328528777233) (lf 53328528777233)) (node (lf 6375989319) (lf 1130531060557086752) (lf 6375989319) (lf 6375989319)) (node (lf 1941677) (lf 8191237162221244547104) (lf 1941677) (lf 1941677)) (lf 1035911484024225803)))) (node (node (node (node (lf 1106053) (lf 85769020735495) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 918828889097732140) (lf 15235063971) (lf 15235063971)) (node (lf 12396716473473078755344) (lf 1130512369530224682) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129454063665) (lf 6494019617145101828134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479126669) (lf 116557561544788) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 1116991671688314932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 6493992579054663139336) (lf 1777753) (lf 1777753)) (lf 2105565)) (node (node (lf 86321931657363) (lf 7527082313574408159256) (lf 86321931657363) (lf 86321931657363)) (node (lf 5033730115) (lf 1035945568885227606) (lf 5033730115) (lf 5033730115)) (node (lf 123160269340878) (lf 7231844329804901122060) (lf 123160269340878) (lf 123160269340878)) (lf 3440941)) (node (node (lf 972861642219094152) (lf 810733701947621404) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1044953874766020744) (lf 1130485979774369812) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407143526567) (lf 7674566193072293806102) (lf 131407143526567) (lf 131407143526567)) (lf 3457393))) (node (node (node (lf 1089541) (lf 1116987274916986924) (lf 1089541) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1008900881645305900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 1130514570432561222) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 8781650069469870669862) (lf 958563) (lf 958563))) (node (node (lf 647215) (lf 1117010364661170262) (lf 647215) (lf 647215)) (node (lf 131953275011216) (lf 1080990361923141690) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272279) (lf 7453250292487068925960) (lf 15101272279) (lf 15101272279)) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 7896125281440327368728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1614019) (lf 1117015860944044122) (lf 1614019) (lf 1614019)) (node (lf 123710025179345) (lf 8560181039900245147660) (lf 123710025179345) (lf 123710025179345)) (lf 3227975)) (node (node (lf 10403070090) (lf 918820093004709916) (lf 10403070090) (lf 10403070090)) (node (lf 1679437) (lf 1130512368188047382) (lf 1679437) (lf 1679437)) (node (lf 1621361844068098150) (lf 8781623039076013375510) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3441021))) (node (node (node (lf 13221666949) (lf 98965375500340) (lf 13221666949) (lf 13221666949)) (node (lf 303113) (lf 1116991671687921716) (lf 303113) (lf 303113)) (node (lf 121510330785941) (lf 1130525566756962392) (lf 121510330785941) (lf 121510330785941)) (node (lf 1126035161941164210) (lf 8560226095687728234544) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288604689) (lf 126450951569419) (lf 3288604689) (lf 3288604689)) (node (lf 1466535) (lf 1035940071327088716) (lf 1466535) (lf 1466535)) (node (lf 9150593986187843240088) (lf 8560289124092278980616) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3195149)) (node (node (lf 963853893275631750) (lf 8855401009271242670104) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13893165251) (lf 1130480481410842632) (lf 13893165251) (lf 13893165251)) (node (lf 1892579) (lf 7231817312605183361044) (lf 1892579) (lf 1892579)) (lf 3391829)) (node (node (lf 990879889489084564) (lf 1035913683048022044) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8707800064226900869260) (lf 1130522264061280282) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355929156955920744490) (lf 8560081968405024210970) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 810731505138958360))) (node (node (node (lf 1138699) (lf 112159514902604) (lf 1138699) (lf 1138699)) (node (lf 11476942986) (lf 8486466143189543338036) (lf 11476942986) (lf 11476942986)) (node (lf 119311441748167) (lf 8191020976244990836744) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 8560289160376162697290) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 7895909108658213191704) (lf 1812111379) (lf 1812111379)) (node (lf 1414163272303001626) (lf 963886875604074580) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 6241820701) (lf 8559955859918876213260) (lf 6241820701) (lf 6241820701)) (lf 3277083)) (node (node (lf 2214797321) (lf 6641602571436743295004) (lf 2214797321) (lf 2214797321)) (node (lf 14564253833) (lf 666609718516678668) (lf 14564253833) (lf 14564253833)) (node (lf 129757942939812) (lf 8560009907512451268628) (lf 129757942939812) (lf 129757942939812)) (lf 3375457)) (node (node (lf 10805813401) (lf 810742496966901804) (lf 10805813401) (lf 10805813401)) (node (lf 14027448519) (lf 1130500274499485732) (lf 14027448519) (lf 14027448519)) (node (lf 7584211051) (lf 8560199065293870940192) (lf 7584211051) (lf 7584211051)) (lf 1080947482781679640)))) (node (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 954857685043019820) (lf 12013887651) (lf 12013887651)) (node (lf 132506252353743) (lf 1130531061228175402) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 7453277330577507614758) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552966797) (lf 117656804606038) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1117004865827602490) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 8560027915313891016712) (lf 66526963769431) (lf 66526963769431)) (lf 25636552814)) (node (node (lf 117108525670547) (lf 8264952076524132401176) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 8486511197877514797142) (lf 14161584323) (lf 14161584323)) (node (lf 14967029966) (lf 7969714092754625363980) (lf 14967029966) (lf 14967029966)) (lf 3424565)) (node (node (lf 50029859676187) (lf 954848888547131420) (lf 50029859676187) (lf 50029859676187)) (node (lf 58829979623499) (lf 1130494775867523092) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 8191102048734865047574) (lf 135805189808295) (lf 135805189808295)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 954862086109429812) (lf 4630585349) (lf 4630585349)) (node (lf 319525) (lf 9150620983040286703660) (lf 319525) (lf 319525)) (node (lf 14430150867) (lf 1130531063107223622) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 8560181056392919564330) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 9329000538) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 954875277229064268) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 8191147077034557440008) (lf 14564384921) (lf 14564384921)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 8855355973274968883224) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1679557) (lf 1117024657037197402) (lf 1679557) (lf 1679557)) (node (lf 123709890961617) (lf 8560226075896518934540) (lf 123709890961617) (lf 123709890961617)) (lf 3195211)) (node (node (lf 33537319477275) (lf 954848888949997596) (lf 33537319477275) (lf 33537319477275)) (node (lf 42336231399437) (lf 1130525562327777302) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 6125039693076896153626) (lf 136905372803303) (lf 136905372803303)) (lf 3359103))) (node (node (node (lf 188423) (lf 112159514787898) (lf 188423) (lf 188423)) (node (lf 860209) (lf 918833287144243252) (lf 860209) (lf 860209)) (node (lf 972894631594852500) (lf 1044957167193227358) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2023543) (lf 8191327254005001420868) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 1117019160485757030) (lf 10805715085) (lf 10805715085)) (node (lf 2023591) (lf 8486511192379956658252) (lf 2023591) (lf 2023591)) (node (lf 12765570287955625000986) (lf 5682263784414951669772) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162383)) (node (node (lf 1677910037) (lf 1080947480969560088) (lf 1677910037) (lf 1677910037)) (node (lf 15503843527) (lf 1130491476527284232) (lf 15503843527) (lf 15503843527)) (node (lf 15504007331) (lf 7969687075554907602964) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 2214846491) (lf 1008892085552283676) (lf 2214846491) (lf 2214846491)) (node (lf 1695823) (lf 1130494776672829472) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 8560226083593100328986) (lf 7315742765) (lf 7315742765)) (lf 954846693215076376))) (node (node (node (lf 614411) (lf 112159515033676) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1008905279020679220) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 7674521149379438624776) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315186392) (lf 8560289168072744091736) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013707411) (lf 8855139800492854706200) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 1117009263874228308) (lf 4094124077) (lf 4094124077)) (node (lf 15101304989) (lf 5903651734897633214476) (lf 15101304989) (lf 15101304989)) (lf 3490077)) (node (node (lf 88520954929301) (lf 774704903854850076) (lf 88520954929301) (lf 88520954929301)) (node (lf 14027366537) (lf 1130491476795719692) (lf 14027366537) (lf 14027366537)) (node (lf 57731273252903) (lf 7453250299084138692628) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 15100813469) (lf 8855247897879028072492) (lf 15100813469) (lf 15100813469)) (node (lf 14966972619) (lf 1130525563267301412) (lf 14966972619) (lf 14966972619)) (node (lf 7449960527) (lf 8560262115688654241824) (lf 7449960527) (lf 7449960527)) (lf 810733703893778460))))))
set_option maxRecDepth 524288 in
private def p28972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2461882f104fa2e54040827b1802014479780a103a22ea40e78bdd015606e400440ab80a205640b9807516e900261788f2b184228ec1848c3104fa2e54040827b1802014405081d11752029414d807d01ee02ac0048bc300be07940a386ed0dde1adc35c86f50dc606ac05c81f91e02312c63283e11e41002605582f11e56308451d8309186209f45ca808104f6300402880a1014a0edc14d8f2f00fa00240fc8c4b09b6319429e8c55055a11941d2848918810e961f0831900c60d3c39986b30e960aac20842ad83fe14620fcc3b71d860f341e58c41186a315403183e3062a06a463283ff0a36147c29084651d4d06b63d6873283530f8c03181e701721b7c37186b30d721d2c39b840f0a160d3a004cc3104fa2e540e88ba901ee0a6c13d8c0100a201f40048c4b1d860f341e58c4118aa018c1f181a918ca079c0d580b90dea1ebc37041a99d860ffc28d81f90a723c2a004cc3104fa2e540e88ba901ee0edc14d808100fa06a462a83e100123c5c63282ad0e861aec37b81ad04d607dc4ae42ad80fa0e941d0826b063224bc62081f91d7d00260d586f50dee1adc35d86e10e8602e400483a083530edc29e83d118ca30d478081e71e2102ae51d830918620bc40d48c4b01b6315429e8c650156136c5e186910d1e30c415680db01a631545ba838b030a18c44af41a9810e28ec7978309018a30c41fa8f228157142405680ab14760bc47958c2100fa193432181430d82051c37686b70dea06a40d5826b09b6312c7618c41092a11c44e7895503f214345904f11862e06ac1d086f70f221d0a51dcbf10d1e28ec7938f11062128ee5f88f2f02b205c40bb8ba916ea012403a868f14753c9e79982dd18261a3c793831101ce092c5ba4f279e5630841788f371e660b7460982a100c22fc478c8f2f00fa3c9c79a4f378d26020404181d9103209ac4014f35818a0f7c0f88f1381723c4c3814f2797e23cbc06580d101b22e545ba8c550102011c7934f3397e23c643478bc300be059418886c1028e1bac35987031e2207c406380cb01a203645ca8b7518aa020402382b708460292788c1b91e622f7478881bd01c22e52798c08303653c4678881bd01022e52797c64f0c86019c03482e48e1b1bc43c8870c9e5b06047624f2b810a09ca794c1bd0ff93c9e062841901493c961e583b09e47036c62a46c181e603e43604f218a7a315278fc6bd0e1d3c760ff854c9e371f0c3c4c7b50f113c660ef81e117ba2f0c78ac0831e293c5e0f481e717862f7478ac103036d3c4e3d686de9e2306e40dd81bd17522e54787c04f01413c061f783eb0f0731047618c4a85e30bc434786430d02172417846c380d2084411d42f18f060bc43618a4298bb1f1c3cbc61b0d8b1b143cb42f18b5a0bc45aac497145d28ee0738310945f198434f879d9d1619f23c1c2f10d221a3c325856f0f3a28bc3c1837b0c5d28be63386910c9615bc32185af145e0da42d04783906a2904519833f066e1e0c50c4a2f906228ec517833f066e1e0c50a479d8c961a44780856e85e3317417846c9803e00cc11946c19e0a2f72178cb551e0e3c3c2e485c70b7a289c5218a35141e291451f84e90876176c33385550d3e1efc3e186c90d821ec43c4879d0d1a174c17886409e1f1a44347864b0c8615bc33f8f01867e0cdc5218a35106e286c3c1c3b3073e312a361c5ad0b8e16f45228a3f0bb6199c2aa869f0b131efc3e286c90d861e4c3c1861b048a162262ecc5d1e02304c33d8c670b8e09141258c3116ea3c3607382b69e0f1a4c3268f069e17108475183911e13039403a4f078682116a782c083036d3c0e201851e9e03317433d8c6700d21a4432585bd047608442ba8c01070a095c5ba4eff848a304a77ec33d1df7140422d4ef98436087432b4ed78a0a3b5a363c6c70f553bde0f583109deb13cc0f6852c9de7054c1724097812e0f720e2c1a303893bc633086a09ddf0494773c2bb05a114be346852f1dce1eca776c66f1dc516fe35285be9dd7085c01a4ee98a5a196c21c877b0eb21142773c7b50ef13ad621f84b50a06049c22e471f8d1a3ad438f4ee58cda12f4771c6a90d051bf637e87598f4e1d623b4c7690f821be2770c0ed06213b7e3e087688b7f16fc33f4edd8b9619fa3b0c7c10ec13b6e3d3871e9db30ad40624ed783f6025c0ec4ed58c963a72769c5010bda0d1c1e94ed18f7e1f043c94ecf8cfa3b362958ecb8f4a1e9c3bd4ec98ade3b1e34c845a9d8b01940738074875b0c8c1d64ec3810e0ff419183b482ff05fc760c0fb026d3afe20184890a2d3af605f82089d771ce475cc7910de13ade06080c300693ad63d387b6842f085410b86569d6718bc758c4070189361608084489a9b363c6a6846b1b093abe35486849d5b14f47504eab89fa0f72754c4cf0d093a9e1a7840f1d4b1ccc249c7ad0e950eb604383fd07591236249864709193a8e34786930aa115162a285430d3514ee29d85330d353a865b584db16e114f629e83f90a353a7e118822b00693a76282869a9d3713ac1cf85dd09ba1a343b48e998f821ec274bc5dd073e175274ac2851d271a3438c87990f713a4627e869a9d1f13ac1cf84e29d1b106c21780c49d171e84744c7c10f7d06c608481b09d0f3a1c582849b16453a1e24f84a515f13a16220844300693a0e273850b087a137233ec6590cf9) (ReplayFast.packedGroup 6 0x2ff616880fd036d28ee06f8a3a9737058c0ae8b9b039e2de2415c3fb0c42181a157cbcb0b9e2f4a0e6c2a7055e02ac000864b0c861a3c348824504be09746088b63071618cc60583790c2616ac0e642af854e193c321868f06220abc17282a7048a094412e8bf316c6012c0c28f5a8e873a845ae4705881a0e7c62146bb848a303a157cf2f1e560b7435d86050c1608ec30683df07f6101c01782111e0a300461a82dd054e1c143a1805f04a22fd45c08bfd0536033c15746bb8d1e0a9c188859d0b221c141538f6d1ed21aec3268643092a1a3c34085f310560fec62b8a350a2228aa62bcf6904be1a4c3478c3f18a628bc23884970a46151c514482b81ca19343218f6d092a1a4c34786910c0e031431a8019105a20ac7ad838906fe14440c4845d18ae3534619844d10513db634786910a7a101c31a86069ed703e47a24f6984be31827b3c3fb01893d9614d829d1805257e203851a8e3b017c60e8c170e3a07a44af4f6384a62fca7b0c0dd1e413d7e07e8f049ebb3d747af8b7903762df27afc1c3037a2e627aecb9b178a07045bf4f5b80ca1a3c3488075017e03a47acc60b0c0e3d5e2e086349eab1814305860d07be0aba7a9cbe703c22ee27a1cf431756077c5d64f4997c2077c0f08bcb1e2a2eca7a0cf491e822e127a8c0dd00e93d3e60c8ec3182d3d361078585046d3d2e3cf870a9e930a0c13e8bf49e8f1e7c3674f4580be02e477f814e8e4b1f043924f4383c207945e24f4184f62e0274ccc090b0a30da3cdc7af0dad1906320868d1d321e6a79fc7bf0d413cf632c8ef10f7f1a3474c87be9e7730e41e58c509e7301440504f338f5e1c4a796c1ff06210f2e20183ca9e4f14f41884f2583be06f405c808f0dbe1eb436a4f2380a60292790c081008e028278cc5f715693c5e59d8ab70346279a75fc5f714792e561fa8b9498570fb41f88c368d7f1cf405c86bf0dd12f0e37180b88ee70c5405c83510dc61cee3cf87368e1f1c3c3b9873a975f01840318c06973b0c641a84b9581023c924e7c169028d1bd618c847106a91ae60e78be28797122428f41cd947a17f452040cd9d8630f2055c0ab074a3cac0348001039a30545c2829f00f2033435982dd17661c744e786b907962e5235cc05f04ba02e45b286e301ca1ae437a8b938dde051a4e7c3e707e6306c29e8c1c8e3b03cc07c8f0517951bd60ac815f00ea01245d041cd8d1e073418846b781f23c3a0e6c6b7000202ac1d28f2b00d20b7437a8b7b039a09ec5c0821104761c7412e8b568e3b1a4432586430b7a16841b6856e8d7b00140a341cd80be0a8c03e81cd0d7a2e3412e8b5704be0e2c5c946bd81b60f9c35e42af855e02e20e6c6910d1e07940f48b7d17223cc40e6853d03ee2de43198b8d02be184c48846f58dea1c16034825f04a22f045d782110b7a08ea37ac27d00fa01a402f86f503ca0974128870501da039438e83e716d91c16066827d054601f438280c50032021c41688231066068c2e787fd16d607dc03a470581f2079402f83df01721b8c35c86ef028e05640af870517860fdc38e470580ea01240258b9c8deb01a41e589cf178e084475f823a8797193c7828f31039a006c01781f703f60b4403a823307961c1235bc00101560e940348b870d660b7435b8bb500be0a8c03e853d1852033c1f386f5179a2ea407c80b90dc61ae4377814f028e11940b685190a7230aa37ac64f0de91ade5da82a300fa193c61683f30d6e2f3437acf051e62073400d802f03ee07ec168807504662d9c12b8bf68d6f07a402f80f90dea1bbc35b86b903821b8c5d180b9018e03245b38189009201d237ac1e900be053c0a3847108d205a46128c2b06ee2d9a35bc6ed0dde1adc35c86f50dc606ac05c84db018e033c6138c29010e0fd40624f119dfe02e2787cead01713c2e3cf86ee9dff1bbc3cf86e29d5b1b9475c81468d77097412f8b72815702ac3a18211010201a4062823b0c96190c35d4bc380be0f7c326864316d22d9438e83f507f23ab45b5849516e2173c2388b188e3b0a7c5e18b6d0d7b02e430982af8dce0abc35e871c9d7f2f3412f85bd17b53a9e12e8b5c98cf09745ad4c3598422f640f48baa984307940f38bbe980301ec03e8bca9787036c0698b6c97532f340f28bb4972b2f2c0f28bb2947702040e88f0e92bb248c2fb89248e8725740238742939f09445e6495f88e2053a37bc7910ded2576348808103f20a4c034868f01560c4405081f700ea1d0e1e58bf70e0b09745b043cb84a2095c5b341f9843209da000c00118021a44325825904ae319c5ba83850ae900261e58001800200241478c311dfe0004004828f186209740fc8b748d8307940a341cf839e3cc20fcc00100ca02040fc864b0c860844062823b0d770d7c2de85a08d671a3c18843cd80ca01d2000c0090d220f340428000879b002434883cd00030a5c00483a506122fc45ca82790d7600040dc81bd1e622f72000c0cb1e3201e40f887030e0a1acc35b86eb0dae02340008005006e010401c814717522dd47968bc28d7705640b8817717522dd402a8ec4879b00241d2828904ee08641e5cc13047e30021d2c69105e30a5414c82ad810a0ab20fcc0090d2202ec15881f9052a0a64156c21304ed07e600482b101571a3c06f831080133cac61082f114760c24618827d172a037c7958c211476)) (q (ReplayFast.packedGroup 6 0x93c6304fcd80ba0d427e5c1a91f8302140fc4c338352314406080bf080a30f40fc8c1d18663eee7e08c20986706a4623831907c203547dd807b00ba3c8c1a885790c0a1834619829b185a3e3e311826318c130ce1f080b90dbe1b843d687af0e961c4c6194f23988e0f8406a807b00ba1cdc39c879f0f221b8c37880b905360a846168c0f06120b745f68f951f4530ce20883b7073e0ee41de827118662e4413c8f2283f307e47c74fc981a603245c34bcf80ba2f3a7e3cc15048e300a7e1c0b90dbe1eb43a584109f73302c7abc247185131267dc8c268353136c62486930d1e1a440d486070c163f0c04383b1076a009c18e80c51eae0f727e1c1a90c16181c7dd84db0d261a3c6218fc306123ebc2a68be70a4e219a7e1c68f0d2218d461385911f73091c6044faf9e5e3b620d4cfbb0352136c0f3807b0d26190c347864d07be10142008c371f72310c24a8fa301aa03e4238850d1e8a2aac14d854d1e9f0c2461341a989b61a3c3488fc30c0e182c7e3808707623ebc1da83b718363d3c01383131db206a431a8c150b223d927e3cc19010a07e41398c090566091c6134fc3818210047d9cfb3183131261fd860708560fec30386270c4231227decc07048e30927ddc1a3034e3ef47dd8bbf1f2e2fb4184825d18593eee7dd83fb0c0e3f0c215c08707620ed42158fc5804e0312624cc2704c231227ddc6911f86021c20083b10d260ed418e83dd004e3eea7e1c4db1f7a069c0d18fa31f2e2f9c184825d184d3ef67de8fc185ba092c6074f8f84ee3e3c6074fbd89b60b747de8fbf10563b0c624824f18113efe1fd864b0c8620ac30582dd0b4d3ef634884db1f72021c20083b10d260ed418e83dd00ce3eee3478607018a182c7abc0e11ead3ee616e8fb09f6f021c1d88607085603127dac0851f6707e47d8c24b18113ebe0428277006610041da41a980f603540d44fad8c0e3e0c612862718713eae5c88b9518a13ea660e8b851836136c5ca8c1897eb06e45fa4fa780ba001c0374bf5837a2e1479c825717e93e9637480b89f472efc26d8bb89f433d3c26d8c1c97ff2e4479c825717fd2e865f081bb17413e7e02e816302913e7600e823a9f371acc157c2af17b93e662e783a69e8f3d1c3a74b9382c603e43cf8b929f2f058c5cb4f9582c62ff2615cc2b18820fa46254f938dbe02e27c8cc2f0b1e3092066c0cd188d3e3e109824117fd3e360b48bfc9f17300c7848bf384ae2fca7c4c4650a4214627c3c05d00dd3e16293847115553e0e2ce860a9e03017401f806e97ef149c20a43f387e63c02156cbf7055a3052784c2131e113e0639b834e9eff019c23e81568e7b1cac39e428b81020a2c13944938172105424986de9ef73cc47a14f71810a07e2784c085051209d25f5c05d17be2e0c06881f100723c243844bbd97d62ef27b7c0551eb708441194ea780ba03247534f0980de1e443684ea7811a01bc750cf470db12ff607c81469737139c21e850b09bd1ace0c78b9b0d66073c7ad4bc79e0a03f40ee4b9b9736095c359830904ba2fda5cdc18f0106193c5cd8bc717fa08ca5e3c02f1e092e6e041801b036d1ace359818f00da2e6678a8f5f03211c9e3da8726972f017406881e103e2051c0d9cf0b0e0d05be04181b30d263c1407e81dd01123c540b746b3831e3c5404186931ebe06cc0ee80890d6605be5cd8b9702de2eb2359c64f0c86063c78a8f2f05ca3c14017823b1ebe0b44347892305d225cc2e18680831f1acc5e3818f17323a845ae806500923c225e3cbc7179a063c5cc86b303123a9a359cbc70d653a865e38bdb84ba2f325e3c18f17321a4c321868f0c9a2f1c032804901ce01d40c6818903022f5c5e28bab17b62f64750849106ba0dcc7b84ea18d261a3c750851897b71a4c321868f0c9a3dba5e3c6430c9a2d7402e83091e5e2f1412b824b04c603440bb8bc717922f6c10882dd04762eac7a185790b2a16445e88bdd07e23dec5ec849508e2053458c86eb0f5a1c0c28681f49ef701747bd8465029a1bc43c8873906a53dee068805d0a32147c29083ff03ea2f4c38383190f3e2f3e39b83508fe3119428c8bd885971d4c39586dc831f1fc43478bcf05d23dec0c783110d2604343f88bcf05d23dec0c781d705962f1c7bf84c109a614645ec8f391eba276428689de9e73020479c4f7f8d26075c47389eb1eba3ce6070828f1e71063e0c78b5d04ba3df61848bcc9ef7043434986430d1e193422e8683162204544f581f703ad2f3e086864f05a21fc4349868f0c9a3dec54b8f7d08ba2f5c536867b094a11345ed8a89179e0df410285509efb2a047be8bd909a212fc28c4f7d8a1a144454484bb14f13dee54086430d1e1a0c26084d314f214642888bd88fe304347bd86430d1e3df417382e905961fc44b98bc71dda1a041c68b5d04962f2410885c304753df6321868f124605cc0ba82ed16ba2f5c54b838d0d013dee32782d09ef31a343d187b50f652fae5f58bad02f22d6a5f5c16b02ce2d7a5decbbd17d6058c5b74f7787f63dd631386068d8f1b1c3ae4f738612193c7af8f05039e0b44017801b074a08ca7b8c5510a353dbe29284690a12123c2a58b209ed31f0c3b5c7b50ed51e963d387a48dcf1b9c05c4f5b86120e92750c51f07f215426a6c7650efe1f223abc7b50ead0bde17e82b905ed315e334850f0d41) (ReplayFast.packedGroup 6 0x69c319800103420a8c1ff840307be01ec02e864b0c8616ac62485cf085202e40d286f18dae17e455c44298dc61e7c39b86df0f5a1d2c02e8319173a0d3c2c28465180a14643098c32834f06a4203800103420a8c1ff83df00f6067402e86f1034e0c2416e8f43177205a435b41a7834e06a4203800103420a8c20183f9017e01ec34786910b9e10a455a85f91572171c31744298c96190c2bc85a1173a170439a82b70f5e09e43898270834f1bc40d483ff0346069c214830905ba2f9c7cb8bb888530f7c03d81a9080e00040d082a300ba069405c86e30f3e1cdc36f87ad0e960c6421446f1835206841ff86f11f6206a420386430806192c2d580010b9e2ad42fc85850af62ae42e38c108de306a4203800103420a8c1ef807b00ba06940d180b90dbe1b8c3d6879f0e061c2c7a68f16834306a420381a1015606a420383f90d1e1a440d0863300020ffc20183df0c96190c2d58fc706aa069436b86eb8b0a3ed460246d79e322ada1aac35508270a7c1528c04834306a41ff83df017e030402e81a11ee2306418c830905ba2f847a48bb302d203e47cb8147037206f45d086eb0de22e1402787ad0f22028c3a58739076e2fe20d0c1a9080e00041ff840307f20f7c060807b00ba192c32185ab0dae2a7454d81a10516300c18482a508263d2435f41a183420c240ef8b7e95371a4c3488089077a0f6454d4a9d98323a641398f1905662ada54dca9d0bfa2a6a36bc1a9080e00041ef80bf0186030403d805d034a068c7e686d703420a2c6018309054a2f840bb8f34834306a4203800107fe0f7c5c281a117053f360d4840700020ffc1ef8c191812068615281a08daf00e418c83bd011e1b6436b879f0f5e1cdc3a68bf89f9701a40624f4f971a14f45bf4bf1869a192c3218bfb0b563f2c29e8be717e22f7c2e78f4e9f97310c62a85cf1f512f8e5f1853d18513f167e2853d17c20a2c5bf4fc5971a0a2c60d4bfb8c96190c5fd4fa9869a192c3218fa918153eae347869108160f9c3c18f579eae181a013c087076a0c7401383b10d222fcc06280e11d553e26290840e9eaf182c2c886349867148420a4bfb8c0e182c31185a697f301741a78f89081d2e0602e8b8088532e741a784650a3214842fc841486ab312403d8355085230125c0c51f08ca0d3a214c08504ee084c7b143558632017405c86e30f3e1cdc2c28b9d06aa119428f83f91ead0686042807b00ba02e40d48f09051609cc13b8279004a082c0d086bb085230da35dc6930d1e100c28f851b018a11ec07786b581d61542214c6e10f5e1ad436f87ad0daa01ec02e8bf9171200f421441a180f6017405c86e10f5e1ad436f87ad0daa1aec01e824118122e0c18c81a08d771b843d786b50dbe1eb436a807b00ba2fec5c08319007206860d0808c8827017418c858506aa2e742328c1b03f30fe428f41a98352104c6198ec3187a07e47d58fc103be2fb41848c2d01561aea7e0cc6505460fc403d805d01721b8c3cf86ef0496303c055830905ba3eee5f68f95177d3eae06480d51f553ed634786910816184c31985fd157107e62098c33183a021c0fc4c33882630cc06880d317da0c246164fa98b563d3e2c28ab4986706a42098c65188e0fb403d819d00ba3f0460e82a30496303c055830905ba2fb40bb8c350d6e3e8a214cc61011a0e740d0c1a10029104e0d48c330852104c06880d5085602aa209c1a9085202ac0d483f300f6079c2098c3308520004151805d01721b8c3cf86ef0e6e1b7c3d6874b0e062fcc7d4842b05ba312e0bb8bfd17752f3e21280c4972b09746024429986610a4556c0d101a603545ca842b97e60c245f44429882606a400082a318663b0c1f981e700f6017405c86df0dc61eb43cf874b1e9e3ef43858737010e14345568c4b07ea10ac1d883b5004e0c4c0628bcf085217f42fc8b469e9f06a41f9807b03ce104c00082a300ba02e4371879f0e161cdc36f87ad0e961c0c6198ec317e63d3c7d4cec30a1a2ab41848be51f4305dc0fa4f4f989630e278bc30917be05dc0f84bf3810e2fca625c2a300ba3d34605442b87ea10aa5f9c3f501de3f141da4aad80ba021c288850d069e103c18983b70765104e6198ec303520fcc0f3807b0c86193400084131ee23e840558f4f05ba0c245d9849517c203e42388f971e8a068c3008aac88273ea40d480011866021c7a782770426104c1528bf28827021c13b803307660edc1da83f5042609cc13c86431d86192c2d583f303ce01ec02e868f0d2202e436f87ad0daa1d2c6308c4b0516027c319850d13ca3c5c2098c0b0b0a30e24f2c5f70bf23c640d189e49f53092c6014b959f922e546144c319826091c6184f4f810e031c06980c901aa3ea413b8025018a0fd4614828b1719318601c809098972e0c1208b80986706a426d8c4b18c2306415183f303ce01ec02e8c3301723c8e06880d31e9e2f9a619c1a909b6079c02e86e30f3e1bbc1258c09186602aa630c4db1f6930ce16e83091f463e545f341a9835230cc0438ec308020ec41da8c3d076e0c4c6308c51010e10041da80271f6d31861f180d50c0e182c306857908223a947e64c3398660fec0d486070c4e1884616826118c130ce0d48c5118663f2c60e8fbb1e453f3e6168247181d3c8e30585790352311c7918fcf173b0f8402e8b9c9f9f30f47c1858f181e))) (q (q (ReplayFast.packedGroup 6 0x2e741a783a10af211c41db83bd0c0a3e745bd82b3014911f63268643069a1254205868f0d2615345f08bb30a4e11c458a447b983a100c60b41a7963217f41a941838c9e190c172818307be069c23e8bfb079611ea23ec00107e60fc41f68f3b17e630ac1e58c46834f0f7c20583e308fa03320c1cf2f0112060c0d3824b181603bc5f98f75018a30240008085117e173c60141a783060c2404486930d1e102c23e854d04962f7c6078527166622e47d78607166a17dc00041838612069c0c181df0d9e0fe45f44183834e060c1258c0b07ee301a0c1c1a7030600041258c0b17e6302418c871305463e2a0d3c0c11e5e0c240d38a9b03be1b3c35d8be49537069c20581830002190c32782e50612022403d805d0d261a3c1258c0717be0f2c0bb854d181e149c59981f50c023c4a0d3c309034e077c1258bde834f190c0c1864b069a16ac00083090112092c5ef8177034e0ffc60483190e260a8c601828b170606f45f5471386122f7c0bb8183000202fc0608f2f011201ec02e80b91e6a1b840de87af17061cfc1458f991805069e5ef840b0d261a3c2a68c0f0a4e2ccc2fe8b3083070fec0d38309080e1b3c20281830e251b3e0f381df17d9060e1fd83090d1e1a4c203854d0c86193c172808900ba092c6078bdf0a4e05dc4ad81f502a61c1c58a879f08ce1b3c606806f030600ec5cf473397c21bae2938fa08c4f13e4320447b87be2fec3038ec30c4e31441f58c4287631ebc39f42a5810a03120d4c087076103361f283e1019906860758208811306a404480c701a2034c06480d517c63d3c184808117d20fe455c408983521a3c0d086eb011202ac30585911eda0c42044c6eb054a02240d481a10a36147c0ce806d0d260c2416e847b0a6e03bc5de81991f9602043ec81d903461f4223dc6930d1e30e423d85508dd70a940d487330dd63ee2399c0890352068428d851f033a1a4c3278643061211f429b80ef1e5e0b94062848902a602045f28c3b171207640bc81bd0fa11bae3478f26854b06a40d0851b0a3e0a9435b80ab034206a428f851b01120a9435b800107ce3dc4205846500f61a4c347830905ba2ad436bc55108f6305c5db82a31ed51ade321864d1f060b74249c4b709210a9620580890352068428d85210a3e1194152800107ce11f42098fbd07961adc24981e5048e2ec2249c61307ce01ec02e84928d6f01ec0ce8ba91ed62ed223ec51b0a3e1a4c32786430d1e0c242a8847d05c91ad605c8eff02910a960d481a1054a102c04483ab8d1e1a44303860b0c6a16b42c78a9b1f210a9628f8bfb06c2182a044c1a101120a941d580aa885302e436f86e30f5a1e7c365873700de001c1a743ab869a06a428d851f0c861a3c348864d0c0e182c2c886350a6e3efc24842a5854a02240d081a900f601741d5800107e22a7420987370f3e1b8c05c81df034a2f8c214853d048e2f7a214c643069a192c2d5868f0d22302c31985850dad0eae1a681a10c96190c303860b0b82169a152c0890352068428d85210a3e119402e82a5033e02aa152c3e3011206a40d0851b0a42147c232807b00ba0a9400084130d6a069405c842907551ad6321834d0c9616ac3758ab6854b01740cf4089869a06a40d0851b0a3e01ec02e86430c9a022401382a506121ad40008c2b0daa0a8c55a80b90e661adc6214ab5833a0b747a147338632119402e86e30f3e3e0236acf710a36147c321864d18361ade29b82dd09211ad6349868f0c0e189c25b8550854b02240d481a10a36009c7b885210a3e119403d805d07c6067c00082a518320c241518be705ba077c7b58bb8854b01740d081a90a3e119428d85210112067c00083e3081601ec349868f06320d3c39987370f5a1e7c3a586e3082a103c1cf85fb017206944368fcb096e1ad20cfc3e30c0e182c3068579156902261a681a1035201ec02e8bfb00020fc435b82a5153a1cdc3cf86e30172077c044830908562f9a044c34d03422fec00083f100f61adc152805d03522a7439b879f0dc602e40cf81a503be1ccc3d686d5033a1a4c1cd8bf11f8a022401c808f073e3ea44d3853d03b12a761f8834d0a3e119402e8a9d06260c641da8e9906a50ed604383b4854b0a8c1528c03181602140778ab99e5e031254ec3f117011ade1a681a117f600041f881a90a36148428f846500f6017435b83ab153a161455c82a3061202e40ef8bde953b01740d081a90a3e119428d8521069a2fec00086b707560fc4321864b0b5601ec1a98ab70e6606940d187ad01721c0c54e4ab9869a3a642c28087076a300c0198276956f0fc478c8ab586a63a9420a43ab87e20d3436f86e30f5a1e7c3a58737081e0d3c1a983b706260eac74c46b7869a06845fd800107e2190c32585ab0352146c290851f08ca01ec02e8319069e1ccc39b87ad0f3e1c0c3a586e3082a1adc0d281a301722a761528f168d6f18342fc86d6834306a4201840703421adc61280ab1537091c60346b78352100c0d0840700020f7c03d805d06122f940ef817715363dc416e8c170d6e2eda54dc1a908060684389c24b180d06860d4840707f206843898c290156091c605471383520fe40d0840700020f7c03d805d06122fa40ef81770e263dc416e8c1b17761ade15186b68e2706840d483f9034f092c60541a18352101c0d380ab0352101c1fc868f0d22) (ReplayFast.packedGroup 6 0x2f6c013805d06123ddc5e28bd507c202e436f86e30f5a1e7c38186ef03ea053429085270fe1180606980d1004e3df45e245ff9e2a0b9229ec0270c9e190c1728f1504962f220d3c4070a7a069a249c05d017211f602e8eac8857184c208441380d210047db81a687e714e424843ab81a2034c35c8fc8833f1a4c0cf42ad804e3e6a139cbb31f2e2f820cfc0831e6206dc01180fd033e0312133c02701a2032406a8be9171a073c5ea419f81c203ac0ee40ad835a1b2a044c05d00fe1afc5ce4027804e031c06980d501123f246148081033e0fec55c4089804e035406480d1016202b4063808900f60174184842b17d22f9c5bf808105163cbc0628be107ee0fec5f28001162a1d043cf86ef04962f7c16e8f8d1759060e2c28b38804f09740138183033f02ac13941838306009c614882b04c630ba0c1c0270816060c1ef83e307ce0f843c18fab0755060e12e819f004e099c05580091f7a0ab403d819d00ba30140c180b903ce2ea41e58c2c83071b843d7873f03063b0c613808900f63e6418b824f18460dac6174267833e102c013825d184a10147c183aa833f102c01380890c96190c3478691069a067c31980ab001216ac1338355180a16142fb8b3884cf184c1aa419f833e102c013868f0d223d620d3c68f0d223d5a0cfc027033e02ac0cf8407034e0b7461041a78802101c0cf8f71069a009c044805d0c86193416e8495034e0fcc14d8267163209b455443f3804e01ec02e80b90dc61e7c39b86ef156e0974133cc2d08e22ed20d3c34d183a30645d983190e3a11c4379873d069d067e1a6840b004e022432586430d1e1a440d386330b56099c0f3800106aa184c6028c2d033e16141ff8b390b9e31221aacb3d0bfa2cea133c027034e0ab403d805d0172099c371879f0e1600247a68b94855b104c0044267804e030420581a71f8e09dc019834d00f6017405c86df0f5a1d2c0cf826708120d541238c1284cf0ecc1db84110c2630c20d3c027080e069c0f38fce834f101c0138fcf004e069c13382ad1eca0a8460242ad834e100401382731f6201ec02e80b90dc61e7c39b86e10f5e1cfc36f87ad0e96022418c8b9d074e0d3c2bc84650c0a3d54306826b15361052139c24b1809069e060802700f63f1c13b8213034e09cc14e8f6284e7009c0cf41a781823f1c13982790802017405c86e30f3e1cdc0cf8f550af2091c5ce8c08833f30140c1c2410559009e04482a7030601a40cf83df034e11ec7d683f300020fb401380ef018a17fc45f447b834e0f7c1a683e907de009c5f98f751855009e6288c43004e146a0d3c3df07c60f9c1f080cd0f06146c7c18027186d067e0c181a7033e060c7b88069054e022403d819d00ba1a4c23d830905ba11f47d6800109260a8c05c86e30f3e1bbc30080ef17e6031404088bf03b2173c4068be7037a2e2a249cc1b17c22ecc077816301f203145cb8081037a2e1223ec07b00ba124c23e82a301721b8c3cf86ef0c020fdc5c1460180ba312c5f4447d88fa31541fb8c408927306c1fb8c1688fb0fec2028c3888f7067c0c18f71011201ec1a682dd08f6180400086b701f2124c23e851f0daa11941518f448c03181c7ba862304c6314a23dc18305ba0c240cf8f71011201ec02e847b00021adc249847d07f20ffc60d8c4305461802249c34d0c861934284849509251ade0c182dd033e3dc4044807b00ba2eec5d98bf305462ee4300c0b9162a0ec4370449380f603e42388b190c023d1223dc34d00f61a4c321868f0c9a101c1fd847b0a9a125460d8bbb153a03e42388b1904da3d1223dc40707f631420cfc183033e069e1848ab4833f069c20581831ee201ec349868f06120b740cf847b0926000435b851f0a36119436b46b780f6017460e873305463c42249cf83187a147c35b851a88f7067c0c182dd0612069c2058f7101121a4c34785090dd615340008f830c0e2f947d785271171067e0c182dd034e190c326834d156211ec0cf8fc10a3e124c28d419f8c0e067c7c7447b95620d340c182dd0612069c2058f7101121a4c321868f0c9a1424375854d092a000454e86071f5e0acc45f826b1059067e02e851f0a361194290819e834f060c7b8807b00ba0c2455a82dd034e2e0400086eb08f60a8c05c86e30f3e1bbc399840317072edc7ca8be48e6701747dd46eb80f6017439982a301721b7c37187ad0f3e1c0c3778f8d0dd51cce02e873317c22ecc5c98706970301742038405187a2edc5f281690a4e2ff4389c1b303e9069e0c182dd06122ad47b8808900f601743898001034e11f41ff8ab1054602e436f86e10dc61eb43d7879f0e061cfc39b86ef156e119428c8521162a2f9c5dc816303e92c5618c8f98956f0d3c0088319029e2ee2558c18305ba0c247b88be11766058c07c8bf5172d11f67e08c1c834f0d34044807b00ba190c326850908fa125415180b90dbe1b8c3d6879f0e061cdc0d384710dd71bac5d6471383060b7418484070e262fb45df816301f22e5c0dc81bd17fd1c4e326818305ba190c1a68407092a102c184868f0d26153455a8f71011201ec02e847d0e2602e454e826d1666143c58c4a9d95622a6e2878aa88e2710040c182dd06122ad402e86e30f3e1bbc3898be71772058c07c847102911c4e371879f0e6e1b843d7873f03060b7405f80c100d2022403d805d0632)) (q (ReplayFast.packedGroup 6 0x20405140a181020282053c081014d055e03381568363020c0d841b5810606d2004c39b001103361f180cc8b7f19ac2df46b9804e2dd235bc02716e11ace0138b6e8bff009c5b5453d804e2da226cc02716cd11f60138b648827009c5b143cb804e2d6a1b2c02716b10d560138b568667009c5b942a98bda1a6a145c7990e3109ce3578e90833f12f405cc66d0cfd02ce05981bd037633ba059cd1b038235ba03ac04700ca3d42037c06b06c901b6122824b1975002632786430bfe002201bc0b9031d002618486930c9e190c3478f2f05ca01bc0738009010a3c241458f2b04ee0b3c0ec82b3003a00ec03a82731eba061c3418037031e26dc4d389d9132e27a44f584db09b2178417e8f3c806f193c1678037073e263417489ba806f264c17489dc801301bc07386430c9e0b9479783090d26192c348803703b2002405983cb00da16ac000803b1eba20640db83d9033d02e605c86f1034627944f4419f8a12063c34981d901ce193c347869100760b447ae89a713b2265c4db84d913ca0bf44f48eb3056626142f28f3d0b9627aa059c693061207640738f2f007602cc7ae881881730d542fc8b3881670c240c786cf0d2607640738f2f00fe193c01d82d11eba265c4ec881709b6303c5f68c1d17220a8417380cb1e6900de07386430c9e0b9479783090d2600dc790803b03ad00de0738081018a011c18486930c9e192c326828f00763d4411181d702a200d4051835706660cb2004c6430c9e0b9479783090d26192c34881d900120f2c03685ab000202cc2e78c0317c22e1460b81bd0b0a20544eb81b7073e0f644da40098d260c240ec806f01ce190c32782e51e5e1a3c3488009178a2f640598b7d1eee0f645ea854d0a4e0ef405c89b280131a4c18481d900de039c321864f05ca3cbc0048037033e2fb201bc69303b2039c01b819f89b6203405cc03b1eb900de0608c1d05521acc5c8400986121b3c03780e71e5e01fc06283df006e2f7c5f68be116fe018415084db0b9e00247bb8405055a2fa45f280b9077a0c6437483a101571cac3a2403786121b3c0378f2f006e190c32782e51e5e01bc07380c50d260c240ec807f0d2202ac2e780091eee10141568baf00763d744d0826b04da25fc79a829702b2060e0258ec48077012401d40ab8d261a446018b85037a093460f838b18360f641de89b0806f039c06283df06121b3c03f84db073e303c60e8b9100c20a840de80cb1e4a3cd401b815900e901be0138b6300de3c2411f8b6080df009c5b1806116ba0c245af81df1e5e01fc5b282a108fa14f404080e10826031400083df030606dc35d806f01562da20c1c001004e2d8c184864b0c861d0c0cf81cf16d216ac0c1419f804e2dc45af86930d1e2db42a6819e8a7b0c240138b5f16ba1a4c34881d916ae14f40de8743103206dc5b683d9077a26da23ec02716ca2d745af81df0d2611f42e7808101822dd40ec8b570d67181c0de82b31e6e1ff2300c42307a514f60138b5f031e1a4c0ec8b57037a276223ec02716c62d9415085cf08262dd2139c6930d2209cc1ec42a98552307223dc083036d104e03f8061004e3ddc5b6806f07c202e4371879f0e16104c11b820b041e09dc5b24413804e15e4302860b0c4610145b9857f16d10eae0a8810a855f0d8424842ad855a2fa40678b7e855b03640658b8c8553173c632427386fe0f6a134c6e50171099e2688550839f03bc1fb80c4836f03bc0d3c3f90189067e2938b3282df10b42a840b3855e063a055c0b90dc61e7c3858f4c80df009c5af80d916d900ee0c08074804f00ec29e82dd004e01bc1848f4301660ffc0cf406f804e01bc29e40278a7a3dc4347816f004e0c440e783a5015607347b98f40815714f401380ab02de020c0348f310d1e0c440fd80c5080e0b7401d8bb503d230b2013c16f0a7a0b747b88309033e009c0598407000105be29e82dd1ee200ec7a18c35055a0c240d340278076009c3598f490b9e3d4a059c083036e03cc79881b91e2a00ec0598f9703d22fb2059cbad03c62efa036c40717f500ee01d853d00da01be20980aa80db00ec556853d05ba3dc4043830900da3cc40db847d033e06e4079840104e60a8c000406d80762ab429e8bf306120b747b880691d86021c01386b300ba2f446008bcb175611ec0b4806d01720a8c1368bdd0d723b64303406d80ba1b7c37187ad0f3e1b2c37786bd00dd00ee01386b30a7a3dc416e803b04ce3c8c30080831e6206dc1d581b901e60c247bb82730b9e000201dc53d05ba3dc434786b70daa3cc47af81b900da0c440e783a502de00ec15481cc807702cc01386b3174630545c3803b02ba09a4753416f976a0a6c5d9406d8daa020c0db80f31e6206e47af80270d6601b4349868f0612067c0b78b9904e60774151826d04d2000449789051eee101c04f82b30a9a24a4499870512611b5601386b3055a2f2c14d826d04d22f341848f770d72181c7d782b310451ae65ea8bc517561a4c321868f0c9a101c2028bd9092a15347c28bd08d6f14f4034805d0d1e1adc0418f31036e03cc23e831103f603141ef86b9017201f403f8fb28d730174371879f0dde273c16e806d18ce2ed223ec083036e03cc79881b905ba3dc4034805d0612067c0b78273017e0f7c03e8f35017211f45d646b78a7a0b747b8802717a60ab46008bab02d2) (ReplayFast.packedGroup 6 0x1fc5b244cd8de212cc262c6ff00f2056c409807b039201fc38e84c516ca2322262c15b10260be447084c509a6224c08887ee89671bc425988930cb613343b686d6899b12cc44987c905f2238403f807d099a1bf42ea82f90d0a238237ec2f90b922382266c6890de2056c40982f911c201ec03c8497099a232426984b90fde22ac088843903921bf422844cd8d121bc40ad881305f2238403d8079099a072408887ef09822d8a266c15b10260be447084cd03da2ed2266c7010f02125c37882f917662382259c6f102b6204c17c88e100f601e43e686891176125c26284b3099a232445587ef0a1e07b477a81c70df61de245dc7cd16ea14045b6887a8f9b1bc43b686d700fe01f431b8b5c8edb056c5c346f182b6204c27688ba89c303f40da415b89c2232427f82f911c21a9c0ad87cd00ee2eba270c15b11760be4470807b00fe01f427384e10eda1dbc3ac86f10e0a2efc449843b15622f142eac6a511b6175446b4bc585f223842e4819f0cfe22ac32284990ade0cbc2274ab18bb2179c2f688db156221ea5dfc07f00f622ec27384e10ede1c140ad850316eb0be44708b750682172422d8aa98ca215ba0adc8bb05f2238403d807f1552232427384e10e3a1f240ad889309662d8e62b88aa82b7143424b84e700fe01ec270876b0ef214b43b6872d05f2238421d8b6302b612f4455415b892e0be4470866908ea056c5da4aa985f2238445d807b00fe12e426288ab112619a42888aa90e3a2ef63e486a0976b13543f74bb38a5a12f428788aa97631aa434d4baf83fe2eb62a8854b036e0c425d4c5e70c692e8e17c86a911c12e8636086c50c3d2e7e329857497331c2c36b4b978cda1a0a5cac50d1727139c2964b8d840a1abc2a845d58bb617525bac07f00fa17642f38b7511b52e062e3856e96fb17cc34e4b698cea12525b3c341087e117a434c34108c52146357854682df1aac0b742f985f20ba477388508e531b0438285d68e4b10fc22e47158dde1c5217cc2f911751be62848ef089c7130c22d42fb868e15d217cc2f909da13a45b442f9821a01ec03f807911762df434482fb0392204c43482f90e521c745548b6685f71be43928b7d0d1201ec03e88bb00fe3b7c271863f05f621a25becb8116fa2e1e4098b83860221a25becb8116fa214417e8868970322ec086865900f601fc03c86cf0dae3b7c37f8aa903922da65b4889296fb22ec0868133024a224c3f784a916c52d9e5b3889296eb235c2eac5f70ba90be603d807d05f12dce37f86d696e319d40a984bf091d2dbe33a8153096a123a5b6c5dd11ad2dae1a08ec896d3204c5b3c133024e214417587ee96cb22ec270c50d09c12d8e03d807f155210ec5b0c76d16bf1d642284b5d8bae235a5adc6ad0d352d66098846096af156c2ac803496771bbc3674aa989d22aa20fec1fd01892ce62058b158986151a55bc07b00fe139427d8ab695730acc1884ab791762aa44494ab59ef219f2558c07f00f210341e24aad8d5e1a6a554c43b09c52a7600d82329537141476b80c5010207624f5c053014527963cd87348363100c24181b103fa145a4e7c0ed034d0fae02f847107d63aec0a749b1838602324d0c4ff03b925fe01f8351015b02b47c34933808e028a497c103036920ae2f883da902f02fc303454f89a215262a786970a9120560678043078602423f8c5030d350c9e19383250cad1f0609e850303b11ef615d82ce8e3f1c7c16647bb80720f0c7c38ea1011d1ee6187869a8f6f006c1e647b58c460ada3d9c38d032918b603380c48c5718b4315869a8f6307c404647af808e039c79c828f056e029418585e91d391eb6185869a8f4f12c43cfc43f1df91e66294840e8f230c541a7401380260d423c5c4070c111e1e17082d90cad1e0e1e1808e8eff362c1c28d808a4b14a40f941b38a4a11a40f981b302911df6238814e8eeb1a541884771863601ba3b3c31506a11d961fb806e8ec710b431a475d884618d23a9c33f0bda3b542b746db83be07c636d86e103e10c860768208863f0c8418f86568e930c3434d418981ca062402483cc8e8f1b5c391852a8e8b012c1e647438e1e0d42044c3e901111d061f28bf68e7f01fc7cc473780fe2c5237ac0631e990fae1f586f4839f01ac0e7473383c23e7a398c07918c1009e0138742812301e4048426f80fa09ba0d5c07b035506be03d81ae86a3018c1a8408d80f202321d1c07f07450d3e031834e86a7018c1a9423780c208da0a7c05f029d052602f81488297017c0a5414d80be05320a3c05f028d0e8603f83a0811f01e4047409380f2024a166c65d0599115632d845488a7196c22944518cb611421d3c07f074d113e32d844e84e301f4138403b80ce00ea396c7a70ec51b563da86d48df71ed437d472b8f5a3e4a00ac7ad00291c8639687208e371cb438d47018e5a1c02391c77f0ef91c763bf87708e331dfc3b2470b8efe1d72384c77f0e911bfe3bf86fe8e0b1e643c546f18f321d1a377c7c10f0d1bae39587748dd31cac3b346e58e561d4a371c7910e451b863c887088dbf1ebc398468d8f7a1a3236bc7bb0d191b563d9868c8d9f1ec434646c18f721a32358c7b70d19005635880148d7b03e402f86c08d771a9476e40a9810202a2052c08101490ebe04383ae8767021c1d9423b80d208ea13bc08504ed09d604282748147)))) (q (q (q (ReplayFast.packedGroup 6 0x116a7b4c4bf091910a62148003001e02b27b2c65505c93d6e0258f5a9ec7038c0534c67841e319a6e5ca230bc62c3a687c305060e28025d9cd0f1766372a63acd471902057c63a4c6f89f6117249ccc6f09d213d449c4c6f928a13b447a417582ea31ba7afc0ef01d615227acc6730aae16827abc11509893c0e2418f029eab019406e8eb09ea714a420a493381ba24ca0e2c4ed0389157e2af80348f3b19843ce869c9ea313bc2528ab49e9f1ab43194f4d82123c127a4c3ff0a353d0e043806705c60b6c77c8657065600d27a0c6450c96194479dcef90475352e63a81691a953cde24e84a109462c1a35fc07b00c6119c0f386bf0f21221e79b888d093e221a79bc4a50936228a79ac43507213c9e3f484a51e4b17243fc4f2389d210ec22745378a6e145a3d8c0cb0f61343e0e181bb1a1d3c8623887e09e331e6c0464f178ade371632884608dd7155c2b745138a261bac379403982c6034407c80389a33059c0f081f48bff00242ff4d0989d22fda01cc1bd0071330639c873b1d722f0c0058148990f155c2b845a98ca2191424845a5998232ba047c5a90c8a169201cc039011e1b64785814698e731cc6e281c11a3131ce0e181bb1a1131c6330869c98db17c404f83dc96eb07945ba4c6b98d631cc63481bd18e131ae6358c6d0382321a635c1c3037631aa788c7230d0a14b408681eb032117262e48e8a8dbf179c2b746cd807e3e1c19886df0d993a7603380651d393c2617388429dff1ddc7448c56899313247764ef58bde1a6a613c66d184d3ba608984549dbb10e42274ed780d2019476accd11d8b092c7184eaf8cde38a24bfc31512fd08f611e824119793ab6035806700ca3344641846b19913a9e061851a98f705b463d4e9d9a8e3a740b88ea182ca31ba74ec0671a8e019474ccc7b02be31ca6a3c17702e605a46a3470d846e1c340a74e918f1a1dda745c66f184d330611e8cc0973f17bc1168b9f059d38a6034806705760b92646c06700ca38a463f8165191938a60bb81691b2d362e2ab85a69adf01a46b7825d04ae38126b7c06900ca328c1288c949ad31b4439c8fa7069d355618e83ae835f136c0d74cbb83ca03e40a74c67854208da632c34b00aa15d2630c1d91ebe268262ac06702ae00a4062476980d208ec01580c4838f137c3b481c698a3198c33e4c4b887e312633a86568ecb0e543b283988edf13fc2a6463b8bb614343b7863d0c76174478d869c98831814000476f8a1a176c3b784dc898b13bc2624c3d83b2075c02780a49843155c610448b8cea122a26ec4e70a1a1372618c5f50aaa1742617c337068a00d2616c053015130ae2d888e2985319ac613c6a90d01309604080850bde08b414b47618b9e38a23aac7550ec211d2611c26b117d30862de856e8e2b15bc2bb8553044a174c38a8284983f074c3dc4c1d8a22143c45c4747881a1d1a60dc2b706212326464852c972f12f45cb4c1997322fe260bc4cf0d05305625c8b96884f13f42134c13840a0c42608c4210aa1303e2f3869a981b07dc0ec4c0b8a0a0f625fdc5e517f530262f9869e980f198433e44278bd2109a602c5dd1065300e27c84ed10ed2fa6040808505662fa25fec08101062ff2600c4fb095e1c925ffcd65037a338a213c0870102109c1ec4be3810a2f8c5ff81bd038235a25ffcbe30102021467381bb1a292ff627f81ff03b12fee2ef887e97f3129c5fbc43b08a12fd621c849d08a11d7e390875e8f830204014801901061f040ea4bf3834623125f8c40b17d71b04362861897d317ac14a47978f2e1b025f1c081010a020c6828dc1038635525f0c26b1676174a5efc7bf0d3d2f762ed85e110fd2f6e41085df10ad2f565ea88e50bc620ca5eac5db0bbe20d2398c0391f0e3a8439846c78d8e11425e6c081010607dc0ea4bc9838606ec6864bc581760ada5afcb5f0d612efe5cc844e956b196455a4bb58cda13047714bb38382347a5d7c21904752eb602980a497471f0c5b6421f843e088432b4b878a7214725c1c0ef08692dd607c86b496db199c34f4b6581d603125b1cb631982092c713474581ca1d125b1c25f048a09746574b5d86b200d255bc3bd077233aa558c61b11c31b143d440ad815a0d3a0b5ccf302d6337246dcf6909bd235e02a813c91931c8c36b46b580be1ad245dc059006922ae339865681330ac42f880990529224e0f08f1102991dbe38e87c90ede1c142fb85d10c721a7243dc0e10149204e74586a08fdf141404f81dc8f9b13442a547018e020c423c7c5b10c351a2e34586850a1e1d543c6ce890d391e0626a8eae8edb081427d8bac8e0306dc2a846fd8d16126477446f18bf2186a342c43909321142262c4390989175662b85c58a5a133639187c8898b126462b84510eb21f12259c12d05a10f1627d845a839319bc2e281418d4a1a0209dc141003604ea0adc15b10262e0c0e442f98bee1a7a0e4c2f90f1a131417c878d174613343c7870100f601e40ad88130de20724086871d0e0a17544648ab710d21b0432d889285f30be447084b30eda0f1435385d511910f1625983c5099b1bc437f807902b6204c03d81c703d61c7426285d511922adc0b7855111b610842f0887a898b1bc426243c589661c7438486ff0de2056c409807b00fe01e40e381eb099a17544648ab70aa2102c21083c510f5175603d86f10e3a) (ReplayFast.packedGroup 6 0x13ac5644add95fe13d456e42678842099a853c43b087a2bea803c6ad200d42962758ae09d1f13ac747455f8aba157a300c5e9067a18026a6cd4d08e92bc624f84a515e1428e24f84a5143942865e7891ca13f2f3c81c509d893e12ac4a7509b86c20e3a779c6751de54266254849b12a1425e3968474a12b172c3c05093833a075a848c5c3033d17162e286a0985316b461446bb8cda12f435d4e919d2214b2847c50d0a1e2c6a846c4ef143d422e286850f129d3afe2fe8ebea11313bc2738a66979f0cf4820441988322f3a843c63503060e4a842c32700dd420e24784910806146a840c32f0e5d41fe2b78059046541f62228e9ea0f711141ac832ca00b1de43e19004a0f30aac30d48e191c2301a83bc4450cad41c63ac907108a141d676f84dea0e708c41695071821a0b42837c1f703294016334850f200941b62878fce80a7418402981daa0d70d142b9506989ea2b8a833c33f07a5419627884ef14b1418e36a87c30d392e062ab8fe68e5f179c5c0433186c20e5a00ac0150e5e0cc282fc5570ae53f9e1b08fe69fd7179c7f5504b8bce15da80ad01520bd288e82585e50bba288a825cac50bbe28427facff5209627f2830c1d703b6037c052505fa0be13c42738abea0bf2b042758afc9157155c4554a37946e17742ef8a12946f2b842f28a369b97372c2ed85df144941761558284a0b713bc2748b36a0b301940338198a0af139c57f505580ce01940cb50538a1a2a02828c5550bea174a539c50f0a1a29ca827d04f123e128c53a504f8956127c48d504d8bee1e72825c5e514bd412627884e714b5411e48984a1145541164b084a11639410e041808103b53a3e3678edf1d1d1d1e27887469fbb17dc6384f6b887e140c7b5463b873e18ea59ec43f1ed5285e50b85dd0bbe176c50c4a339fba1a72518ca31167a177c5194a318bb6178c5184a419482177c2ed8a449487290c2ee85df1435290e52185e515d9410628181270996118a80dc127203540fe1a0902aa07b17b47ea4aeb8a1e127c3ce4639842e08ca2e8c5f70ba218e434f4a4196a6178c5214a17942e2bac2f28a40a0770c741d9478d8d9e199c2fc850f0f19285e2f085e3142d2b6627884e715b1276627984e713b140e681c84eb09ce2b9281ccb3709e22b7281bc303131140d602780e1014140ce288850d164940c68188b3709da278a818c4e709e62772817ca5d09d629fa816d02d132a13b453f502d89ce13cc4c9502b8bce155c2dc856ea05319c432b5027951a13cc4cd5025a04a26ec27889e2a04b13e42798ae4a047408c52e84f91329408e27884f313192db62fe8ff71e362db250fca1f09ce28827a7c5eb1e9d408681084e709da2702810cafd09e626fa766cecd180d407e21d901d88722c72320c4f70c81025e2828096a03707dc0ee501982261142802c69d200a14aa320c4e909de2752163c2c70c81405e27484ef14fd405627484f509de2b52809c4a516bd404606f80a0a01f10b42a7500d8a1e1a72805c08b1335130633982e48173130405c4bbf8cb62efa804c65b0dae1c2c5fa50079db20c42802c40b200717cc317500180a202a27ffc6ad0c5d3ff6102854a9ff71b043828ff69ff316e47ac4ff78aaa17f42e84ff58bbe17744f84c098b5a30243174709885a18ba1e3c08b0dae1c241e34ff38b8e15c27f8cff11fe626b427889c09fe713cc27c8ac09fe313d427784f713653fbe02880a29fdb272427c8ac89ac7358c6bc81bd19f13fae2ab85b90ae13fa6617856e9f5b19b47d64b99973211527f3c6710b413f961c7804d072d272e24d89ca9fc7126c5904fe18a1a23221e4c50107920fd422d844107693f6605f8fd89fbf047c01a4fdd899a14aa765c52d1d9619f25acc50106922d627edc8cf0a1e22ca7d6c6a91f593e6622280349f03054c7b442219f323e02109c221042615c27ecc27700660ed27ebc447006931462d78c509fab0cfc6104fd38bf216bc5174b619f8610ec2528b608dd71c2c22945bb8b761baa7e8c5bb18513f3e33385f90d392c265848b0e9f9b13547764b098bf22c227e4c5f70bfa2d0a7e3c5f70bfa2c2a7e2c50d0a1e2bc27c5c5f71f153f0e21d84dc9f83111c32b4fbf8a222c7a7dec0fb05c93eee223815516d13ee62fe8a2e9f6f036c7e14fb585da247a7d9c2b105313ec617689229f5f1c2c3d58c069f5b125c3414fab8bee28ba7d4c22f0ae93e9e21185c7067e0e4a7d0c6590cb629c27cfc5570b7a15c27cec5f916d93d3e1598f4e93470bf418289a29127017c4494f9b8afe1e727ccc2fd060a269a7cac999060229527c9c195070606427c8c49f12853e3e17e8305133d3e363828c309f1717f45484f8580de0e3a7c1c4a5093229f27c0ca530602265a7bec4a5094e249a0e3c4ed038d318627f8c608367078c0d94f7788020ed235fc3ef0d7d35a606a8d688d1719a434543eb83d20faa044c0d501113d560408f54838b0c040e24bf989d22fe231dc5f70c7506be0f381ae8f07033c3c149b1808226c23b1c6ab0ec51d762f4875c8f77033c3dd474181b21d0239fc3ed0e7d1cde1f487368deb0a8c37a44e389f6138a636c50518d92ae63568ab89863176c618468589de1a12754c6a71d513d062c68f40982b1a9c60a4c058bca30127bac65d05fa1b027b9c1ff0edd2fd60898bf49edb0a9c1884f6b8962)) (q (ReplayFast.packedGroup 6 0x17dc33082f90f8e1b147b6431d80b20c72396c7790f8614ac307869c8857036c215472787c611ac3c841a781d201940d346fb87d20c641a745d583d21df226ac3410bde3082237c6d11f0d0bde26a82f70df6125c23784b305d2203c287806b00d2204c2d685a70b66213a26ac2f705d2210a17bc2f7116a1bec2ea84d50fc1175678482f785ee1724173885a85ef12cc79285d5021a172442d8c57098a21c43e1889b0e4e049c17b881d0346230a2eacf250df6125c259806700ca06440f5872d119e07dc40e84f30ba91cb626a86fb8186147423784b300ce019437d81970e5a1ffc79284a102e51ffe77188b48e5b019c03281970e5a1f8425581728e5b019c032819700d2127c0b9872d1d8a3ab237dc023002e1bec09e813f00ce019444646fb91a617243ff8843116a227c086806700ca0bac3f081270332218c40481eb1de2071437d87c28fff234c2e480c30a3a12cc03380231d5a1ffc461880b0ff2049c40e81b5118e20e42358de1034621c241cc0671d5a01a41258d9e901712840b48db28fff0ba475685c90966019c42d849f1b66202c3ff812711bd202e4238023037206d46f081a3107111d627384f3101511be23782e908e91f2621c847288df12cc33a88430186147428788a3096619d4421850f0186147423a849f00d2019c03287c91c6232b46cf8813108611bc24f85ad107e237e0b487d4907f210c28784cb11d220fa3e4c7c90ce6213a3e4c5851f3511d623a85c910b511d625984750b9219d446780c30a3a226c27788b51ad201ac0348e2b1c6239a446f87c30f921d5c5fa87f891bf197c34e85850ce6237a715c4b308ea172433a88cf116a226c6b4865f09ae1a843e4c4ef00ce01943e187c90eae3c42474c4ef00d6019447487c30f921d5c391844f1ee614aa474c65f0d41234e259850f0a1a227a396c50f0fc111d633a865d0cbe191c25988d30b9222d462b88710f8a1f2417e872d0e4623a44418efd092e132c3fc88c3087a139c23a81650a5923a632f864509e23cfc2f088e919930d0439748d38cde233e28788b4918f143c451c06b00d20194664824b1c5522360fb819890971424409480f80d2019c3f4c6530c8a0b92259c4b311a6072446744b3804a40cc46390bf0cc60ba4176884b0fd20aec77784b305a2429c407888d021a228c44384f708721b1e363867ca1df17ac35682b30c6140ce174884b204319cc71448cf919e01a42e488d305d20bb442587e9057612cc7798e29110e19cc7e988c69b8b17bc6e285749ee70cbc20583929e1f0d046104d6988ca221c44d849911a519b62ce823a897319b425c482b813e20aa300c5010c0133063578f728c83190481042fb8bda0bea4d8c0cb13611db62f7903289a719bc26947158bbe1c520f8c17103e11cce02f8f0e87af1abc3b643d580be3302056c3d70d320f52002c1631ad23ae43998011000a02b2876c04b1dd5133629584cd0d4119fe15880c4897312e433f50bb8b5e42ea7fec4c71ff943ae305862e95db43ac5a985e115d943ae2ed85dd15dd43a613b82969f670bb41748918812b02547d950e78102021c1ed50e582aa0b927e0d0c91f81438e0a882e4a1c3191c324810aa0930374052502fa09240ba86fc559067615ba86ec4e909ea21da865c675092142be33090ae8b37166c32b50ad8ce6169a83fc4431e0940ce2ad82290ae1084e109827683bb07740ec80fd11ad3f1602b813c966f40cc7e28b36a0ef156c6965047888a0cb271dc67520ed383e11890ca9a9708cc698c2111de513660ee81d9023a34c2142c26b05090d568238a38839b13640e683549a63020c01a4ae595ca2c1c2788ac895cb13bc27a8ae49a5b179c7f9431d810e0c72693cd271c7634c413f8e129a4f349c13d82831a59349e693827d1c1d073679581cd04fa11f23c1c0430f050856329821520fd05ce6a5817302be320274ac26b1d292a760178a9c963b2c748568b2c978f2f1c0ec431d863a00d286dc3b30ab20c742ba4a0786060bf4503414981ea052286cc661156909be2e7826ea1af195416850d58422434e0ab82e4a0fb31247e0907c9f4319747d050af8cd242ba868c44902020b42853c23b1de5397672e8e37048e33625bac47116e9312615d8c48a03b429c80e4affa14e407457f50cb9d3e0af486550cf8ce6432432b50cd85ca041432b50cb823a0b427e0c6751f810afe08e8034857b0af415f8034902719844098c06a1930b04864419382a2064a864c2c30069431e642847119953f162878b1c95fb3f1457e50c58cea111c1618656a187140c7428035023e1172845cf0503b5302e04f8c0a95fb2bcc2888afc92b7422c4ad851112a110a6031842896c72d8c131825f049a328a860c0ff0202195a415c505105542fe2d988c6a17b02540ec50bb8bc22ad285cc4ff155942de251894aa16b2c4c4ba849d165d287601490429213242424d84a91215242650e84a3121142ce21d84e920e942c65138a2b093a244a857c667165142b61cf8ad2963710ec21c8b1a981319843d187c3181219f2558c5f71562301a855c4d102dd304625b8c10a087006409e9042a153133c0b74ea98b963aa283ad0750d9d35363348d4d0d393db67b6861a8cd719ac35384cf0b8619fa46dc6690a2210f446d869c8d0702fc28f44d38d4e134c3414c178d4e305a56ecadd09d2) (ReplayFast.packedGroup 6 0x1ab42f3869b061207321b7c0bb005200640e9820909f604e2140c1410b6a0bb43fb41418cd623143358281103e05043fd84b911aa21cc1b78c25106e3b9c3de810d0266089444e8bf90eb60a2c47385df04be0a121b7c66b10ba19ac0a082e70ff50a0633581410ff612e446a80c10176020c0dc81ed0412146c2868bf31b99050606084b90a3619ac4738281097230a44628885073e0504281881f11aa021c0418873034614346ed4141897219ac46288d50a1a19ac14085ad028212e4614836f110a30ac46a88c509ce030404080830a3631cc4758bff081a34f46ee8c4f0a5e07ac0de881f024e0752639c0c1005a0d048158b3d00dd30ae040802918562174096887321160c0440f4c2b8102020c1828c0d103d0dbe06080bb005a10d41b3836f06e62cf4815876498530a04613c5010e2d22f6043808107b30cfc05642818cd612e40a088e711aa227432d80c1010e020404288c50a36143421d88bd0c0e0f644428e9b073e390c69c828121fd0f6644e850d0cb6021c04185e907b2207c613887303460c046ed85cd2165309e40f8085010637445f9c1a310e522f644e88c50876235428680c10a36196c43988bd0346207c5f988850bda0f625f9c087010a3a6c1cf82f31c850f6604380810a0a0f6245ec087010a020c6e88de50b9e376a1ecc3d906ce439a335c141018200b42d68c29184e01ba25cc141018200b42d688bd097219ac03748bd917a30ac41b8427110a0214473808101062ff440f808b10e609ac5f98d0498572fa445ec8bd185620dc4738bfd103e21cc18086af11d62ffc0a080c10c0e17dc00085ef0d3613ec27e889d110a23141b0865b203a068c7474c2b90e6239c5fe881f11d60304042808304d617dc3038bf31ba922f606085ad117a1aac21685e721d5308e32486530b412ffe2ed88e69197020404285ef05291e165ff8d5088af34446de81c11ac9114e456850f11950bbe127826104b638120a0c2630182021401585ad05de050411d84530392239c47188731ab21e14612883704d6182c22b4785803200ac5f4823288a70bbc22947178bda0cfc873471598462192371c26b10ca0e7c42f445788ae15f42bd8e1888af39042bf8e1c82830bbc2d6845308ae19bc0a04457854e0bbc22b84528c4b0704689445785de238c47385e7005608ec06080850b5a1ab45f48873106e0bfc1358c2b21d617f41bf871488a716b474588bc85df16b47ac90fb0b5a3d6437182a705de0064042802b0bce40ac7f58625065e08945f482331d160aec473883710e60b442ef826b050a043423e87170d3622ac3ac84e508ae10dc229889c8dc70bbc87d8be9010a07244738873106e09ac12f8cb28b6f1ab45d442ef817600641e681590af200ac87d860d1fd616dc3c286e317d208cc16282ee985732d42bf8ca0917b30ac475487d98e634c231dc8dd1196236445e863b10f943fe5f48836a1fb033c1de8410996332842e78cb0a1f7030430341f3837a07ca87cc73b06a143de41a88e504d621ba87ac5ed0add42964e484ef13c52cce20083ae95b32b648528b329f5317bc1a58fa8a1e70a5c878c0e10145277e2ad822905f527664ec89df09da2cca85fc52703c607d2858c183062141264b4840d128140ce173894c9f830dd424a4faf86ba12427cdc0f502953dce0ff854a87a30f444f54f6d808e066a792c88711693c4620385a09e132c04255894892c7129425489629de32724089899a9dc71294254896696cb2d943174ecf886218d240ec5f5103a30c2762c32907693b0686080349d5b0b948668c4b02ad0a1617f82848b57195c16b85aa8153013c0544ea18bde08b46434e698bde15c2713cfc100692d962038b648b4b389c2d28c9e9c4f389c12382411c29389e70682531c4d36e60f281e71b71393e0f281df03ce366a71fc69903b138ae21f867502a612426e1c50d18e1142e332850b1d9d1ffe28187fe808f011c8244b6f887e2dba6cfcc0109f612bc6b6c05708b535ae20386069acf17b42bb4d5f8a061182681c1c30376340a6accd5904be09641268e049ab3356411f82511c4d356670a82451c19355e28084629a2f151c076854a9a0f341c0e081bb1a2d341e68381c31b8534c66988cec98df31bc6724d5399e6357c0de8d729a6b355c0de8d6a9a6335b40de8d5898df354c0de8d6697eb070c0e08dce8c73012c31c403d807a3e1a5c9c16502ee05ec640421f843e09da50cc591047528562618c6e91d305c40f58d471d41237e1f383f11a691ba60f086e88e2707840b286e98e26051a36ec04b046617bc2b744ad8a521e0c25686e90db9149606c8524919f040c0ab48c780923b02461c3fd064601ba451c2bb00aa0b4244fcf410d8615d2446c153033121c62858b92904b209450d85bb05d227c2353c3e1082112e635384b8904b16b47454681857a00d408c82d08b7716b43408a1b0cde050450c87bd0b7616c450a46818b6616d450a8a191fd616ee33985ad104a209c2dd8a190282286c815822b185e3b9c08c88708b7719cc15d85ad104a209c2da8a1b04561a0434a868f0b7622ac7738101185d21c6176890690c710e424d8faf08a1213e15d8d31214d211e09684cb08bd20fe0998ee690732424858481d87721862405ce4f1a6e09d413e8e3e8fff3a1422d477d8be628ba2c4c5550bee19842c482f88ef3))) (q (q (ReplayFast.packedGroup 6 0xee435345a582a2065a2a9c0d5082a3d1c7c342cb85961042297cbaf0d860a5a008c6b507aa00441a742ef85de38341318c9485df095c12c8cae84b72df431842438b4a090c177852f0b4a090c1778c968487169412a825b0486328a297c24919290f1e0d188da8283351c4748e98816713dc27c8ac28043175c05985bb0042050432c8be90c223b9c777812d0e520f1c41988310ffa208c4148819034610ec2ee8e8e878f02cc5f480210c223bbc773812d100e1ca42eb85bb0282196429785df0c7a21ac2a988032056217c197839f078d14be0598be9004218447778ee7025a201c394810d0bae16ec0a08659112e23641ec843b205614bc36b832f0dd518f60a080b317d200843088eef1dce04b440387290f7a089432c85df04be3a52308c0b317d2175c0a08019005608cc7f582e910a5175e2d9814085b710fc814428b86ce15ba059c5bb0042050432c85d705b62f5414583b709d630ac44c8835087602cc437881b05fe2f345fe810d2026234225cc88b10760bfc410428b851621fc81e880c85170a2c440903d0c790a2e16d8bd50bae05042d7882509721f6c1458553a07a21aa145c5ad02821c5c112865905fe09ac36786c10dde0a2c14286110ba6154c19f90f48e2f0cfc6b344b989ca1c5c25c4825828216bc4188819a07a2092406c14111ca16bc46c47db828216d444042db8bde175c2dd80210b5a18f416d8c2101820da43ed42db81820b6c3edc6071eb10b6e61285ef0102021414a8c210182021c01680290032020c1b683610892203428f80270fb60b6c455480d8ce6155c06088018c0e168a3edc1970332307c09f463d828216d42d988dc8baf008406080bb005616b461385d70fb617bc61484cb068210d442c863d1842194c85347db9856309c2dd802106824104059881a8baf1c5401045bb804216ec2eb8715825a3b9a2ebc5d717d21c5429785bb0bae00840a085ad0d5a3bbc39487db100e196436a87c30cc21a7c2f985e70c611f6e2dd80211dde1ca42eb88070f7a089438a852f054e22fc432882d0282196474a4729909a200c17f87fc8e2b0f642eb44dd89ba2102371c6e30936129445346e39112127c447463d8ae61b741cc4601983a22822ebc5d70281072e181808b022a072a2ebc5b5118116ee5f9884889bb126c42244d984663faa1b7c43909361142140c1151ac500860108280816720d487b880d110100862dd88bf028202cc00c836f010200ac010802d09ba136427f85bb119a141404181d5026604345f986010cb2309443688970fe614bc41982ff183116ee059801906de02040158021005a137426c850509fe020c0ea8133021a2fcc30081410b76218443288670bae217a2ddc0b300320dbc040802b004200b426e84d90a0a309427f808303aa04cc0868bf30c0205042dd882d104a20bc41485d7873e2d822ddc0b300320dbc040802b004200b426e84d90a0a309429784ff01060754099810d17e618040a0865905fe175c2dd87db10ea306443c45d785da1f9a2ddc26b05fe02cc00c836f010200ac010802d09ba13642828c250a5e2fcc30081410cb22cec1b78087010a0e7c04080b3003200ac010802d09ba13642828c250a5e1a5c0418e3f0b5a3a5c2eb85f30aa618c47f9818304c632da26ec36f0f8202ce1ec8bf306de00a400c80b3026e2002059c0b30bce0f641b78bf30c02050432c8c250a5e1c542dd8803100a20643fe826b073e0bfc37188110d9e1ca476f863d09b91b8e2f385ad185116ee1b78087010620f42dd88330fa6208c1cf81a317a6371c0f686e3105d20f61b78087010220f443b808b170a1f64436839f1a362e2c0f686e310cd2e161b780810106068c135818f19fe1fcc0f686e3119921de42f826b10fd20f60428083101a217c3ed81a3179637040f686e310f120360438081010a020c0458d2b1a0a0e7c0d1886c8e2b020404287e7101a21dc416808b0e2a34545c281ed11721b8e35584fb0d3502ce1ec8bf306de00a400c813910023094059880d105a1c545f140b386de2fcc1ec8019005204e44008087010a02cc3e88803100a20643fe839f04d635fc0b88de881670dbc040808317c602cc62786e3112e21fc43688330222022c0d18cde8dc71b8c1cf85ba90032124400883d10ae0e7c05943d9810e020421183d8909b0c1c1808c2510451d6e5d98d528c030084040802d003200ac2728c030eb61364300475b90921d6c273842710991806043880d100e13ac3008804900f201c27b84f909e621d4213888e900f201c27a84ef100a109c4084c0389e613b460184271171313e3f387db073e1fca059c0870102020c0598c4f1b8e070c6854c4f810e020404180b31ab530a61a08aa909c521661a080c1017600b442c843518423e1242cc50118511fde1a08b3c8cd713ec261886886df0dbc3358859028230ac17587f6985716d40a04859828216d442c466b86de07ac0a08659017619ac1048be91856313c6398bf3109a1f5c4248821107612ac17f8fe0989f00a42828c4f208531ce639887909ce21da639c4eb09e222e2627c0870c0130ae05d866b04122fa41b780290bb214bc282904318530cf48734bf385d20502445c2fd0606208a3adc84909d620f2335c5ad0612179c3b1452f97f6301441244b9a1ba222c275887486df3b9c1b78c250176020400c8281079a) (ReplayFast.packedGroup 6 0x11c42ea85939d761bea2c5c2dd07c9154e1f28029005e09dc673829b19d220c4634823b082f164440c43ed8b2e166a1f2cce50542339c1d6c02f04ed0e8e675836b04c1073e1f3840b19de033c38685cf062e0e8a0bcc3e707e20fb46788ced19de021c0e7405b99da016c2c28ce50d9617e43a0405b8a4e07ac2848ced062a0f8c06a840b06a21cec3a787410c1e33dc1c68cf30a92119c2fd85930d7e229466f8f15091900f604383ff1062021c1ff817919f20eb46708ced19d62de463483e50af2161467286c31f96338c02d8baf0476339c017803d1d8a3d0c66e43e587c603540bb897e875b087407583ad18d105e61ff8ced19d6102c4188c6907260e440bc8ce101d60eb67e5879882f3188c1ff883118d20f8c06a8b790f1615e44bf815902c633740338f7f003600c4082858b219d00fe39e8ceb01aa00fc67683e30c220c543c8860d0c260d442338cf90af21e2c67a403f8a52035401f8cf507ca21d201fcceb0a520eb41bc870318d233e401f81790c26154a1d6c52901aa33dc30b83ad082d1c0e29481eb01aa102c03582a706f20dac6348ceb02f23c0436986e50e1a021c381470d81aa102c67780cf07c2103a2d5c40510620084386427187e2018c151807d04e1164e06a8063043a0e146708ceb03c61dca138c0d5061233840f18f130e55082e15b82790be63d041a68b7907fe222c6778b9d0e6a3ccc1d8820b0b26223c67382a30b9e1cdc0448271034a337c7a685aa911f0a243fe420b975e08ec673820b04df0a8c137488b8af2222c634888f100e3392447c8771117087467088350e4e33bc1ff883087ab0f541a74889853e20c4674487f9e0233aa43cc16719e521de1258c6881ab035406c886490eb103c1d6c3b7075918c60b3863090df1a6431a486b81ae034c432cce1043a31a2430c5950475217e0b48c6890b3059467048538de61cf41a9484d99ee017400648499d760532420c47106a511de1318c6885c70a2415b406f880a01ba10cc21905c601721c4c3ff19e9017666e821d19c201740738cf7004201a411d85790ce611dc1e68159032a3e4c1c4837719d633c4676831507c60d4439c8eb9029a051c23880f319ea00d42ae8f111061208606c86310c221b94379447788ee33da171ccf7004220b423b823b05c603bc0348373079a0544418803507f615742d048078d861ff612b8ce28e5703540bb90be8e1b0de467b46cb862a03641f180630e9e1b9439d83510af22ebc673807d054601747d2463d99ee149c3fe442b86320d4210ec21d19ca18f41bc842b19d9120e1c28cea88570c244108ce8843b087467b837919da10ac3db44778096201a10ec309001b097c674400b80160034386421b8c263eda02ec1e105ba337201ec0e718d203bc678824b19ca00f4241823a807b039c634824b19ca00f4676821b047500f60758ce101ce31a40b181e100fa01740778cf1018e02fc0028471007a119467a86cb0da61cac37282a319f21e2c3068c330a39086e06380e718d203bc67880eb19c2092c672821b043a00cc0b180bf16f201bc23b8cf3007a14a436886e11a31120e5bc83e107c60f946778ced19ea120c461426184c233da41ec25f19ed20ee355863502df1a640b74835810e00846778cf7071633c4419c3790e4e33b2418c06501ce0312398c2dd0e623372417c9a1125d20661318cf68f33092c6724185830e06123a8c24f19ed06160c287510f3233c23a8c06707c21d4467747998f3203a40cd47998336019c1ef837319da0fa4677808701891d4604383e507ce33d467c80731d611d2e18f88ba8e4f1c9c3a58ce88e4f036418c83e100ca039c1c28ab7103233d4393875103c2077c66e8cdf030e020c6798eb10f3233e43a7873b06a2161416e8ce48ea31c9c0ac8385156e203406c83e10a521e643a886e103e91c9e1c28ab719d6039c06c83e1071a0f34679801b0f321d3c39d86fb0e4e11940ab8cdc90330e1455b80d907c2149c207874f0e76206437d474b8e96078466e82dd10351d2e14e806300fe0f8406c872b0e960e3406c83e119e620bc3cc429d85360a7414f8ce719ca33e410c8a18905f0e1455b482d8422338c12c8cf690530f9c67c482599c6095612a8ce89047039c674837904aa33da0d3c3ef034e33d2410c42b10370914672442b885633e42c886c30fb70944671442b8be61ca421587b7861233a2215ccf907e21edc1c28ceb062a0d3c39d874f08161f6c30980db085633cc20a80cf0a42148c7a48cf48f6f119440d87b719b9206e235880c8f6f03940c287b702ad2066233880d871a33ca403c25919c5200e235814a8ffb036c30b84148fb7097c1c68cf68e870ffc762473182ca1af2394c38b19e1069e1f483e319de33c404381a68e0703c475846ef849233da375c25d18d11a9e38180d9030605640c38cf30a5207d2243c4870c7b093467b4487870a33ac1bc838b19da237c2c283150e861bd21f9c3f3092911fe1678ee700aa04e223bc47f08ee195a241c483090e3be21e1c3c3191e05a46cc43c382fa31ea1dfc675091d0ee628283d285972adc6c140cf819e36241df8cf0819f0f0c1dc8cee811b033c1de83e1059602322cec4050cda1674019806e8c630784235814c8c230f8c7a9455387ce154a064c0c90e61175e1dc85bb0b9e0e8e3a683b10745015e02b813e8b77)) (q (ReplayFast.packedGroup 6 0x7840b3846b0162003c00840b182ce02c2075c21d19c220d408380eb19f1041e1c58cf1043a33842d5810319da1c9c67740eb870a33ac1c58cf1043a33841bc8ced00b61c9c67a803d19dd02ae39480eb015633a41c28145020e33d4244803c828b0874670883319dd041e0558ce9043a338441a810319f20de41c28ceb043a016c6704103880220c2075c21d19c2000c0ab8185030e33cc1bc838b19da33c43938cef01a602ac674838505ba33ac672831501d633d4233834f047e06b43538ce281d70e2c678821d06f233b4670872719de02ac67483850079034e67081e303be33d466f83ff105e145a055c0ab016b0de467640ab89060e3440d829d043a3384679872719de0c541f180d502f602c466e80ab0fb502c60f0846b07a902ae0018065010e012c108803506522de47a1405f87c61d9a02ec21d19c20f8c200840719de33d4393863c807f16443b4401399ee004c2c88ce5071621da009c3fb19ee1884304400b85ba33740b4800b19da08ec2bc841719f205e44bf80d10c45002e16e886119ee017423b400581de3d9a001c031007e33b400183df07de0fa41f18cf519de33c41d784211e91000e0058cf5016a004c0588cdf007e33b40558cdd07ca03cc00d80230052000c674847b19e2017c67081e1000a31a441880e707fe0f34677815900fe1ad202fc7b70007000c40d4013801633d405a80ab19ba000c672801303c217ea009c03f19da02ac66e846b19e611940058cf507ca03cc0098cf901a6067442c87328027000c672803f19da02ac66e805f07ca16140758bc30e763d2c00940eb801633d4011802900fe33bc1ff81068007000c01f8ced0156337407981a718d2154c2bc83530e723ae40b4814a8007040c0058cf5007e33b40558cdd07ca00bc232846b19e6000c0a281a718d2058c670853902d633bc07580888007000c63481a78162337c08480ab0062006c0118029005e2de411d90cf0b1a2132001c03f19da02ac66e846b19e61194081800b19ea02d41f280f30006124c0f08ce10a7214620cec407170d05ae1ff85168007002c67a803100fe000c6778f8707fe0ebc3698517076e1b947c44103801633d405a803f19da02ac66e8023005233c44e783f919c203140f080e918d2058c081846508d614dc6794103807e33b41f28428816b008c01480c701aa03141fc8cf08017002c67280ab19ba07a401f8ced08e20f9407980b51e8a01f42c540b5805e02d4075c5790475002e01f8ced01d633e42c280ab19ba07a423883e501e602d40058f4481d702ac66e81e9007e33b423883e501e616647a280d3806201fc2cf40b181a633a40588ce5007e33b40b580d319d221ac08140d381d633e40588ce50052166406980eb19f202ac66e81e500f600fc676805f07ca0f7c20084071f4a33bc67a873d063211c41a7416b834e166a083c683018903ae01f8ced016233942c280b5007e33b41f880ab19ba07941f2807b00be3e9439e86e71e3e02c46728585002502c62a9819d007e33b40558023005203ac0588ce90586042c223810307be0fbc062868319e9040e0558cdd03ca01ec1f280f30e6609740b28864816301ec0558cdd03ca0f94075805f007e33b40588cf107c609a475c87310c4502c60ce80eb00f600fc67680ab19ba0f94011802901de06dc7b380c519ea02c41ef8b7507160c240a040eb8af202d601f8ced0156337407980230052031c06a80c519e20fe41fa8cf507d633ba058d0e118461684328810a807f02ac66e805f07ca03cc01f83df08060ff41fb840519ea33bc6788cf903d201fc06a8fa51e8a1b942348cf306d20dd46758cf70c1e16ea01fc0ab016a3ae4368803f18d202c467280eb19d2040c0b5837504c1040e4358f01074503ae01780eb02f206aa058c03f18d202d475c86d1048e040c67480b101d500fe05a86f30dca08741b9836d06ee33846788ceb19e614a4386803f19d203ac2d58828820702ac1278cf706ea0dac0b5887e816b02ac66e81af016a07840758ce119d208746348107020506be0558cdd01e6051c42f821d06ee21e467040eb815633741f280f3004600a40628831018e03ac6348ce102c607840a387331d72000c23741078052008c06280ab19ba00bc5bc81e903c2079467a8ce119be06c40838593047506ae3368cf88207091c67240ab805202ac16e8ce5048a33a4069c83110ed02ae16e8ce500c2040c66f807b07ca03cc5bb83df01a60eb4673831719da121c67c8407080233d467781e709b60c641348bc31f4a1bdc39d80ab035e06ac2ea86fb074e0e8417982f50b06161c236448799ce121c43b431785ba339406983ad19ce0f7c030810319be01ec1f2840307fa101467a8cef19f2079c26d8fa501560c5c39f446d88da173431340d385ba040c2cc861318d2034c0688ce90c470c24670461399be035467883f519de0fe467a84db07ee33e410e81d50c260e2c0474613843a338467280d519e20fdc676858513ae07bc20d8b308bf7338410e88768bab0f7c1a8431786320c5c6768ceb06da0dac3a88c68849309241278ce9106231a22cfcf7719dd166e1238c688b33008c01480c701aa08de06283fb19e1004e00982368b2716642cf86568aa700bc11d43e587ca154c67c82a30b173dc4673414f8b26053a2a9c0f30aa61014203840119da33d4677858b19ba) (q (ReplayFast.packedGroup 6 0x2a0421e85e914be07ac2f589fd0a1207fc4cb83070116071c0d18a5288f7215442b900688ef42ac491446f8b663f54547446d93fa0bfc52944678bc64172214c5db1561105e20b8b510bfa2d4a20bc5f70bf22d3a207c5f912d50ff6338849087f31a040948ee687eb0c1c04584f91d260a1a1f2c33f0e5d0f0e5b28634877f0ae417e82cc87633cec17243ad8bf20dca1d3c2bb20f90e8e279897c874316f4361421982a61b2410c90c91a950e262848fce86ef213c3de427184020c42089c65d09de129c08982710cba13bc089871e84e318fc5af426f84e209ba1b9c61b0f263a24351432b885e1542191c65305860b0461786de86370efc245815516b90c661838301141d0c5e32d8b9885eb05d444387f885e70074017813885df037c05342af876a02b20edc05500a2076a06ac26b01a90a8e0808f98853b0c045b981c48507037c051c04f014509fe25f82ae84f714347484271849a0bba137c2ef049608fc64f4269881a1862130c32b0765095635685eb056618d2127c5730ca60b4a124c65520e508de2ab85bd20d5087645187bc843301540258196841b0aec779420b86c2362a0fac4fb0aa1079e101854e839f13dc0888b5e836300c400f8136835f06bc0888113133106be4e3810f14dd06b60d589bf021e299a0d5c1110226264a0d3ca451472103450d41759e6e05d425484ab15e506964b18f08833b021c1ff80c48027004c6998d2904f634ba0c2c2e714f905d679b8175164905e62108eaa82eb3cdc2538afa82e72c5c2878b3082d7423c59a416382c625a44a6849912b1058e0b19099128d058e2528f9082b7056c6cd81691921056e0bb8165190505161748924820f3af428e4103a06629c2000cd6b000103ae54785af152903a65c983c281ab176c82840d3867a355a068c34108be194439740b58bde15d2047c6450c8e2daa044c2ff149d017e85284f709e62c1a02ed05b20ae2c1a02dc0e30141013659b869c807f05cc0b6817d02e900f60708051014a3ce42828b5b056d004e0098e3d04fe3852009c28304fa3842006c2110d860adc815805900173b9c11940059d8602b2001c00d017a02ec0028c6900062de40268ce505ae0b7c12e825719d2338c1088013001633aa009c2110e95003600680050dd500360028c6919d2003467b8013009a33942ca88068027016c006803d002633e402e800500d23f2c152808719ce33bc2e782dd061206440a087f2807b017401e8ce7010a017a01ec00518d21e64676803d000a31a4678808f19de2e7439a83b100ba003467b803f1f9633e404182a30b9e1cdc66f8089034a21b2055cf4b18cd023e02e808700bf3f2c02d405d99da017c02d808f05661a64006803d07be33dc297859119f202ac6788623000a31a4068817712fe0172055c08f001a33dc0028c69041633d4138888f19cd023e0068cf7056e0014634804d19ca1ff42dc86c280bf003467b800518d2017c3da82b704ae092c6718ce51ff21b0a02fc00518d2017c14887fc80bf2de43d6405d86fa33aa01ec03d00b73394026c00510ed00f62bc8005100e31a2006c477000b00142bc800d007a0134674403d801a00f467c80ab19ee00840328237001a00142bc805b19da00f467c80ab19ee008403283e3018a100402e8cef0e9e0c6487c400d815633dc073800c800b02ac67b802100be339400280bf0491001602d8ced015633dc02f8ce50afe00f467c8021043a3384032808f016a33a4002810319e2031467783e3080e0c6467a83511d4a1d0205acce501561bba047c05b19da02ac67b805f19ca15fc01e8cf9004201940268ce90c2e08da026c05b19da00f467c80ab19ee008410e8ce100ca00140818cf1018a33bc06a83e3080e0c6467a835103c6149c39c873b0dc21d3c0fa840f02b22adc02683cc80bf02ac416823a80b702ac01e8cf90b5620f4674403d815633dc0108065000600f42bc857d0af633946768baf19ce0dcc67880d507ce183c02d8ce30096084401a831306360c8c67585d719dd016e0558cf7007a15ec6768823015633dc01e85790af633b41b98cf10afa33945d78ce700420874670836d06ee33ac6798529039e0ff47e5403d815633dc01e824d19c900f601e8baf0d86016a01ec0b5015633dc2f9802100ca000c047803d0096084401a855d0ce6168201ec5f3015602d40478cf7007a33c4671805b0432095202dc0ab19ee00f4678837f19c602d467683f119d60c541a887351e6603a40108ce7104a08347e583f5083a33bc15b827904dd00f60698cf3016a33b40558cf704be33a430780d5043a33841c18ceb00be016c39d8cf50e9e00f407540d3820e056c05a8ced015633dc30780d507e2018c010821d19c218443a786e50e760d441a9831908ca119c2358cef19ea337406983ff11123e92083c0b519da02ac67b825f19d2039c30780d507e217cc010821d19c2023c7e5810719d60e0c67986110e9e1cec1a883530632119c1c48cee820f02d467685f30156023c67b802104be33a40738fcb0c1e035410e8ce100be016c39d8cf50e9e0ffc075c5bb19dd02d605a835f016a02ac67b83f719e2183c10e8ce1080633d429380eb16860ddc2a440eb816a02ac1fb85e70be63ffa05ac0ab19ee00340558cf7004220c2055c0b501d633a414e80ab19ba0e2c678821d19c2035440680b187c6) (ReplayFast.packedGroup 6 0x7ce06581f2807b0a3c01e41b380aa00d409b88d706761ffa0b3c16703650fce3238f648773180c1af8ff884f713f42f6842120cd096e1c5838518d906fe2818127033f132c434417f886e1944840844e82df143c26640eb8bda0d1c86f86df0ca2156c6af8b591fbd02e60b78a89017229e4075849f09422a5c7e6892281d705fc0758a9682ff3f344918a811fa202e453c843d02de2a2427386690a1e05fc54a8a8f0bf235340b2827a81d702e453c866502de2a2424f817f152a2a04273843d033e297c07585390a161e8c3d5840b0ed61c8c7418b9b10e20e6c0df8ab50bb20cfc76983b914da265c0dd86c6837f11b40df85f11816265a0cfc16f15122a04273817f152a10340b78a89017229e424f817f1502124c28540b9833e05bc544825b01722a5a12dcfad033f05fc12d8ee5152e067c075d03d01d5067e7728a97033e265c12d8c070f461eac3ab876b0e462a04282816f1512139c286852d03d611dc1f9425b94be096c54b86a902de2a240bf8a95081a13c4540850d0a561ddc7448fcf0b0d096e0b78a8902fe15fa0cfc19f14be05fc54a855d0bf2096a0cfc17f152a15742fc8a8f02de2a24540850d033e145a2aec16f151205fc2bd8bb5152e157452f857fa0a6067a2aec16f15122a5429c87a11d1215722bdc17f124615ec2bf8a970d52160c3338587a1222a3a2c1c16f151207b4279827b150115fe3bd87a50926301a2bdc16f1512248c0f684f320a614b22aecdc3150111be11d86c30ab615c20e3c6ad056a179c2e38ece82ff071c0bf8a790d762a5c0b78a890173129453684ab124602e45b741c782de2a240e48a9720a619842bd855d02de2a244098f3d0b5a17640e3846f1fe915ee540857b14f205fc0b7846d151215fc43881eb157115fe2bd8a7902de3bfc544457b82de2a2435d8a970af612942558a6d12463ad4110457b8d762a5c0b7846d0aba2a242e3866120a6071a05cc5090cc202e22a9c3990ee20e5a29ccc5104b740f4547419f952a05bc54484f1081a124c766417f82de2a2424f84a1152e425449140b982de02e42328518817329e433a819f124629e429c855301722a5c2bd825b092e05bc54484a514da10fc2be8eb502fe215442b8e2b06b243240a9827f076115f6095834308bd15ee0b78a8909de13cc5368eb5132d02e635280b884b7067c49185530a7229e40b78a890d5a2ed454b8659038e11b412d857b0afa2ad43ce85d9200515f642a88570b662a3c25f82191fd515ee42a8857036d096e3568ef704b5071e87782550be6102c519419f8aa614e453c819f038d096e29688c90eee1764744825a8abb05bc54484e71501067e356819e8aa729e429c85530d762a5a2a9c5ad02de2a2440982ed092e12944918a6d02a619d421f90828a7329e454a8ee5152e14e42d685530b7a2a3a2a9c16f15123f3c2fc87c70f3a1b1424b84a514da1e7c52f82698bc209a229ccee5152e2a540b78a8910aa215c29c8a8f01d617e43ce8497094a12ac536892316ce10fc1a0811b02562d5c76445398ce20d8429bc5571ad61682111c2390445145e54b86a921210fce3d38a6c82df05bc54b8c1702de19bc54b43c38cb62d7a0b7cfb109a2145c53683f302de29e454084e90a2a198432c850910aa215c35782050a6a265c0bf83c310aa215c188867f1e7e0c1c4fe45358d5e13fc380416f8a2e29b41f9850902de2a5424d85b5102514be19a845a8a2f131c42a885707ad137e27681a320e9124e2da8a9488ef10ec5fb84df021a424a1f9c6af08ee0fcc54b448b83ba0a6223bc4cf08ed073e32d81ce878705bc54a85e1078613f452f447788ee0fce1f98fb0891313fc7b943f387e6121e10287cc87e70fcc0b78a9509ca13ec27f84fd14da297c32d84d10bc208147768a97062216d4153822117410fce1f9820507e611ee205854e87e70fcc53684fb16710fce491840b02de2a5432d83f30a8e152427284ff09fa07ac4cb8a5f150204442f0829d14a511de7768a9687e7248c23b8a5f07e613f424b865b02de2a5421c8487132e13dc08884510eb212244fe85f1091611ec54b448b82fe2ec2244c3070bc61ac2243c40b09fa3c7223bc497124605bc54a85e109ea133c25b8a9714f211dc23d81ff132d11ee54a81110b6a218a23bc4390cb6112c491840b02de2a543b7899702762a04088851110c62d7c6ba860f037e236a1f9c4b714f10f0e2ec8aac82df05bc26889231d52071e1768a9682df3aa454b842d02de071c2a441fd89f63ff20e3c2051f6105fe4cb8f31031e294c0d18a8082df10b40e38a9702de1aac42a885703fa18cc1e1817f14da126c53c85151db105fe1e184970d5613ec0bf8551091229e21e1c1c7152e1aac0b781fd0c5e16b442541fd838e2a5c1e181fd0a720bb423b43c3880e14d423d41fd8be6071c54b816f0a121aac42a88570aa20f0c2d681fd14f205fc536879d0952121a0fec6ab0aa21aac42b885502de0f0c2d685f3038e2a5c28484890f3905fe355885710aa05bc27d85510786145421f8c011b3e3b64319860b0ce2163c1f981fd02fd12260e38a970946121e10289228907081c2a841c7899e16fc0b786ab0b9610b4317840721d505be34c81c702de42a454b416f82de13447d841c78bd617a452f85d90a12071c54084eb13fa07fc4cb83071e7a305454b41c794f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1067b88211047615e404680d706da01dc03c80b707c6018c041808105ba353c6d68da51b42365467e842b01b6010413e81c11e321cd2031c0930422023406b836d00f202dc025806505ba30bc11d85970af20f8c0318bc11b5a36946d090c501ba01fc21580db0536365439d8bc31b72101c28f40d781ae024e10880930475035e19f8616811b1b0c0498337067e2ccc02580e500ee0844073800d04f21b0c0498597051e0234306830901ad0236032830917de35dc6918df701ba01045fa808c81cb01dc0c1833f066e039c00682790d86024c2bc828f06da0e0c03c80b707c60cbc0f580d901ae183430183af01ca163420a87411b6a39fc29081530a3903963a7874d0e761e6c215877f136234ea06bc04b0422060c19b8f9302a23adc30340b785ba36a203cc07707060db41bf821100f2363473d8e6702c211ac7cd86f3067e1cf437d8e710c2e3d6411d4079842208ec03c838300ca15e406b83e301ea1bcc39e80b70b1e0d4c2358dff1cfe03940ce40f58126165c03c80770706012c108806501fa03d43a2815902023e6c2358c5901ba378a080cba701ba358207acd771bfe03d40b0880281fb1af465d815908d61d146ff40d78126165c03b838306da012c1088065187e39ac6c38161066e0cfc06e8dd91666079435e86f30dca398c1f08e6b01ae11a407e40d79cd6398c06b80fd9cda3d546b58d370c1a43f206bc16101ad037619b8083185e042486740d789b6148c0a440799ee201e2057c46b10a501e61c181eb028601dc03c8195030501e603b80791dce3d6a03cc38303d6050c03b804b0ada02bc03c40b787c61a8a057c0dd0529024e1b68f5880f306541e6407786fe01e416f807702ca024c6298101058622ac361409380ee03f4079807905be07841c1836d028e3c2c38380931cd63764294852503e606e469b80dd067e028a049c0f303c2051c379873d058608441f1823b0af20d4c2358c590c4501de0328211063a0b7c03c838306da0dfc02583ed079a056461780830d8615e406b80771cce39c41f4863080ef02bc04080770106012c1e6815905be01e41c1836d01b2053c3658279012502be36185790102020c02583cd02b20b7c03c838306da0dfc05780b70c62399c31e8279029d18c635187391d7218c435e8de28d470d4c215846b1ce918f605780939a6e398c6ec83bd037a1b6c049414f8d86020c02583cd02b20b7c03c838306da3d6c15b903d024a18340a788210a52376407c86e8829f02040418d431cea378c1de81bd1009035e032804b04220fb461786c300ee021404183cd02b20c7403c82df03c20e0c1b6837f0d460494116903d0c7a1b4406c86cb01ae0a6c72d8e531bae11ac07c814e81af035c71e46d18102202c69b8e63077a209a06bc0d71ba6392407c85290dd118f60408085010618f469f8f291bbd1b2e0f083e301621ccc07c8de28d47232c11943ed8422019405d8c2e85bf01e41c1836d07da0dfc108806505ba2f046d88da90d4636941f1823b05be0b5c0c187af0af2056467e8623063a1d2c6d680830856365439c86e103e50fb603c836d06fe084403282dd178236c46d483e304760b7c16b857907da188e08088aa87db018c5e080d7063a1d2c6d68083010a10ac6ca8da10e76077c311414b8302031e07d815680f30e0c0c48dff06da37d403c81811b3a11ac0ac837f1bf60f8c1088065047615e41a987391d7232ec0a58dcf01e6020c617407986da06246fa837f1bf60f8c1c18dff17de012c108806503060f3403a8deb0176031c69186c300f230bc07982c301f603f40808d9d1b9e0fb423581e51c060a7c7a246c7951a0efc559420386020bf44cd40f1840603c235fce8716962cbc24c8b128d773f245a346b5893642da2ddc5bb137213cc57146a78b7a3d622c3c58713ca2052352c51114e91a8e6da85291b61012603280491d811a7617e897883ab045c0ea466d9fda13dc27a89ba8c7f06bc47f811512490f9e1838a0484370f9c10d463d9c8a34fc13e8e568c673c540ea46279e0a0752311c07d05362f0a310c6490ca6168a30bc4011aa9184e221813685f73bf432882fa87570b0c1d540d38996034a2e6c40d0c3d03fe25f8153032a1734017844701fe184613f90a68bf716cc53545f1961e177456345eb86c215fa2f4c37f1119175e2ed85dd14c11756018801f027d17460aa810a8b9b054c0ca888d009204fa2e5c76d1fd10a2e1b8828a835b06b44a281151239044621f83c4821f172c7788111021e29c22e5c94d1202045449345bf82a609fa2ddc4f109f227822d7c4ef132916ae56285db158d169e32982c31fd10b363af82cc8b3f19243278655043d166e7ca82fd060a26a22ccc3050602292a2cac9a3132a268c1808a4e8b23046c095803483e7077c0f940ed81da3d9a13fc67104fd163e1f7884081630364058458d81b218422c5c66920190a162ef82848afb132c2be41fd8d5e07f2244c6af0911079e21781e68b0f0f8c3c84249826a09220e6c3a50399160e0c088c68aff12d4715428389622d9a0e8c1d1050515ee21f8d9e8abb190c32586050b4e101430343d181c60f4229cc663217514ae03290ec8a2f0b0c86645138bb6174201cc1e100710f5e26383d6899b4274822426789fa099a249c4fd182111de290908c8293144c0a4446d81be27aa19dc0551dd5) (ReplayFast.packedGroup 6 0x7bc79780bd001e07ce34d81f30621003e0e1800b0186147434a81ef096608d40078f2f00d201942938cad048a1eb465f42359e5e01a40328c89048a1eb464541ef8386002c0f784d7018601a4032818b05ee0b540fd851d11a632b41228cbe83f73cbc05e87b9061e07ce1488c0f056d07be00581c303c60494061806b00ce01946408cc703de11c428e8cd083df078c05e806700ca008c00b81ef041204e463a87e083df01940348cab20b209141848cbc83c735a4792400f8386002c061851d024a07ac00581c303e641640ac84b300d601a4032827d04a622d440481ef0536003c6528ca9070e07ec046400f8536094c3e581e31e5e01a4032800f070e0a845b185b50c5622ca007c06b00ca33141f7800f046a0232150cf2f017a01ac0348065070e2d8c1378ccb0c560b8c0a483ef0542224a14dc06900ce019414d425380d2019c0328253053731f463f824d070e321213ec06900ca32b4667824d070e335a129c06b00d2019c0328471198a32941c3824d218d07ce035806700ca008c00b813905ea135c63a8c81198e3c8466841c383e6070a0fdc5b3195d0756034806707e607520f9c00b1d4d04f628e88d31dad049609281f703d6002c259813d03f61f7479381f30cc213bc2e241fb85da04f20f9c5090386234a09ec89b024a07dc3fc800b09663cbc034806705ce216c1f9880f1dce31240868133898a22d2092c1b9001612cc0338065027a0b147778ee71c52043433a813301d2049426287dc827b002c0f98017004604f474e829a83cb17b4833400b83f6002c21682550b823d3c061860a801707ec0f28023002e009412984fb09fe04e400585c700d20194137425383f61abc7978c0e83f7094c3578f2f017a01a403281fb055a0adc0ce8b630ad209f2156cf2f0046005c2f78aad09f613fc09c87cf1dce0b7a129c25303f60ab418e87f905d208b43ea431d855a07ec12981b9045a0b7e00b8f2f00ce01940118137028200fc2f7854115590ab60fd81b9033a019c0328023002e1ef4184813702820a6e3fc82e90fa9094e05e82b7033a094c05e82b70d5e3cbc13ec69b0d5e01ac034806516c60c442b585410a860e42129c0bd056e01a40328b630ad206760ce824b1add08462678eec83f713440338065040a0662099c4d702660bda0f9c06b00ce0bdc0f4cea71ed10796268842d00d601942e3839682c713dc0b141e1899604b482a41d580d6019c25f90ca824b019c03287e1108620240928190838701ac034806707e62da20e0c13321ae357a0ddc4bd099e0bda0cec0651ade08fc0c7c245192d05d627d8b1482cf176c2fa861882c7126c76e416184a632aa0a7c1fb2179053617f83011311052670d824b1971051e2f683470a023c5a0a1c10920c1034626580d08203156c108857081fb428c514849b144103d607a878481f303e40e081bd1ae103e600181bb1a3903d622b81c303763402073ca730d4a29fa072c08b000502be07c80ae811b07a423888490b1d01f601684488023084403e823a801f004400783d480fb16f4000407b80fa01ec6ea404380fa01ec6e840018422000411d400d80861ec2000c08d042200040068189184240ac11686951e1a0c4206ec6830a91036e33a84910b52193432a80b6811b0844046823a81af0ba405c40cd898613ec23140b79c76389a048c17502c502362de800104223b9c006407f87f6181a03cc5070d35018e2c8845e808309fc2228fd6801b155c36e400180021b0c1c2836d1eb2012c1e681c7102d001e0a181e11c9e07a46e64001842208ec0318385008200841c1821100ca0cfc61780011266045c8374001800e00041088065070a01040108c2f01e60db47ac8337067e2ccc2cb87810ce615e4031807307060dfc7588f6900f2012400681950612394472683eb1ca9001e025821100ca0e140208021066e0fe4119856d054e001a000c38500ca0844020802100960cdc1fc82330ada0004184800784ee0a52000c04b042201941bf8383070a010401080630ce60db47ac8337185e43241fc823304f20cfc59983410b2e17cc3c08159044a036c0ea80d7000201247c940018c2a18347d080f30af219347518f7b055a00041fe810b1fe2043405b8007081a165434687210b6a1b1a003c0cd01ca037403f86ed0de602343cd873d000e02445c4858f172103767d18baa81b703743498bc71e61035e032804b04220e141b6804100423d6419b833f16664324617857900c601cc0ac838306fe06547588623186a033415680d701b60ef4208874f0e763c2c215807f176d039652d8acb15aa3d5c55f40db97ce2ee46228821186d035e5bd8b7f171e20845c440b7819a30d405b80db077a035c5c789dd15e2275206dc9ad135e13144d940d7873e0ef41ce818f16f6023435e40b797ce2ee46238167188902be0578146812727a42ee89b8801b018c1bf800d1a9102363798f0b0e7a1c1c1a88be518762e245e881bd0a4901fe35e814d17ae11a45ec4079987231345dd8c4308d619ec58e4063870a0104010821100ca018a03bc51f0a9d018e0a88c2e801b00341c2804106fe0b7412f8da2801b0e14086804100420db41bf821100ca039c0c186c3001a018c2bc8f5904f20cdc19f8c2f166605446d58da719f60fa421587350f3626c41848d9680830dfc03c804105ba36c2031c28f0019)) (q (ReplayFast.packedGroup 6 0x16dc3178a9d0d921b0c0c184010a2e168423c852a8c2f107405f85ad00420ab42f386770aee15c42ff8345066e19443258645079a185426b83970d5a01be037862e8c2b05541d8460d886243aa295c0210b5a085c29581d5072517fe2f380210b5a15dc83b81d48a2f16b401082ad0bce145a2afc3410996157a2fdc60d0bf6127c2ff460d894a126c2d98b1e8c0712fc7d745ff8b662c022fdc5b315e9172e2d485af068219ec33b80050bce1ab42e5864300f1172e2d485ad0b5e0d142f385c11a5a150c292823300420ab40e386ad0cee001428b84310c5a16dc31784010b96085c2ff8009030e31122e5cff10bce302432c875702fe288c36a8f8f0bf5170601085ad0a6a054414845af8a4a071c35685ad0042179c2b7904b0ca2192c32285350c7210c4316862f080a0e4a2d4c3b908d3071c23445a79542127c55145a18d1e17fc5d44193822e064a2cbc36d0022362a2c8c15105ca0044240c6b32182065a1e5ca37094a288a1c7c9cb138102361e5853d011a1ada002c3e50ab219142d68717207a008415685e7000a04cc075cee701f6145a002c59707ca191432586510b5a0cfc2118717207a008415683b101d612041cc838f00ea0012240c48109ad03ae2f380210b5a051c075859089030f942ac86450c9619440aa84810a563e9a2cbc3e50ab2191432586510b5a0cfc21187170042165c1cc8011074e14aa2cbc3e50b5a1c5c81e85e7004214d425f83e50ab61564211903d067e05440c380351f4e01442c9c8c30159164607d813700aa0d2a2c7cfef052916363de8ee7024204ca2afc5ad21be00842b786510ab6018a29ac6530a690d2e01085ad0aee15c41a582908a9f0d1c5548efc8a87179c23745358c8a145a299c1330ab207ca292c5251571149e11582be8a4b00842d680eda1de03b412a451788de0b92285c55b05c5136e853810182023bca267cc2d008e0e62262c4c515ea128c4a444c58952126c4a944bd89ea26d2259c5dd073e3fea1cac0110729124627784f1158512261828115078507be19a81ee890724e44a980c3129109c621685ad040a11d4138854f080e0eba052c01b014911d610290aa88e316cc0d2446b84b2098c64e41f5898e08140fa42718d5a00840ad8271018911a601080c488af256c17580e6889317fc0e6443381d20a6a000c001072510c620e8431018910ae277850f0cb23cfa20cc35b0892164a20acafd18e105767408cd51b6e36440ae895a88230e4c7e2814087df10b41f783fd872e3f941e643af8d561a64299862e826b04d41d743498a02110407482e30692118a1fccd6d08b90fbe3558f5f086621bc68b42f585ea11821f6c3ed1232128c53243ed893612a448d43eb89ee16ba1f4c3610cea054c25f8f810b52257c2d043e3824a120c06243e187c22c8c251896687c312ac24f895687af047c17a43d582aa002a1e2c4b705790ef62f283f4875f048401a41cf8872073a0f3c68303cd0e9e16190e2873b134415e43538ce60d462d190ad06770d7c30343238a2e434a18ed0c500ad0b3621c8115059a114218dc5f704d104462578110861f1abc60942bd83fe2ff415e848885ef19541e2416999a605a46da40db81c2029a005c00b01b502de00580b680c7002c03140418016010217ac00b06750b8e005859085bf002c2e542c58016169a10cc00b043103b600580ec857f002c1fc42bd801614d2075c00b01d506ce00581b2855b002c19142a380160a8a152c00b0abd0a86005831a8537002c867429180162d5a13ec00b0ffd094e005867e846b002c34041fb8016383a0f9c00b074d07be00590c283d3002c15e41e3801643220f0c00b083107560058c2e8387002c15241c180160f5a0ddc00b153506de0058eb0833b002c0db415b80163b6209ec00b1d6504ce0058e9e818b002c062412580163a3201ac00b006903a60058e84818710e424d9070817b3b6c1df40a18a123302035c4710b0d01a6005812f057d019e35587088017002c7768eaf0375019664281771b3900960b481651925008e21c83c2802f17b4139400f8d5e3cb2005c023024a3cbc034806707e6203c624800b116a0bb43f0400b80160494061880f1e5e019c03483f318921474773810d0046003c25980bd00ca00943fc80170a1e140c104815a804b04948108023001612cc24f850f05da204c2d987ec8047049400584b303c2008c24b84bf1dce40840868017004a143c26288130b662242012c8a90b6628bc2fe88ae804704940f0800b00d6019c01181e903c5008e00580c303aa04f200bc1331135003e797800f0d5a303a007c00b001e0d043fb80230966030c05e806900ce019400b8025056e06745b18569046616b42de81e103820824050851d01d2125c1c383dd038632340ad8fdb081a0bb444141c38ff21fd47e987ec81d301ac033806501d20e443fc87e10fca11d4205849f0a15008e5cf82f6801f003c186800f1e5e01a403280230d3607ec2b48b6280473cbc0348065033a09bc77a8022824b002c0e182f680473cbc05e82b70c521a6a007c00f0016070c0928023002e0bdc0f781f3046a04e477342358016030c28e84b320b20974125830b00d201945b18de71c4a0e1c2938e2083e73cbc05e81f283df030c034851d11a6095c1258e0a801f070c00580c300d20194007851d11a632b411f8c9c801f) (ReplayFast.packedGroup 6 0x42633980eb057600fc00280210b5a1ef4115823102121a4434a869911560b4411a83251eb214dc30382710a9a062c2a3410981d616b42ab87bd046208ac339803f0ade134420e859702321692075c0050b6a16cc0758049800a042402442df8b5a0d841fb8f59057f106c3034109807e008408484d1049d04262d68109190d093e34c8695040a0c3c2a5819d0aa1057611c833a821300fc268802118420cdc02c81e30aae19cc00285ad02120b7c33d85908213308402c85570b5a04241194155a0be05541bd8c870d321a5482f855107de15320aacc870d321a5482f85510a960d9c29b410984720d4a046c5b50b660d4201fc03f068204241278231004208ac0748847011a1d140c180210b5a1634188869521bd012e0c083f2807f0574084822d007e00142da85b3147a2c2c5a1808d0022012c0aa8b27057e0d46176896c857f198477789e7060e10ac2ec85e5057e0cfc57442758ae615dc3288ec6811b09d40468005007e0d04127822d0b5a08ac010823101d2211c1a8834d142e20fc11286590b6a16cc12f89e7147a0fd4574435189620a0c78381210a65093e01085ad0ae6093c2ac855b02690a2e2f782de84eb0a2c002803f011a09d4024434da1ea030c0a34275868200842d684cb069a0864364876481871914329864b0ca2031c1d8408d807e00140468275051604242da85b316862c2c33085b30b6a0aec0aa8b270186143c3e286a082ab08c411582bb004219d417281550a661a4420e42bf8b5a0afa1a6c5ad0bde08bc15fc5c10add0a6e0f0859307250a2e2d6826f04eb00fc361815d8f7a0426002803f0b6a16cc075c2e9152102362da85b3161613bc5a1405381de0ada024c5b5008f0bb40a2403f800a16b4339855701d600fc1a08573008e10041cc8497000a03ac01f85ad0aae0d04339839306be20042d68557007e0d042b9802101d60e4c1ad8f0f0d2208e4219801b0ce60bd421b800507ee0d3402382ed12b6012433284730e322ef2024c5b512ad011e1a085ad06a2132c1cc403f800a16b415f8345008e00fc1e6836d051500fe33b800501d60fdc02384d70822008415f8345066e078c2ab86730d660c8c3398557057e0d1401083370472001407583f70cee011c26b84110d6600d48608ee7000a03ac1fb8677008e135c2d683970b3a19cc2ab82bf068a008419b823908221acc14d8035020a1464860815d05d200fc4ae4047800a03ac1fb841100420afc1a28337065e40f42ab86730b5a02341c1836d0b2e362c2b88e690f7a08e478685d90d221a6413a8047006a0a6c0248d270212405421b80530b6a166c5df8a24882316d4743408d800a02342d6833b8ce6362c2ab833a811b008415f8345066e155c3398239006a054424082bf068a008419b8239000a03ac1fb8519006a05440ac857906d2023420885ef0ce6155c15f8345066e008401a90c1207a05447c9874903ee141a208c2bf068a0cdc01082390822149c1194411800a03ac1fb87bd0a320ba4073846a857f001407583f70aae19cc33b85ad0ae60afc26b83990803012c1e68011102e168a15fc005057e0d462d685570ae619cc008835086770cec2d142bf8b5a155c002835301d616b41c985570ade17bc2b9802106b608e415f8a9d0d2200141fb82d708310fde2ab8673004216b41b08d8b047200040ea85371f750006000857287df0da429b42f5804216b42b786910d320bd2145c8171eb103ae2d68271000a40f40758695035909c61fb83fb1eb106b65c18ee1086903ae2ab85ad051601fc7ac40058b5a0014075842d04a903ae0d685e70b5a001403385f300420ab4614821d1dce1ef4115841d023203ec08e85a901d611c41f286610d3e1f142d982ed090506b62d785ad0bce0014033842d038e16a42958407080a1aac13883ef0ec610042378543079a1684292854109ca125c660802118522a7414886df065e145c0ab8fb3082230243ab84551dba3c8c0d688f68b5f179c002842d0b5a019c0e385a90a5615c420285430b820f34237826e8a87179c2d68763085a006c1a28fe50bfe0e4c26881828a5716b42f386ab21d514963dc854c86970d2c26dc5ad21be00842b786510c96191417a44718bce14d21ebc4a509362b32002c5ad0bce0f5c01090df0b1a0012234cd411bc206f46fe441d804216b423443d78cee16a400285e7004216b40e3821d0f7a08ac07583d709ae1074234c1d5052215ba20ec6ad004216b4018843100dd0f5e3de821d0bce00842d685270b820cdc36f40eb8f7a08ac10e81c70b5a008415685e70cea0ddc07583cd026607542188359072500162f380210b5a11a420e80050682332486f86510c9619141eb8d5e800b19dc00284db09ae16a4238852480df01bc1fe4525800a16a42d685430a32115c1268e3089b716a4002841d0a2e179c2e5400588d2071c356841d0b5219dc00285ad00420ab42f381f709b614942d78431153a2eb41a0813d0d86189c2fd852b031a0ba412680e71c6114ae1748263049a039c656441d8b5219dc29585ad0bce15dc1a08571068a1ab40e385c109ae172c20e862f080a0ff22e5c6ad004216b4306452b8b5a179c2ff857102aa14d2234c469068216a42d744698b9616a433b85e70b5a11a405f841d0c2e145c26b83fd0d5a0d5c03745178b5a107405f835d07fa19d42f386ad04aa))) (q (q (ReplayFast.packedGroup 6 0xf32227c291089d058e4a7894502c623e2247c48f1436178452246ab9642128c4b2463d8d820c5c3628b130c7a187214ec4ed05391a968578f3e8d472ca4586849916891a866838d350005123e2f285e315dd0a8e01a82a301f6123a1e9c895093622b202dc05b07a516962d283d28b4f169c24d84a515551a7e28b90b48d03100c2a4467f880a43aa193c3271d6e421233dc3a9081119c62fc896e8c9305ac7ce81728c3318fc27786bb1f9218622b3cb110ace2a9a31fcfc716110e4e03f83928c7b2c1c589840d159118c687982928c5b2fec6028826826b03a409a462b968a143c5944629a03e0f0a312cb490a1e2cb2311d0af009918662fc8b408c2f1b8c44e88d5093222da1cbc0c5024a0d7c1cb460d882e3a02192c0e90649172e32486550b9517fe18382ff11e1172e7e0848e863314542a4414d829a0c644d5406d80da172a2fdc4090189175e2eb82570496381a295c5bb0a562ad2235cc6b049611aa2ebcc99047e32a22a2c13d0a910b2e05f82b6819f033c1658d8082fb068c49a416d88b61a642ba40c38aae030a0b4c16902fa05b464240ed81da2ae21edc9590a222582190cefb184e03a2123c50107b508f666b824b1c6905860b0823d1936091c70941619c46058470442458a8a0c82076cbe901d901b6122824b00d9172e2e5825d0bad01960328245049632f2032ccab04ba388a012c02500c9152e4b885e3121d10f6180843c827300c400f8138833b06742a543e787ce1ac22e0c301120905260a485c1049a172a0a4c2630496052471c85cf1c5917d61258e388be3097412b824b1c0901b60368cc30b9e32ca2ebce170ec2387a2e5ccb1194d17066668cb90b9e336a2dac0bf1d7a306a0b5d08f02d5159e1358a2682d72c8c288816a85ef15a42b382f7059d15e614881e318950fde1fb8ad709ce2b7a248c49109f215e22d9c5b3132613a44c745b389ee13b4533458f8cca127c55a44f58b1e13d42778ae08b5f132c1a085750ca2117a14bc08501020a5a2d5cac1093e2af22d4c5ed09a240f419f827b084205e44618f61072113ae27a8a12892326342758992845b1244532849f14d107a61168c25173e0b3c19b834503d10d2661389df06923bf22d2c8c307211686268819488ff11fc477459d8b8e1c5a2c9c5c71851164648c84a5123d0b6e2ab82da82630bfc7a8411f8262047c148458f958a13c458141af8c7e06bc4a5458d8bbe3d42134c5f504d10eee61883bb02cd149627b852488ff13b448e42ad8bb60ab2239c5bd170111662e38472841716f4105436d85fe0db20fac6af03e90d4e2ac83528317062c0e9845902750a7e15d847e84370a7c10d41cb89f2072a2c4c2bb214d0ab62d9858883f7171c156412f83f604ba2bcc4ed14b50e3e1c784a5093e26f21f3c57906020f9a2bcc99f05fe25f22a7c54f060e0bfc4d3454f94160c044c2454d8a9a126c254892c8a9b24ac2518aa08a8f24f427c88fc826b04d42714543892e154404843438be62fc209ac343066a04d40748a1488831394639845b08c6110409a453794de0bf4552453385fe0c0c52a452f8e8a42c20a1c6990d22195c8608142807f00fc52a82ff13fd14ae29589a905fe261a295c301060e283226fc28f10f510f621e851109bd149e2688b8c8a4b13d447942678d5e081413345178d6a2be42548956882310444bb82ff131512f62f6854e886729ac24d8a76816710cc05984bc89b7136c4c784f51319136e27b84f914b111de23b89c509ea26da23bc4f709f22b121bdc37b08ed133e03f8b808923129424d8a74891312244e384f31609122627784f713c108d658d823489072b442ee8b2a8903066c07d819888ef2b1c27c89c688e70d0482544718686015423142e389961174265852f05c511be252849f15ed11ae6378d030c4a36fa157c4230e2e0cfc1f2875d1e721564157417382e614347df444f83aa1cba219c0b3138510ae215898306022822215c30705fe269216ad06514d213d452e412f859e0b5409781e888332aac251893088230c1c18089ee841719c410544019ec6133a0a3c347028d0fde27584f116610fd627c893a87df163c14940df81be0a521f5c6610d3d0e5627b848886f713dc27a89b8859b0c14166436d860e0c0c4c5436788ee287c2748a2c86a70ce487a435184760c8a19dc3951b150c968608138863f175c05c42df8b5617842f842d387d6263c2798a68857f194c1d8424984922d342ee8ae8817b02f435841478a0616b42f681471ace047c26d427589860af2138c4f10f7e162a12fc9710bbe2442127c9fb05fe2942124c5db0bc22b9a0aec49115be13d4580410986060bf450440eb81d62c142788ac681d713bc834408f9dc62c14255894a811b298405c839f150500fe18182fd141900162d6803f011a03ac002866b0682130c2718275011e19542208765009300440a582e4800b00140468557004216b4787869100920aec45584410492057421940eb89f61fda046c0050212023401f802109a2093c07587bd046208ac010841d0062149a084c0eb057600fc00285ad0ce6042434888ab05be0cec12f856d04e20d6c86842718aae3d6415f800084bf16b482f82d3063e3612084c5b5000a03ac2d68c870aae15bc19b903d02123a8411286590042097c17681fb122224fc1de88fe846b3c8c22784f515b5) (ReplayFast.packedGroup 6 0x4c1ce87bd063a0a4c2cf8f7104263bcc1c2838100ca3a1c174824981720ab421942458c7e186c29b41fd8d120b7c1248edd090614e42ed8ace825700ec009839d0f7a0014095808d8e06285c74385a701fa0bfc155808c825707dc25f867502a61b9c0cb807302370554051c2b70ee9023616a84428077004c0fb85e70b8e34b412781c70db641dc11d87010c8a2eb41d38627007609ba009c7bd0cee023400985571fd61b7c2de8f9f068239a42ec8ff106da1bac24b80a306620242051c08d00261b7c1a08ff11f3e17643de85570b7a39a41b686eb1fd60014159815308e60d846b58f688027046c0098341048a04ac2f782b1016a15dc44f86510c96194c322855b043e43a431880a300360a0c869412b848a1ef40098341023611640468a17178a0b2c1b68401025620c45c187a3087e12c40fe839902da3d0412a42458f7a004c1a0811b011a116418e8a1706da100409587a3087e0a0c59e84b10cea420c34c86970d26139416e85830622091412ac0050f7a301c2918f3c8237004c22c808d0f7a1c2408d85ef0257285c1b681fd0a4d046e2658f0708b20d042d785750256046c32986450ab615640cb82911d6e0c9c0c080bb1e69004e12a801306160c24153808d0f7a001415f840f0cc20dfa15fc0130616023415f425580260c243de80ff0cc20c2c0468005057e0dfc743835104a90dfe7f88730857f179c2e385070e0d004e1bf8013011a0694121808f0bf219847f887bd0cb214947d984a50b2a2f7a009c013057e0c762f7872905250afe009808d06fe090c7f887bd000a196415981450cea03fc0a987c30402065c2b982bf0ed20d7437c8f68857f054c33a8ef307e6172c301851a832f194432582be80271ef400985ef05320a4c23680570425004e046837f0cc2125c1218ff10f7a001432c83cb1e560acc1b68c2d032e004c5ef82e91d7e02e20cbc153070a15840e6831d032d0dfe04682431fe21ef40028659180e1e8c0a285ef05320a4c49982771ee2156c23b81608487179c35685c70db641dc31a823b06fe090a200c65903fa05121a8ce8705be17841eb42b39fe20e3c74383cb01fa0c1c155844282ab15d41c28570828b285c1b686d4811b1ef41598497011a0d0427d8350811b0acc24b8405000a02342ab85bd0ce60554734840106120814795801306622422046c2b3092e101435787bd000a05141538309011a103e292854b0e56103a046c14506120acc24b84050d5e1ef400285d7011a0c7c12ac77901ad023612a82e901722a440468b6c84ab0b7c24d848283cf079c15b41458d5e09543de82b3092e0c3c202836d142e19642a586791f661b5425487c3028a0be406b440f9f6612a420781448a4b0b7c25481450bb6178449e440f8d961c9c20744438e4e035a159c7bd05660d0427d84c306a31fdc3358f0709c61b7c32386510caa110c0fc8137003a0d4223bc0b5070239a2159c69d0a4a0acc15386af0f7a0014184866108ee1cc618f8ab50e5708843bc859a8d3b1abc3de80050e56134425b869d0bce171c36d8707065e13940b1469d8a4a1ef400282a708ee285c34e472b8a4a0a9c3de800506da101450b847721b11496357852504ab17bc14982550e5302d42ad82768a4b1b4c3de8005142e0db41878524866311cc1988237102e0f322ebc20501fd148e2eb82e905da148c48f47278bee1b2a093c12703ee3db438fc5032035029678280a50ddd0c7e174831e8e2f07fc27f8c3c82132384084447788ee10a41bd469d86da4362208c2ed05d2240a1b6c41106da0c1434e45259f664364176852489b70ba426d42238582088a386c76d04ed0fde56c8fb907ed07f6174902283f307f40fc81f48e1310fc25a867502a6420a383c5710c961a6a381ca170cb2198433e87a30f521b1408486d501d63eac27a4109821200fa380c5350ae11bbe0ff8c608b7719643308bde8a4f198432c8bdf0b76149c79e45bb8b7617e41fb42d585d20b522c8cfb309520ba42c846e783ee2232134c293175e05820d5c2e90dcd058e7d98c070f461d5c79184550356058a12ac29908da0c420aac5bd02a9093e7f582548213093c17e8303140e042450582691405093e05c80890dde09a412746fb8a0602d408f8dc48def17bc2ad8291013643a2379c3410dbd1bbe4f882ff148d09562e390ef04aa0fec3054089811227e2373c6e713fe179453046ed865e1b6a375c00521b110167f585e70d5a10b42e381c70c5e182c2168405080e0ff4102900e8dd3176c2f089b680af0e141c0819b0902015a2ccc59913211b9e2f085e313e11b965378d0915051b8e3718305060623b2371c903060e23ba370c2770c611b7e2de905e866316f426783308a4f05cc2fc816a833b13947f885270d5e081418784d10339152e059837b055a11da12fc25f0bb6152a36ec06d0d691b6e2e3904a8947137c3ca407d805201f21aac4a306a91b4e2f385c70ec51b4603a8183052904a608c8129006912665598aa709322aba0edc1db20c118de5a285b11695174e27884ef1421137e3c486d50cb618dc58885670ba5014602884de8d7b16f475044198d7a1062365c6590f2d1b1e09285508d7b12ac24f892c8b4308142d046bb9fc62c0a35acb2d1692126458846b1831242c2227c22b089d128e25184ab093e242a251c90d094628a2195c1890656)) (q (ReplayFast.packedGroup 6 0x2772276c10f027613b22aacb51148a29045a984170aaa2f8455d457f92be3eea1dec41f077a4284817457b85ce298a2b9c5e30daa1e5483c85f7169115c650082e71225154622b8ecc85930c0c1648a268a7317e483684759da241e21b2c65d0f190aa62b0808e81571b543468bbf0e3602aa07ac22701e906be28282a8806f04ec1b28c41035e17dc01b446785561bc221ec65d0879103e2758d74864b0aec32b821d064a3b9a1d7c673081d0dde28c8b371da90c0610e804106ed057e04883af0602278c48089c902be274a1d7c091156624d4553815f155d0a1e054819a84cb079c18741f5840a13442168475201e20ec1d782b5036d04462eb811103e902ae3ca87110556119c30f82870f061eec36c80ab04c914de68790368a6b289c08a89888787427c818429d950a0a7452b415f89de10e4334850f02bd05c627783c302e22322293ca9905ce25d2292ca8d05ce25a2291c523128a0b9c53345238a460b9c4c78a49087a2992291c92b11ea10f44a1416582ca3b9a1bfc1f706fe40520b2c2bb0cde1aa47458b970b8609420afc15f02e205943aa868482bf10e429686fd0ef6057c84b44ff8a321ada22ec50f0cd23cfa13fc27f144213dc4c043f98d86434a179c65505820b0c1fc845d03de04da12bc2f304a308ec7de90d2818f031c319418f84a217c40c78c9484a3094411f8257194511e623c8786838b26240e28a34839f249c4cd81cf14f913e61df893489eb146427644f3858643920f6c94d160e07b44e444ed966e363a275c17702e231da274c6050c19133e25782bd0545131e334851109d2418a1a6c96909de2532164c303059228fc51c8a2b148a17e434543059f1e0d32101c20314ae0c144d542fd85fa280417f8a5685fb0c0c17e8a0e895704541df439588720e52026ce89009912a62fc8bea858f10e41638022890b2a347c18a70848f174c2758a2080b7140402d824688ff3cc41d5447b85da1f4a237c7e30fce1f6421e87d088c70ba44224447893e219c45c843d1021028609280a08887001400780ef01430284409443385d211fa217c5ff0b8223b2212c005084a301c86c87a30f561d5c391842f05fe10ca217c9f3085e27da219ca49149a10be5fc8171172910960028903122a0bfc86c43d787ae16aa20fc2e920590e8e545858f14f509fe27783a281df03bc062841f056d01060a9827f008208e41f94127979e049a207c4c101f6434a202cf8b0171100622b879c87ef111c2e843f585da0ba4490437f8a0a027c1bf87ee80973bec025846287db004444643e3874e00d21e8c2dd00150f2e7d580d6878b029422b8005180e1e847448fdd01ad0b4e176891684fb0ba416941238136048c0388633032107be0f7827c877b405c8448a68876311bc35d4097884a025a1bfc1d9022e3c1219ec6430d3508b6174822c819b0ba42d940ad884213f419e81750986138c06685510e8628ec056435186a2139c27689e086a32cd427989da860f0d44501830713390d4617f830112f50d364c7830114910d1e1748a5c86770ba47da433585d22a1a088c4c70bd20442198c93313d60e42190c8ed09f2241a18fc2e907d90be617686e28547130c27d86af0cea04442bd8725066a04dc0178029054614541f142b987ea23ea124c2b9049102265038088859b0d1c19042c58bce164a01bcf31006d0afe1a3834c856717843a342978bb61de213ac5bd099d09be2ab853484ab16f419d41cf893a073a127c3850b2d092627b82cc82df19a40b7424585820b12121c2ab077908de355849f095625520a1c14321d1049e2658126846b10fc33a81530afe15f41d8822386b2078a10fc2ab0b9907f6284847a81e310bc03980f081271ba404940dd88da27ac1e880dc83871a0c7af41a58c8a0e9c148416d887e12d40a98341032e05b20b0c6650cc622b20aecbdd1101050e02786e0823f1c34318403b8bb6178456740138f7a004c01d85570dbe16f411b8f9f0ce60d0473486991e56088c08f80830102303450e411f866e078c0a181d4821307dc188403b802600ec1a081090bde0a5c37d410980760d040098f6b037e1ef413a80a5002600ec13a84590f7a00141fb8108816b130c36340a585d2413a047c651023e357a046c0a50e2d00ee01d80130f7a0014046824f02ba0c241858161016a023c7d9831f095212943bc8964816b004c046824f02ba05842f790db012a00ec3de83090f8203143028005180e1e8474488130a1219241ae8fbb08121bdc05a837d0ae105862f782bd2172192c23b415d8cee004c046824f0c0a17bc04a803b05320a4c18e8075175e084c0e1838106d60df415e8161034a024404785f90cea310410f90db081212141f9412b890a17ea046c03b00261ef4002815d06120c2c3e081fd056e04ac077808d0cee13fc6608543109507f62f385c7038e1b6c83b8701175a075407d863282bb00ec00987bd000a090c095808d001e004a095c3c502561644084ca170cb2301c0848f78825703ac27a82ad02b900ee009839d00761ef4002812b0bde0954153901504de08d419781fd06a23a1c2d3824905fa110a0fec661202a19f43d187a90f421d5c3628e8903f908d62f785770aea227c322855b074e43a404086f683fb19840fe8ab5048a3c8c76e823505f22c62137c4bf0cea054c373819702a9095609585ef0076) (ReplayFast.packedGroup 6 0xfe02080a9007e034411680050efa051a01fc0a9008200fc25a804b00ba08b47e98335207a0b5202ec1bf083d012e020803f096a012c116800505d227e42f1808921b1012e020803f096a02a40028659009604540d5833501121b543ca82e908ce27e201fc03f09ce02a40ac804105d20ef201fc04100ba08b400280ab035640f4330867d0f423a2417480e50bc600fa072c9f513fe41b44fd40ab80820174116800501560ba40728215000a0aac21480b881cb301c3d08e8918ae27d2055c22d0dd5017602080a9000a196402581bf022a06ac1b686d50b1e1e5405582e90746017453b40ab85d227d2054c041000a172419d80a5180e1e8c3ab83c5008e1ab42e381fb0bce071c01e80ab00263ecc26b86c909de31640bf88ab00de102c2a8405d8bc6119a02cc6750345010602e85c901520104072852500b2171c2f38153097e086438040e58152010402e867501ca054c25f82190492065c69640e58152010402e86750b9215c408d812701ca298c17e85e514e23df44938fa1150a10ec286817081cb15c481980e50bca0b9c4a040e58606197436b871d022625044b08fc3073e25ca053c9410276043c05380e51201044e32e86d70e16044c2538ee9044a1bb2093c5e70b8e1ab4211833f0b3a1d4c843835d055d046e22c843f050612c47838a9d042e06ca054c05d0b9202a408d85248153139402e85c909de049c05487f714e1049e02e85c9023740c4093810715c902a63fb9032808301742e48041151a28e45a585250cba0c0c2b985ad07d218da020c5c900ba19d40208a011532067c155811b14c6103405482fd032a3e840d1c5eb02d902a654c8a63081a2804155819f01523e8417e819597421b042d886c515260a6c30e40a994c628041a087f705063dac34b8a85015213844cd85b514ae068c04581ad1a19046e2e48a0100ba1e9c81e8fa1152616c42fc90790f2a0bf436a40418b92017432e8285091e0a1c1638153097e086417e86d70d1a1b0437f87210d8a01040d381f70dce06540398071022e0a4408d41a7844e197407f81eb034e07140e589ed0556103410f861d0b5a16c42fb83e9169d07164dd84ab153d069e5898ac904862722020c5c900ba0a1414382c70cba0bf424786d70dfe1a3439084bf02a629140d38a0f038a07dc373819500e2043402083bf147e096425441c581fe14d40f581c4858f1724142848f0cba01742b883030a4e0b9c15590490d822e8436285b10c3a25bc14dc5f308e50a1e2e48285091e197402e83410fee0a0c7b586990d26043429b8f0f046a1a342b88721044e0b9c27c42858b92017408382f50b9201740838571060640f432e86c10d8a149c17382ab0ce21e3c4b7425586061974346872109f1041e19f903d0bda19d40a984bf032e08642ba40d39ec20bbc143404b899606fc1a085ed05f6034c280903d08e23dbc02d804b0792169202ec5c900ba041c12a9031024e00f45724255820e01742e481fb007a02ac572410780ba17240838249007a290c0688fa1166e0bf43524249838e0ee406241ed8daa1f0c31141478bce171c35684310c5d00f62f385c70d5a40f419f859d07ca1d74328864b0c8a00f431c829a81a3179c2e38cc901a2437c285410780ba1ab42e4818505fa14942e381fb0bce143c0558fa1012240143ab86d50ae21794083875315fe2b244a0901914c5041e26b80910276043c6c78685020e07b46b940aba07e11646648a9d0c8a0fe202ec0ab028e17241e1805c83b7089c12440ab8b9202ac5468a391696197418182270556178c346871b15660a145a440ab8b922904055419f9402178c54c40ab815617240a381151f420bf436786c11d121b140cf8c57165d067e81e8c5714562b4c155840d0c3a17dc5964115a07a16f42ab8673068206fc26586f31e1e3b2412a86950d3219541af819f035a3dbc1cc8583098102ae2e4814702b2076c7d080ab14022a6453e8a930556143c2d883ac815742bc16486d70d9e1c6474480ab16a22c4c59786bf058e143c2c585810f9102ae36086c5015628ac59485b108cd02ae36a90af0a1e1e3451f8b0d0d46089c21c8023022a1cb405541db837e0bf42c88a9914fa2a4c542899b14ae17e41e341478b920bd429281db09de051c1a682e714e1051e2e482f50a4a076c0a3903d2071051e2e4852505ea076c27881850a4e15c422e82e7204e2a4c53181470a711176338896f0b1616c423a42f58a4e178c2b841db85fa076c0488fa1030a143c36a82f5207a149c159845c830b06144ac445d94c62b244a0900915a50bd6857858d0a4e16c4315872c83b70bf41a0845d0b2e19cc2ab8f0f207a1bcc34886950d321b2454e852f05ea2cdc28c865520fe3ab47b781db0b6a181c0d6852704c633643078cce8b2f164429385b1152511762c685bd207a1bcc36483b3166e146473b8c5f08ba2c722c6c5270ae20aac2c68a7d152617e462e906c8b1b197417389590f1a25ba01fc0b913fe29bc01f858c8abb15741914593882e164c2778b13144e2bec5868aa71622162c78d80d48b27105c52086d50d821f0c38290af20c6162c3158625165e28ac06a8aae8b23290432e86d50f8614ce20b8622896b0ba454542158a660ba44ff41018822177c06b40598b92179c81585b91fd6016410a8233020214920b6c16d096a086207aca3501ea)))) (q (q (q (ReplayFast.packedGroup 6 0x15d42d685191e6211fc3028277000e1a5c186830b03ca230c072818d008608b424c8417166e1ad405880f08087181428c83b701c203246f08e311d0239e472c80431c9e018410d40e58b4a125c035c0390192204a01cc6050a32105c59b8e5c800f18140a883f308fe3cc428c85ad074e197c0ac8279007206241bc818d06220a3c0358007045a126420b8b370d6a02c66dd8e6f1c9639f413680b0800f14640708007019305ac7e9817280d71464078822d01ca001c6cc8ded1be201ac68f4039874e0cf40a883f308fe3cc432f83b702b209e407784810622125c14780c9007219f43d08e890c92204a01cc6050a32105c59b8dbb1bca336401c8d4481931464078867d0f423a2407a80c90c92348207ac5190c923242078c6050a32105c59b8e0081df1814184818b05e20f3c074c065045a1b72072c0b301c219f43d487ab0d8a1c8c298833505d202e40b384b481c32cdc27440b384fa017a036c6cf1d1201b47ce8b40815b17bc00e822f013b027487440a5806a08ec1d3404f8122135c28c84ed000a058a01fc5c9001a024401f8005008e0fd42fc8400801b00f400684d5087e12c414183411e0e035c02782350362018a027c0d70bde08bc02790e880c719d40f186150069003601e84d5001901361298310801b132401e8519009a056422585ef04f202941a4855f06823c1c06b80ad01660b8c031845f0afa1a5c2ac84e102860c443618787054e094c878819907be0d5c05790df07160032057cb3705d2039a006c605000e00340578347096a0cd42f083ac815f127c07085291c5e377473e8e651b5e16140ef80ae81c337cc6f78d210b0e37e2006c605082e380473e8d451bca39840de84ac800f36cc6fe8d4108d2397c003800c81af17bc2ad82290ae902ce1a083490bde02b422f81d106120bc2056c6511f5203a2052c4cb009b00f426a84c9015a00f40338519016617bc055804d01be1a5c2808311054e038400280d7008e029421440e18c0a080c20b8aed18c6418a06fc34110d2116c0618c650c25013601e84c9015602b40338519016603342f7849706821814026876d21be0afc2b785770766194413780c304ee1b4411788cf08c21a5c18886c321e21714275846b029223f2026c341092e02b40338519019a16b41c68375009a18140558813030a080c20b816f18c639848318e6f19b2036418a83c102ee1b3206dc975209205ba059c4c9019a00f426a80b2819b0cec29240b3807a13242f780b3019a12f410980d58612034e06f83ee819b02b40f585ad009a02942668185082e128446d817d120102ce26480ad00ce07ac24b852d0eee3a2402680050a6502b620f9030809b019c055852d1d961ddc20b804c81571984334818480cf115c59b40598cea13ca01fc0910276135c08784f4807b00f401f8089007a00fc0338264808343640598fd306f500f6020803f007a0af424b8442807b010402c803f007a0be42088005015a02ac06684970b8e10b436981c707fa0d740ad40cd8cc22ad417485e505a502ae05682f90cc20014162831f02022ad201ec059024e00f202cc04100b2004c54e8411008e178c33080050cb200fc1b680ad156a125c06680d107ea02ac1b083430d4d034632c86d50f863e72066c49700260c7c27d866b08e204da056c49105d610ca02cc03f09fa01041b68411008e178c33080050cb202b402c80cd0daa2ad43e18497084240f4428838907e902b601f804106da104402385e3000a02b418f80cd21b102b635780ac816b0c8415c854701aa0eec494408d882e131a020c03f0d5e01040ff800f01de1dbc04685150dde0384062408d807e010405a803d038e023205ac03f0d5e010400780ef03fe1dbc165851e814f0dcc2934041807e010405380b50492099205ac2050221029e020803f014e12dc055842d04e902ae10582390b7a0d8484d8fe507aa0752053c0410ce6029c7f5902b153a07ec86a81d4814f010401f80a705fa02ac27d866b09860bcc3798f6f075d012e3268748808300fc020804b0cea05b42eb404b808200fc02580678b8e07d2025c03f0082012c26880d300ce0adc187406783ce03c2025c03f0b52010601f86af00ce01042f3804b096e171c21681c70a89012e01f84cf0276029c0878571040e049c177804b00060b9c8058a62808300fc03384cf0276029c08786af016a034425b83110596182406d8f31082e01046bc8d6302f62402068c6af092502d605382f5007e019c267810f1f4207ac10380b500960b9c14e899a816b13f42f684b7084209ec19f817910a2404428a801f076902a616183f680cf029c01f82fd0d5e02a4087813b0156179c05a803d0da60ad406d804b0b8e10b4033867f07fa06dc79880d1070614bc2bb40d1830a050420781570a222a7407a8a84816b029c01f82fd015202ac18486d28157043c2b882f50156249c4a68901044e13dc12a40ab85ce073c53840a9815200fc35784fb016902a601f86af068219ac261812509c606240ba8f030721029e108803e8113081425d82bd022101765a88b3f15de12cc5a94059895e1e7a025c0a71225010620b86051b2100fe020803f00b200fc02e808909de0104252804b05d2040421240898096010402c8fb280bb010419d8059897e041c10c8012809701043d387f70506004c02c86930a0606c402a8a9d0af1) (ReplayFast.packedGroup 6 0x1c2b0856b068a0dac1c2833f066e0df404a81e300c240ec30286b90cae01945d7812b07e501962b5803d0bde001c14982a70b92171c2de80610c0a0cfc0098aed207602541be836b0b5a03142048509014d018e11d805903a9012e22290471e921252021c0d70bde15d4006809b007d00ce3b6823b0065007e01e85ef000e007c0fb80430aae30842de804b0515010e003801f03ee00f4021876d047600cc0ea804b822e05447c94043800e007c0fb803d0bde012c038838501ae08ec0d2815500c605440c080430c4e1a5c34987af0211018e01e804b003e01c41c280d7000e08ec0d28073018a0de412d838d0b5a17240fb8ab9037e038c1f9810d022e00d4196839b07fe0dfc027822d0d7e121424c86a30d6a2bb47c68f74809f018c07040438302010a025c5ad0b9200f4003801f03ee2ae40df8123009e012c1bf80650326066c0cc8291021a0b74033828f178e01743498661045a19f43c387a30f4210dc3ab8e8908a201ae31f841480cf004c02ec60500b9019601e8007003e06fc027851903ee012c12981230b5a172455c85ef092e0e041c38375113e069423b828f0c0a10241d980310c4e043402e80638cc219f43d1875705d2039c372904d0171017628c8b37082e38dc1258cd8809f001c00f81f7007a048c2e48ab9037e0c443478697009e064c0cc829105c20b7416c8787031e08a42b58035064e0ca47828391105607640a7843507f60a34074404f807a001c00f81f70b5a172455c84970702035c11d806a80873c540eb401f8b9200f42f780070372033402186730aae3e7c61085bd09aa40f4145824f048a135c04880f30d66195c00f80670a32405408281851b6633443348f970b89010e01e85c90bde001c021804f00ba135c048806300ea031c380852f0d2e0772031c0670a3239fc1318cd0809f010c01e85ef000e013c03a838d070a035c006822f0a5e060c0f786970915013e2d6803d00862ae42e480cd0bde001c02784d701221acc031830b0f5a06bc27280670a3237f44098cd1030a05dc06d4063807a1724027809109ae018c06b823b00c9018e01e85ef009e172426b80910ad609a2027c5ad0086172401e80070a060aa41a086fb1f52035c0f784970476013c1478bc6809f2ae403388130071010e01e85c90bde001c021876d00ba013c03a874521d101761a0808f0add010e01e804300ea1d141c280d70019010e2e48043009f0c2404884d700ce1464668825d1cb1010e003803d0b9217bc033830d0085012e04f8505178d010e27f87f0806717bc2b785590191005607c8dc901f22f246ae400d8bde43a2005c5ef0522158c04e4007807a001c2e380ec800f00f42f7800b002a002c003800d0b7a0fa2006c00b000e003401e85ef02763e7c610822f003b0cdc021400b801a00cc7f88007007a17bc7728fa100160074017855b04521db4160813f002618c40aa85ad0a0e080c5768417175e181402e8beb0d723bcc824810f0e92012a005c0070cea003411d800b02a603fc1f982010c060312005c007007a17bc0198ee5001a013c00582770da1002e01e85ef0066001c11d806d1dca01843028059001a0754027822f006a0d6401f907b088a15bc20e86b9016e018c3c3800a80c718140038ee500c21ae41cd8033001a125c03184790b9614244098aed12e62db44b740638276018c025406d834209dc069406180c2105a031c2ed021d018602385f907e9013e09d823b0026043c20b86051af608fc6be404b98f205dc6bc4033800e00cc01e40458446002a019c33f207a035c0194043806a3cc4054403f8ca2192c2ac8062806702b411d8059006a0a4419c8033208e0d8c0628277013100ce1d480c51fb2026200ac2291f3d001e00a800d000e3f4405985570ce600f42f785bd1f3e3084145824f065e1464283804f1e6200cc86083330d6e001459b403382a2064402583aa803f00140338812802b40f4003c03d0bde001c19b85590aea0054144828d05e1005601f800d000e175401e85ef066e15640228033008608ec2ba8031003e10741898fcd04f206d430285190a0e02bc00a87ad051e2f645c88f5d17da2e940ef80cb03e226c200ac0af01663e841f780bf00e606a40cd84971026080c576801500ba0acc0364045807a17bc0038033008609dc06a4043807a001c019860504ee078404c8519018a0d5c33d40158a32181420b8b3700f639846c98de51c9638dc02280f700c2083c00a4007801a00fc7e680b3007a001c058823b017a03242d68277008503262f7856f0aee191411783e2808700f401f8007001a3f3405980b104763e84064804281c71ecc0c840c9845a198433e87a11d120fac174840480873f34101841715da1b543ca80c9054e010a064cfcd0bde0fbc0398038817b00f401f8007001a3f3405980b103aa09dc2f78fcd016602c411d83a70cbe05441a2832f0c6208942b580d51f26043406482a7017a038c00280ee817b02cc7d0822d090a12641018aed017903be05980e30cfa1e8c3ab845501cb18fc51740e39f42080c20b8aed0c7903261f782f1017e01cc07185530072125c00280af102502c67e68fa10bde08a43b680d7002616b402b846d0406105c57682990daa0a9c3ca80438c362bbc59782711695001e006803f1f9a00f42f7833f01ae08ec0f080ad006a05443f483f30ade)) (q (ReplayFast.packedGroup 6 0x1ef477782bb1dce04741fc866f001a1a542b486c30d62181420b85f519b5003677787bd05763b9c08e83f90cde190c41f90b909ae003200ac01709ae0244006c51901c1002e01780050016000c00a8231001a179c0e386ad0b8e113c0188119086218bc03785f316a9003601a8003001a00bc33080050cb200740058015044a04340f4801b033a099401b8e8707ae03f4121838e806f285c86c867d0f521b143d187890eae1e9432c803b0a5610ac183854f103a115200dc661000a07a450b854b003613142a6851710720bfc0684035805e001400e800b00060054118822b001a07a40968135068200ce3308a170066125c1f0841906aa08dc22080428067285c33e852b00361e8c3d487890d8a0bb405a402f803a002c0018015046200340f480350cda01142478037092e00cc34a86990ad215b40a6802f04ca0cac09c87648067011401b801d000607a4006848f006a19b400580470c0a105c0258265029a00ca025c41703d2123c33680c310721a7c2b7814d0b5a128c83c4047808a00dc24b80350016000c00a822b001a07a419b856b0252024435786c30d622d8c0e182b6808b00d40058003002a08c400685e7038e1ab42e3844f0d8600c4079811901f61ac4218813d0b6e01bc18484d70a4201141268263191231f465480d90e25011611e802507b500de00e800d006a000c00581e9029a07a4247866d021a105c31484df17462c32019c519166e00ca01ac00303d200340a68003002a08ac005800d003a08c409a90250242113c0f4848f005f146459b8605006900760058003002a08c4086800d03d200740178037023216a422780050c8200f435f85a701fa0ec42f1804385560bfc393403d8c82198432c867d0f461e943ab803b06de11446848b1716360ab458c403b9b960f9a01bc5ed03d20aec12b80c30c860f94330800504e6024433e87a900361b1434384890c3241e413f402f803a002c0018015046200340f4802f023216a4227805f0a322cdc0a68605148200d620b803398c607b2017c33f0bda0aec12b80c30c860f942b785ad0bda07a413984d70122017c0af8605082e316c2c985550ae628e200ec33f0bda002c0018015046208ac00681e9057604b409a82cd02420afc280805b0696094424b8387071a113c1cd865f07ba40d411d80390cfa1e8c3d087891d12006c4ec851306a1006e176825f085e2ad200ac7bd00050036001800b0cde132415d8fcd04ad002e7738002800f17e425481fd20c5000e003800b09a600f435780890382081455c804d09a2099c1ce841b0d8e152427285090806101c353800300661db47f28337014a197c00d80050019000e01e80070d5e002c102804d083613442a48403080e1a9c18782b104ce0e7419885090d8e139479882a71572070404484d304f216b402b80d7072201c400185a10baa029432f800d8036204c00e849b001a3cf41748598801b00ec241400389a606042a484030a1242bc006801b003a126c00189d1139a024c1d640038d4221f400a844d0b0e000a00ec30505be18fc2dd401b9f42080c576841717bd00367d0875b1026024c10189d3139202344ee400b800e00f400684b70bde0af4151813b00161db40328c21068a0072005c03d000e17bc00684b7057a0a8c35785bd0b8e006c06b823b00b2002c2ba822f0a5e00d401b844506b21a4c150853b0721002e02c80d7096e0af42f78563001609dc18e80d504a6049418c401b800e08442e385bd001a12dc15e82a3027600f42f7856b068a0e1419f80130c62043c5d780610c0a31e46be82411af50036003803d0bde003415e800f21721bbc325828f08ed003601e80070bde1abc021800d01da091400d8673184240f47cf85570a5e00bc06e80450aba168a022cf71052a0ac41cb402f807a001c108876d0bde30840ea832f207a19cc12280ed0276125c1b48d8b05ba3cc4085864d155a139401780050796011a017c10f0406040c5768316803700f400680ed000e08442f780430d5e006c2bb856f045e14bc2ac80370eca13f42a0853f092e098418890f1005e011c7e983f4805f04ec025401b807a001c357800d0eda17bc11d824501da010c09d8345067e075400d85650a5e00dc3498f3106460b84870401b8bde047a006c007042200f42f780430b7a00bc06b823b008a15d400686530c8a006a022c03d000e1abc10885bd0bde010c01780d7008a171c297803709fa04941c8827701aa1a04026404b8096043c067400d81ae17bc2ba831d001a192c3d684fd21e100be2e385bd1f4215ac19f8013005e149c02581850406040c24e85e1011a2582022c2110b7a02ac2e385ef00863e841c68045006f00dc5564045892e16b427284fd00c228bc1018aed17bd010e27d84c301bd00be7d0832f0ad6004c293804b15fe2b7410185e1177e148a00fc64f1ee209dc01790d28037006c8694007807a007c021800707d20192003c01f0086054c33a803d0bde001c2de84bf032e019c06b8575214e08bc0224067897e0e143734043803e00f402180650aae0d84239857f051501963b685ef00c615dc2b7822f007d012e2bd8940808700f4003801f0b9201942de80430ac608bc06b85c70cea019c02c8035088a0d6483d804b00da3d24150406d88f201846204067807a01942de80d7047501962e385bd007a172400f86750bde) (ReplayFast.packedGroup 5 0x4fc060860b0102020c42e889d082e0a0440f400d8002008406080bb0052006400685571fa20f3400282bb1dce16f400a820b1fce0d8416d85f30c0e0a7c2f38b5b17fa074c4af82dd004a12345aa87fa802b00040068fd1000a309481e862d0b7a0aec45580bb00320f3401080c10052315400a8bfd053e130c0b487fb0cb211ba00ac00100fa00047e88005184a02ec41f8f0f207e0824051400d800202ec01680290032002c1e6800d0d5e2ff414f84c309f60d0434d87f705ee1d92006c00b0002309406080bb0ed20aec305802b02ca1ef4010800d002a005c23d866105da1fac3f987d90fbe177c098401791c621cc473883711aa227433382ff0bbe17f432d84ef17bd005600080bb00320f3404380851896158c00782ed02921fca007c087010a0524473400d8002030405d87690056059400c83cd1dce0084061800d107e185c26b8377102628bc60e84530bfa22c2006c001018202ec3b48019079a3094010802900560a7c6138cc906820adc0198038801700042e48005800a0bb417487d6800b1fec173885c80072f740ae85dd11c9000600182bb0002001400582d10f7a0154115869106c2082c2398c2107a2075425b857e8017001400080030aae07cc3de40058002000c1808003000200143de822b03d23cac325868f1dce119436186b100c60164209847d0e5e04cc620831306b214f41f8834f0e1e1bd2002c00300021ef410e822b007e07ca000c0030f7a087477380050232113c001821d00163b9c0028119054a1ef4339822b0b7a0754099835b1b161a9c03f8000800b002c124800b00060aec77383af04721ef40088005023a01a41ad85bd03aa0e4c35340058016000c15d8ee7075e08e43de8011021a3f4433986bd018616f481e832520021a443478693003e0ccc23e8a171e1e073400285670cda0c24029814d0a8618a2005c00d0006002c3de8ee7023a0154227400d8006002c77787bd05763b9c08e83f9001a0014337865f0c8a190c323810d00aa20fc007867d0f521b1409781e90456005450b801b002e091c075861920f1005e33e87a90d8a1e8c3ab801680370014050401781ca0dbc176895712aa254418d8936802b04740ea867d0f423a243d486c50f461e243ab810d0a0a0d4c2f68017012e135c1e685a506e20cb41cd806b1a1228c400a84ef06ce186483c8b34802b34241b78b171fee2c62006c00b00063bbc41f87bd05763b9c08e83f90cde003c02a844f0019003e24b82bd01210036001800b1dde20fc77387bd00aa0aec08e83f90c8619bc1158015001a107434a8605082e1b0c358801b001e0144377401b89ae38cc1258cd4801b))) (q (q (ReplayFast.packedGroup 4 0x22ac16b85bd0c41000e00680071fa2000400786171f4200840598013180e1e8c81e8003028a4364465859b04420a9c214401390ba22dc40f801d072a2272007c00100420204613871f18e6000c007865908c6199460e8447156a1e742cd85f70441003e439885d116e207c21e88c4800f003400080c101761da4003815301120fcc28d8b70800f0004006808100320214015800717d20724119800f17fa109c009888510e62174473881f106e022c13582271a49003e00080c101761da400c802b17d208cc22c81c90106182c00a8bcd1a5a07dc0dd8645032e171c009814b001d005630b84b9004202cc00a90d905d22f6a00ac87310ba22dc40f889d03b620da003c001001a008404380170d5e134c1028bfd03f200547d0846302c2006c00f827b0082152c1e9849b000e226200fc5d904e6000a00dc59b052e088200bc001001a030405d8769004214742e4801b0c2e005c5e6810d009e063402e8463183a204a00bc0210c2e02cc00b8003117a102c00e8463183a1e747668fc9119900765ff88ea802f008400b846302c22ad42ca822105d23e2c5754017802e238a00dc0c10a3a00840438081010a309c38f8c73000618ec05784cb002e19642318161088e2ad4739879d1c8e173c11040178406217445b88eb06ca235200ac0290032) (ReplayFast.packedGroup 3 0x4c1f6820c802700340038205000600040608c2504ca10b403b4007801a000406080070026054c25f83610a361232009c0070006003438a8001057601f4455400780063b9c086800d0e2a3f3477780010056162461280070d5a179c1ec8078800f185c0108bd5007a185c45b889d00be05340114003800e000c00080130182181c239400380020034003801300062ff400a801f040a1abc7e88021002e006c81e84db21b20ba426e40178182181c0148019027e0204041885d11ce23ac40f889d0bee0a0200ac0190056135411986f2802700640158be909b1000e00680071fa2003c00080c1005a181c0018bcd1b0a)) (q (ReplayFast.packedGroup 2 0x2c0a98610800b000400186930d1e030428f8005090e00040018087000a1724327864b0c861a4404080190056001c0aa823300220e945f482e50012003c0c386171889001e060851f010e020c35b80270c01001600080030c9e190c01490d3000a00040158fd10475000e00182bb001a0b3c003820509a2) (q (ReplayFast.packedGroup 1 0x840408007000600143de86430c9e012416840098002000c04380050f7a008405d808100320f34003c33307421122002c0010006193c326802b000a) (ReplayFast.packedGroup 0 0x802b000619340028009000e16fc2c44007800a000400180870f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28972 : (runProg 6 (evenMask 217) (s28972,get4 s28972 0) p28972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h84 h91 h94 h95 h96 h100 h109 h114 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z801 96),Z5206,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u71 Z2019 71),Z6400,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2840 63),Z7487,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4544,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1084,(R (R Z5393 u109 109) u117 117),Z1084,Z1084⟩,⟨Z2224,Z6760,Z2224,Z2224⟩,⟨(R (R Z3119 u92 92) u122 122),Z7850,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z4749,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1510 62),Z5769,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2391 126),Z6918,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3458⟩,⟨⟨Z574,Z4930,Z574,Z574⟩,⟨(R u100 Z1858 100),Z6048,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2625,Z7146,Z2625,Z2625⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4192,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z5270,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z2067 100),Z6492,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2910,Z7583,Z2910,Z2910⟩⟩,⟨⟨Z294,(R Z4592 u109 109),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5542 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2249,Z6806,Z2249,Z2249⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z476,Z4794,Z476,Z476⟩,⟨(R u65 Z1695 65),(R Z5798 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6943,Z2454,Z2454⟩,Z3570⟩,⟨⟨Z606,(R (R Z4971 u93 93) u109 109),Z606,Z606⟩,⟨Z1893,Z6124,Z1893,Z1893⟩,⟨Z2660,Z7236,Z2660,Z2660⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4276,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R Z5307 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2117 121),Z6652,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7672,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4640 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5710,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2278,Z6837,Z2278,Z2278⟩,Z3331⟩,⟨⟨Z492,Z4857,Z492,Z492⟩,⟨(R u114 (R u100 Z1752 100) 114),(R Z5843 u117 117),(R u114 (R u100 Z1752 100) 114),(R u114 (R u100 Z1752 100) 114)⟩,⟨Z2493,Z7031,Z2493,Z2493⟩,Z3665⟩,⟨⟨Z657,Z5014,Z657,Z657⟩,⟨Z1936,Z6228,Z1936,Z1936⟩,⟨(R u100 Z2698 100),Z7295,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4384 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),Z5370,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2187 u122 122),Z6704,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7816,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5734 u117 117),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R Z2319 u61 61),Z6886,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3384⟩,⟨⟨Z550,(R Z4881 u109 109),Z550,Z550⟩,⟨(R u100 Z1799 100),Z5976,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u114 Z2589 114),Z7066,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3716⟩,⟨⟨(R u7 Z710 7),Z5039,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1981 7),Z6304,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2786 62),Z7392,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z806 u79 79),(R Z5230 u93 93),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z2024,Z6428,Z2024,Z2024⟩,⟨(R (R Z2876 u87 87) u127 127),Z7497,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨Z1103,(R Z5399 u117 117),Z1103,Z1103⟩,⟨Z2233,Z6780,Z2233,Z2233⟩,(R u62 Z3192 62)⟩,⟨⟨(R u65 Z431 65),Z4774,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5779 u117 117),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2401,Z6925,Z2401,Z2401⟩,Z3472⟩,⟨⟨Z583,Z4935,Z583,Z583⟩,⟨(R u100 Z1862 100),Z6076,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2635,Z7158,Z2635,Z2635⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z897 114),Z5278,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z2071,Z6516,Z2071,Z2071⟩,⟨Z2917,Z7587,Z2917,Z2917⟩⟩,⟨⟨Z298,Z4602,Z298,Z298⟩,⟨(R u20 Z1183 20),(R (R Z5551 u93 93) u109 109),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2258,Z6813,Z2258,Z2258⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z480,(R Z4815 u93 93),Z480,Z480⟩,⟨(R u65 Z1703 65),Z5809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6957,Z2472,Z2472⟩,Z3595⟩,⟨⟨Z620,(R Z4976 u93 93),Z620,Z620⟩,⟨Z1898,Z6168,Z1898,Z1898⟩,⟨Z2664,Z7276,Z2664,Z2664⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4284 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z977 20),(R Z5330 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2131 u109 109),Z6668,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2957 121),Z7683,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1300 28),Z5715,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2282 100),Z6866,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3341⟩,⟨⟨Z515,Z4863,Z515,Z515⟩,⟨Z1756,(R Z5848 u117 117),Z1756,Z1756⟩,⟨Z2502,Z7048,Z2502,Z2502⟩,Z3677⟩,⟨⟨Z677,Z5019,Z677,Z677⟩,⟨Z1951,Z6244,Z1951,Z1951⟩,⟨(R u114 (R u100 Z2706 100) 114),Z7302,(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4403 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,Z5375,Z1027,Z1027⟩,⟨Z2196,Z6713,Z2196,Z2196⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7827,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),Z4722,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z5744,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u62 Z2354 62),Z6890,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3390⟩,⟨⟨(R u28 Z554 28),Z4887,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1846 100),Z6004,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u114 Z2599 114),Z7070,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R Z5051 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1990 7),Z6332,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2812 126),Z7428,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z5258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2053 u36 36),Z6444,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2885,Z7510,Z2885,Z2885⟩⟩,⟨⟨Z270,Z4570,Z270,Z270⟩,⟨Z1115,Z5409,Z1115,Z1115⟩,⟨Z2239,Z6790,Z2239,Z2239⟩,(R u126 Z3197 126)⟩,⟨⟨Z453,Z4781,Z453,Z453⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R Z5784 u117 117),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u63 Z2413 63),Z6932,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3509⟩,⟨⟨(R Z593 u92 92),Z4943,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1866 100),Z6092,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2646,Z7169,Z2646,Z2646⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z910 114),(R (R Z5288 u109 109) u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u100 Z2075 100),Z6532,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2926,Z7627,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z306 7),(R Z4608 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1222 96),(R (R Z5559 u93 93) u109 109),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u100 Z2270 100),Z6817,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3317⟩,⟨⟨Z484,(R Z4819 u93 93),Z484,Z484⟩,⟨(R (R Z1735 u36 36) u50 50),(R Z5818 u109 109),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R Z2480 u64 64),Z6988,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3633⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5004 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6184,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u20 Z2673 20),Z7285,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4295,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5335 u93 93),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨Z2159,Z6680,Z2159,Z2159⟩,⟨(R u121 Z2961 121),Z7718,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4664,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5722,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2286 100),Z6878,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3355⟩,⟨⟨(R u91 Z522 91),Z4869,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1788 u36 36),Z5866,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2506,Z7054,Z2506,Z2506⟩,Z3692⟩,⟨⟨Z689,Z5026,Z689,Z689⟩,⟨Z1963,Z6268,Z1963,Z1963⟩,⟨(R Z2740 u61 61),Z7340,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3976⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4414 u93 93),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1047,Z5380,Z1047,Z1047⟩,⟨Z2207,Z6732,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z7835,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z386,(R Z4737 u93 93),Z386,Z386⟩,⟨Z1452,(R Z5753 u109 109),Z1452,Z1452⟩,⟨(R u62 Z2362 62),Z6896,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3427⟩,⟨⟨(R u28 Z558 28),(R Z4898 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1850 100),Z6020,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7077,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3739⟩,⟨⟨(R Z779 u32 32),Z5197,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u7 Z1996 7),Z6348,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2818 126),Z7470,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z5265,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z2057 100),Z6472,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2899 u64 64),Z7571,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z289,Z4580,Z289,Z289⟩,⟨(R Z1128 u94 94),Z5415,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,Z6801,Z2243,Z2243⟩,(R u126 Z3207 126)⟩,⟨⟨Z469,Z4789,Z469,Z469⟩,⟨(R u1 Z1672 1),(R (R Z5792 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6939,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3531⟩,⟨⟨(R Z597 u92 92),Z4949,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u100 Z1870 100),Z6108,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2655,Z7198,Z2655,Z2655⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4258 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z958 91),Z5296,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 Z2086 57),Z6636,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2939 57),Z7632,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4624 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R (R Z5581 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,Z6827,Z2274,Z2274⟩,Z3322⟩,⟨⟨Z488,(R Z4851 u109 109),Z488,Z488⟩,⟨(R u114 Z1744 114),(R (R Z5828 u109 109) u117 117),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2487,Z7024,Z2487,Z2487⟩,Z3647⟩,⟨⟨Z652,Z5009,Z652,Z652⟩,⟨Z1925,Z6212,Z1925,Z1925⟩,⟨(R u114 Z2693 114),Z7290,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4304,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5363,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z2175,Z6696,Z2175,Z2175⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7727,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4696 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R Z5728 u109 109) u117 117),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2304,Z6882,Z2304,Z2304⟩,Z3375⟩,⟨⟨Z546,Z4874,Z546,Z546⟩,⟨(R u100 Z1793 100),Z5960,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7061,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3710⟩,⟨⟨(R Z702 u94 94),(R (R Z5032 u109 109) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1974,Z6284,Z1974,Z1974⟩,⟨Z2772,Z7381,Z2772,Z2772⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4528,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z5386 u117 117),Z1076,Z1076⟩,⟨Z2219,Z6747,Z2219,Z2219⟩,⟨(R u28 Z3081 28),Z7843,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4743 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1471 u31 31) u61 61),Z5758,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u62 Z2368 62),Z6900,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3451⟩,⟨⟨Z564,(R Z4923 u93 93),Z564,Z564⟩,⟨(R u100 Z1854 100),Z6032,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2613,Z7081,Z2613,Z2613⟩,Z3759⟩,⟨⟨Z797,Z5201,Z797,Z797⟩,⟨(R u71 Z2012 71),Z6376,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2830 63),Z7480,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4068 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z802,(R Z5224 u93 93),Z802,Z802⟩,⟨(R u71 Z2021 71),Z6404,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2857,Z7488,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4546,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5394 u109 109),Z1088,Z1088⟩,⟨Z2226,Z6761,Z2226,Z2226⟩,(R (R Z3120 u92 92) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4768,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1518 62),(R Z5770 u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2393 126),Z6919,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3469⟩,⟨⟨Z576,Z4932,Z576,Z576⟩,⟨(R u100 Z1859 100),Z6052,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2629,Z7147,Z2629,Z2629⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4200 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R Z5273 u117 117),Z859,Z859⟩,⟨(R u100 Z2068 100),Z6504,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2911,Z7584,Z2911,Z2911⟩⟩,⟨⟨Z295,Z4594,Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5544 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2252,Z6807,Z2252,Z2252⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z477,(R Z4795 u117 117),Z477,Z477⟩,⟨(R u65 Z1698 65),Z5799,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6944,Z2459,Z2459⟩,Z3585⟩,⟨⟨Z609,(R Z4972 u93 93),Z609,Z609⟩,⟨Z1894,Z6128,Z1894,Z1894⟩,⟨Z2661,Z7243,Z2661,Z2661⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4278,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z974 20),(R Z5308 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2119 121),Z6656,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z7675,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4642 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5712,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u100 Z2279 100),Z6838,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3333⟩,⟨⟨Z493,Z4859,Z493,Z493⟩,⟨(R u100 Z1753 100),Z5844,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2495,Z7032,Z2495,Z2495⟩,Z3666⟩,⟨⟨Z663,Z5016,Z663,Z663⟩,⟨Z1937,Z6232,Z1937,Z1937⟩,⟨(R u100 Z2700 100),Z7299,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4386 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 (R u20 Z990 20) 28),Z5371,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z2188 u122 122),Z6705,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3020 57),Z7821,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4704,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1387 91),Z5735,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2320 u61 61),Z6887,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3385⟩,⟨⟨Z551,Z4884,Z551,Z551⟩,⟨Z1802,Z5980,Z1802,Z1802⟩,⟨(R u114 Z2590 114),Z7067,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3719⟩,⟨⟨(R u7 Z714 7),Z5040,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1984 7),Z6308,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2787 62),Z7393,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4090 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z5231 u93 93) u117 117),Z811,Z811⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7498,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4560 u109 109),Z267,Z267⟩,⟨Z1105,Z5400,Z1105,Z1105⟩,⟨Z2236,Z6782,Z2236,Z2236⟩,(R u62 Z3193 62)⟩,⟨⟨Z436,Z4775,Z436,Z436⟩,⟨(R u96 (R u95 Z1641 95) 96),Z5780,(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨Z2402,Z6926,Z2402,Z2402⟩,Z3501⟩,⟨⟨Z585,(R Z4938 u93 93),Z585,Z585⟩,⟨(R u100 Z1863 100),Z6080,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2640,Z7161,Z2640,Z2640⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4220,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u114 Z899 114),Z5283,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z2072,Z6520,Z2072,Z2072⟩,⟨Z2920,Z7615,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z303 7),Z4603,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u20 Z1195 20),(R Z5552 u93 93),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2261,Z6814,Z2261,Z2261⟩,(R u126 Z3304 126)⟩,⟨⟨Z481,(R Z4816 u93 93),Z481,Z481⟩,⟨(R u65 Z1704 65),(R Z5811 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),Z6976,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3613⟩,⟨⟨Z621,(R Z4977 u93 93),Z621,Z621⟩,⟨(R (R Z1918 u109 109) u117 117),Z6172,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2665,Z7278,Z2665,Z2665⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4286,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5331 u93 93),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2136,Z6672,Z2136,Z2136⟩,⟨(R u121 Z2958 121),Z7686,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4656,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1302 28),(R Z5717 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2283 100),Z6867,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3351⟩,⟨⟨(R Z517 u27 27),Z4865,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u114 Z1758 114),Z5850,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2503,Z7049,Z2503,Z2503⟩,Z3689⟩,⟨⟨Z678,Z5022,Z678,Z678⟩,⟨Z1954,Z6248,Z1954,Z1954⟩,⟨(R u100 Z2709 100),Z7303,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5377,Z1032,Z1032⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,⟨(R u121 Z3046 121),Z7828,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4724,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1410 28),(R Z5747 u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2356 62),Z6893,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3422⟩,⟨⟨Z555,(R Z4894 u117 117),Z555,Z555⟩,⟨(R u100 Z1847 100),Z6008,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u114 Z2602 114),Z7074,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3735⟩,⟨⟨Z758,(R Z5052 u117 117),Z758,Z758⟩,⟨(R u7 Z1992 7),Z6336,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),Z7442,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4103,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5261,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2054,Z6448,Z2054,Z2054⟩,⟨Z2888,Z7518,Z2888,Z2888⟩⟩,⟨⟨Z271,Z4571,Z271,Z271⟩,⟨(R Z1124 u94 94),Z5410,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2240,Z6791,Z2240,Z2240⟩,(R u126 Z3198 126)⟩,⟨⟨Z456,Z4782,Z456,Z456⟩,⟨Z1659,Z5786,Z1659,Z1659⟩,⟨Z2423,Z6933,Z2423,Z2423⟩,Z3519⟩,⟨⟨Z594,(R Z4944 u109 109),Z594,Z594⟩,⟨(R u100 Z1867 100),Z6096,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2648,Z7171,Z2648,Z2648⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z911 u84 84),(R Z5289 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2076,Z6620,Z2076,Z2076⟩,⟨Z2928,Z7629,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z309 7),Z4610,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1223 96),(R Z5570 u93 93),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2271,Z6818,Z2271,Z2271⟩,Z3318⟩,⟨⟨Z485,(R Z4823 u93 93),Z485,Z485⟩,⟨(R u100 Z1739 100),(R (R Z5819 u109 109) u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2482,Z6990,Z2482,Z2482⟩,Z3642⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z5005,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6188,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u20 Z2675 20),Z7287,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4296,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z982 20),(R (R Z5336 u93 93) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2161,Z6684,Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z7721,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5723,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2287,Z6879,Z2287,Z2287⟩,Z3359⟩,⟨⟨(R u91 Z529 91),Z4871,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1790 u36 36),(R Z5869 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2507,Z7055,Z2507,Z2507⟩,Z3696⟩,⟨⟨Z691,Z5027,Z691,Z691⟩,⟨Z1971,Z6272,Z1971,Z1971⟩,⟨(R Z2741 u61 61),Z7341,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3984⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4416 u93 93),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5382 u109 109),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2210,Z6733,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7837,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z387,Z4740,Z387,Z387⟩,⟨Z1455,Z5754,Z1455,Z1455⟩,⟨(R u62 Z2364 62),Z6897,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3430⟩,⟨⟨(R u28 Z560 28),(R Z4899 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u100 Z1851 100),Z6024,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u114 Z2610 114) u122 122),Z7078,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3756⟩,⟨⟨Z780,Z5198,Z780,Z780⟩,⟨(R u7 Z1997 7),Z6352,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z7471,Z2825,Z2825⟩,(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z5266,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z2061 100),Z6476,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2900 u64 64),Z7576,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z290,Z4582,Z290,Z290⟩,⟨(R u7 Z1132 7),(R Z5537 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6802,Z2245,Z2245⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z470,Z4790,Z470,Z470⟩,⟨(R u65 Z1689 65),(R Z5793 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6940,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3534⟩,⟨⟨(R Z598 u92 92),Z4950,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨Z2657,Z7199,Z2657,Z2657⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4260 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5303 u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z6640,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),Z7639,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4631 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5584 u93 93),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2275,Z6833,Z2275,Z2275⟩,Z3324⟩,⟨⟨Z489,Z4854,Z489,Z489⟩,⟨(R u114 Z1746 114),(R Z5829 u109 109),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2488,Z7025,Z2488,Z2488⟩,Z3649⟩,⟨⟨Z653,Z5010,Z653,Z653⟩,⟨Z1926,Z6216,Z1926,Z1926⟩,⟨(R u114 Z2694 114),Z7291,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3878⟩⟩,⟨⟨⟨Z87,Z4306,Z87,Z87⟩,⟨(R u20 Z986 20),(R Z5365 u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2183 u122 122),Z6697,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7728,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4699,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1381 91),(R Z5729 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2310,Z6883,Z2310,Z2310⟩,Z3376⟩,⟨⟨Z547,(R Z4876 u109 109),Z547,Z547⟩,⟨(R u100 Z1794 100),Z5964,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7062,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3712⟩,⟨⟨(R Z703 u94 94),(R Z5033 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1975,Z6288,Z1975,Z1975⟩,⟨(R u62 Z2774 62),Z7385,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4535,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5387,Z1077,Z1077⟩,⟨Z2220,Z6749,Z2220,Z2220⟩,⟨(R u28 Z3091 28),Z7844,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u65 Z415 65),Z4746,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1472 u61 61),Z5759,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2386 126),Z6912,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3452⟩,⟨⟨(R u28 Z565 28),Z4926,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1855 100),Z6036,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2619,Z7094,Z2619,Z2619⟩,Z3760⟩,⟨⟨(R u96 Z798 96),Z5203,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u71 Z2013 71),Z6380,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 Z2834 63),Z7481,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z803 96),(R Z5225 u93 93),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u71 Z2022 71),Z6408,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7490,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4548,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1098,(R Z5395 u109 109),Z1098,Z1098⟩,⟨Z2228,Z6762,Z2228,Z2228⟩,(R (R Z3123 u92 92) u122 122)⟩,⟨⟨(R u65 Z428 65),(R Z4770 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1519 62),Z5771,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2394 126),Z6920,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3470⟩,⟨⟨Z577,(R Z4933 u117 117),Z577,Z577⟩,⟨(R u100 Z1860 100),Z6056,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2632,Z7155,Z2632,Z2632⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5274,Z864,Z864⟩,⟨(R u100 Z2069 100),Z6508,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2913,Z7585,Z2913,Z2913⟩⟩,⟨⟨Z296,Z4595,Z296,Z296⟩,⟨(R u7 Z1148 7),(R Z5548 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2254,Z6811,Z2254,Z2254⟩,(R u126 Z3301 126)⟩,⟨⟨Z478,Z4796,Z478,Z478⟩,⟨(R u65 Z1700 65),Z5800,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6947,Z2461,Z2461⟩,Z3589⟩,⟨⟨Z615,(R Z4974 u93 93),Z615,Z615⟩,⟨Z1895,Z6160,Z1895,Z1895⟩,⟨Z2662,Z7246,Z2662,Z2662⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4280,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 (R u20 Z975 20) 28),Z5310,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u121 Z2123 121),Z6660,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),Z7680,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4644 u109 109),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1288,(R Z5713 u117 117),Z1288,Z1288⟩,⟨Z2280,Z6864,Z2280,Z2280⟩,Z3335⟩,⟨⟨Z500,(R Z4860 u109 109),Z500,Z500⟩,⟨(R u114 (R u100 Z1754 100) 114),Z5845,(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨Z2500,Z7035,Z2500,Z2500⟩,Z3670⟩,⟨⟨Z675,(R Z5017 u117 117),Z675,Z675⟩,⟨Z1948,Z6236,Z1948,Z1948⟩,⟨(R u114 Z2703 114),Z7300,(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4392 u93 93) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z993 20),Z5373,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2189,Z6708,Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z7824,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4712 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5736,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2348,Z6888,Z2348,Z2348⟩,Z3386⟩,⟨⟨(R u28 Z552 28),(R Z4885 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1817,Z5984,Z1817,Z1817⟩,⟨(R u114 Z2596 114),Z7068,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3722⟩,⟨⟨(R u7 Z716 7),(R Z5047 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1986 7),Z6324,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),Z7396,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4018 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4092 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z5232 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2044,Z6436,Z2044,Z2044⟩,⟨Z2878,Z7499,Z2878,Z2878⟩⟩,⟨⟨Z268,Z4562,Z268,Z268⟩,⟨Z1108,Z5401,Z1108,Z1108⟩,⟨Z2237,Z6788,Z2237,Z2237⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z440,Z4777,Z440,Z440⟩,⟨(R u96 (R u95 Z1642 95) 96),Z5781,(R u96 (R u95 Z1642 95) 96),(R u96 (R u95 Z1642 95) 96)⟩,⟨(R u63 Z2404 63),Z6927,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3503⟩,⟨⟨Z587,Z4941,Z587,Z587⟩,⟨(R u100 Z1864 100),Z6084,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2643,Z7165,Z2643,Z2643⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4224 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z908 114),(R Z5285 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u100 Z2073 100),Z6524,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2924,Z7621,Z2924,Z2924⟩⟩,⟨⟨(R u7 Z304 7),Z4604,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1198,(R (R Z5555 u93 93) u117 117),Z1198,Z1198⟩,⟨(R Z2268 u36 36),Z6815,(R Z2268 u36 36),(R Z2268 u36 36)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z482,(R Z4817 u93 93),Z482,Z482⟩,⟨Z1706,(R Z5812 u117 117),Z1706,Z1706⟩,⟨(R Z2477 u64 64),Z6978,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3620⟩,⟨⟨Z624,Z5002,Z624,Z624⟩,⟨(R Z1919 u109 109),Z6176,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2666,Z7281,Z2666,Z2666⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z979 20) 28),(R (R Z5332 u93 93) u109 109),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,⟨(R u121 Z2959 121),Z7713,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4660 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1313,Z5718,Z1313,Z1313⟩,⟨Z2284,Z6872,Z2284,Z2284⟩,Z3352⟩,⟨⟨(R Z518 u27 27),Z4866,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1765,(R Z5863 u117 117),Z1765,Z1765⟩,⟨Z2504,Z7050,Z2504,Z2504⟩,Z3690⟩,⟨⟨Z679,Z5024,Z679,Z679⟩,⟨Z1957,Z6252,Z1957,Z1957⟩,⟨Z2729,Z7304,Z2729,Z2729⟩,Z3955⟩⟩,⟨⟨⟨Z141,(R (R Z4408 u93 93) u117 117),Z141,Z141⟩,⟨Z1038,(R Z5378 u117 117),Z1038,Z1038⟩,⟨Z2200,Z6716,Z2200,Z2200⟩,⟨(R u121 Z3047 121),Z7830,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4734,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5748 u117 117),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u62 Z2358 62),Z6894,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3424⟩,⟨⟨(R u28 Z556 28),Z4895,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1848 100),Z6012,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u114 Z2605 114),Z7075,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3737⟩,⟨⟨Z771,Z5054,Z771,Z771⟩,⟨(R u7 Z1993 7),Z6340,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7464,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2055 u36 36),Z6452,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2890,Z7520,Z2890,Z2890⟩⟩,⟨⟨Z287,Z4572,Z287,Z287⟩,⟨(R Z1126 u94 94),(R Z5412 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2241,Z6793,Z2241,Z2241⟩,(R u126 Z3201 126)⟩,⟨⟨Z459,(R Z4785 u93 93),Z459,Z459⟩,⟨(R u1 Z1663 1),(R Z5789 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z6934,Z2432,Z2432⟩,Z3527⟩,⟨⟨(R Z595 u92 92),Z4945,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1868 100),Z6100,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2649,Z7186,Z2649,Z2649⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4244,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z924 20),(R Z5290 u109 109),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2080,Z6628,Z2080,Z2080⟩,⟨Z2930,Z7630,Z2930,Z2930⟩⟩,⟨⟨(R u7 Z315 7),Z4614,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u96 Z1228 96),(R (R Z5577 u93 93) u117 117),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2272,Z6822,Z2272,Z2272⟩,Z3319⟩,⟨⟨Z486,(R Z4824 u93 93),Z486,Z486⟩,⟨(R u100 Z1740 100),(R Z5820 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2484,Z7017,Z2484,Z2484⟩,Z3644⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5007,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6192,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u20 Z2684 20),Z7288,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4298 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z983 20),(R Z5337 u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2162,Z6688,Z2162,Z2162⟩,⟨(R u121 Z2963 121),Z7724,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4668,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5725 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2288 100),Z6880,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3372⟩,⟨⟨(R u91 Z535 91),(R Z4872 u117 117),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1791,Z5950,Z1791,Z1791⟩,⟨(R u57 Z2518 57),Z7056,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R Z699 u94 94),(R Z5029 u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1972,Z6276,Z1972,Z1972⟩,⟨(R Z2743 u61 61),Z7342,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3986⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4516,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5383,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2212,Z6744,Z2212,Z2212⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7838,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4741,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,Z5756,Z1464,Z1464⟩,⟨(R u62 Z2365 62),Z6898,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3443⟩,⟨⟨(R u28 Z562 28),Z4901,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u100 Z1852 100),Z6028,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7079,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3757⟩,⟨⟨(R Z783 u32 32),Z5199,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u71 Z2007 71),Z6356,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z7472,Z2826,Z2826⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),Z5268,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z2062 100),Z6484,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2902 u64 64),Z7577,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z292,Z4584,Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z6803,Z2246,Z2246⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z472,(R Z4791 u109 109),Z472,Z472⟩,⟨(R u65 Z1692 65),(R Z5794 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6941,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3550⟩,⟨⟨Z599,(R Z4968 u93 93),Z599,Z599⟩,⟨Z1876,Z6116,Z1876,Z1876⟩,⟨Z2658,Z7200,Z2658,Z2658⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4272,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z971 20),Z5304,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2095 57),Z6644,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z7641,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4632 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1270 121),Z5708,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2276 100),Z6835,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3326⟩,⟨⟨Z490,(R Z4855 u117 117),Z490,Z490⟩,⟨(R u100 Z1749 100),(R (R Z5832 u109 109) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2489,Z7028,Z2489,Z2489⟩,Z3651⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨Z1928,Z6220,Z1928,Z1928⟩,⟨(R u114 (R u100 Z2695 100) 114),Z7293,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4308,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5366,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R Z2185 u122 122),Z6700,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7731,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4700,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5730 u109 109),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R Z2316 u61 61),Z6884,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3380⟩,⟨⟨Z548,(R (R Z4879 u109 109) u117 117),Z548,Z548⟩,⟨(R u100 Z1796 100),Z5968,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2547 121),Z7063,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R Z704 u94 94),(R Z5034 u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1976,Z6292,Z1976,Z1976⟩,⟨(R u62 Z2780 62),Z7389,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4536,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,Z5388,Z1079,Z1079⟩,⟨Z2222,Z6751,Z2222,Z2222⟩,⟨(R Z3092 u64 64),Z7847,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4747 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1507 62),(R Z5761 u109 109),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2388 126),Z6915,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3454⟩,⟨⟨(R u28 Z566 28),Z4927,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1856 100),Z6040,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2620,Z7106,Z2620,Z2620⟩,Z3762⟩,⟨⟨Z799,(R Z5204 u117 117),Z799,Z799⟩,⟨(R u71 Z2016 71),Z6384,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z2836 63),Z7483,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z804 96),(R Z5228 u93 93),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u71 Z2023 71),Z6424,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7496,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4554,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1102,Z5398,Z1102,Z1102⟩,⟨Z2232,Z6764,Z2232,Z2232⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z430 65),Z4773,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1520 62),Z5772,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2396 u109 109),Z6924,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3471⟩,⟨⟨Z581,Z4934,Z581,Z581⟩,⟨(R u100 Z1861 100),Z6060,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2633,Z7156,Z2633,Z2633⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4212,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z875 20),Z5275,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2070,Z6512,Z2070,Z2070⟩,⟨Z2914,Z7586,Z2914,Z2914⟩⟩,⟨⟨Z297,Z4596,Z297,Z297⟩,⟨Z1182,(R Z5549 u93 93),Z1182,Z1182⟩,⟨Z2255,Z6812,Z2255,Z2255⟩,(R u126 Z3302 126)⟩,⟨⟨Z479,Z4797,Z479,Z479⟩,⟨(R u65 Z1701 65),Z5808,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z6955,Z2463,Z2463⟩,Z3591⟩,⟨⟨Z618,(R (R Z4975 u93 93) u117 117),Z618,Z618⟩,⟨Z1897,Z6164,Z1897,Z1897⟩,⟨Z2663,Z7273,Z2663,Z2663⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4282 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z976 20),(R Z5329 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u121 Z2125 121),Z6664,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),Z7682,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R u28 Z1291 28),Z5714,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2281,Z6865,Z2281,Z2281⟩,Z3337⟩,⟨⟨(R Z514 u27 27),Z4861,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u114 Z1755 114),(R Z5847 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2501,Z7038,Z2501,Z2501⟩,Z3675⟩,⟨⟨Z676,Z5018,Z676,Z676⟩,⟨Z1949,Z6240,Z1949,Z1949⟩,⟨(R u114 (R u100 Z2704 100) 114),Z7301,(R u114 (R u100 Z2704 100) 114),(R u114 (R u100 Z2704 100) 114)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4396 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5374 u109 109),Z1023,Z1023⟩,⟨Z2194,Z6712,Z2194,Z2194⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7825,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4716 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5743 u117 117),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u62 Z2351 62),Z6889,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩,⟨⟨Z553,Z4886,Z553,Z553⟩,⟨(R u100 Z1845 100),Z5988,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u114 Z2598 114),Z7069,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3732⟩,⟨⟨(R u7 Z720 7),Z5048,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1987 7),Z6328,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7412,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,(R Z4020 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4094,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5233 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2052 u36 36),Z6440,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2884,Z7508,Z2884,Z2884⟩⟩,⟨⟨Z269,Z4564,Z269,Z269⟩,⟨Z1114,(R Z5408 u117 117),Z1114,Z1114⟩,⟨Z2238,Z6789,Z2238,Z2238⟩,(R u126 Z3195 126)⟩,⟨⟨Z452,(R Z4780 u117 117),Z452,Z452⟩,⟨(R u96 Z1652 96),(R Z5783 u117 117),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u63 Z2407 63),Z6928,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3505⟩,⟨⟨Z590,Z4942,Z590,Z590⟩,⟨(R u100 Z1865 100),Z6088,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2645,Z7167,Z2645,Z2645⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4228,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z909 114),(R Z5287 u109 109),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u100 Z2074 100),Z6528,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2925,Z7624,Z2925,Z2925⟩⟩,⟨⟨(R u7 Z305 7),(R Z4606 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u32 32),(R Z5557 u93 93),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2269,Z6816,Z2269,Z2269⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z483,(R (R Z4818 u93 93) u109 109),Z483,Z483⟩,⟨Z1712,Z5814,Z1712,Z1712⟩,⟨(R Z2478 u64 64),Z6980,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3632⟩,⟨⟨Z625,Z5003,Z625,Z625⟩,⟨(R Z1920 u117 117),Z6180,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2671,Z7284,Z2671,Z2671⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4294,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z980 20),(R Z5333 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2157,Z6677,Z2157,Z2157⟩,⟨(R u121 Z2960 121),Z7716,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4662,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5721 u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u100 Z2285 100),Z6875,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3353⟩,⟨⟨(R Z519 u27 27),(R Z4868 u109 109),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1787 u36 36),(R Z5864 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2505,Z7051,Z2505,Z2505⟩,Z3691⟩,⟨⟨Z680,(R Z5025 u117 117),Z680,Z680⟩,⟨Z1959,Z6264,Z1959,Z1959⟩,⟨Z2735,Z7305,Z2735,Z2735⟩,Z3974⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4412 u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1046,Z5379,Z1046,Z1046⟩,⟨Z2204,Z6731,Z2204,Z2204⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7831,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4735,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),Z5750,(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,⟨(R u62 Z2360 62),Z6895,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3425⟩,⟨⟨Z557,Z4896,Z557,Z557⟩,⟨(R u100 Z1849 100),Z6016,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7076,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3738⟩,⟨⟨Z773,(R Z5194 u93 93),Z773,Z773⟩,⟨(R u7 Z1995 7),Z6344,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7465,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4105 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5264 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2056 u36 36),Z6468,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2897,Z7567,Z2897,Z2897⟩⟩,⟨⟨Z288,(R Z4576 u117 117),Z288,Z288⟩,⟨(R Z1127 u94 94),(R Z5413 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,Z6795,Z2242,Z2242⟩,(R u126 Z3202 126)⟩,⟨⟨Z467,Z4788,Z467,Z467⟩,⟨(R u1 Z1666 1),(R Z5791 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6938,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3530⟩,⟨⟨(R Z596 u92 92),(R Z4948 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1869 100),Z6104,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2652,Z7197,Z2652,Z2652⟩,Z3829⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨(R Z943 u27 27),(R Z5294 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,⟨(R u57 Z2935 57),Z7631,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4616,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5578 u93 93),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u100 Z2273 100),Z6823,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3320⟩,⟨⟨Z487,Z4850,Z487,Z487⟩,⟨(R u114 (R u100 Z1741 100) 114),(R Z5821 u109 109),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨Z2485,Z7020,Z2485,Z2485⟩,Z3645⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z5008 u117 117),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1924,Z6208,Z1924,Z1924⟩,⟨(R (R Z2687 u36 36) u50 50),Z7289,(R (R Z2687 u36 36) u50 50),(R (R Z2687 u36 36) u50 50)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4300 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z5338 u93 93),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2169,Z6692,Z2169,Z2169⟩,⟨(R (R u121 Z2964 121) u122 122),Z7725,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4695 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5727 u109 109),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2291,Z6881,Z2291,Z2291⟩,Z3373⟩,⟨⟨(R Z541 u79 79),Z4873,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u100 Z1792 100),Z5956,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7060,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3708⟩,⟨⟨(R Z701 u94 94),(R Z5031 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1973,Z6280,Z1973,Z1973⟩,⟨(R Z2744 u61 61),Z7351,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3988⟩⟩,⟨⟨⟨Z194,(R Z4524 u109 109),Z194,Z194⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5385,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2217,Z6745,Z2217,Z2217⟩,⟨Z3071,Z7840,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4742,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5757 u117 117),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u62 Z2367 62),Z6899,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3446⟩,⟨⟨(R u28 Z563 28),Z4921,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u100 Z1853 100),Z6029,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7080,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3758⟩,⟨⟨(R u96 Z796 96),(R Z5200 u109 109),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u71 Z2010 71),Z6360,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2827 63),Z7477,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z5269 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2064,Z6488,Z2064,Z2064⟩,⟨(R Z2904 u64 64),Z7582,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z293,(R Z4590 u109 109),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5540 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,Z6804,Z2248,Z2248⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z473,Z4792,Z473,Z473⟩,⟨(R u65 Z1694 65),Z5797,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6942,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3566⟩,⟨⟨Z603,(R Z4969 u93 93),Z603,Z603⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨Z2659,Z7224,Z2659,Z2659⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 (R u20 Z972 20) 28),Z5305,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u121 Z2112 121),Z6648,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z7671,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4636 u109 109) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R Z5709 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2277 100),Z6836,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3328⟩,⟨⟨Z491,Z4856,Z491,Z491⟩,⟨(R u114 (R u100 Z1750 100) 114),(R Z5835 u109 109),(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨Z2491,Z7029,Z2491,Z2491⟩,Z3663⟩,⟨⟨Z655,(R Z5013 u109 109),Z655,Z655⟩,⟨Z1931,Z6224,Z1931,Z1931⟩,⟨Z2697,Z7294,Z2697,Z2697⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z5369 u117 117),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R Z2186 u122 122),Z6701,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3018,Z7812,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4702,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 (R u91 Z1385 91) 95),Z5733,(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨(R Z2318 u61 61),Z6885,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3382⟩,⟨⟨(R u28 Z549 28),(R Z4880 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1797 100),Z5972,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2548 121),Z7064,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u7 Z707 7),(R Z5038 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1977,Z6300,Z1977,Z1977⟩,⟨(R u62 Z2781 62),Z7390,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4540 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5390 u109 109),Z1082,Z1082⟩,⟨Z2223,Z6759,Z2223,Z2223⟩,⟨(R Z3118 u122 122),Z7849,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4748,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1509 62),(R Z5766 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2390 126),Z6917,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3456⟩,⟨⟨Z573,(R Z4929 u109 109),Z573,Z573⟩,⟨(R u100 Z1857 100),Z6044,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2623,Z7112,Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u96 Z800 96),Z5205,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u71 Z2018 71),Z6392,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z2839 63),Z7484,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28972 ok28972)
