import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s12958 : Store4 := (node (node (node (node (node (lf 286731) (lf 1663051) (lf 102258474024971) (lf 1026932877441138742)) (node (lf 102265185861787) (lf 7181475939) (lf 100066027552820) (lf 116561924390984)) (node (lf 102816082665643) (lf 1958065) (lf 13690732584) (lf 14497021964)) (node (lf 9076653869361651925158) (lf 3326247) (lf 116559776251948) (lf 999910180299456586))) (node (node (lf 1302673) (lf 7449862223) (lf 102258876825611) (lf 116560715317306)) (node (lf 10805829783) (lf 127008828350631) (lf 125354795368512) (lf 125358956970084)) (node (lf 1351106279510409228) (lf 135255098540210) (lf 126458065109032) (lf 999917874599149590)) (node (lf 102816283967642) (lf 3359035) (lf 116560715268148) (lf 1044953874765250640))) (node (node (lf 1543675923) (lf 941365585509941392) (lf 126458467762187) (lf 116560715497530)) (node (lf 88521290481808) (lf 57731273269289) (lf 14631010424) (lf 128657088512106)) (node (lf 11745452199) (lf 210014640652350) (lf 6863008545114027376684) (lf 130854232637476)) (node (lf 175926223028272) (lf 3424613) (lf 13691191348) (lf 175926223028272))) (node (node (lf 18143619768329) (lf 120410684874907) (lf 8486529178191163850776) (lf 126457528238144)) (node (lf 127005875364007) (lf 129207851638955) (lf 900819985864507432) (lf 104465953177608)) (node (lf 12483739827) (lf 3211535) (lf 116559775793196) (lf 999900284157935664)) (node (lf 1630279) (lf 3449251) (lf 954865387798216758) (lf 1630279)))) (node (node (node (lf 319495) (lf 129207314800843) (lf 94561490010123) (lf 1026937275487649846)) (node (lf 10738704538) (lf 15772475619) (lf 125354795368500) (lf 119860189904968)) (node (lf 102266259734699) (lf 1712305) (lf 126450682822696) (lf 999913472794427404)) (node (lf 9076653868811560468630) (lf 3260715) (lf 1035947772606201900) (lf 127557845844072))) (node (node (lf 1695919) (lf 16040730831) (lf 1035930175722176523) (lf 1053944574500143162)) (node (lf 12819095707) (lf 9076870068535266394310) (lf 14228750492) (lf 1035953272311824484)) (node (lf 1441965) (lf 8121147479) (lf 126450683002920) (lf 1044936279357980704)) (node (lf 4362592315) (lf 3350935) (lf 13690732596) (lf 4362592315))) (node (node (lf 151734215417874) (lf 14631469267) (lf 126451891093515) (lf 116560715776058)) (node (lf 2886000675) (lf 66527500509225) (lf 837764092583575592) (lf 125352379449430)) (node (lf 1450033) (lf 3260675) (lf 981884785868062764) (lf 130856380121124)) (node (lf 5570617411) (lf 3441003) (lf 128657088397364) (lf 5570617411))) (node (node (lf 119309428007063) (lf 120410617757850) (lf 10469507112) (lf 125358553464896)) (node (lf 22542605918217) (lf 129207784521898) (lf 1035927976698888232) (lf 122058139484168)) (node (lf 1499191) (lf 3326223) (lf 1053936877918748716) (lf 1071975470382039088)) (node (lf 126457663258823) (lf 3219847) (lf 900819985864589366) (lf 126457663258823)))) (node (node (node (lf 106507) (lf 128657491869899) (lf 1026915279751708679) (lf 1053942375477067830)) (node (lf 1302559) (lf 195719848542244) (lf 116560447635510) (lf 1026930674257133640)) (node (lf 1417261) (lf 811059) (lf 1035937872303685672) (lf 14497021972)) (node (lf 1414164371814629418) (lf 3211569) (lf 1053936878858616876) (lf 972888582937722942))) (node (node (lf 2214731785) (lf 14966972615) (lf 1035937872303685643) (lf 8633977048683239768122)) (node (lf 14966841503) (lf 9076870068535266164902) (lf 128656551936106) (lf 128657088397398)) (node (lf 7449485359) (lf 974903) (lf 14630715432) (lf 101166881308708)) (node (lf 4228341815) (lf 3522881) (lf 126450682822708) (lf 4228341815))) (node (node (lf 84023517438318590189256710) (lf 12618104422856248672326) (lf 85772108038168) (lf 1026922977675739194)) (node (lf 55528894308389) (lf 128108541542600) (lf 1053936877918584872) (lf 128657491165290)) (node (lf 11879702701) (lf 3547567) (lf 918836590108164140) (lf 1044936279760633894)) (node (lf 15369674953) (lf 3342703) (lf 125358956118068) (lf 15369674953))) (node (node (lf 118759605084310) (lf 14967062734) (lf 14631010344) (lf 8053768256)) (node (lf 26940786647049) (lf 16040943847) (lf 112162668757032) (lf 118760543928328)) (node (lf 11437512780695877238806) (lf 3227927) (lf 116561924161580) (lf 999903583229689918)) (node (lf 44535120453641) (lf 3408255) (lf 1035927976698970166) (lf 44535120453641)))) (node (node (node (lf 1206988890464952330) (lf 7449747535) (lf 14630158347) (lf 8634103147273783115830)) (node (lf 6375596059) (lf 61029808365607) (lf 116560716070970) (lf 126458065944678)) (node (lf 26941055082509) (lf 2023603) (lf 125358016593960) (lf 118759605059606)) (node (lf 105015911211163) (lf 3473717) (lf 119858981683252) (lf 1044953874094161990))) (node (node (lf 5436088337) (lf 14027448521) (lf 128656551526411) (lf 1026932877709574202)) (node (lf 88521357631641) (lf 57731273498697) (lf 125358553923684) (lf 14631469176)) (node (lf 7449600047) (lf 206716307161192) (lf 837764092583641132) (lf 104465953177636)) (node (lf 105015844192414) (lf 3342663) (lf 109959216431156) (lf 105015844192414))) (node (node (lf 100066162573463) (lf 14564360344) (lf 1026904284635594776) (lf 14228750400)) (node (lf 56628540137507) (lf 1630363545429098538) (lf 14630158376) (lf 96760244764680)) (node (lf 3959857203) (lf 3178765) (lf 8486340038001930223660) (lf 999900283755282474)) (node (lf 1745101) (lf 3252619) (lf 126451891093556) (lf 1745101))) (node (node (lf 102815008792731) (lf 778321) (lf 819749700650844204) (lf 1053967664244621376)) (node (lf 10920940892388331913224) (lf 131407411994831) (lf 1035930175722176552) (lf 130856380121096)) (node (lf 105015642841255) (lf 3277083) (lf 116559775973420) (lf 118760544862278)) (node (lf 14564270279) (lf 83568655269899) (lf 8412616117599299239990) (lf 14564270279))))) (node (node (node (node (lf 9518817198302440800262) (lf 120410416455883) (lf 4295294987) (lf 1053954475205410870)) (node (lf 119857371906203) (lf 7181492323) (lf 13691486260) (lf 1026932878649098312)) (node (lf 129204361732267) (lf 16040730801) (lf 14227603496) (lf 122058139484172)) (node (lf 9076653869361651925142) (lf 3457321) (lf 119858310856748) (lf 118761215950928))) (node (node (lf 1695889) (lf 14027448523) (lf 112162668757003) (lf 102260353269818)) (node (lf 12819112095) (lf 135805726941383) (lf 126454307012672) (lf 126458468597862)) (node (lf 11812577450) (lf 2023543) (lf 128657088397352) (lf 118759605092378)) (node (lf 1564735) (lf 3391803) (lf 1026922976333217844) (lf 1071975472529522768))) (node (node (lf 1812111379) (lf 1728595) (lf 1035953265466703883) (lf 119860996030522)) (node (lf 88521156264080) (lf 66527500738633) (lf 1035953269090599012) (lf 125358956118102)) (node (lf 12819226795) (lf 210014640521278) (lf 819749694476828716) (lf 118760006991908)) (node (lf 175926223028256) (lf 3457381) (lf 14227783732) (lf 175926223028256))) (node (node (lf 18143619751945) (lf 122060489244874) (lf 94568469332008) (lf 128656551526464)) (node (lf 12215238823) (lf 130857656139978) (lf 112162400288808) (lf 108863999754248)) (node (lf 169328347856932) (lf 3244303) (lf 119858310676524) (lf 1044936280431722544)) (node (lf 98531217785703672605851654) (lf 3473785) (lf 8412553067204515938358) (lf 98531217785703672605851654)))) (node (node (node (lf 581639) (lf 119860593524939) (lf 94562295316491) (lf 1053958873251921974)) (node (lf 10738704538) (lf 1876069) (lf 128653330300980) (lf 1026930672914841672)) (node (lf 128654538801323) (lf 130857454665904) (lf 128649974513704) (lf 122060286967820)) (node (lf 1515702) (lf 3326251) (lf 1053962171115716652) (lf 130856380727406))) (node (node (lf 113261375897744) (lf 13893198023) (lf 14630256651) (lf 102262634971194)) (node (lf 14966579355) (lf 9076870068535266394278) (lf 14631403676) (lf 126457528385638)) (node (lf 1433647) (lf 8121147447) (lf 8053768232) (lf 8191291205416773091360)) (node (lf 4362592311) (lf 3375425) (lf 14227603508) (lf 4362592311))) (node (node (lf 1237015) (lf 14497259730) (lf 85772107841560) (lf 1026922976333447226)) (node (lf 29139809902627) (lf 15638257893) (lf 94562295316520) (lf 126451891093590)) (node (lf 35737416605737) (lf 3318163) (lf 8412535047308448284716) (lf 828759099599880230)) (node (lf 14295867593) (lf 3457387) (lf 14228062260) (lf 14295867593))) (node (node (lf 119309428072601) (lf 999919527894007962) (lf 109961632350248) (lf 128657088397376)) (node (lf 26940786663433) (lf 1957999) (lf 1053942375476805672) (lf 127555697704968)) (node (lf 34638307581975) (lf 3178773) (lf 94566053576748) (lf 909831590682116158)) (node (lf 15436677319) (lf 3416479) (lf 112162400370742) (lf 15436677319)))) (node (node (node (lf 221195) (lf 14027432139) (lf 102258474123275) (lf 100063611895862)) (node (lf 2214846491) (lf 195720049893412) (lf 1026920781068402742) (lf 1035937873511891016)) (node (lf 26941055131685) (lf 1666396739890462770) (lf 109959216431144) (lf 118760006991892)) (node (lf 1414164371814629402) (lf 3375413) (lf 100059853537332) (lf 972891881472655422))) (node (node (lf 3288473609) (lf 16040845519) (lf 14228750347) (lf 900822188109135930)) (node (lf 8191210140627843104918) (lf 9076870067985174806694) (lf 13691486328) (lf 125358957035620)) (node (lf 3154468903) (lf 7986798647) (lf 1035953265466703912) (lf 891809487940616228)) (node (lf 105015911309487) (lf 3547567) (lf 128649974513716) (lf 105015911309487))) (node (node (lf 100615985504407) (lf 12618104419007622332438) (lf 1035913686403563544) (lf 109956934729792)) (node (lf 55528894341157) (lf 1925227) (lf 102258474123304) (lf 1035953266674679908)) (node (lf 11879686289) (lf 3383707) (lf 954865387127128108) (lf 1071975469710950438)) (node (lf 1745097) (lf 3482023) (lf 128657491050548) (lf 1745097))) (node (node (lf 972878685320454294) (lf 14967062686) (lf 125354795368488) (lf 125358956118080)) (node (lf 57727112224777) (lf 16040943791) (lf 116560715268136) (lf 118761215098888)) (node (lf 101717107957927) (lf 3277079) (lf 119860459044908) (lf 1044939579503476798)) (node (lf 57729259986953) (lf 3441023) (lf 100063611715638) (lf 57729259986953)))) (node (node (node (lf 147335631970314) (lf 5302214727) (lf 125351036878859) (lf 1026920778652483638)) (node (lf 4228112407) (lf 108203214755541699262988326) (lf 13691486272) (lf 14228750456)) (node (lf 11068262641749675245580) (lf 1859795) (lf 126457528238120) (lf 1044936278686892054)) (node (lf 104466155454634) (lf 3522869) (lf 1026920777309929524) (lf 8191291228506517274698))) (node (node (lf 5436219409) (lf 14027432137) (lf 13691191307) (lf 1035940076964331578)) (node (lf 88521223381137) (lf 57731273498665) (lf 128657088807018) (lf 1053967671358210148)) (node (lf 11879702699) (lf 25233924214) (lf 94562295382060) (lf 14497021988)) (node (lf 105015844126878) (lf 3359063) (lf 14228750388) (lf 105015844126878))) (node (node (lf 12215107735) (lf 119311240331416) (lf 900803494129762328) (lf 13690912832)) (node (lf 88858040197222780681601030) (lf 1630361895557480490) (lf 125351036878888) (lf 12348325896)) (node (lf 3557187603) (lf 3195149) (lf 8633913990591875072044) (lf 999917875941326890)) (node (lf 1876173) (lf 3375481) (lf 128650914381876) (lf 1876173))) (node (node (lf 120407194837147) (lf 778273) (lf 116559776546860) (lf 125352379449408)) (node (lf 1400875) (lf 1958121) (lf 1053944574500093992) (lf 14495809548)) (node (lf 100617327796375) (lf 3162407) (lf 119860995915820) (lf 999907981276201030)) (node (lf 119311039013063) (lf 10469408779) (lf 900819989085880374) (lf 119311039013063))))) (node (node (node (node (lf 73735) (lf 129206509478091) (lf 14227406859) (lf 112162400829494)) (node (lf 119859250970779) (lf 15504023779) (lf 14228357172) (lf 1035944475950366792)) (node (lf 129205167038635) (lf 1908945) (lf 5771886632) (lf 999907975236206604)) (node (lf 9076626847213796245654) (lf 3522857) (lf 94566053756972) (lf 1044949475108126800))) (node (node (lf 1433759) (lf 14027448519) (lf 116560715268107) (lf 1026922976333267002)) (node (lf 14966595743) (lf 131407143297191) (lf 112163609083976) (lf 128657491853418)) (node (lf 11812577450) (lf 991351) (lf 14228062248) (lf 118759605141536)) (node (lf 35738356244535) (lf 3440955) (lf 1053944574500094004) (lf 35738356244535))) (node (node (lf 1812127763) (lf 5839151171) (lf 1053967664244621323) (lf 1026937275756085306)) (node (lf 2617548835) (lf 66527500738601) (lf 1053967667600113764) (lf 14630715478)) (node (lf 16040452263) (lf 3219847) (lf 918834391084875820) (lf 122060286967844)) (node (lf 175926222913568) (lf 3457383) (lf 14631469108) (lf 175926222913568))) (node (node (lf 101715631349911) (lf 122060489244826) (lf 10469408808) (lf 13691191360)) (node (lf 15436464295) (lf 130857656139946) (lf 116560446799912) (lf 114361557975048)) (node (lf 169328347856916) (lf 3260687) (lf 1026915279751872556) (lf 999917876343980080)) (node (lf 127007486189767) (lf 3539321) (lf 8486340043499488362550) (lf 127007486189767)))) (node (node (node (lf 9740061028098951421958) (lf 128656686547147) (lf 112161729118219) (lf 116560447340598)) (node (lf 1286298) (lf 195720049893474) (lf 100066027634742) (lf 119860190183496)) (node (lf 128655344107691) (lf 974947) (lf 116561654906920) (lf 127557845188620)) (node (lf 12416630936) (lf 3391789) (lf 119858311135276) (lf 1071978769453793374))) (node (node (lf 1140957193) (lf 14966972619) (lf 125351036977163) (lf 954873084648161338)) (node (lf 12819095703) (lf 8781695141208057757862) (lf 125358017052772) (lf 14631469142)) (node (lf 3288719403) (lf 974951) (lf 125358956118056) (lf 101166210138148)) (node (lf 4362592303) (lf 3408193) (lf 14630256692) (lf 4362592303))) (node (node (lf 47832447000599) (lf 47834326425623) (lf 85772107939864) (lf 1026940574290968634)) (node (lf 29140078370853) (lf 15638257865) (lf 112161729118248) (lf 1035953273251348580)) (node (lf 26941055115281) (lf 3350935) (lf 8633895976193365557292) (lf 855785095410728998)) (node (lf 15369609417) (lf 3285391) (lf 125351037157428) (lf 15369609417))) (node (node (lf 101165808427158) (lf 1826911) (lf 13691486248) (lf 14228062272)) (node (lf 57727649128487) (lf 7449960551) (lf 102258876825640) (lf 130854232637448)) (node (lf 11437512784544503578662) (lf 3227925) (lf 918844286689673260) (lf 936853188446388286)) (node (lf 1646665) (lf 3359103) (lf 116560446881846) (lf 1646665)))) (node (node (node (lf 352267) (lf 13960323274) (lf 4295393291) (lf 1026940574022533174)) (node (lf 2214846487) (lf 15571132642) (lf 1053942378832674870) (lf 14631469260)) (node (lf 26941055131661) (lf 2023651) (lf 14228750376) (lf 999913472794427412)) (node (lf 1414164371814563866) (lf 3391797) (lf 112162400288820) (lf 999917877283504190))) (node (node (lf 5435957257) (lf 8781650092566125297862) (lf 125358016593931) (lf 112162668986426)) (node (lf 1318945) (lf 1908841) (lf 14228357206) (lf 126458468663398)) (node (lf 7449468971) (lf 16577781943) (lf 125352379449384) (lf 936845484885409828)) (node (lf 105015911309471) (lf 3162439) (lf 8053588020) (lf 105015911309471))) (node (node (lf 100066162573463) (lf 119311307448473) (lf 1026904284635398168) (lf 1026930672914726976)) (node (lf 1368103) (lf 61030076604459) (lf 4295393320) (lf 122052099014664)) (node (lf 97318457409680) (lf 3178761) (lf 981886984891351084) (lf 972874287944171562)) (node (lf 1876169) (lf 3359091) (lf 14630715444) (lf 1876169))) (node (node (lf 1269787) (lf 122610177917086) (lf 126454307012648) (lf 14630715456)) (node (lf 57727649128457) (lf 16040911055) (lf 102260353220648) (lf 122060286967816)) (node (lf 105015777091751) (lf 3162395) (lf 1026932876770050092) (lf 1071961177267748926)) (node (lf 57729796874249) (lf 3473791) (lf 900819986804178998) (lf 57729796874249)))) (node (node (node (lf 1206988890464952330) (lf 6375989323) (lf 837769590141796363) (lf 900822184887844922)) (node (lf 6375596055) (lf 131407143526599) (lf 14228357184) (lf 14631403606)) (node (lf 1351106279510458404) (lf 1859763) (lf 14631469096) (lf 972881983183503382)) (node (lf 104466155454618) (lf 3359031) (lf 1053942375476805684) (lf 999917878088810570))) (node (node (lf 11879587985) (lf 14027432081) (lf 14631469067) (lf 1053954475473846330)) (node (lf 88521290514584) (lf 66527500755017) (lf 14228357240) (lf 125358553628772)) (node (lf 11879702695) (lf 7449862207) (lf 112161729183788) (lf 122058139484196)) (node (lf 105015575691422) (lf 3318163) (lf 13690912820) (lf 105015575691422))) (node (node (lf 1253401) (lf 14564262040) (lf 8412616101106624823320) (lf 14631403584)) (node (lf 88859811084653856798556166) (lf 13355938164155175485482) (lf 837769590141796392) (lf 101166210138120)) (node (lf 3959873587) (lf 3244301) (lf 837764096744439852) (lf 1071975469979385898)) (node (lf 1876181) (lf 3408249) (lf 7379535399074901999670) (lf 1876181))) (node (node (lf 120409073885339) (lf 6376005665) (lf 1026915283510263852) (lf 126451891093568)) (node (lf 58827831877675) (lf 16040927441) (lf 102262634922024) (lf 118758664650764)) (node (lf 105015642742935) (lf 3211559) (lf 1026937274816561196) (lf 1044943977549987910)) (node (lf 128107668971721) (lf 10469507083) (lf 116561924243510) (lf 128107668971721))))) (node (node (node (node (lf 188423) (lf 129207314784459) (lf 125351036780555) (lf 119860995997750)) (node (lf 10738704538) (lf 15772459235) (lf 14631010356) (lf 116561655300168)) (node (lf 129205167055019) (lf 1908913) (lf 125351036977192) (lf 999910174259494924)) (node (lf 9076653869361651826838) (lf 3195179) (lf 1026940573351444524) (lf 122060287705182))) (node (node (lf 1695903) (lf 14966989007) (lf 1026922976333217803) (lf 1035930175722225722)) (node (lf 10671579287) (lf 135805189808295) (lf 1035937875927810120) (lf 14631403640)) (node (lf 1417386) (lf 8121147495) (lf 125351037157416) (lf 999900283084193824)) (node (lf 35738356244511) (lf 3522875) (lf 102262634922036) (lf 35738356244511))) (node (node (lf 5570224147) (lf 14698586323) (lf 1053968763756265483) (lf 1053958873520357434)) (node (lf 2885984291) (lf 57731139051561) (lf 125354795532388) (lf 1035953265466703958)) (node (lf 16040583343) (lf 3227907) (lf 954863188103839788) (lf 127557845188644)) (node (lf 5033746499) (lf 3391851) (lf 125358553464884) (lf 5033746499))) (node (node (lf 119307817394327) (lf 122060489179290) (lf 100066027552808) (lf 14631469120)) (node (lf 26940786663461) (lf 130857655943338) (lf 1026920777309929512) (lf 14497021960)) (node (lf 169328347742228) (lf 3293455) (lf 1035922479140831276) (lf 1044953872617766960)) (node (lf 13826064583) (lf 3187075) (lf 837769594302578742) (lf 13826064583)))) (node (node (node (lf 9740205152083120300038) (lf 128657491853515) (lf 116559775629323) (lf 119858981945398)) (node (lf 1310877) (lf 1603338648727339044) (lf 112162401124406) (lf 8486529204579442917448)) (node (lf 128655344124075) (lf 974899) (lf 1026930672914726952) (lf 130856380121100)) (node (lf 1515672) (lf 3457325) (lf 1035922480349102124) (lf 972886383914434622))) (node (node (lf 2214731789) (lf 16040714443) (lf 128649974513675) (lf 900822185827434554)) (node (lf 14966579351) (lf 9076843046387410583718) (lf 126457528680550) (lf 125358553464918)) (node (lf 3288719399) (lf 974935) (lf 126458467762216) (lf 118758664650788)) (node (lf 4362592287) (lf 3440961) (lf 125351036977204) (lf 4362592287))) (node (node (lf 84022336846697872777953286) (lf 52232641372183) (lf 819740904289386520) (lf 8486529196882861523002)) (node (lf 55528357437477) (lf 15638241481) (lf 119858310512680) (lf 125358956281956)) (node (lf 11215841098488869093392) (lf 3449251) (lf 837764092986343468) (lf 118759605190694)) (node (lf 1679561) (lf 3309935) (lf 128649974693940) (lf 1679561))) (node (node (lf 118757994471574) (lf 778327) (lf 14228357160) (lf 125351037157440)) (node (lf 57727112241161) (lf 13503516619794991923246) (lf 900822184887795752) (lf 118760006991880)) (node (lf 11437512784544503578646) (lf 3162391) (lf 900814491527741484) (lf 118760007991358)) (node (lf 57729796874311) (lf 3383707) (lf 1026920777310011446) (lf 57729796874311)))) (node (node (node (lf 614411) (lf 5436465227) (lf 14227505163) (lf 1053962171786805302)) (node (lf 6375612447) (lf 1892455) (lf 112162669559866) (lf 125358554316900)) (node (lf 24741897609229) (lf 2023635) (lf 14631403560) (lf 122060286967828)) (node (lf 1414162721943142426) (lf 3424565) (lf 116560446799924) (lf 972891882009526342))) (node (node (lf 3288604689) (lf 14027448525) (lf 126457528238091) (lf 119860459159610)) (node (lf 4362346521) (lf 66527500755045) (lf 14631469212) (lf 128657491918954)) (node (lf 7449468967) (lf 206716307161192) (lf 126451891093544) (lf 118759067353124)) (node (lf 105015844192430) (lf 3293511) (lf 1026930672914726964) (lf 105015844192430))) (node (node (lf 10604445847) (lf 14564360392) (lf 1035911484024356888) (lf 109959216431168)) (node (lf 56628540153895) (lf 1630363545429098570) (lf 13690634280) (lf 891795194289242120)) (node (lf 3691421747) (lf 3227913) (lf 8412553061706957799468) (lf 118759605223466)) (node (lf 15369674957) (lf 3391859) (lf 125352379449396) (lf 15369674957))) (node (node (lf 1270031589404983306) (lf 14966964382) (lf 128653330300968) (lf 1035953265466703936)) (node (lf 10920940892388331929636) (lf 16040911023) (lf 1026922976333217832) (lf 127557845188616)) (node (lf 101717107859607) (lf 3195163) (lf 112161729740844) (lf 936857586492899398)) (node (lf 14027399367) (lf 3539327) (lf 981894682143948854) (lf 14027399367)))) (node (node (node (lf 81605370723245044590002182) (lf 7449731147) (lf 100061329932299) (lf 112162668806202)) (node (lf 10805829787) (lf 131407143526567) (lf 10469687360) (lf 13691191382)) (node (lf 1351104630041640972) (lf 1728691) (lf 125358553464872) (lf 8191291199919214952470)) (node (lf 104466155389082) (lf 3522871) (lf 112162668757044) (lf 999917878491463760))) (node (node (lf 114361021759633) (lf 14027399313) (lf 126458065109003) (lf 112162669264954)) (node (lf 88521290514576) (lf 66527500754985) (lf 125358956576868) (lf 126458065256550)) (node (lf 12819243183) (lf 210014640652382) (lf 1026915279751774252) (lf 127555697704996)) (node (lf 35738356162593) (lf 3391845) (lf 14631403572) (lf 35738356162593))) (node (node (lf 18143619768341) (lf 122610245001371) (lf 1026904284635775000) (lf 125358016593984)) (node (lf 88859811120685952352403462) (lf 131407411765419) (lf 100059853537320) (lf 101166881308680)) (node (lf 12550856883) (lf 3162383) (lf 112161729282092) (lf 118759605272624)) (node (lf 125358554317000) (lf 3424633) (lf 918836590779252790) (lf 125358554317000))) (node (node (lf 120409073901723) (lf 6913040483) (lf 1053936881274535980) (lf 128650914381888)) (node (lf 90068884478223274941366282) (lf 1958097) (lf 109955995140136) (lf 118759067353100)) (node (lf 7010591510958326464662) (lf 3309863) (lf 1053958872580833324) (lf 118760813297738)) (node (lf 1044953874766045382) (lf 126454307012619) (lf 119860459126838) (lf 1044953874766045382))))))
set_option maxRecDepth 524288 in
private def p12958 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x206e0a0810e903307ec156481782a604a240ac10100fe00aa1acc3590671204e04f80be88630cc42184811856e09fa1a6c0350699112609f844884bf02ac12f480f83561f3a406c1410211202e08580290419202603e8266900f01f4402c265063e0682401c013002a0dea08fc0d3023d200603e839e8feb057c0c047a186b20cea37bc31d055d1bc6143829481bf032406f40db81b61bc2158c6f701b7036c158439f848e099219fc325073e0cfa006c02d0019097e116825e864f00f4060428d820a048a13fc32704fe0a3419b4799867e0d2e3d7833a818b03141a5478d869e0ce23acc78d0f020b543ac435d83521e5a018c06300620d721abc3b10381036e0f881f30f41006607480da801b00641ab800c8f2f0ee419c434b81ce0d2a1adc07d06cd0b8e1ee83950fe90ac63cb81f50f31006e1ad801a855b0ac418a82ac84eb081c171425f84be09d23e8c1a90fa11ffe1ee87fd872a058a149c0d305250d7600d835d00910ed61da81628ff706ac3e7873183820ea61d883f6871701f404442e181d603a439842df85be0b84154434b825e0d2a1c0c10f06cf057c0ce4067804e008c03380c0829b0be414482a881bf04cc06f40dd802e0b54064814d01ba0d9c1c0414d829a03fc1c5836787520bba0a6c14d06ce0bba3fcc3cf06710a361ee83bf05191fde140828c86db06ac0e1400f86da003a1dac3b507311fd60ab816486cf0d241b347f385020a3a3f6c24704d1013e10d804e82df0cac0b7833b06a20f923e0c14101c91e9e1968340889300f4051802a888f070c1d683af072a0f7c3d343b987720f6a221c7b7066d11061408290878f00d410b8007078d016e053805a887f08ac0f442d985b2068c07d819a886f1f041d7443183621ea43d7834287ff0ffc22443c987660f22214c24704950ffe1ff83dd07c10ffe3f6844306fe0ffc1b7844687ff0e8c1df87ed0886004c00a8441086e0ffc21f82070fe609a403e81cb085210c40cb82c306220a323f9c24708811fc60d481948fdb1fb421f47ef80fa02323f6c1d7086d1fae0ab81ab02dd1fa618d82948fcf01f43f1c20704d1160e08281a087df0a1c17143eb840e098a1f3c07d04c90f86192833a87b3050c0dd43d587ba0cea1e9c24704c50f460a887e8879f1f2c0e143cb87be1ea21e2c10505c90f06082819a86f705640cb436f802e005416d435987be0f221aac3df06750b6e14082da83f307e40f3404f838e07cc0f18355001d00be003802f0032013c1b7835886e70a241714081814e0202151c29d05460c821b6c37b01b9036e06287e306f6036a114c0ad0055030e05880c2828f02b411440c3828e030a1aec36d06b90da61b48076844b05640c8400386e6000a0c3c2250481053e0a381bc818f04b408980c7029e03fa0bfc17f0632061a1a2c09906890076008801c869700241a5434d84360d32027c095009d003e002800e801b001400640db8012036a07fc01501fd01de009807683c7002c0f140198022006206fc00901bd037600480dc80a3001c028401b8022006a1d9c3e107810e361f5838c868f0f641a3436d87b20db21d8c3b307610e9e1d983a687370ecc1cd438587660e121e1c3d307950ef61e983c4876b0f4c1e1431387de0c4a1d4c3a907a10d261de83ce86270f5418940038692000a1a3c347000508a60a38228871f0e641c4c3d3071d0de61c4837886eb09bc2c1436987ce0dd2027c04100be013a1afc0d10f7100761b4801c86ab0ed41aa434d800a005c1a687e6803f001400f835f07ce0d5400747e982a600aa1e3c01f078e014231ec63d05da18ea3f3c217000a071c0f881e286970d2c06e43d787d60f5c18947e5835213723f1c00501d200321b4c369003d1f863e581c486af0d5c1ae47df827e06ea3eec14b03891f6e0d481c0879b0fc41d1c3eb07450e261e683888fb308940f347cb87be0eba09ec13d01c50e0e1e9838286730c9419c43a18f960e821efc3e107bd0d9e1b3801e8faf017c0b247d582b205923e9c1c106a70d4c1d047b3865e09bc1a143ed82b2058a1f4c15d0362064a1dcc3ef07da1f42114c22900550e1e0ac83b886c303fc00f8361070d0d5e1ec83568773058c3e3819287230fbc1d0414f870e0e440a7435b87d20d6a1b4c35f07ce0d621a6c3b9003e0d341b4436386c6007a1c8c3e907210d961b2801e86e30f641b843c786e20f641b1436586ca0dcc027436f87ce0dba1a2c00706890dee1e3837a876b0f9c1da436187d20d821bbc02102a90d16022801f06c20d141bb8076878f0f9c1aa437f87d60f1a1a5c37f003e0d2c1b3439f8f5e0cda0dcc3250f6506de0dc8025036d0d461a8839e8f8f1f1c1d047d1864a0d0a3e2c7c507410eae1ee839587d60e521a7c3df069e0ebc0e0435386a60eaa3e7c33106851f3605b81c28f970d4c1d581c2873b0fbc1ce4397872e070c1a783ae8f930fb43e3c3ef07251f161f783da87770fbc1dd47c38216067a3e0c3e1072d1efe0a0810a8de70cc40d5816c8de31bcc0f786f086e70f341b947bd8456079a061c233005502f60618021017909ce115820a84e309cc01382708f77084c111820a8f730ce414787b787ba0efe1f583be8f6b0c7c18b80a70152060a3d9c3390f630d043d7c3db0f5b0fbc1f647ab86520cea3d4c32b06751e9e19d830f02c51e960ae81a50321) (ReplayFast.packedGroup 6 0x6ac0d884ec828b051407240dd826e0372309c3250f3117ce137865a8bcf18ac0d885f28b6b179c2ea833f0b6a056431545d58b6205642ea460f83520d0c1e681948bef0cfc3cb81a90c79179e3328339067e0f741d181970bab18a417686268b6316c42d945c78f221e3c3c9871d0e26205c37740eb81e2039c36e40b98dd61d8c0758750816702e405945ad8dce00343804599835206422c3c74b05c21b7a2bcc1ab0352179a0e2c32503890306011802701811526125806b011d14b605d88368147028c0dd40ed81da1d2c07786de899f0fb40d487c6888f0afc19c43f583521e9a1d5c3ab07d903d60c7884a81db03b407a86dc87e7041417482e5045e082a1efc0d30afd0f2e03e8268865b0cb436543c3831e05fa1dcc58f01a617621d7c04d0e310d5e0a5835685af06ac0e041c5865e0cc4309414382861ac40e283af06261aca0e2c2d702861ac41dc880b0ce6161c192833b07be07140a5852c8773050c35886b30d5e01f419283c28767185425a867286bf12d4304431383b21a8216bc1430d620c4c40586ce82870d7c0a1815f05ae0ecc1dc860f0a910ee616b835f0286057c2cc43b385ae0d7c0a1815f10090d7e18982d703b21a9a16bc3af02850a3e16b828e86ab0a041e5434b864a0ee2148c7b306aa0fca0a1c3b302860c941a5880b0522162c14084ce8523050c06983b3064a0cec1ee83bf072a0a421a5c3b3064a050c1a5857b01a61adc19d83f507b90d2e1d9807d033a068c1af8325069615e21afc07d064a034c223866b05020d7c28144478f42111a267c35f099d050e0a1880b0b1b07642df41438b8a01f40a145498b1a158c25a85488b1b034c2c682810b8e21242ff81cb0bed16662d684b50b31163630787ff0c2d0a460b1831105210ece33a807d0baa163406983b28ceb0c4c0ce880b034617542c686d10d8a1ecc06983f507e1183e194832b0c1d14c6166825c87671b442c686750a62052c1d981c4900b181c25a866687970b141e543138d620c4c35e43af863e0eba306c38d07590c4e35c85cb0cda1b04140858100fa0c4c306815f02850c4e069880502ae0cc43e48393062609b412183e690cb0b1427247b78f6e0ce21eac32b07a91ede3db87f28b0b03442c2486380ea02223e4c80f0f921f522b3c2ed0acd0ebe03e83af07cd0ed606983b50fe51fb603e87ec90c3009c120485b905a09a2358c1db10b601f43588143063e217e134885d845a0832358c07d0d62099a42dc1db03ba1a52342c685057a0afc28646858d0a0b24290485982ae0cac0b64857864a1ec63d8833a90ab052c0e0484b80ae05fa416c22d04ed205e12783c78082005c1e3410b8276042a405c247100201f41d7c269045a0ebc13b42d985060bb416c87a68e631cc41a047c3819a058a1d7c02501621f0a0e2c3af038a1ff605a808e8f4302d404446b5819a1f52358c80703b6202a2bfc3390f720f7418887fc85af0c3c1da42018afe080435282d7040220042bf84b08ce30c1c094420f83561eca0a1c14303410806100857f041d13fe16184fe8b8f0b0c3dc458581a6133a271c31d0335135e16284e285b7033c26b420185ae200410084b305ae075c16d44af84de1612100c2db05ae075c16b880104020a1419287a1095d170e3de82ac888309bc33843b38766110216dc2db0aff076416b447b87ca0f8216dc2d7100212cc16d847b05ad15f612a824a899700dc06244b583561ea442083db04f61eb43e7447b90020c94256828106be11b216dc2d71002120a16bc2db05ae1ada1a7c34f066d0b5e16d847b050a1ae416d8201064a1ad43d082d688f70b6c23d86b9064a12d4221c4430fed12d6162851c88f70b6c35943d78292205a1dbc0d301a2132a1a4c349076d0f560ab83d707a90f2e06787b88667055c199831285b712d40ed82db09761b0403e832504ca1ac418f83c3833a0cec0d1882d07b50b6e10083cb05b60f0c23d807d100e099418f8143833a050c085447b897212f419283d501a60fd61df8440878715f42bf858108f60c94425880685b7172424285c700fa201c13285c301f60c7c16d819d0786068c1fa485385d62052424c0d310921ea23ffc0d302ae1ffc19d484b81f61e8416d4817816a071225ac4b5100e12a240ac149061512be16b84ae900b034c3eac15702c50b5e14182ed05ad12d640583cb90a6080c1e5880500fe1f521e5c853040604043f78817097a00ac40a884b034606d425a83cb0921214e3f784a890a3052409145b185da16c2142c28505960a52427c22304192136115820c9097099418f819c9093055c3ff47d587a204920b2c7d502ca055c2f1453385920af429948478ede21163c3833d0f15210e13786c2874b0e941aac32506a90f3e0d283ce908306ac1e7483f815206ea41ec07506f520ee3f0833a90730cc40d58340906f02e4015483580ea02323e3c7c7044920ce0d483390f8a08921d5c3ab067120c60d5859c905f06d40c146ad81ae05c2158c26f0d59036e06d82b0905b1eb43d9435f858a0d7a415c37b0f8e0fb21dcc3b906750b7614182ed05b920a60d48650904f08941d383f70f6520961aa83ae86970d2c3d942e385c61ea21fac3f50f650f3e1e787a887971ecc1e583f29047027c0154821829204a240fc1a9070d207619287b890330c1c14a444d816e11320fec1fd1031)) (q (ReplayFast.packedGroup 6 0x148c16286ba8a0315e43e583e08917173c24585010ba51566123857c8a03176c3d583db0f5a0a442e482470b66140423d88308a9f0cbc0d487db07520d0a2a1c1cd00190d8600a83608a8309ec3fc4315862a0c6c3f1453983520f841a583e504f60ec42bc4529815e09da280c5cf0b66169427ec1a90f651356082812685bf0c9c04e827305bd12be029815f105d128e053818280c30184392447b82be0f2a143c2eb050d11a61758453902a07021f3c1ab10a90f2e1f383cb001620b2174c10505d10c5610382e884670c7418a8180803f08cc13b40018002007a087c19d021d0a9e15082a70641037610f80dc801f02c413b40018002003a10bc017042e007a21bc855086e1f0a225c8290cf5110633481a90c8910fe21f85ef0362189221fc1ab0352178a186c30d035606a42f240bb8176150c0d8854e818f00dc06342e58d960b1429441a185e20b92054c1a10152066a1fac44b016e11a21a9c1ab06a50fbe26a83b70a0d0f7e1f6839b08f50f063d487c50f49086e10d880e86f70c6418e82a886ef0fb41ca83ad0fb50dc618c86f6868f0b141a3403d807a04a20cbc15901fa065a1b6c0d1075505ae3a8871b02d61dca1b2c0fb10a10d760c08349830a02b402b434781a20a3a00cc2071011002e0558018800b0014003800b0dad0d1619283de865b155c29c80d1099106460d8815d03210276144809c864f0bc41b9430d8c4e06c42f840ed8f4a06943e940b981da02e210dc3a906d9018637380610e31078e0fb87d8838f071c10d81e2860b05740c942ef88a602dc25141418282038a122c34905dd0146003800902e1000e0b88051000e000a020c371068e0914020428f8afe0c3414742fb8aee133416282c90aea15b40e8857082db0c6c42f826480a305b40b8809b00a10b9614482aa820f041c0808142850f0a1c17242f3875215e2176c1a306950b2e0ac8192855f0bac30942a582ba06940b6429582be0f020a2c2a502890a4e003836484bf004c1a2422f852616720f5c2e5101a0aca02dc08700b601b20cac0b1037503a619a82ae80531d0c0148748801b0774006409f9036027c155400d850a003204fc2f105ee043a006c00d01d20652042c09f010903a6074800d025202340478079064d03a600680e9032b19c414a8287025503a6006825700ba044409381290f820c1c14a831d062a023404780e90332019430740e98dce1cec2d680e90e9d04ae093812902a2043a08cc0fd0239045e0ac803a822b0334280410d8226070204ec2f105c900360ee800d013a050c2c084fd0a4a03342e540c18352215204ec6f103b602741bb82cb050e0034179843f056a0c1404682fb00ea097c17280fb04ae0cb4086819508820302086c4af0ab10276046807d0d290066058819c801b0a14342837b028600341f7801904da04341ae4019813a003400c87e904c500660ed837b0031027634283ef06f600340a1809d021b095c3b3870d02321d1a04ec09d0ac5039607287550dfe045c39b40e581ca044c08c86fc81cb1bec08a872e81831d1438581190ec902ee0d581a90a81027619c83db0f5a15542c482ed07e900ee0d4819280530cf43a2400d83b600a41bd81430d2a0ad419c83e507620b2c1f7830505f600ec2fb826d04ce01ec00681a30ffa070a006c1eb04ae050c2fb810d001a023a01dc2cb00520bec1bd8695060a0ad41f7808d00ea01ec0f58257028600ec19c83db0f5a0f741d1810d011e00340d188570baa1ecc0c98622801b09b411a8847031e019402e80bb005604ac04e833d0bce1da43a486f90e1e044c078800c813b171c04e871c80530dec15a82cb00330fbc10680290286088c117833907ca0ec4072808f011a02d4060807500ba15742fb81c3067a06b40d58257003115760a185f300750dee37881db0b0e16d4105828705f60b9407d82b506720f941d883dd0746023c04680b500ea01f41bd87f10aba1f74278437b81f60f741d1837a8b6b082434a43ef83b60fba2c5c30904290fbe0a483ef011e02d43f083e087df0ddc1428155041a050c18387e90d2a098c134826d00ea1a1401d4155805205521bbc287103100860108860814f029c02b4025804a0dda0aac02302a90156053805485e70fbc14382f2808301040284397872e058a176c58b05da1622196c32f06590cfe0c08069031100ee19f803a83d308c40f4433f8b6a0cfc33f80fd0c550cfe30985d5067d183e0c4818a8bcf1d7419e875a89fb13f42c045dd86720f941d881c304f61e5a2d3c3310fd515e60d481c28a03215421b83ec89fb19b432486c10b9603f426744ed8af2179a1a9c1a90bb906560ca852b09fa09bc30741958296065431985010b4d06560d4885506a606521bdc5a906f6187a170c4ed0fca137a075c0eb0db60b84396411b819a052c08d40f7819a03da30ac0cd07d916c633681a90c91140606685008b23098c34a45018e6a1ccc0f886d8867f0ce419f85f707ba16c41ca8163019a14020f7c1ef03ea1b8a2b5c37508610bce17482f30211159e13786128abb0f741d187f10aa115662ac856b0c1e15722acc3390f2e0f741d1855103520dec29d435d8c26159c1ae855905da156a01dc03b0ace17dc2c882ed0b1d159e2b3856880770cfc2bb40198e921da437c87530f4600ec00c458785f60fba075c0eb0b0d0906113824089db) (ReplayFast.packedGroup 6 0x9640c78787000a08fc11d81ed066a0094004800101c2206c0158757005e05143bc803302f605e438c876f049e00840d486408067063c19087b50a221a52017c2b50f160aa4426877f05aa148a000c23f047607b419a8297056a0aac074874f05ee0c0c426802b0ebe1b9c05c877f012200cc097821d0001002614b831d109e1dfc10e800910360a8414f87570ef21e2c09a82d5048a071a004c335052e06040c2874f014e02b40a387230fbe0f643c580990ebe00243ab4025866a00940708071005306d4015402582be06040c281b30451008628282c50cdd001600282eb003a001417882f505d600a430981df07a60764106401d84da184a002c02909fe0ad4002831f02be0c641bd817902e61ef4193809f003a08c41388277015609a200ec3d303be1dc43ac81a90c620b2427d400580520cd415a8005003a089c116814d06160554138812b0fda076425282c90586146200ec2b5066a079c154828904e209dc05581d902d9001601484ff066a0ad4002801d00420094027814d1036076427f82b5005e0f4c11180678616049c0aa404f856a13fc0028029066a079c154828903b208341e9802f83be15d431b402587c20f941d88335067e068c06d4021803a001419a8029005e008421481df004a05dc3c34025804e008c0378537017d008615a802503ce0aa200ec02904ba039421481de800b0cd415a801d029a080400282370429001601482b5066a00740a6858703be013c1a581a300420cfc0ce820109fe05a4002818300ce1c9c03481bf046a0c243b04005856a05342c381df0696068c0ce84ff035a06bc3098021064a0a5c035806905520c6c0024069804e0a9c0478216809f0cd400e8029004213fc01781d9056a0cd40a6858703be080419283e106961e1c3ce83db035e06b40bb83bb0e42013c01282a8809f017401181e1030e0a9c3cf824304a21bd41e38716805f0ad415580258636092a010c18f04ba039422e880103bd0076192802909fe0cd414b8169056a079c154831b0512161c0ef80e50496184c1a581a3035e06b40ce81d9000b080400287810ef61cf438186e9005a03cc02740058b0e080427f82b500d201ac00285490106008418581330292009441d8111005e00e400e87050daa0d3438340e5831e09743c34057831e060c0578056805300a4175851f00520bac30981df05e2215c22d80e509fe06a40d1826d05ee0bd41098499043f14b404742138402067403f82c70055077e2b682c31085039601482eb10ae068c27f8335031e144c038c15f09460672014c02904da0bb415a8335005209b4138834b0b4a0aa41bd831b00e209dc113822d042a0e841e584a880e300a413684ff0aea029405585ad01121262014c25704b613fc15a83e107ca0ec401481a301b605f40ba807081b70ab43ec84528053077c12b8847088205cc19a82b505520a242ae8029046e0392014c3e107ca0ec427f82b5061605243ed8029043e0852014c7bf0052066c19680db0ade13ba072c335056a0aa4144855d04ae211c12d844102ee038411e830901ca048c1c0882300dd0396144855d0636095c3df821301ca098c2bd455d8a2a0b243404441856a0ab40efc55d03bd0e8628984fe84b713fc0c7825b08ba0e841368271069615d40d1835b08810e8615a818f04b6116c2d9884702fa1c642ae818f108a1e1c1f083e5076213fc3bc824f0f9a0e822d9c55d0559117605e872509fe0fd416282c908b9147e0af84ff10ae144e0d484408a0314b4036445f836a0f440a1445b8a2a0b14164868288831104161862c8863098c1328201107d0e8622d82c308bd094e17a81e5055901ce051807280970cd4121831b063e03a40c481e10096094a1c8c5190396147a1b9c2eb10ad0d4e148866e84bf014c015422b841e1a2a096c03b0cae18cc2fd86910d0e16e4346837304f61fec3e481490252144a01dc22b06a600ec11582910c5d00ee01d82910ca500ee0ae87a908621624280816f07ba0f9411083a30762064401d87db025a097a1a9c22b052217d2182c1b10f5a0e443e7826d06a60c121b9c21b074209b41a9c075073d097e01b825e85f305042e1422b86a617a41a981b10c39053617c814d04560dca271c4e306e516b60af80ab0339169611881e68b3b0afc347458384ba1c922b7c0cd019e16da29bc429010b021404643d7811e0f5c09445358f6e122a289c5130b71015602a808c8a27034c2b74511909e099a271c7bd0565117605b845c83d70a240f54199858a0adc28840c38fc60fac103819905ce030c163c23d04290b0608284e305d10a1e07d8286810b021404742b9825205440a9808f011a208c11b8215040a08b410fc201025504360d2810d0f49067e13a831b07d5053e0828583033e0c740af80b1029e0f1210bc247010507d60fa82170da60b1c349421785820aec34841f58a2614d415c8536805f1c2438f872b005e1c52099c2190442087c3cd40ff84ba10a2064c0c9026603fa077c0ef03ea085a2c4c7a90f5e20e22c3c20107a50c6618c831d05550e860d283a10afd129e0d487f888d7129c15f846a89ff13fc16282c90ca913fe27f85068aff069418243a5874a045a2bec64f06da19da2bac1a90695027e18e8319013d0db605b850081bb0b141b6400980120372299c2c30a6515b613786888abb1ef43ec82148a47))) (q (q (ReplayFast.packedGroup 6 0xf941d8846905220082040c00103161db413c834a80e715ac0334039856a127401c80718f520f941d8858910a60b5a036c00105c20b1421f406789920b142ab40638002135c30040618066018c0308463058a11f2030c061058a019c3d483dd072a1ad424440678002124a030c06d08e6212423240398002219430440338066018401c803308d500e60198061006600e2030c00d004d00ce030806703ba13fc25a80010bf20b140194061850a0a5c030406f83de1b940f9877680c30b0c030406d8002119a034c4dd0a72137a033c2850002071403480670bf2195419d83db0f5a08aa033c069052e018603082c900cd01a616282c30a19019e27f83e107b61eb44078589044206ac1f283b1073a0f741ca84db080e1f542d388591082070404a84ca80c3000427382c90bf100ce00084e10586139a000c06100020744019800100c20734032c699057e1452031c1d1039a12a2030c0330002003401c846a809f2174100403f8dce1c44031872480730b2415e8474805708f411b802a80670a14000c039000200cc01f82bf009e1b1c14881a306b61b32027c001006600fc15f84c2807f00040198391004d00ce000803300020adc16280270396148201cc001009e00e41758567007d013e192803905d6000415b82c509f214240d487b080970184027804b057e15f2025c4f706da141a01cc2b500720c2c0a4800100960c9403382bf0cee01943274067864a13dc2838065904a1f6a025c2b7058a13e429c850880730004013823b009600e4030c2b7058a13e422b836d0a11012e00080270476015c2ac804b0d4100be017826f007d00be137802e80af00cc34b40538cee0afc283404f88aa0afc230404b856e0b14297403f8a4e0afc36340398d520afc28c4033856e0b1428d402f856e0b92013c533033214cc2ce850e804b09bc29340238b0a1362004c009067a1bb4079874080131b840798738800b091c1904001800a074c00480270162000417a82768003001401280e10012009c0be8175000202c415a8335032a09dc01181e5055209c418d847b017e01b2013c00904da0abc0028009066a0ad4013802304720794116814d06160aa41388155063609a4017808f042a12a2017c31b102600a623d812a804f002413b80a501560ad4013830b0112052419280090b5a014a013c005001208ec13b80ab014a022c25440258012009405882b5000a094c13b4025856a0014004826d055e094c18c802e801f08e411f802a80130c94004833b07ca0ec4007802503460ad442b82eb061605240e0849c801f003c012817d02ea03840008335056a009c0a68500804f0024012800f01c200140148027007e08040dd402980120004007802502ea038419a852d005220fc043400980020014007802502fa05d40708335056a08ec11c823f001200e414482f1006500e641f81a3056a215c34a82eb02da00ce03981fb055100a62578038804b0004014800f01c20cd415a80330096013c144814d013a0bc413a810906160f4401284a8809f00140e7804e80a70cec1f283b1093a1f6c24c404f895200cc007881b00520ad40278001001e038410f402580a60092025c005066a0ad402581cf05bd012e019800f103600a415a804b009f0bd4033404b8d2a00a41088214806700a400780e1000a0cd40af803306b6012c10084a9007e084a025c2b505120bc419382a9054e09840ce40398072050a01fc2f503ca08d201cc52d00560f4401f4029800a000411d8239001e038411f802b00a61a54254802580f602ca007c335056a003c01281a3005200e41b9830a8073068c15a813f007100a60d182b1069500960078001000a0cd415a802506e20cfc0ff4025856a013c012830106310096019800500020c9415a833b07b60eec014833503020624032805705d60a74012804b0641015e15a81a105560c6c0e7808f109a0204135404f800a00cc19282b506760f6c1dd8335034200a4007830b05d6009402581cf109a098a019c005039e1a52014c2b5001e0cd401481a3036600cc01cc37303420aac18d8430806700cc0d1837280670ad419a81a1000a094c185845f096d00a615a833502be00140008253001e1fd40c4833f00ca014c0ff8029054609241c581cf095100a615a81a10616066c1e8810a801f003c0d18373056a0cd40d0800504760aac156831b109a1642007c005047e0ad41298001066a003c156837105ee097c0c4400f800a08ec15a833503422134007831f0b21003e002823b056a0cd40d0884d047e0004129818900a600ac17b82ab06361642000c005066a0ad4000823905ea079412982a904b200a2000c00104da001419a82b500660964007831d02f605cc38c8277014a02ac3918013008a013c3c181ff02e61c9401c81790ede05ec38c809b02d205143c5821902720184149404f856a07dc15782a8801f0004007833500ad00ce000800f04ee02bc1e1402f866a14a40c44001800a0cd415a8259000208e417a81e504a600a415440258042215c0d4864b058a13d2000c259031e00040028025056a00bc0a281fe805f0ad43c187870616211c224827d0e4900a615081fe804b09640c780010f061e1c19a82b5004a0aac17b835d02be09f439280a302fe028407a4025866a0c741a48232801306cc0144001800a0cd415a800105120bc40fb82a88003) (ReplayFast.packedGroup 6 0x1ca020c335013a20340d0403b814e01bc019c247006500e60058142803b0074193402785160132011c07f0a290066001801900460a340a8830100820c741e240238032008c18481288047000c00c8129060e0854102818b039e00ec0f3800e8033000c14580190476008c15a8021004d008e044800300320244005808b06120bfc01c818d0dd61d8c0c6873f01e2008a01cc00b046e1eec01c4091803208ec01d82c3011606dc0c587730e7e02ec06782e08117006411d828b00060bf41688289064e09d43dd403985ce041c10f40198006006415a8039039e008201cc2c5056e0ad4145803900e213a200cc0030116076400c401f87460242005c7e70636002a00cc57b068a1712005c20704ea0064005801e8123218c165408b840e0852041c06104ea0e9c1758082808720e4021880e8083041402040898102076424e84b50921021e10382e905820c6c061408180e60204256408387ee20e2040c483068e11b201ac1a90bb9001e0038034803b1ef400e407f8d2e0d1c2dd407383aa00340394077834605243c6407383ba12a2037c0af073d01b62f585951066177a034c30509e1019e178809d064e050413982ac80cb0a242714063823a183442a40618afe011c3d2405d81f60c52024c15d034a05ba022c093008a01dc1bc80c8808f03ec03a8314808709b4175819e8083066c05481bc807f00fc0d881ab0c3d00fe2ef81a90bd500ce42d826480430bc419382f90139007617881ea801f01bc375878503e21df2001c00f00061254007800300121844194833707ba0efc305860303ae186415c822f0a99000e00780330006075c023849080070084007800300120ce41ee80410286017401f83a3072a00742cd854b0bc605940cb80fd0086089402481a700cd0086007800900ca008402ac061067100fe1df87f70bdd00ce00785fd091e17fc01f807500fa17ac2ca83a50bbd003e031803300aa122c1958009066e0f741ca83e507620f6c1ce83a3001e15a435a850a80c700cc02a8063028601b4258406380660154031848b00d2050c2628009068a11fa034c32b00120cdc1ee839507460f6c1ce83e50762003a031c0330cf200cc02a856900120d14245405580660154031806900db075c25d406980660154245800906560cdc1ee8395098a00bc23b406380aa00cc25840558656002403180330572198a029c1d5001900ce25a8033093a01540eb849a8067014c006803280cf0da41b540538066073432c8059006500fe123885f073d00ce004805306a610fc3f786728007000c0198495000600cc245860b00b2000c01984eb068e1862019c03300060024195833707ba0e5424587d508ee034425d84c503ae12c2019c067007e0024195833707ca0ec41ed839d07ba0e8c1ca8003091601a4007c7d5001201b400786b5006501b6268810d09f501a60a18067807e00241958063866e01861f283b107ad00fe001803f0cf20164335403f8006142c004832b066e0f741ca848b005f03443ea402189be164c01f85ee8007008400180630012063405e802f0e4a018439440658902124c01f846680c700840018059008f150c2fe40218006002402380210c1200fc2cb40218012000c0238063001200842cd4063868e012e0ec8600808f0ce41ee83bf0fee139a01fc28101a22072007c32b0faa0d3c07388588007003c025800900c60a1405e818d007e0194001844d0b05000e05e818d0b060cac19b83dd072a1f54065815707b60e741f183bd05de019c14180d706660a6c0b88047039209341fc800280cf055c17787d70d59019605e818d07ea160a01fc18d04ba127c01f845080c7012c00482cf031a1e240e8825880c30b3c12e400f8096002402c818d001a0b3c007405983a2003202bc20f0b99012e25a804b00ab12840048020809b0edc1f780cf0a75012e004832b066e0f6c1ce818d00ae141c22c85af02ae19bc195804d02e2015406b804b0ced015e00480538656110a025c04d075e14c438d40418012124c23c8345090100fe1d78059014200fa017c02f0919009e01381f4806b011c0204033834a156a017c0b7089d008619c83dd003b0efc3fb400f84b21e22004c03303a600240e78032801300cc0ea8057006607540048301001d00260948008801f002400082b5001e062c01080330616054400e80e304a5007615a8009061600041e88091003a0ab4426802f00da06dc3b6876b0e9a1dd409b86e1006a03ba017c079005e1124045401d856a0c2c00481510002038a007c00f03aa00ca007c05706120024019802100960bac17b8695003a003a025c001056a048c0a081e30559002e03f804b04ce0c7c005404b80fe09a2017c2b5027a0c640ce4009806600bc0e8804b00120192025c02f039a00ca017c0610286014c004804b0002050c0db8063006609542ac8271005e1e52031c001087e0adc186405380c200cc0a180010012015c11d806d036e020201cc053056e0b142844021895200cc11d81cd007100260308143006600240e8802100ce018c195833b07ba0e8c1ed830503221a9407e807280cf018c033863910920b1426940218012072c0194009850a0022007c00f00f61442004c061028600cc00081b700da008411d80010316215c1f0834b0ede0bac1ed81fd00120e7406a85bb10b201a2010c061028601b415a885707c2)) (q (ReplayFast.packedGroup 6 0x1160ec802c807f135400b402d8746005c0248433007e1094043843c80270e8c0168013002a0112024c40f071a00b40088015082e046c20240458fe2104a00bc0290872005c00c800906b20dba00bc029002e01cc2224017803200241ac801707fe00a41428434802f005c00a82dc808700641958329083d00fe4018416807b106c40184268077108c0eb8424805b00f401d842d005a105201ec019007a10bc004803f007610b201fc7f307920dba01ec3fd0032004c00a803b085a00d420584151056108402a842a8077014c1fe402d81a2100a00cc00b03b210ea007c0350112000c01682d30032003c2a282fb06560cdc1ee83db07460e7401d803d04da20042b9403d806a0064007854505f60cac19b83db0f5a203c2af403b8656157c2a883c1054a15fc1e780450091003e01d800305161354096808900060064016803f0076021412580630252023c01e825d0a5a01ac10483d3008607a41208307001d010e021802c807f0c6c12383f3010900b600c85fd0f520f742fe85bb005a145201dc1d3001500d600581d9006a00ec01f85a8806b00fc01a80190c3e00fc00c85a901a60f7a01fc035009e000400c83e10a720f6c31a87ad007e1eca027c345006a002c29c81d90b3d00d60278089007600d2027c7ef009e000415b800b003a0064351404f80160d143f7858c808f01340054043803a0222020c029009d00e60008338806b00a4241402f82a20192016c395005d00a60ec800a80470184093401b835201ba005c01b005a00a4005803501fa03b40a58022805300a42d54023803605a401180030a4900d60148023091500a6016801b02d2008c001800b005219b2016c071001604440118143003605a400186488047008c00d816900160444038802d007200d435980190d7100d60388543004500b6011801b005a00d400d800b0cce190c35981a5066214740a580ed050e1cc201ac01b001600d43338643034a05742e280d3072e09ec3e440358036008c016c02d040e06c402382eb033e0b9c13680fb0f9e0f340c8402d8036008c005862109e60f9c1d480428037006c03880230016044430380390bc200b40d484e5022a165a016c5ed0037006c03880230016044401c8035000216c432480670a86149435e802d057603f403480410d8100d601180710a8601c4011800b022200e401a80710046002c088803900da192433685b10b9605640698387076a133c03a805d0d8101b603880230016044401c8339068a0f6c2d085ab0f5a129c13d87d0806b19a432280350d79019e038800d056a008c0058111007201b4041807b0016019c360833907ca01fc335408380e200340118207064e073c168407b801601ec2d8832506720d541f286690c8a01fe1d880c080f7002c03d864901fa00b203dc00b064a0ce41aa83e506ae19a2016c00b0cda1af4067802c801b0b3c006406d80e2008c00581110072149427985030352129c13d807e8037147403686b90cce002c00d85c480db000435c40298d8200a4292401b819a052c0188337088e0c3c3e1839907060e2407b80f9023a048400d80de8063052c06683dd07ca0e341ca80310241019e038800b0222050c323400b8016008a030c08d01f620f2011c69b00e6008a02ac07d020a01b2005c00b00ce0182005c061001604a402a858b040601ec1e840558b8a0d1c28e400b80e2150c35e866900aa002c033c66d00e2172c04180670c91020e35c87ef00e1002e03880010012020c33386590a86081c0058669042a0b0c11d812c8107020c04580730d2d022e04182c50a29020e00080710a8600641af40618b0201c42bd85710072154c2b081a900c209b4041854700021502041c16900060fac18d808280c3160419280710af615c401c85530ac206a41a183f1074601fc2a38061000501fe0008796803f0fc405a801e80f701c403d808c808f0cc40d8834107e20e8c0c8804707d101c603f84b9097a01c4242407f83b612a2038c34708dd00c63e1816702b6052c1d883850fba00c407c406d829e201a01ec03d011d01a62ec806d07da0e6c034406d8cfa06a40368225074e01a2036c06d029203ec08981230b1d01b633e81a903820ddc1d683a3044a03ec355812707721b4c0eb86be80d319f41fb84fd0d95019e0d48067075a0e8c41a82ca80cf20843ed40658202049202dc2f309f900a60a58028807700041a24029819a04641c78614804f09bc2a74021804e0fbc2d780cd0ac900761458005056a002400082c3003a008400c82de8043074c3f7812c803b001400482b500020c9c00e87bb03b217fc038865c803b0c5c12582f1064e027410481f902820ab2002c0050006076400e803b048e00a200ec01d00420b6c29e4021868a0d1c266401d851e14d2002c01d0512008419a815f000a00ee0ec85bf068e145a00ec02103a60c9c04e801d02060214094808f011a08240a98822803b0cd400e402180b6027407d82f10042050400c81a10632019c18b8559079600ec0c681b702d601b202dc2cd013a050400c818b064e016c1058085020a0554075851680b70c9c1788289013a0504032807f06460cdc1ed818b01f61fbc10480ff00b614b409d806d01d601a203fc2b3064209cc3f7816080cb0c5c03240638206049a016c14b00c5006e016801b06f901be00081b8805700ac10a404d83ae) (q (ReplayFast.packedGroup 5 0xf6c3d6852709fa141a003c0050072001a00ec04d00a611ba007c15f002a008a002c005001600a400b801d001e09fc3304005801e00a419c83db0f5a00cc1698005005a0ce406e815900760eaa002c02f001e00a40058497000a204431d4033805e003c014800b0102001429c86350c7a159a017c02900461fbc040400f8002003a016c4fd0b7900661cf8022802f00a404040138046131c364867b0bae005c00987b304de186c1f8815704360e8c05a838b0ca2218c0c94013802e1b243d983f707620fc41d185d7038602d4009865110c6045a009c023002606d403e80330d79005e0d1844b0356186c009c35b00450046023800f000f001c2f7832b06760f6c00b800b00461fbc00c4007802606ac008815707c22104171816f07b60f9402f87ad073a001a009c04b001500463d483db0f5a015a003c2e302ae0cac02883b1108216240d5834b02de004416b86f3044204c404b829901b200dc009800707a9008e017802d007a008c001800d076500be01e800f004700f40118035005a014c011803f005e03f401e80010ce620cc2e8402f807e008c08882d3005a050c0214023805a00bc0208023008719342a186368047010c01f82d30046010401685d10a8616fa020c03f007a0c940008442805f010c023804480570104017815f0b1600ac0928079036a043a022c15f007a00e41ed87ad07ba0dfc01f82d900020c9402284430d990116016815f007e0b4c01e80450d8609c414881a303360d9c08080790d4208040154045807a00b400e800a808700fc169802d0086050c2aa40438ac600f401c83db0f5a0dd43e8403f801600fc021803d006a07642b94043805a0164189403f8016076432e8043007e1a92021c65d007a00e41ed87ad0c6e13f434e403f807a0004082829500ee048a00dc33907ca0ec41ed87ad07ba0e8c08b8833094e1f443ed801b013204d401b822106c1008e01e802d00120ce41ee83a3004500f635381d90d7100ee1f283b107ba0e8c2bc87db018e1662016c4c1005a002c0eb84aa805b121c25f834708e100661828624802f05a40444015848e0f2a008c839101e08840d5815707620e6c1a881c103861f543798037012e0052003c011000d005600880c4802700441b1400d801a1bc2008c01900220f7401c801900220f74021833a8023004c008802d0812006401a83fb00b2106a009c0130022005c1fd80550831004e0098011807e004401683a3002a075c01e4015802200ec1d18803002900ee1d1880300320e540b187d506220c3c20e803b00021ee401e403f80220e8c4018422802b03442004011808a00fc1c68011002a01cc21a811f0819) (ReplayFast.packedGroup 4 0x7800b00b2003c005800900520044007800100520032000c01b000e00a400080d300060012003c029000d000e00583ed07261eb40ac81a9103e10dc03a8003065e0d0c1368018801f00a400b40098572003c0098021001a001c0028009004e0d944134013801e001c004801504de086c00e80b50715003e0068009001e001c00281a909fa007c02d40018002004a010c00109d9007600086a6802f0004259401580021812008c0010aed003600085c08013000434f400780021992002c0010c7d000e29580018002014c00b4001802e000415c80208003004400b8003001a00e41ee8395000e00040028008800300e4000802f003a001a002c03907ca0ec41ee83950002000c1698007000a030429f841100290086017802480371fbc011401587da032c00d4003800601cc00581d70007000c00280290959002600285650c2a16ba001c00300120084015800502be0052015c02b0005005600580150d41008601282b90013000c0a18039000a0024003801d0a7216bc01083aa803b00142ab801d0b45009600286390a72197a00ec3dd072a001401886150c49001e0148073000a11cc00280250a0e008c1f083db0f5a001c002834b101e068c1ad84e6800f001400e84f7000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12958 : (runProg 6 (evenMask 217) (s12958,get4 s12958 0) p12958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h63 h64 h66 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u110 := (R u46 Z2348 46)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have good : Claims4 f s12958 := ⟨⟨⟨⟨⟨(R u1 Z13 1),Z1871,(R Z4135 u84 84),(R Z5458 u38 38)⟩,⟨(R (R Z646 u69 69) u73 73),(R u57 Z2512 57),(R (R Z4937 u14 14) u90 90),(R (R Z5653 u38 38) u42 42)⟩,⟨Z1051,(R u128 (R u120 Z2913 120) 128),(R (R (R Z5116 u38 38) u84 84) u96 96),(R (R (R Z6997 u28 28) u44 44) u70 70)⟩,⟨Z1389,Z3506,(R (R Z5275 u42 42) u124 124),(R Z7756 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1997 7),(R Z4371 u96 96),(R (R Z5511 u42 42) u96 96)⟩,⟨(R u71 Z736 71),Z2655,(R (R Z4985 u14 14) u96 96),(R (R Z5726 u38 38) u45 45)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5152 u42 42) u84 84),(R Z7287 u44 44)⟩,⟨(R (R Z1498 u94 94) u125 125),Z3589,(R (R Z5330 u42 42) u90 90),(R Z7844 u44 44)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2078 u112 112),(R Z4631 u45 45),(R (R Z5542 u42 42) u107 107)⟩,⟨(R (R Z809 u96 96) u112 112),Z2676,(R (R (R Z5034 u14 14) u45 45) u124 124),(R (R Z5784 u42 42) u124 124)⟩,⟨(R u71 Z1167 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5208,(R (R Z7530 u28 28) u82 82)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3778,(R (R (R Z5371 u38 38) u90 90) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z551,Z2339,Z4889,(R (R Z5603 u38 38) u96 96)⟩,⟨Z961,Z2764,(R Z5090 u84 84),(R (R Z6839 u28 28) u68 68)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z3384,(R (R Z5237 u42 42) u96 96),(R Z7694 u28 28)⟩,⟨Z1765,Z3861,(R Z5421 u42 42),Z1765⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1911,(R Z4191 u90 90),(R Z5467 u42 42)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R u121 Z2544 121),(R (R Z4946 u14 14) u90 90),(R (R Z5672 u45 45) u107 107)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u128 (R u120 Z2924 120) 128),(R (R Z5122 u84 84) u96 96),(R Z7028 u70 70)⟩,⟨Z1393,Z3522,(R Z5287 u45 45),(R (R Z7764 u28 28) u44 44)⟩⟩,⟨⟨(R u71 Z332 71),(R u71 Z2013 71),Z4403,(R Z5517 u96 96)⟩,⟨(R u71 Z745 71),Z2660,(R (R (R Z5002 u14 14) u38 38) u42 42),(R Z5738 u38 38)⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R u57 Z3021 57),(R (R Z5160 u84 84) u107 107),(R Z7451 u28 28)⟩,⟨(R u63 Z1557 63),Z3613,(R (R (R Z5341 u38 38) u90 90) u96 96),(R u63 Z1557 63)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z2131 u73 73) u97 97) u107 107),(R Z4703 u124 124),(R (R Z5549 u42 42) u124 124)⟩,⟨(R u1 Z823 1),Z2686,(R Z5059 u84 84),(R (R Z5805 u107 107) u124 124)⟩,⟨Z1182,Z3323,(R Z5214 u45 45),(R (R Z7563 u44 44) u82 82)⟩,⟨(R u1 Z1674 1),Z3805,(R (R Z5378 u42 42) u90 90),(R u1 Z1674 1)⟩⟩,⟨⟨Z582,(R (R Z2346 u110 110) u125 125),(R (R (R Z4908 u14 14) u84 84) u96 96),(R (R Z5611 u42 42) u96 96)⟩,⟨Z973,(R (R Z2770 u118 118) u125 125),(R Z5097 u84 84),(R (R Z6845 u28 28) u68 68)⟩,⟨Z1341,Z3390,(R Z5243 u96 96),(R Z7729 u44 44)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3868,(R Z5431 u96 96),(R (R Z1814 u67 67) u97 97)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1923 u69 69) u97 97),Z4229,(R Z5477 u107 107)⟩,⟨Z705,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R Z4956 u14 14) u42 42),(R Z5696 u124 124)⟩,⟨Z1076,(R u57 Z2946 57),(R Z5133 u84 84),(R (R (R Z7133 u28 28) u44 44) u74 74)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3546,(R Z5308 u124 124),(R Z7783 u44 44)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z2021 71),Z4495,Z5528⟩,⟨(R u71 Z751 71),Z2664,(R (R Z5008 u14 14) u38 38),(R (R Z5757 u42 42) u107 107)⟩,⟨(R u7 Z1139 7),(R u63 (R u57 Z3031 57) 63),(R (R (R Z5170 u45 45) u84 84) u124 124),(R (R Z7512 u28 28) u82 82)⟩,⟨(R u63 Z1566 63),Z3619,(R (R Z5347 u90 90) u96 96),(R u63 Z1566 63)⟩⟩,⟨⟨Z515,(R Z2210 u44 44),(R (R Z4738 u14 14) u96 96),(R Z5575 u124 124)⟩,⟨Z879,(R (R Z2716 u84 84) u124 124),(R Z5069 u84 84),(R (R Z5833 u45 45) u124 124)⟩,⟨(R u120 Z1212 120),Z3339,(R Z5224 u38 38),(R Z7595 u28 28)⟩,⟨(R u98 Z1752 98),Z3825,(R (R Z5391 u45 45) u90 90),(R u98 Z1752 98)⟩⟩,⟨⟨(R (R Z596 u68 68) u74 74),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z4913 u14 14) u45 45) u84 84),(R (R (R Z5623 u96 96) u107 107) u124 124)⟩,⟨Z982,(R u120 Z2852 120),(R (R Z5104 u38 38) u84 84),(R (R Z6865 u44 44) u68 68)⟩,⟨(R Z1365 u28 28),Z3425,(R (R Z5258 u38 38) u42 42),(R Z7738 u28 28)⟩,⟨Z1825,Z3882,(R Z5438 u96 96),Z1825⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u14 14),(R u7 Z1987 7),(R (R Z4283 u45 45) u90 90),Z5495⟩,⟨(R u7 Z720 7),Z2626,(R (R Z4969 u14 14) u42 42),(R (R Z5712 u38 38) u42 42)⟩,⟨Z1088,(R u121 Z2957 121),(R (R Z5142 u38 38) u84 84),(R (R Z7253 u28 28) u44 44)⟩,⟨Z1487,Z3568,(R (R Z5319 u45 45) u90 90),(R Z7828 u44 44)⟩⟩,⟨⟨(R u7 Z343 7),(R u120 Z2062 120),(R Z4539 u38 38),(R Z5536 u38 38)⟩,⟨Z785,Z2669,(R (R Z5015 u14 14) u42 42),(R (R (R Z5766 u42 42) u45 45) u124 124)⟩,⟨(R u7 Z1149 7),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5194 u90 90),(R (R Z7522 u28 28) u82 82)⟩,⟨(R (R Z1602 u96 96) u127 127),Z3651,(R (R Z5361 u90 90) u124 124),(R (R Z1602 u96 96) u127 127)⟩⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z4832 u96 96),(R (R (R Z5598 u38 38) u42 42) u96 96)⟩,⟨Z932,(R (R Z2741 u54 54) u61 61),(R (R (R Z5080 u45 45) u84 84) u90 90),(R (R Z6795 u68 68) u82 82)⟩,⟨(R u57 Z1242 57),Z3372,Z5230,(R Z7649 u28 28)⟩,⟨(R u98 (R u66 Z1756 66) 98),Z3854,(R (R Z5410 u90 90) u124 124),(R u98 (R u66 Z1756 66) 98)⟩⟩,⟨⟨Z628,(R u48 (R u46 Z2456 46) 48),(R Z4922 u14 14),(R Z5639 u96 96)⟩,⟨(R Z996 u28 28),Z2863,(R Z5110 u84 84),(R (R Z6880 u44 44) u68 68)⟩,⟨Z1378,Z3446,(R (R Z5268 u42 42) u107 107),(R (R Z7750 u28 28) u44 44)⟩,⟨(R u98 Z1846 98),(R Z4015 u107 107),Z5448,(R u98 Z1846 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1899,(R (R Z4139 u84 84) u96 96),(R Z5460 u38 38)⟩,⟨(R (R Z647 u69 69) u73 73),(R u57 Z2518 57),(R (R (R Z4941 u14 14) u38 38) u90 90),(R Z5657 u38 38)⟩,⟨Z1053,(R u120 Z2914 120),(R (R (R Z5117 u42 42) u84 84) u96 96),(R (R Z6998 u28 28) u70 70)⟩,⟨Z1390,Z3512,(R (R Z5277 u45 45) u107 107),(R (R Z7759 u28 28) u44 44)⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z2007 71),(R Z4379 u38 38),(R (R Z5512 u96 96) u107 107)⟩,⟨(R u71 Z739 71),Z2656,(R (R Z4986 u14 14) u96 96),(R (R Z5727 u38 38) u45 45)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z3018,(R (R Z5153 u42 42) u84 84),(R (R Z7358 u28 28) u44 44)⟩,⟨Z1553,Z3591,(R Z5334 u90 90),(R Z7845 u44 44)⟩⟩,⟨⟨(R u1 Z392 1),Z2083,Z4675,(R (R Z5543 u42 42) u45 45)⟩,⟨(R (R Z810 u96 96) u112 112),Z2680,(R Z5042 u14 14),(R (R Z5790 u45 45) u107 107)⟩,⟨(R u71 Z1169 71),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5209 u96 96),(R (R Z7535 u44 44) u82 82)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3780,(R (R (R Z5373 u42 42) u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z557,(R (R Z2342 u110 110) u125 125),(R (R Z4904 u14 14) u84 84),(R (R Z5604 u38 38) u96 96)⟩,⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z2766 u118 118) u125 125),(R (R Z5091 u38 38) u84 84),(R (R Z6841 u28 28) u68 68)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3385,(R (R Z5239 u45 45) u96 96),(R Z7695 u28 28)⟩,⟨Z1788,Z3862,Z5425,Z1788⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1919 u69 69) u97 97),(R Z4203 u96 96),(R Z5469 u42 42)⟩,⟨(R (R (R Z702 u70 70) u94 94) u110 110),Z2560,(R (R Z4948 u14 14) u90 90),(R Z5674 u107 107)⟩,⟨(R (R Z1072 u69 69) u81 81),(R u120 (R Z2927 u118 118) 120),(R (R Z5123 u84 84) u96 96),(R (R Z7031 u44 44) u70 70)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z3525,(R Z5288 u45 45),(R (R Z7765 u28 28) u44 44)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 Z2016 71),(R (R Z4439 u45 45) u96 96),(R (R Z5519 u96 96) u124 124)⟩,⟨(R u71 Z746 71),Z2661,(R (R (R Z5004 u14 14) u38 38) u45 45),(R (R Z5745 u38 38) u124 124)⟩,⟨Z1129,(R u57 Z3022 57),(R (R (R Z5163 u84 84) u107 107) u124 124),Z7480⟩,⟨(R u63 Z1560 63),Z3614,(R (R (R Z5342 u42 42) u90 90) u96 96),(R u63 Z1560 63)⟩⟩,⟨⟨Z493,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z4733 u14 14) u84 84),(R Z5553 u107 107)⟩,⟨Z866,(R u120 Z2693 120),(R (R Z5060 u84 84) u96 96),(R (R Z5809 u107 107) u124 124)⟩,⟨Z1193,Z3326,Z5216,(R Z7578 u28 28)⟩,⟨(R u98 Z1749 98),Z3806,(R (R (R Z5380 u42 42) u90 90) u124 124),(R u98 Z1749 98)⟩⟩,⟨⟨Z591,(R Z2347 u125 125),(R (R Z4909 u14 14) u84 84),(R (R Z5613 u42 42) u96 96)⟩,⟨Z976,Z2825,(R Z5098 u84 84),(R (R Z6846 u28 28) u68 68)⟩,⟨Z1358,Z3412,(R (R Z5245 u96 96) u124 124),(R Z7735 u28 28)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u107 107),Z3875,(R (R Z5432 u38 38) u96 96),(R (R (R Z1815 u67 67) u97 97) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R u98 Z1951 98),(R Z4259 u90 90),(R (R Z5479 u107 107) u124 124)⟩,⟨(R u7 Z707 7),(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z4960 u14 14),(R Z5700 u124 124)⟩,⟨Z1077,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5136 u84 84) u124 124),(R (R Z7141 u44 44) u74 74)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3563,(R (R Z5314 u90 90) u96 96),(R Z7787 u44 44)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z2023 71),(R (R Z4515 u38 38) u42 42),(R Z5530 u124 124)⟩,⟨Z754,Z2665,(R (R (R Z5010 u14 14) u38 38) u124 124),(R (R Z5762 u42 42) u45 45)⟩,⟨(R u7 Z1141 7),(R u57 Z3033 57),(R Z5178 u84 84),(R Z7515 u82 82)⟩,⟨Z1590,Z3620,(R (R Z5348 u90 90) u96 96),Z1590⟩⟩,⟨⟨Z525,(R Z2213 u44 44),(R Z4746 u14 14),(R (R Z5589 u96 96) u107 107)⟩,⟨Z882,Z2719,(R (R Z5074 u84 84) u90 90),(R Z5855 u124 124)⟩,⟨(R u120 Z1224 120),Z3341,(R Z5225 u42 42),(R Z7629 u44 44)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z3830,(R (R Z5393 u45 45) u90 90),(R u98 (R u66 Z1753 66) 98)⟩⟩,⟨⟨(R Z597 u68 68),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z4915 u14 14) u84 84),(R (R Z5626 u45 45) u96 96)⟩,⟨Z986,(R u120 Z2855 120),(R (R Z5105 u42 42) u84 84),(R (R Z6874 u44 44) u68 68)⟩,⟨Z1369,Z3427,(R (R Z5260 u38 38) u45 45),(R Z7739 u28 28)⟩,⟨Z1828,Z3883,(R (R Z5441 u96 96) u124 124),Z1828⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u14 14) u38 38),(R u7 Z1990 7),(R Z4291 u90 90),(R Z5497 u124 124)⟩,⟨(R u7 Z722 7),Z2637,(R (R (R Z4980 u14 14) u38 38) u96 96),(R (R (R Z5715 u38 38) u42 42) u124 124)⟩,⟨(R Z1097 u30 30),(R u121 Z2961 121),(R (R Z5143 u38 38) u84 84),(R Z7255 u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3570,(R Z5321 u90 90),Z7834⟩⟩,⟨⟨(R u7 Z344 7),(R u120 Z2068 120),(R (R Z4547 u38 38) u124 124),(R Z5537 u38 38)⟩,⟨Z795,Z2670,(R (R Z5017 u14 14) u42 42),(R Z5775 u42 42)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5195 u90 90) u96 96),(R (R (R Z7527 u28 28) u44 44) u82 82)⟩,⟨(R (R Z1603 u96 96) u127 127),Z3716,(R (R (R Z5363 u38 38) u42 42) u90 90),(R (R Z1603 u96 96) u127 127)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R (R Z2292 u107 107) u124 124),(R Z4840 u107 107),(R (R (R Z5599 u38 38) u96 96) u107 107)⟩,⟨Z938,(R (R Z2744 u54 54) u61 61),(R (R Z5082 u84 84) u90 90),(R (R (R Z6796 u28 28) u68 68) u82 82)⟩,⟨(R u57 Z1245 57),Z3373,Z5231,(R Z7682 u44 44)⟩,⟨(R u98 (R u66 Z1757 66) 98),Z3858,(R (R Z5413 u90 90) u124 124),(R u98 (R u66 Z1757 66) 98)⟩⟩,⟨⟨Z629,(R u48 (R u46 Z2458 46) 48),(R (R Z4927 u14 14) u42 42),(R (R Z5641 u96 96) u124 124)⟩,⟨Z1023,(R u128 (R u120 Z2909 120) 128),(R Z5111 u84 84),(R (R (R Z6955 u44 44) u70 70) u82 82)⟩,⟨Z1381,Z3498,(R (R Z5269 u42 42) u45 45),(R Z7751 u28 28)⟩,⟨Z1849,(R (R Z4059 u14 14) u90 90),(R Z5452 u124 124),Z1849⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1900,(R (R Z4151 u42 42) u84 84),(R (R Z5462 u38 38) u124 124)⟩,⟨(R (R Z651 u69 69) u73 73),(R u121 Z2535 121),(R (R (R Z4942 u14 14) u42 42) u90 90),(R Z5667 u42 42)⟩,⟨Z1058,(R u128 (R u120 Z2921 120) 128),(R (R (R Z5118 u84 84) u96 96) u107 107),(R Z7019 u70 70)⟩,⟨Z1391,Z3515,(R (R Z5283 u107 107) u124 124),(R Z7761 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z2010 71),(R Z4383 u42 42),(R Z5515 u96 96)⟩,⟨(R u71 Z740 71),Z2658,(R (R Z4991 u14 14) u38 38),(R (R Z5728 u38 38) u45 45)⟩,⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R u63 (R u57 Z3019 57) 63),(R (R (R Z5155 u42 42) u84 84) u124 124),(R (R Z7449 u28 28) u44 44)⟩,⟨Z1554,Z3593,(R Z5336 u90 90),Z1554⟩⟩,⟨⟨(R u1 Z398 1),(R u57 Z2097 57),Z4679,(R Z5545 u42 42)⟩,⟨(R u1 Z814 1),Z2681,(R Z5043 u14 14),(R (R (R Z5794 u45 45) u107 107) u124 124)⟩,⟨(R u71 Z1174 71),Z3320,(R Z5211 u38 38),(R (R Z7561 u44 44) u82 82)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3789,(R (R (R Z5374 u42 42) u45 45) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z578,(R (R Z2344 u110 110) u125 125),(R (R (R Z4905 u14 14) u84 84) u90 90),(R (R (R Z5606 u38 38) u96 96) u124 124)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z2767 u118 118) u125 125),(R (R Z5092 u42 42) u84 84),(R (R Z6843 u28 28) u68 68)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3386,(R Z5241 u96 96),(R Z7727 u44 44)⟩,⟨Z1797,Z3864,Z5426,Z1797⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z1920 u69 69) u97 97),(R Z4211 u38 38),(R (R Z5471 u42 42) u124 124)⟩,⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R Z4953 u14 14) u96 96),(R (R Z5685 u45 45) u124 124)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u57 Z2939 57),(R (R Z5128 u42 42) u84 84),(R (R Z7032 u44 44) u70 70)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z3528,(R (R Z5290 u45 45) u124 124),(R Z7767 u28 28)⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z2018 71),(R Z4447 u96 96),(R Z5522 u42 42)⟩,⟨(R u71 Z748 71),Z2662,(R (R Z5006 u14 14) u38 38),(R (R (R Z5753 u42 42) u45 45) u107 107)⟩,⟨(R u7 Z1132 7),(R u63 (R u57 Z3029 57) 63),(R (R Z5166 u45 45) u84 84),(R (R Z7491 u28 28) u82 82)⟩,⟨(R u63 Z1562 63),Z3615,(R (R (R Z5344 u45 45) u90 90) u96 96),(R u63 Z1562 63)⟩⟩,⟨⟨Z503,Z2204,(R (R Z4735 u14 14) u90 90),(R Z5560 u45 45)⟩,⟨Z875,(R u120 Z2698 120),(R (R Z5062 u38 38) u84 84),(R Z5823 u45 45)⟩,⟨Z1194,Z3328,Z5218,(R Z7588 u28 28)⟩,⟨(R u98 Z1750 98),Z3823,(R (R Z5384 u90 90) u107 107),(R u98 Z1750 98)⟩⟩,⟨⟨(R (R Z593 u68 68) u74 74),Z2401,(R (R (R Z4910 u14 14) u38 38) u84 84),(R (R (R Z5615 u42 42) u96 96) u124 124)⟩,⟨Z977,(R u63 Z2836 63),(R (R Z5102 u84 84) u96 96),(R (R Z6847 u28 28) u68 68)⟩,⟨(R Z1363 u28 28),Z3415,(R Z5247 u38 38),(R Z7736 u28 28)⟩,⟨Z1818,Z3880,(R (R Z5433 u42 42) u96 96),Z1818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R Z4263 u90 90) u96 96),(R Z5482 u45 45)⟩,⟨(R u7 Z710 7),(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z4962 u14 14),(R (R (R Z5709 u38 38) u42 42) u45 45)⟩,⟨Z1079,(R u121 Z2955 121),(R (R (R Z5138 u38 38) u42 42) u84 84),(R Z7164 u74 74)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3564,(R (R Z5316 u38 38) u90 90),(R Z7791 u44 44)⟩⟩,⟨⟨(R u7 Z341 7),Z2024,(R Z4531 u38 38),(R (R Z5533 u38 38) u107 107)⟩,⟨Z758,Z2666,(R (R (R Z5012 u14 14) u42 42) u107 107),(R (R Z5763 u42 42) u45 45)⟩,⟨(R u7 Z1145 7),(R u121 Z3059 121),(R (R Z5181 u84 84) u124 124),(R Z7517 u82 82)⟩,⟨Z1591,Z3642,(R (R (R Z5350 u90 90) u96 96) u124 124),Z1591⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z2283,(R Z4762 u84 84),(R Z5592 u96 96)⟩,⟨Z917,Z2735,(R (R (R Z5075 u84 84) u90 90) u96 96),(R (R Z6728 u68 68) u70 70)⟩,⟨(R (R Z1229 u84 84) u96 96),Z3351,(R Z5227 u45 45),(R Z7639 u44 44)⟩,⟨(R u98 (R u66 Z1754 66) 98),Z3833,(R (R (R Z5395 u45 45) u90 90) u124 124),(R u98 (R u66 Z1754 66) 98)⟩⟩,⟨⟨Z599,(R (R Z2451 u112 112) u127 127),(R (R Z4916 u14 14) u84 84),(R (R (R Z5630 u45 45) u96 96) u124 124)⟩,⟨Z989,(R u120 Z2857 120),(R (R Z5106 u84 84) u107 107),(R (R Z6878 u44 44) u68 68)⟩,⟨Z1372,Z3441,(R Z5262 u38 38),(R Z7740 u28 28)⟩,⟨Z1837,Z3884,(R Z5445 u107 107),Z1837⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u38 38),(R u7 Z1992 7),Z4315,(R Z5509 u96 96)⟩,⟨(R u7 Z723 7),Z2651,(R (R (R Z4981 u14 14) u42 42) u96 96),(R (R (R Z5717 u38 38) u45 45) u107 107)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2962 121),(R (R (R Z5149 u42 42) u45 45) u84 84),(R Z7261 u44 44)⟩,⟨(R (R Z1496 u94 94) u125 125),Z3572,(R Z5323 u90 90),(R Z7837 u44 44)⟩⟩,⟨⟨(R u71 Z368 71),(R u120 Z2072 120),(R (R Z4559 u42 42) u45 45),(R Z5538 u38 38)⟩,⟨(R (R Z807 u96 96) u112 112),Z2674,(R (R (R Z5019 u14 14) u42 42) u124 124),(R (R Z5777 u42 42) u124 124)⟩,⟨(R u71 Z1161 71),(R u63 Z3231 63),(R (R Z5197 u38 38) u90 90),(R (R Z7528 u28 28) u82 82)⟩,⟨(R (R Z1604 u96 96) u127 127),Z3756,(R (R (R Z5364 u38 38) u90 90) u107 107),(R (R Z1604 u96 96) u127 127)⟩⟩,⟨⟨Z546,(R (R (R Z2293 u107 107) u112 112) u124 124),Z4843,(R (R (R Z5600 u38 38) u45 45) u96 96)⟩,⟨Z940,(R Z2745 u61 61),(R Z5088 u84 84),(R (R Z6808 u28 28) u68 68)⟩,⟨(R u57 Z1248 57),Z3375,(R Z5233 u124 124),(R Z7684 u44 44)⟩,⟨(R u98 (R u66 Z1758 66) 98),Z3859,Z5419,(R u98 (R u66 Z1758 66) 98)⟩⟩,⟨⟨Z635,(R u48 Z2463 48),(R Z4931 u14 14),(R (R Z5645 u96 96) u124 124)⟩,⟨Z1032,(R u120 Z2910 120),(R (R Z5113 u84 84) u124 124),(R (R Z6978 u44 44) u70 70)⟩,⟨Z1384,Z3500,(R Z5271 u42 42),(R Z7752 u28 28)⟩,⟨Z1861,(R (R Z4071 u14 14) u96 96),(R (R Z5454 u38 38) u42 42),Z1861⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1905,(R Z4167 u84 84),(R (R Z5465 u42 42) u45 45)⟩,⟨(R (R (R Z700 u70 70) u74 74) u110 110),(R u121 Z2538 121),(R (R (R Z4944 u14 14) u45 45) u90 90),(R (R Z5670 u42 42) u124 124)⟩,⟨Z1064,(R u128 (R u120 Z2922 120) 128),(R (R Z5121 u84 84) u96 96),(R Z7024 u70 70)⟩,⟨Z1392,Z3519,(R Z5286 u45 45),(R (R Z7763 u28 28) u44 44)⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z2012 71),Z4399,(R Z5516 u96 96)⟩,⟨(R u71 Z742 71),Z2659,(R Z4997 u14 14),(R (R (R Z5730 u38 38) u45 45) u124 124)⟩,⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R u57 Z3020 57),(R (R Z5159 u84 84) u107 107),(R Z7450 u28 28)⟩,⟨Z1556,Z3596,(R (R Z5338 u90 90) u124 124),Z1556⟩⟩,⟨⟨(R u1 Z402 1),(R u121 Z2115 121),Z4695,(R Z5547 u42 42)⟩,⟨(R u1 Z817 1),Z2682,(R (R Z5045 u14 14) u124 124),(R Z5802 u107 107)⟩,⟨(R u71 Z1175 71),Z3321,(R Z5212 u42 42),(R (R Z7562 u44 44) u82 82)⟩,⟨(R u1 Z1672 1),Z3803,(R (R Z5376 u42 42) u90 90),(R u1 Z1672 1)⟩⟩,⟨⟨Z579,(R (R Z2345 u110 110) u125 125),(R (R Z4906 u14 14) u84 84),(R (R (R Z5609 u42 42) u45 45) u96 96)⟩,⟨Z971,(R (R Z2769 u118 118) u125 125),(R Z5096 u84 84),(R (R (R Z6844 u28 28) u44 44) u68 68)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3388,(R Z5242 u96 96),(R Z7728 u44 44)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z3866,(R Z5429 u124 124),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z1922 u69 69) u97 97),(R Z4215 u42 42),(R (R Z5473 u45 45) u107 107)⟩,⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R (R Z2582 u54 54) u58 58),(R (R Z4955 u14 14) u38 38),Z5693⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2941 57),(R Z5132 u84 84),(R (R Z7033 u44 44) u70 70)⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z3531,(R Z5305 u124 124),(R Z7778 u44 44)⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z2019 71),(R Z4455 u96 96),(R Z5523 u107 107)⟩,⟨(R u71 Z749 71),Z2663,(R (R Z5007 u14 14) u38 38),(R (R Z5755 u42 42) u107 107)⟩,⟨(R u7 Z1135 7),(R u63 (R u57 Z3030 57) 63),(R (R Z5167 u45 45) u84 84),(R (R Z7508 u44 44) u82 82)⟩,⟨(R u63 Z1563 63),Z3616,(R (R Z5346 u90 90) u96 96),(R u63 Z1563 63)⟩⟩,⟨⟨Z514,Z2207,(R Z4736 u14 14),Z5572⟩,⟨Z877,(R u120 Z2704 120),(R (R Z5065 u45 45) u84 84),(R (R Z5826 u45 45) u124 124)⟩,⟨(R Z1205 u56 56),Z3333,(R Z5222 u96 96),(R (R Z7593 u28 28) u44 44)⟩,⟨(R u98 (R u66 Z1751 66) 98),Z3824,(R (R Z5386 u90 90) u107 107),(R u98 (R u66 Z1751 66) 98)⟩⟩,⟨⟨(R (R Z594 u68 68) u74 74),(R u63 (R u48 Z2407 48) 63),(R (R (R Z4911 u14 14) u42 42) u84 84),(R (R Z5619 u96 96) u107 107)⟩,⟨Z980,(R Z2848 u56 56),(R Z5103 u84 84),(R (R Z6852 u44 44) u68 68)⟩,⟨(R Z1364 u28 28),Z3422,(R Z5256 u124 124),(R (R Z7737 u28 28) u44 44)⟩,⟨Z1824,Z3881,(R Z5437 u96 96),Z1824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R u7 Z1981 7),(R (R Z4275 u42 42) u90 90),(R Z5484 u45 45)⟩,⟨(R u7 Z714 7),Z2613,(R (R Z4968 u14 14) u38 38),(R (R Z5711 u38 38) u42 42)⟩,⟨Z1082,(R u121 Z2956 121),(R (R (R Z5140 u38 38) u45 45) u84 84),(R (R Z7167 u44 44) u74 74)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3566,(R (R Z5317 u42 42) u90 90),(R Z7823 u44 44)⟩⟩,⟨⟨(R u7 Z342 7),(R u120 Z2059 120),(R Z4535 u38 38),(R (R Z5534 u38 38) u45 45)⟩,⟨(R u48 Z777 48),Z2668,(R (R (R Z5013 u14 14) u42 42) u45 45),(R (R Z5764 u42 42) u45 45)⟩,⟨(R u7 Z1148 7),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z5185 u84 84) u124 124),(R (R Z7518 u44 44) u82 82)⟩,⟨(R (R Z1601 u96 96) u127 127),Z3649,(R Z5357 u90 90),(R (R Z1601 u96 96) u127 127)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z4763 u84 84),(R (R Z5596 u96 96) u124 124)⟩,⟨Z926,(R (R Z2740 u54 54) u61 61),(R (R (R Z5077 u38 38) u84 84) u90 90),(R Z6757 u68 68)⟩,⟨(R u57 Z1239 57),Z3353,Z5229,(R (R Z7648 u28 28) u44 44)⟩,⟨(R u98 Z1755 98),Z3835,(R (R Z5406 u90 90) u124 124),(R u98 Z1755 98)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z4917 u14 14) u84 84),(R Z5638 u96 96)⟩,⟨(R Z992 u28 28),(R u120 Z2858 120),(R Z5109 u84 84),(R (R Z6879 u44 44) u68 68)⟩,⟨Z1375,Z3443,(R (R Z5266 u38 38) u124 124),(R Z7749 u28 28)⟩,⟨(R u98 Z1845 98),Z3886,(R Z5446 u45 45),(R u98 Z1845 98)⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R u7 Z1993 7),(R Z4335 u107 107),(R (R Z5510 u38 38) u96 96)⟩,⟨(R u71 Z733 71),Z2652,(R (R (R Z4982 u14 14) u96 96) u107 107),(R (R (R Z5723 u38 38) u107 107) u124 124)⟩,⟨(R (R Z1101 u30 30) u54 54),(R u121 Z2963 121),(R (R Z5151 u42 42) u84 84),Z7284⟩,⟨(R (R Z1497 u94 94) u125 125),Z3579,(R (R Z5329 u38 38) u90 90),(R Z7843 u44 44)⟩⟩,⟨⟨(R (R Z386 u68 68) u70 70),(R u120 Z2075 120),(R Z4571 u42 42),(R (R Z5540 u38 38) u124 124)⟩,⟨(R (R Z808 u96 96) u112 112),Z2675,(R (R Z5030 u14 14) u45 45),(R (R Z5781 u42 42) u124 124)⟩,⟨(R u71 Z1163 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5202 u90 90),(R (R Z7529 u28 28) u82 82)⟩,⟨Z1614,Z3776,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1614⟩⟩,⟨⟨Z547,Z2336,(R Z4870 u107 107),(R (R Z5602 u38 38) u96 96)⟩,⟨Z943,Z2761,(R (R Z5089 u84 84) u96 96),(R (R Z6829 u28 28) u68 68)⟩,⟨(R u121 Z1274 121),Z3382,(R (R Z5236 u38 38) u96 96),(R (R Z7693 u28 28) u44 44)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z3860,(R Z5420 u38 38),(R u98 (R Z1759 u97 97) 98)⟩⟩,⟨⟨Z641,(R u57 Z2509 57),(R Z4933 u14 14),(R (R Z5648 u96 96) u124 124)⟩,⟨Z1046,(R u128 (R u120 Z2912 120) 128),(R (R Z5115 u84 84) u96 96),(R (R Z6988 u44 44) u70 70)⟩,⟨Z1388,Z3505,(R Z5273 u42 42),(R (R Z7755 u28 28) u44 44)⟩,⟨(R Z1869 u68 68),(R Z4103 u14 14),(R (R Z5456 u38 38) u45 45),(R Z1869 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12958 ok12958)
