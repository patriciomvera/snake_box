import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116978478823964700) (lf 57349) (lf 57349)) (node (lf 102816082649251) (lf 8855401020266358947884) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 891787498379329544) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 972868785957175334) (lf 15906480301) (lf 15906480301))) (node (node (lf 106507) (lf 13422878792) (lf 106507) (lf 106507)) (node (lf 8855301943827497320592) (lf 126456722931776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110882003) (lf 7305703363693911605260) (lf 122610110882003) (lf 122610110882003)) (node (lf 1693419988264583256) (lf 8781560013969997512772) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 8486276978811053899804) (lf 14161207443) (lf 14161207443)) (node (lf 106115624272048) (lf 9150548947436481200212) (lf 106115624272048) (lf 106115624272048)) (node (lf 122059885199514) (lf 1071938082557263892) (lf 122059885199514) (lf 122059885199514)) (lf 3522845)) (node (node (lf 120956816359564) (lf 1117002666804314152) (lf 120956816359564) (lf 120956816359564)) (node (lf 8486466157489772093574) (lf 5460866824533992112136) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789637) (lf 909828290133966874) (lf 15369789637) (lf 15369789637)) (lf 3490135))) (node (node (node (lf 1597573) (lf 327691) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 131952938975276) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434573) (lf 828743704692031500) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407076245678) (lf 882806693846089776) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112711552868493) (lf 1008923970718318599) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252682408086) (lf 8265105225299742343240) (lf 135252682408086) (lf 135252682408086)) (node (lf 9076770979996205891734) (lf 675621310113693716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105565) (lf 122052770775120) (lf 2105565) (lf 2105565))) (node (node (lf 10671546515) (lf 105563585773596) (lf 10671546515) (lf 10671546515)) (node (lf 14161633475) (lf 136353669906516) (lf 14161633475) (lf 14161633475)) (node (lf 14832803997) (lf 7969741119849947774998) (lf 14832803997) (lf 14832803997)) (lf 3440941)) (node (node (lf 14966579351) (lf 14362001448) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 675614713043927048) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846502) (lf 909823886718533664) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3228009))) (node (node (node (lf 4630618117) (lf 1080966172666970123) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 675616916899020812) (lf 14430134467) (lf 14430134467)) (node (lf 140753663541424) (lf 104465953521726) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1433739) (lf 1117018061242564708) (lf 1433739) (lf 1433739)) (node (lf 104466155389082) (lf 131954818023496) (lf 104466155389082) (lf 104466155389082)) (node (lf 66526426865737) (lf 855765297221861396) (lf 66526426865737) (lf 66526426865737)) (lf 3482023)) (node (node (lf 1261056276323008520) (lf 8855401011470265925660) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 125908377182403) (lf 131956428636256) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018385) (lf 7453367393773962166294) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 1417379) (lf 7084387488397454164012) (lf 1417379) (lf 1417379)) (node (lf 118760746287240) (lf 74772159660040) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129454227529) (lf 104460584468512) (lf 62129454227529) (lf 62129454227529)) (lf 3359091))) (node (node (node (lf 1122439) (lf 918844284475113544) (lf 1122439) (lf 1122439)) (node (lf 35737416572945) (lf 7896161332227578953792) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 972854491231813644) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 118759604551760) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 16643981323) (lf 5435957257) (lf 5435957257)) (node (lf 12953575599) (lf 123158993305676) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930377) (lf 792714905257377812) (lf 136904298930377) (lf 136904298930377)) (lf 3293455)) (node (node (lf 18143888236565) (lf 954857684640038952) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 16107044970) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181475939) (lf 909811792090497050) (lf 7181475939) (lf 7181475939)) (lf 3293515)) (node (node (lf 57727649128487) (lf 9150485875051465343020) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458639373) (lf 792708308187611144) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 855785095410728998) (lf 1941613) (lf 1941613)) (lf 3539325)))) (node (node (node (node (lf 548869) (lf 105562444922920) (lf 548869) (lf 548869)) (node (lf 837764100167843978) (lf 9150593961442522431532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5302214727) (lf 972852292208951304) (lf 5302214727) (lf 5302214727)) (node (lf 62129856897071) (lf 7453277332776530870314) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155211) (lf 112159515033676) (lf 1155211) (lf 1155211)) (node (lf 1507476) (lf 131954281152576) (lf 1507476) (lf 1507476)) (node (lf 135804653084887) (lf 101164465651724) (lf 135804653084887) (lf 135804653084887)) (node (lf 1153058410315055288) (lf 1071964470836330564) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5704491029) (lf 7084387479601361141788) (lf 5704491029) (lf 5704491029)) (node (lf 140750441873584) (lf 1008922871877861460) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510321693) (lf 6125012669280108625942) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 4228128799) (lf 1026932871938015272) (lf 4228128799) (lf 4228128799)) (node (lf 48933166964805) (lf 7231754255613330292744) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616135) (lf 84669375315994) (lf 61029942616135) (lf 61029942616135)) (lf 3318163))) (node (node (node (lf 1597575) (lf 900814492534374444) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 8855301948771138011194) (lf 15906218125) (lf 15906218125)) (node (lf 101553901283135817486237712) (lf 7453151215494289850380) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 1071957878195994672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6346382602072256233604) (lf 14362402902) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2039993) (lf 9150593976835685220424) (lf 2039993) (lf 2039993)) (node (lf 48934106603593) (lf 7969669061156398088212) (lf 48934106603593) (lf 48934106603593)) (lf 17249018081)) (node (node (lf 2214780949) (lf 109961632350236) (lf 2214780949) (lf 2214780949)) (node (lf 46734412161093) (lf 1026938369899003990) (lf 46734412161093) (lf 46734412161093)) (node (lf 1576312652513787934) (lf 7305703369191469744150) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244337)) (node (node (lf 53330676293661) (lf 1035953265466703912) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 7305586267904576503816) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 107764488110112) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441003))) (node (node (node (lf 1122437) (lf 12483387450) (lf 1122437) (lf 1122437)) (node (lf 16040468655) (lf 136351925076026) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 7010456379322219577356) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 972885284000301124) (lf 974947) (lf 974947))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 1695879) (lf 1695879)) (node (lf 4094124061) (lf 8486457149184428113996) (lf 4094124061) (lf 4094124061)) (node (lf 6510288969) (lf 6272640663966070390804) (lf 6510288969) (lf 6510288969)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377215173) (lf 126459138850916) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517664) (lf 891795194960723990) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227973)) (node (node (lf 1876101) (lf 7379562415175108132908) (lf 1876101) (lf 1876101)) (node (lf 12175328513094859710474) (lf 747672310303211528) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 57731139051561) (lf 108858631045152) (lf 57731139051561) (lf 57731139051561)) (lf 3424633))) (node (node (node (lf 1122313) (lf 963880277192015879) (lf 1122313) (lf 1122313)) (node (lf 91882494649641645491191824) (lf 116561118134336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 972894631594852500) (lf 828753600296828940) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 118759604682840) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 864776894657396764) (lf 9731940489) (lf 9731940489)) (node (lf 864796144299262110) (lf 125358016593996) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117015867454570696) (lf 7231979442191768993812) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277079)) (node (node (lf 18143888187405) (lf 1116987273641295912) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 747674511809495052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 84669374922778) (lf 15369789635) (lf 15369789635)) (lf 3490125)) (node (node (lf 1333122667058085896) (lf 918828889097732140) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 100344827939109294114897932) (lf 101164197216264) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742765) (lf 101166210482214) (lf 7315742765) (lf 7315742765)) (lf 864776899690758172)))) (node (node (node (node (lf 286739) (lf 126453166161960) (lf 286739) (lf 286739)) (node (lf 59926403964941) (lf 9150611975841031946284) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731143) (lf 999873891047030792) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143398363182) (lf 101166479114282) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1155085) (lf 1008922874092453972) (lf 1155085) (lf 1155085)) (node (lf 12416508055) (lf 918844282260521032) (lf 12416508055) (lf 12416508055)) (node (lf 135804250415255) (lf 1071957875780075532) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 8781560015069509140550) (lf 1007675) (lf 1007675))) (node (node (lf 10537312389) (lf 9150422815860589019164) (lf 10537312389) (lf 10537312389)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 1843421) (lf 747680004065984534) (lf 1843421) (lf 1843421)) (lf 3457321)) (node (node (lf 6375596059) (lf 13690830888) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 666607513789169672) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 101166210138144) (lf 131407143526599) (lf 131407143526599)) (lf 3490145))) (node (node (node (lf 1335443) (lf 94567328989228) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 7822338323837052616762) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510795824) (lf 891809490222497840) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 647199) (lf 1117015862219309152) (lf 647199) (lf 647199)) (node (lf 34638576115739) (lf 9150611991234194735176) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769431) (lf 6272586620770541846548) (lf 66526963769431) (lf 66526963769431)) (lf 17248821441)) (node (node (lf 5972959255) (lf 918820093004709916) (lf 5972959255) (lf 5972959255)) (node (lf 97926090784102505085681668) (lf 9150666042126304673878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321423) (lf 8781442895090918227990) (lf 15101321423) (lf 15101321423)) (lf 3244351)) (node (node (lf 1335331) (lf 1080990361923141672) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 8781325793804024987656) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498665) (lf 118759604551712) (lf 57731273498665) (lf 57731273498665)) (lf 3260783))) (node (node (node (lf 13221601413) (lf 1035933476740448320) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 9150485886046581620800) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 7969687071156861091852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 108863999836230) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 136348770959466) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1564735) (lf 116561923440716) (lf 1564735) (lf 1564735)) (node (lf 119311441764553) (lf 7453232284685629177876) (lf 119311441764553) (lf 119311441764553)) (lf 3244301)) (node (node (lf 10537361555) (lf 126454307012636) (lf 10537361555) (lf 10537361555)) (node (lf 117111747289221) (lf 9150666049822886068324) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490649) (lf 1071939182068891670) (lf 141302345490649) (lf 141302345490649)) (lf 3211591)) (node (node (lf 88859811084653856798556166) (lf 8412580083304722071596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 6494019600652427411464) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500509225) (lf 118754235842592) (lf 66527500509225) (lf 66527500509225)) (lf 3539321))) (node (node (node (lf 4899282953) (lf 1008916277022687304) (lf 4899282953) (lf 4899282953)) (node (lf 132504104607919) (lf 8486511185782886891584) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775721031) (lf 6494019602851450667020) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130775) (lf 130854232637544) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 1116978477548240924) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702576) (lf 1117004865827848268) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967005387) (lf 855765300040679444) (lf 14967005387) (lf 14967005387)) (lf 3195163)) (node (node (lf 85837127663781805736280076) (lf 1026926274868150312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 118755108257824) (lf 127007486189767) (lf 127007486189767)) (node (lf 1035953273856082082) (lf 7305658335394219212826) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260753)) (node (node (lf 58827831877675) (lf 7896161321232462676012) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 1071957875511640072) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1071957877524906022) (lf 7315693645) (lf 7315693645)) (lf 954848892238331932)))) (node (node (node (node (lf 1106053) (lf 131950724382760) (lf 1106053) (lf 1106053)) (node (lf 11879686315) (lf 1080958476085968940) (lf 11879686315) (lf 11879686315)) (node (lf 16040714443) (lf 666609712812425228) (lf 16040714443) (lf 16040714443)) (node (lf 131957436235950) (lf 93465468338218) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017446539126980612) (lf 1117009264881107028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16577454231) (lf 8265096218100487585864) (lf 16577454231) (lf 16577454231)) (node (lf 122609976533143) (lf 7453376395475658784780) (lf 122609976533143) (lf 122609976533143)) (node (lf 892989) (lf 111057654382666) (lf 892989) (lf 892989))) (node (node (lf 954848892909928580) (lf 8486367050803601473564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 1080980466318524500) (lf 15235326147) (lf 15235326147)) (node (lf 15101305045) (lf 972859988789952534) (lf 15101305045) (lf 15101305045)) (lf 3260715)) (node (node (lf 10671579287) (lf 1117009263874179112) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 7305577260705321746440) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 972870983906312224) (lf 135805726941351) (lf 135805726941351)) (lf 3424613))) (node (node (node (lf 1089541) (lf 11543085067) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 9150539925943575281722) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 828744804203675660) (lf 1745107) (lf 1745107)) (node (lf 140753663541484) (lf 972874283515314224) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1302673) (lf 125353654567012) (lf 1302673) (lf 1302673)) (node (lf 94905178115550791936065562) (lf 126457259802696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901719) (lf 747678904554356756) (lf 8120901719) (lf 8120901719)) (lf 3227907)) (node (node (lf 5972860937) (lf 8265096193911231774748) (lf 5972860937) (lf 5972860937)) (node (lf 117111478853827) (lf 8855473106447699329120) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967038159) (lf 972878684648833046) (lf 14967038159) (lf 14967038159)) (lf 3408193)) (node (node (lf 1859747) (lf 868392) (lf 1859747) (lf 1859747)) (node (lf 972888033719779464) (lf 747672307484590088) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755017) (lf 882809985133166624) (lf 66527500755017) (lf 66527500755017)) (lf 3408241))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (node (lf 35737416622121) (lf 918839884214009920) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 855760899175350284) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023651) (lf 1071965575314260038) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1117024658312331376) (lf 3288473613) (lf 3288473613)) (node (lf 1432179320012783646) (lf 8486511192379956658252) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 136903762043081) (lf 7231916391796985692180) (lf 136903762043081) (lf 136903762043081)) (lf 3162383)) (node (node (lf 12550660251) (lf 131951865233436) (lf 12550660251) (lf 12550660251)) (node (lf 8412670170696942895236) (lf 9150666050922397696102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589668568) (lf 792718200034033690) (lf 140752589668568) (lf 140752589668568)) (lf 3342663)) (node (node (lf 15503515811) (lf 105564659515436) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 8781415865796572561416) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076604459) (lf 7305676356389798494246) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))) (node (node (node (lf 900799099506311300) (lf 109960491778120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 132504104607889) (lf 1026926275271098432) (lf 132504104607889) (lf 132504104607889)) (node (lf 65427317907527) (lf 8191120057635816423436) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023639) (lf 972881980096708670) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 7379472334386467536924) (lf 10134659219) (lf 10134659219)) (node (lf 106115691389105) (lf 136353133035596) (lf 106115691389105) (lf 106115691389105)) (node (lf 122060556353738) (lf 891794095449096212) (lf 122060556353738) (lf 122060556353738)) (lf 3375389)) (node (node (lf 86321998758028) (lf 12885426216) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023109831) (lf 101166881923120) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604255219359170628) (lf 828755800259641370) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3424597)) (node (node (lf 90068884478223274941366282) (lf 8855392013067104190508) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464460) (lf 7305793433487435923464) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175177933) (lf 891803991053746214) (lf 16175177933) (lf 16175177933)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 90117) (lf 10469212171) (lf 90117) (lf 90117)) (node (lf 6862972516324592599178) (lf 9150548925446248644652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 7969885227341442498568) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 828759099868315690) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 13422911560) (lf 221195) (lf 221195)) (node (lf 1080969475564880016) (lf 1116998268758081600) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441748167) (lf 7453277316283856453644) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693419988130267224) (lf 972885277557784644) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161240211) (lf 774704904928591900) (lf 14161240211) (lf 14161240211)) (node (lf 1153027620231119024) (lf 117661971955796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810525) (lf 8191327227616722354196) (lf 1810525) (lf 1810525)) (lf 3178785)) (node (node (lf 1302559) (lf 13422362664) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 5682227753418909384712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 101165405372442) (lf 15906676933) (lf 15906676933)) (lf 3162463))) (node (node (node (lf 1138823) (lf 1138728) (lf 1138823) (lf 1138823)) (node (lf 11879686285) (lf 136350985551916) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 7010429357724455305228) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 101166881570864) (lf 1974385) (lf 1974385))) (node (node (lf 112710479093893) (lf 1008923973335646294) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252279607446) (lf 963880278534307912) (lf 135252279607446) (lf 135252279607446)) (node (lf 9076798001593970114710) (lf 6124994653782087483412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1941725) (lf 130849266532432) (lf 1941725) (lf 1941725))) (node (node (lf 14429642899) (lf 7527172387765978988572) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 8855446079352376918102) (lf 15235375299) (lf 15235375299)) (node (lf 14832738461) (lf 747680008495218710) (lf 14832738461) (lf 14832738461)) (lf 3457325)) (node (node (lf 14966841503) (lf 1035951066443415592) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 6124994647185017716744) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071983720075411622) (lf 96762392346656) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 1080966174479351866) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 6125012663782550487052) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525040) (lf 891820490707484740) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1695883) (lf 15301640203) (lf 1695883) (lf 1695883)) (node (lf 12550750362) (lf 136352864600136) (lf 12550750362) (lf 12550750362)) (node (lf 5973385289) (lf 972858889278324756) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 1269787) (lf 9150548916650155622428) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 136354475212896) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332689952801) (lf 882787995705966614) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 1876131) (lf 8412553061706957799468) (lf 1876131) (lf 1876131)) (node (lf 1663051) (lf 972852292208558088) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 107757508788256) (lf 62129454227497) (lf 62129454227497)) (lf 3252619))) (node (node (node (lf 1237127) (lf 954873081225707592) (lf 1237127) (lf 1237127)) (node (lf 62126769446953) (lf 8265096213702441074752) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 76972793528332) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 122058139484240) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 16644137080) (lf 3288604689) (lf 3288604689)) (node (lf 12953575583) (lf 1026932872340865100) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627905638600) (lf 8781442893991406600212) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3326223)) (node (node (lf 18143888236557) (lf 963864884028997672) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 16643981418) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806307) (lf 84667764310042) (lf 6778806307) (lf 6778806307)) (lf 3342667)) (node (node (lf 57727112241161) (lf 109962706092076) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 855785093397463048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194667) (lf 882806693175001126) (lf 7584194667) (lf 7584194667)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 112155286634503) (lf 155659) (lf 155659)) (node (lf 837765199679471754) (lf 123156845821996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 74773770665992) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666995246) (lf 8781442906086034505770) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269899) (lf 1117004867103031372) (lf 1269899) (lf 1269899)) (node (lf 12819308711) (lf 136352327729216) (lf 12819308711) (lf 12819308711)) (node (lf 122610110881943) (lf 972878683977744396) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905708208312) (lf 972885278631592004) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10537312403) (lf 7379535384781250838556) (lf 10537312403) (lf 10537312403)) (node (lf 1597507) (lf 8855446078252865290324) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 828747003898052630) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 6375612447) (lf 1035940071326973992) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 7305541231908302716936) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616103) (lf 1071941381092147226) (lf 61029942616103) (lf 61029942616103)) (lf 3342687))) (node (node (node (lf 1204363) (lf 900814488306286603) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 9150449853951027707962) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298487312) (lf 666609716033650700) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129454063665) (lf 882802290967740464) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7526974222789667537028) (lf 14362001419) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16711688377) (lf 123158724870216) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882133) (lf 675621314945531924) (lf 66526426882133) (lf 66526426882133)) (lf 17249018049)) (node (node (lf 1543675913) (lf 7822338307344378200092) (lf 1543675913) (lf 1543675913)) (node (lf 55530505183301) (lf 125358687682646) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393488019486) (lf 792716003158392854) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309873)) (node (node (lf 4362346513) (lf 1080989262411497512) (lf 4362346513) (lf 4362346513)) (node (lf 57729796874249) (lf 675614716265152520) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243941) (lf 108863999754272) (lf 62129454243941) (lf 62129454243941)) (lf 3457387))) (node (node (node (lf 13221568645) (lf 900825483422728203) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 7822320312737077985344) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 7231817308207136849932) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 999906881764573252) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (node (lf 4362575917) (lf 954875278302806092) (lf 4362575917) (lf 4362575917)) (node (lf 8120967257) (lf 6494001592850987663380) (lf 8120967257) (lf 8120967257)) (lf 3326217)) (node (node (lf 10404224882845061103626) (lf 123155772080156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 117111478853765) (lf 1080989262411546724) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600452128) (lf 891795196571336726) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293509)) (node (node (lf 125355869618308) (lf 7527136367765052981292) (lf 125355869618308) (lf 125355869618308)) (node (lf 12175328513094792527882) (lf 7969741112153366380552) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66528037642313) (lf 111057654333472) (lf 66528037642313) (lf 66528037642313)) (lf 3449251))) (node (node (node (lf 2751537157) (lf 963880280480464968) (lf 2751537157) (lf 2751537157)) (node (lf 91882494649641645491159056) (lf 8265105220901695832128) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 990909030104334484) (lf 7010510422517748121612) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147479) (lf 1071975470918910040) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 918820090991149084) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 1035940071595622476) (lf 1581121) (lf 1581121)) (node (lf 1117015867454554312) (lf 7305766418486741418004) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326231)) (node (node (lf 51129505521677) (lf 11543085096) (lf 51129505521677) (lf 51129505521677)) (node (lf 113812943986883) (lf 792710508485935116) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789603) (lf 1071941381091754010) (lf 15369789603) (lf 15369789603)) (lf 3178833)) (node (node (lf 10920940892388331929608) (lf 8855355984270085161004) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 130305886871749) (lf 972878683709308936) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194661) (lf 972878685722574886) (lf 7584194661) (lf 7584194661)) (lf 900805696441352220)))) (node (node (node (node (lf 548883) (lf 9329000488) (lf 548883) (lf 548883)) (node (lf 11068532865974057410602) (lf 125355869110316) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449862223) (lf 1071931485487693832) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 1071957877793341482) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 42334217805837) (lf 1026937272333533268) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577405095) (lf 9150503904843137646664) (lf 16577405095) (lf 16577405095)) (node (lf 122609976631495) (lf 7453340366678639755276) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007725) (lf 972886377069412422) (lf 1007725) (lf 1007725))) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277955) (lf 9150611997831264501844) (lf 13356277955) (lf 13356277955)) (node (lf 1810645) (lf 792716001010778134) (lf 1810645) (lf 1810645)) (lf 3522857)) (node (node (lf 4228112407) (lf 963886874261880872) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 6124985639985762959368) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 91266444738592) (lf 131407143526567) (lf 131407143526567)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1080958477897957420) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 8265060181606887161914) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 909823888732012592) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 81605370723245044590002182) (lf 15033491552) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 125357748158536) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 6493947549655459119124) (lf 6510288983) (lf 6510288983)) (lf 1157561459784024256)) (node (node (lf 5972877321) (lf 8855355975473992138780) (lf 5972877321) (lf 5972877321)) (node (lf 97926681079912863791333380) (lf 131955757547606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321375) (lf 855785094336987158) (lf 15101321375) (lf 15101321375)) (lf 3277119)) (node (node (lf 2886000675) (lf 1117019159478976552) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125705) (lf 693629111553441800) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642343) (lf 122058139484192) (lf 66528037642343) (lf 66528037642343)) (lf 3285391))) (node (node (node (lf 1220741) (lf 105562445267008) (lf 1220741) (lf 1220741)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 765688905285763084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811059) (lf 972886383511928902) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 868363) (lf 1187857) (lf 1187857)) (node (lf 35738356244527) (lf 9150548943038434689100) (lf 35738356244527) (lf 35738356244527)) (node (lf 136903762043093) (lf 7969741118750436147220) (lf 136903762043093) (lf 136903762043093)) (lf 3260685)) (node (node (lf 12550643867) (lf 1080949679992946716) (lf 12550643867) (lf 12550643867)) (node (lf 8412670172896167502018) (lf 131956697071716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 972859989864153110) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227975)) (node (node (lf 10847144904496058220550) (lf 8486367059599694495788) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 828755799051681800) (lf 1679437) (lf 1679437)) (node (lf 108807456308923179341512744) (lf 130849266532384) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 1026930675263766600) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 106114751766673) (lf 1008911876761583680) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 828755799320117260) (lf 52232775720983) (lf 52232775720983)) (node (lf 2040055) (lf 891817185193279550) (lf 2040055) (lf 2040055))) (node (node (lf 1543675923) (lf 10469310492) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047702560) (lf 13691076684) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14967005339) (lf 882786896194338836) (lf 14967005339) (lf 14967005339)) (lf 3244315)) (node (node (lf 85837127663781805736230924) (lf 1035933474257109032) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 101166210834470) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 7453232287984164061210) (lf 1876069) (lf 1876069)) (lf 3293521)) (node (node (lf 58827831894059) (lf 8265096202707324796972) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464516) (lf 7305766411889671651336) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315693613) (lf 882796791798988838) (lf 7315693613) (lf 7315693613)) (lf 963856091224653852)))) (node (node (node (node (lf 1138821) (lf 136348770959400) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 1116987273641803820) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 6124985642184786214924) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317645164718) (lf 972870984980430890) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017453136398098442) (lf 1117009265149542484) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16577257623) (lf 954873079279550536) (lf 16577257623) (lf 16577257623)) (node (lf 135804116066455) (lf 891789697402585100) (lf 135804116066455) (lf 135804116066455)) (node (lf 761917) (lf 972888577166475338) (lf 761917) (lf 761917))) (node (node (lf 1237015) (lf 864776897476165660) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 14227947604) (lf 13624729795) (lf 13624729795)) (node (lf 15101305037) (lf 999881586956828694) (lf 15101305037) (lf 15101305037)) (lf 3309867)) (node (node (lf 12819095707) (lf 14227767336) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 666607517010395144) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143297191) (lf 101166881308704) (lf 131407143297191) (lf 131407143297191)) (lf 3457381))) (node (node (node (lf 872488965) (lf 864793392365174842) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731837104) (lf 8781623053369664536624) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433745) (lf 1080989263955099748) (lf 1433745) (lf 1433745)) (node (lf 105015911211163) (lf 1117002666804592712) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332425) (lf 765693303332274196) (lf 53332287332425) (lf 53332287332425)) (lf 3318163)) (node (node (lf 5972959241) (lf 954848890023739420) (lf 5972959241) (lf 5972959241)) (node (lf 125907571876035) (lf 126458870415456) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038111) (lf 999900282413105174) (lf 14967038111) (lf 14967038111)) (lf 3440961)) (node (node (lf 11476983971) (lf 1117024657037197352) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 792708304429383688) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500754985) (lf 891817184522125344) (lf 66527500754985) (lf 66527500754985)) (lf 3441009))) (node (node (node (lf 188423) (lf 12885426187) (lf 188423) (lf 188423)) (node (lf 35737416605737) (lf 8855355995265201438784) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 891789696731185164) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 111063023091786) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 16107044875) (lf 5435957261) (lf 5435957261)) (node (lf 12953575611) (lf 1008918473831350348) (lf 12953575611) (lf 12953575611)) (node (lf 123709622493385) (lf 7305703368091958116372) (lf 123709622493385) (lf 123709622493385)) (lf 3211535)) (node (node (lf 12550627475) (lf 136349911810076) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 131956831289446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140752589652184) (lf 101165404782618) (lf 140752589652184) (lf 140752589652184)) (lf 3162443)) (node (node (lf 15503581351) (lf 7527172396562072010796) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 828759097586614280) (lf 44535388872717) (lf 44535388872717)) (node (lf 109412288176133265261609034) (lf 8781415882289246978086) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3441021))) (node (node (node (lf 109960357789828) (lf 1080973870792310856) (lf 109960357789828) (lf 109960357789828)) (node (lf 864788446912544912) (lf 8855464081656258527296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 828759097855049740) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 891820483728162884) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 7527046286976412385308) (lf 10403094675) (lf 10403094675)) (node (lf 141300197744825) (lf 8265105231896812109908) (lf 141300197744825) (lf 141300197744825)) (node (lf 122060556353690) (lf 891794097059708948) (lf 122060556353690) (lf 122060556353690)) (lf 3391773)) (node (node (lf 120956816408724) (lf 1026930672914726952) (lf 120956816408724) (lf 120956816408724)) (node (lf 7896134315035445444742) (lf 96765278486576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13134604257418382426180) (lf 765696604417376282) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3473749)) (node (node (lf 90068884532267569981440010) (lf 9150539918246993887276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 882780299124572168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 8781541983078813581350) (lf 16175177901) (lf 16175177901)) (lf 1035913685531148316))))) (node (node (node (node (node (lf 155653) (lf 94567328481320) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 8412724198492798189612) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 891787499989942280) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 7010555475006696325162) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 954875280517398604) (lf 352267) (lf 352267)) (node (lf 1080969475564863632) (lf 12885770304) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311441748119) (lf 882806691430170636) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754200477912) (lf 999906875724660804) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 945840594210685075) (lf 9150359765465805717532) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 140750441922744) (lf 8412724220483030745172) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510321749) (lf 972858890352525332) (lf 6510321749) (lf 6510321749)) (lf 3162407)) (node (node (lf 2214846491) (lf 954875276826345512) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 630578716770140168) (lf 1646665) (lf 1646665)) (node (lf 129757741859012) (lf 891797393983979546) (lf 129757741859012) (lf 129757741859012)) (lf 3244383))) (node (node (node (lf 1204359) (lf 837764098019508268) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 8412580091001303466042) (lf 15906250925) (lf 15906250925)) (node (lf 62127843418129) (lf 7231790286609372577804) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 972878686393663536) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552835717) (lf 1026938371845161046) (lf 112711552835717) (lf 112711552835717)) (node (lf 135252682260630) (lf 9150548940839411433544) (lf 135252682260630) (lf 135252682260630)) (node (lf 1777753) (lf 6493929535256949604372) (lf 1777753) (lf 1777753)) (node (lf 17181802716) (lf 1071975465952804952) (lf 17181802716) (lf 17181802716))) (node (node (lf 14429708439) (lf 8265042150715703230492) (lf 14429708439) (lf 14429708439)) (node (lf 8338874188302428700867) (lf 9150593984532266614870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1826911) (lf 828759098526138390) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 4362346525) (lf 1117015860944044072) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 6493929528659879837704) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108012517094375590) (lf 96764002959392) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 1116994971498381370) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 6272586616372495335436) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 909834889216999492) (lf 958515) (lf 958515))) (node (node (lf 1302663) (lf 15301959780) (lf 1302663) (lf 1302663)) (node (lf 4362575931) (lf 8265096220299510841420) (lf 4362575931) (lf 4362575931)) (node (lf 8120901717) (lf 81370840039444) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 32437673631771) (lf 8412724189696705167388) (lf 32437673631771) (lf 32437673631771)) (node (lf 125907840344261) (lf 8855473108646722584676) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332287299617) (lf 7969876227838769135638) (lf 53332287299617) (lf 53332287299617)) (lf 3178821)) (node (node (lf 1417349) (lf 9150422824656682041388) (lf 1417349) (lf 1417349)) (node (lf 12175202411205714526218) (lf 74773770272776) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738633) (lf 909835981346619424) (lf 66527500738633) (lf 66527500738633)) (lf 3375481))) (node (node (node (lf 1368199) (lf 954873077803057163) (lf 1368199) (lf 1368199)) (node (lf 62126769446929) (lf 8855392024062220468288) (lf 62126769446929) (lf 62126769446929)) (node (lf 990910679573217476) (lf 6272640659568023879692) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 12348883024) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 774704900767809564) (lf 5436088337) (lf 5436088337)) (node (lf 12819325103) (lf 8855464088253328293964) (lf 12819325103) (lf 12819325103)) (node (lf 1117015867454570708) (lf 972878684514615316) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211543)) (node (node (lf 15944730714125) (lf 1026915279751708712) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 136355548954736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181492323) (lf 972862187813208090) (lf 7181492323) (lf 7181492323)) (lf 3375437)) (node (node (lf 57727649128457) (lf 7822338316140471222316) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 882806691161735176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742821) (lf 891813892429758502) (lf 7315742821) (lf 7315742821)) (lf 85771235426332)))) (node (node (node (node (lf 286731) (lf 116557561364520) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1071931485487497224) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 882806693443436586) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1400971) (lf 13690830859) (lf 1400971) (lf 1400971)) (node (lf 12819308695) (lf 7822338331533634011208) (lf 12819308695) (lf 12819308695)) (node (lf 135804250415303) (lf 999900281742016524) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754200232120) (lf 999906876395864132) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 117108525670547) (lf 837755299711893532) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 6241820701) (lf 693636811356061718) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 2080595991) (lf 1080976068271767592) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 7453115184498247565320) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273252903) (lf 972862188887408666) (lf 57731273252903) (lf 57731273252903)) (lf 3408225))) (node (node (node (lf 1335435) (lf 1026915282369413164) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 7969660049559096819724) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510992464) (lf 7453376415266868084784) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7527046280383705464964) (lf 1035951068926492768) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711688377) (lf 8486529204579442917448) (lf 16711688377) (lf 16711688377)) (node (lf 5973401685) (lf 693635708623208468) (lf 5973401685) (lf 5973401685)) (lf 17248952545)) (node (node (lf 5972877333) (lf 8265060165114212745244) (lf 5972877333) (lf 5972877333)) (node (lf 55531042054213) (lf 126458199326806) (lf 55531042054213) (lf 55531042054213)) (node (lf 1576312102153994270) (lf 7969786155846221561878) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3359035)) (node (node (lf 6510092321) (lf 1117018059967332392) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745161) (lf 7969669054559328321544) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 111063023042592) (lf 66527500755045) (lf 66527500755045)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 900825487919087680) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 8265042170506912530496) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632900) (lf 7305604284502109274124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007715) (lf 107764488405060) (lf 1007715) (lf 1007715))) (node (node (lf 1695903) (lf 15435874315) (lf 1695903) (lf 1695903)) (node (lf 4362575901) (lf 8855392030659290234956) (lf 4362575901) (lf 4362575901)) (node (lf 8120901705) (lf 828753600833699860) (lf 8120901705) (lf 8120901705)) (lf 3178765)) (node (node (lf 10671595675) (lf 1026906484061798428) (lf 10671595675) (lf 10671595675)) (node (lf 125907571875973) (lf 1117018059967381604) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944727638820388896) (lf 909809593470238742) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3342661)) (node (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 747672311913824264) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 6979977248) (lf 66528037642281) (lf 66528037642281)) (lf 3473785))) (node (node (node (lf 4899086345) (lf 1008916274136809479) (lf 4899086345) (lf 4899086345)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573102740) (lf 7305658327697637818380) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798679) (lf 122058139566174) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456905) (lf 1008892084880736284) (lf 11879456905) (lf 11879456905)) (node (lf 35738356260913) (lf 126457528238156) (lf 35738356260913) (lf 35738356260913)) (node (lf 14967087307) (lf 7453340371076686266388) (lf 14967087307) (lf 14967087307)) (lf 3408153)) (node (node (lf 33537050976269) (lf 12482723880) (lf 33537050976269) (lf 33537050976269)) (node (lf 118210990497987) (lf 792714906532446228) (lf 118210990497987) (lf 118210990497987)) (node (lf 15504007363) (lf 6272640667264605274138) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 1333122667527872520) (lf 9150503889449974857772) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 112713566560397) (lf 999900281473581064) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 999900283486847014) (lf 7584194637) (lf 7584194637)) (lf 900805696709787676)))) (node (node (node (node (lf 548899) (lf 131948911853575) (lf 548899) (lf 548899)) (node (lf 90673421238059478307651596) (lf 1035922479409578028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 5534689831825006821388) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058031) (lf 882798992432857130) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 80999653353768227677749252) (lf 1026937272601968724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16577405079) (lf 112163608428616) (lf 16577405079) (lf 16577405079)) (node (lf 118211661586583) (lf 855760901994168332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007709) (lf 108858631127110) (lf 1007709) (lf 1007709))) (node (node (lf 14295474325) (lf 7379562406379015110684) (lf 14295474325) (lf 14295474325)) (node (lf 13624713411) (lf 125358553464916) (lf 13624713411) (lf 13624713411)) (node (lf 1810637) (lf 101165136347158) (lf 1810637) (lf 1810637)) (lf 3195179)) (node (node (lf 6375596055) (lf 1008922871206674472) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 6493920521460625080328) (lf 57730333745223) (lf 57730333745223)) (node (lf 127008828350631) (lf 792726996127137824) (lf 127008828350631) (lf 127008828350631)) (lf 3375461))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 112162668904506) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 675616912067182604) (lf 5704933443) (lf 5704933443)) (node (lf 132507192107185) (lf 972874282441506864) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187979) (lf 15033171979) (lf 1187979) (lf 1187979)) (node (lf 94905178124558541550665770) (lf 8855473093253559795784) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 7010456383720266088468) (lf 66526426882121) (lf 66526426882121)) (lf 3187075)) (node (node (lf 2214764553) (lf 9150503880653881835548) (lf 2214764553) (lf 2214764553)) (node (lf 97926681115941660810297348) (lf 136353804124246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025162959) (lf 891813891356016662) (lf 123710025162959) (lf 123710025162959)) (lf 3309887)) (node (node (lf 1368227) (lf 15435874344) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 693629114774667272) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243913) (lf 12348882976) (lf 62129454243913) (lf 62129454243913)) (lf 3309935))) (node (node (node (lf 13221666949) (lf 1080969471201902603) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 7896125303430559924288) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 792710503452639244) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 999907981276201030) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 1138794) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244511) (lf 117661435084876) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622509769) (lf 747678908983590932) (lf 123709622509769) (lf 123709622509769)) (lf 3293453)) (node (node (lf 102815008776339) (lf 10469851164) (lf 102815008776339) (lf 102815008776339)) (node (lf 7822338331541218279556) (lf 136354743648356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709958095064) (lf 1071939182069088278) (lf 123709958095064) (lf 123709958095064)) (lf 3260743)) (node (node (lf 10847144907794660253702) (lf 864785693569187884) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388921925) (lf 765686708812726280) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 6494019617145101828134) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 1026930675532202056) (lf 110510650499205) (lf 110510650499205)) (node (lf 132504104607917) (lf 9150593972437638709312) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 7305676342096147333132) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 891817186803892286) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 6862963500321660567580) (lf 1812111379) (lf 1812111379)) (node (lf 1441187619047604256) (lf 9150666036628746534988) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14966939803) (lf 7969876226739257507860) (lf 14966939803) (lf 14966939803)) (lf 3277083)) (node (node (lf 86322065875085) (lf 1080969471201902632) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173379) (lf 101166479220778) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 747682205907861530) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342673)) (node (node (lf 58827831861283) (lf 8412670155297269645356) (lf 58827831861283) (lf 58827831861283)) (node (lf 990904631520952460) (lf 855758701360300040) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315497005) (lf 882796793409601574) (lf 7315497005) (lf 7315497005)) (lf 1008892087766876188)))) (node (node (node (node (lf 1204357) (lf 327687) (lf 1204357) (lf 1204357)) (node (lf 11611234445) (lf 11543593004) (lf 11611234445) (lf 11611234445)) (node (lf 16040714439) (lf 6272559594774731063308) (lf 16040714439) (lf 16040714439)) (node (lf 131957436039342) (lf 1071950177185366058) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 95118293082253) (lf 14228185172) (lf 95118293082253) (lf 95118293082253)) (node (lf 104465954029718) (lf 9150539933640156676168) (lf 104465954029718) (lf 104465954029718)) (node (lf 9076798002144061571270) (lf 8191264172823892541452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020074998952721350716) (lf 118754235842640) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 2080563219) (lf 8855301932278463594524) (lf 2080563219) (lf 2080563219)) (node (lf 14161600707) (lf 9150666041026793046100) (lf 14161600707) (lf 14161600707)) (node (lf 15101304989) (lf 82470351667222) (lf 15101304989) (lf 15101304989)) (lf 3375405)) (node (node (lf 14966579355) (lf 1008923970718318632) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 7969660047360073564168) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805189808295) (lf 882802288551657504) (lf 135805189808295) (lf 135805189808295)) (lf 3506533))) (node (node (node (lf 4630585349) (lf 954865384912748602) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 9150548933142830039098) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691)) (node (lf 132507124990128) (lf 999895881279586352) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695889) (lf 1080989264223535204) (lf 1695889) (lf 1695889)) (node (lf 12752216234) (lf 13422641224) (lf 12752216234) (lf 12752216234)) (node (lf 66526963769429) (lf 792714901499150356) (lf 66526963769429) (lf 66526963769429)) (lf 3350935)) (node (node (lf 1261056276323024916) (lf 9150539909450900865052) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 117111747289283) (lf 15033253984) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926440472734) (lf 101165136936982) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3473729)) (node (node (lf 15235080355) (lf 16107044904) (lf 15235080355) (lf 15235080355)) (node (lf 972888033719779464) (lf 101164196823048) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 57731273269289) (lf 909831583300042784) (lf 57731273269289) (lf 57731273269289)) (lf 3457393))) (node (node (node (lf 319495) (lf 12886040640) (lf 319495) (lf 319495)) (node (lf 62125695672361) (lf 9150503900445091135552) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237829) (lf 909804095509102604) (lf 121510599237829) (lf 121510599237829)) (node (lf 1859795) (lf 111063023288394) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 16107266160) (lf 2214731785) (lf 2214731785)) (node (lf 106115691405487) (lf 8855446073854818779212) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930389) (lf 792714903646765076) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)) (node (node (lf 6862900449933387776138) (lf 837764092583575592) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670172896167501956) (lf 136354877866086) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859683) (lf 855768595756744730) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 1035923583015338118) (lf 8265042159511796252716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 792708306576998408) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133265261609002) (lf 828759099599880230) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473789))) (node (node (node (lf 109960827576452) (lf 1080973871060746312) (lf 109960827576452) (lf 109960827576452)) (node (lf 1080969475564880044) (lf 9150611986836148224064) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151174) (lf 7010555458514021908492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164312) (lf 7969885260326791331908) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161191059) (lf 8264916049926136627228) (lf 14161191059) (lf 14161191059)) (node (lf 141300197744817) (lf 963886875604074580) (lf 141300197744817) (lf 141300197744817)) (node (lf 122060556288154) (lf 972858889278717972) (lf 122060556288154) (lf 122060556288154)) (lf 3440925)) (node (node (lf 120956816408716) (lf 1035937872303685672) (lf 120956816408716) (lf 120956816408716)) (node (lf 8486430125394151096454) (lf 122058139672670) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13134604257418583777348) (lf 8191120065332397817882) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3490133)) (node (node (lf 102816082665643) (lf 116559775957036) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097415308) (lf 7969876220142187741192) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676941) (lf 8781559997477323096102) (lf 15906676941) (lf 15906676941)) (lf 1080949681804935196))))) (node (node (node (node (node (lf 286725) (lf 102263909990440) (lf 286725) (lf 286725)) (node (lf 837765199746654346) (lf 1008900881645305900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449747535) (lf 8781541966586139164680) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929871) (lf 7305703380186586021930) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 614411) (lf 1035940073810214988) (lf 614411) (lf 614411)) (node (lf 1515669) (lf 9150666030031676768320) (lf 1515669) (lf 1515669)) (node (lf 122610110881991) (lf 909828289194442764) (lf 122610110881991) (lf 122610110881991)) (node (lf 140754200477880) (lf 107759119499332) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1220629) (lf 94568469331996) (lf 1220629) (lf 1220629)) (node (lf 140750441922736) (lf 8486511196778003169364) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510321741) (lf 1071938082557460500) (lf 6510321741) (lf 6510321741)) (lf 3211559)) (node (node (lf 2214846487) (lf 1008918473160097832) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 6493884492663606050824) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 909811792493494298) (lf 1892455) (lf 1892455)) (lf 3277151))) (node (node (node (lf 1335431) (lf 864785695783780396) (lf 1335431) (lf 1335431)) (node (lf 130304007577741) (lf 864793390150582330) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553310987325458780586000) (lf 7305577262904345001996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913457) (lf 101166881767472) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552966797) (lf 1117010364392734806) (lf 112711552966797) (lf 112711552966797)) (node (lf 1581241) (lf 117661166649416) (lf 1581241) (lf 1581241)) (node (lf 53332287348821) (lf 828744804740546580) (lf 53332287348821) (lf 53332287348821)) (lf 17249018097)) (node (node (lf 963857191810515078) (lf 9150485866255372320796) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 123159664394326) (lf 1613893) (lf 1613893)) (node (lf 12913153249393488019486) (lf 7231916392896497319958) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178801)) (node (node (lf 6509830173) (lf 15033172008) (lf 6509830173) (lf 6509830173)) (node (lf 57730333810761) (lf 828744803935240200) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365720617126) (lf 104465953177632) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391851))) (node (node (node (lf 10000343173) (lf 12482723851) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 12483117114) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 6493947545257412608012) (lf 1728659) (lf 1728659)) (node (lf 1007735) (lf 107764488208452) (lf 1007735) (lf 1007735))) (node (node (lf 1433735) (lf 1080990363735162982) (lf 1433735) (lf 1433735)) (node (lf 4094124077) (lf 8412670172889455689804) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769417) (lf 1071938082556870676) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 32437539397651) (lf 1008892085552283676) (lf 32437539397651) (lf 32437539397651)) (node (lf 112713432342661) (lf 9150621013826612281444) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 882787997316579350) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195205)) (node (node (lf 1876141) (lf 102266124582956) (lf 1876141) (lf 1876141)) (node (lf 99740291179273090748661770) (lf 828753600028393480) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738601) (lf 108857020432416) (lf 66527500738601) (lf 66527500738601)) (lf 3408249))) (node (node (node (lf 1630343) (lf 954873081494143048) (lf 1630343) (lf 1630343)) (node (lf 91882494582086001678942224) (lf 9150539929242110165056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990910679573217428) (lf 6494001588452941152268) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023543) (lf 130854232637520) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 837755296490520604) (lf 5436219409) (lf 5436219409)) (node (lf 12819325087) (lf 9150611993433217990732) (lf 12819325087) (lf 12819325087)) (node (lf 1117012018962530504) (lf 101165002719252) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3227927)) (node (node (lf 51129237069837) (lf 1035922479140667432) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768226848774) (lf 76974068596748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504023779) (lf 999883785980084250) (lf 15504023779) (lf 15504023779)) (lf 3457357)) (node (node (lf 1333122667527872550) (lf 8412634126500250615852) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 100344827939107644646129676) (lf 891813890416492552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742797) (lf 909828290939273254) (lf 7315742797) (lf 7315742797)) (lf 837755301926486044)))) (node (node (node (node (lf 548875) (lf 125353654517800) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 8855464070661142249516) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 972852293282758664) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143666798638) (lf 972878685991010346) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1663115) (lf 1008922873824018516) (lf 1663115) (lf 1663115)) (node (lf 16577454265) (lf 8265060189303468556360) (lf 16577454265) (lf 16577454265)) (node (lf 119311441649815) (lf 101164465848332) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007723) (lf 909835981749305414) (lf 1007723) (lf 1007723))) (node (node (lf 14295408787) (lf 8855274910680699322396) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 123159530176596) (lf 5033730115) (lf 5033730115)) (node (lf 6241755165) (lf 693636812966674454) (lf 6241755165) (lf 6241755165)) (lf 3326247)) (node (node (lf 4228112411) (lf 1117004865827602472) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 630578719991365640) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 792724797103849504) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))) (node (node (node (lf 1597579) (lf 94565113888775) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 9150485882748046737466) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461164236816) (lf 8191020978444014092300) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992432) (lf 891809488611885104) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046286980775231620) (lf 1117015860944044039) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1531963) (lf 8855464086054305038408) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 6125012668180596998164) (lf 53332287348809) (lf 53332287348809)) (lf 17248952513)) (node (node (lf 2214780937) (lf 8412634117704157593628) (lf 2214780937) (lf 2214780937)) (node (lf 55531042086981) (lf 14362165334) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321431) (lf 792716004769005590) (lf 15101321431) (lf 15101321431)) (lf 3391803)) (node (node (lf 87046201075363972919820304) (lf 15301640232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 119310502125765) (lf 675614717875765256) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 12348686368) (lf 57731273498697) (lf 57731273498697)) (lf 3244399))) (node (node (node (lf 1155205) (lf 1026926277485690944) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 8486403099391829803072) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632852) (lf 7453178237092054122508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007699) (lf 1071964475802632260) (lf 1007699) (lf 1007699))) (node (node (lf 1695919) (lf 131950724382826) (lf 1695919) (lf 1695919)) (node (lf 4094009373) (lf 9150539935839179931724) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 7305658332095684329492) (lf 123709622509781) (lf 123709622509781)) (lf 3195149)) (node (node (lf 102814874558611) (lf 125354795368476) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 15301689444) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025212121) (lf 82470352060438) (lf 123710025212121) (lf 123710025212121)) (lf 3162439)) (node (node (lf 10846892702916925472774) (lf 8265006130714777223212) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 8781397851398063046664) (lf 13758980291) (lf 13758980291)) (node (lf 62129453998121) (lf 130849266335776) (lf 62129453998121) (lf 62129453998121)) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 1008916276754251848) (lf 40134926016521) (lf 40134926016521)) (node (lf 132503030849709) (lf 8412724209487914467392) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 7453232280287582666764) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 1071978769453793374) (lf 16712130791) (lf 16712130791))) (node (node (lf 96766755176584) (lf 1035913683047612444) (lf 96766755176584) (lf 96766755176584)) (node (lf 35738356162593) (lf 1080976068272013388) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967087259) (lf 855765298430066708) (lf 14967087259) (lf 14967087259)) (lf 3490073)) (node (node (lf 85837127663781805736280084) (lf 1008911876090232872) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007083520195) (lf 12349038624) (lf 127007083520195) (lf 127007083520195)) (node (lf 15504007331) (lf 828753601236353050) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 101164197412872) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 101166210678822) (lf 7584194605) (lf 7584194605)) (lf 918820095219302428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911853579) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865974057410572) (lf 126455380754476) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14966972619) (lf 5682263784414951669772) (lf 14966972619) (lf 14966972619)) (node (lf 131957436235982) (lf 8781541985277836836906) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81000833945388945089052676) (lf 1035944471856726100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819161239) (lf 7896161336625625464904) (lf 12819161239) (lf 12819161239)) (node (lf 135804653068487) (lf 8781505939988143390732) (lf 135804653068487) (lf 135804653068487)) (node (lf 893021) (lf 972886378143219782) (lf 893021) (lf 893021))) (node (node (lf 14295408773) (lf 8412580074508629049372) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 126458065109076) (lf 14161584323) (lf 14161584323)) (node (lf 1810589) (lf 82468741054486) (lf 1810589) (lf 1810589)) (lf 3244331)) (node (node (lf 6375858207) (lf 1026937269984591912) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 828743704423596040) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941383) (lf 855777391849848864) (lf 135805726941383) (lf 135805726941383)) (lf 3391845))) (node (node (node (lf 7158066364012550996100) (lf 11543085063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 8265096210403906191418) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 6272568601973985820684) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363505) (lf 96764003221552) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1187975) (lf 1035953267949748324) (lf 1187975) (lf 1187975)) (node (lf 94905178124558541550600218) (lf 9150620998433449492552) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 7969687075554907602964) (lf 5973401673) (lf 5973401673)) (lf 3195139)) (node (node (lf 5972959253) (lf 112160655638556) (lf 5972959253) (lf 5972959253)) (node (lf 112713432342723) (lf 125359358771296) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025162911) (lf 101165136740374) (lf 123710025162911) (lf 123710025162911)) (lf 3350935)) (node (node (lf 1400995) (lf 136347495776296) (lf 1400995) (lf 1400995)) (node (lf 118760746303684) (lf 693629116385280008) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129454243881) (lf 130854232637472) (lf 62129454243881) (lf 62129454243881)) (lf 3342703))) (node (node (node (lf 1613957) (lf 1116998270033264704) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 8412634137495366893632) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 101164465258508) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395718072385586) (lf 108864000032838) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 1117024658043895920) (lf 2214731789) (lf 2214731789)) (node (lf 11732417495893935505438) (lf 8412724216084984234060) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136904298930391) (lf 6494019607249497178132) (lf 136904298930391) (lf 136904298930391)) (lf 3326221)) (node (node (lf 10671579283) (lf 9150666010240467468316) (lf 10671579283) (lf 10671579283)) (node (lf 8412634141899923931268) (lf 15435907174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668572) (lf 765696601867157530) (lf 140752589668572) (lf 140752589668572)) (lf 3293511)) (node (node (lf 10847144907794593103878) (lf 9150449846254446313516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 765686710423339016) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 828755801064947750) (lf 59930564976683) (lf 59930564976683)) (lf 3391869))) (node (node (node (lf 79174032212100) (lf 1035937874786959432) (lf 79174032212100) (lf 79174032212100)) (node (lf 132503030833297) (lf 123158187999296) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 7453250294686092181516) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023655) (lf 104460584615998) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 7084324429206577840156) (lf 1812127763) (lf 1812127763)) (node (lf 1441187618913386528) (lf 131955086458956) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14161633435) (lf 882786897804951572) (lf 14161633435) (lf 14161633435)) (lf 3293467)) (node (node (lf 121506572230797) (lf 1116998268757737512) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023044291) (lf 101166881873968) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418583777378) (lf 6494019610548032061466) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3391829)) (node (node (lf 90067113590792198824411146) (lf 954857686116761644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 855758702970912776) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 7453376409769309945894) (lf 16175177957) (lf 16175177957)) (lf 1026906486007955484)))) (node (node (node (node (lf 1335429) (lf 1105960) (lf 1335429) (lf 1335429)) (node (lf 15906218155) (lf 9150666019036560490540) (lf 15906218155) (lf 15906218155)) (node (lf 16040845519) (lf 6493920523659648335884) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317645164718) (lf 855785096081817648) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479126669) (lf 14227767307) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682408102) (lf 116561655005256) (lf 135252682408102) (lf 135252682408102)) (node (lf 9076798002144061571222) (lf 972854492306014220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105581) (lf 1071975465952673872) (lf 2105581) (lf 2105581))) (node (node (lf 10256777031044682629126) (lf 9150449837458353291292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 15235342531) (lf 131955623329876) (lf 15235342531) (lf 15235342531)) (node (lf 14832804045) (lf 828753600967917590) (lf 14832804045) (lf 14832804045)) (lf 3391789)) (node (node (lf 12819095703) (lf 1117010363385823272) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 666607518621007880) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846534) (lf 891809487940616224) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539301))) (node (node (node (lf 1409392645) (lf 1026922978950807610) (lf 1409392645) (lf 1409392645)) (node (lf 7449468967) (lf 9150593969139103825978) (lf 7449468967) (lf 7449468967)) (node (lf 1761491) (lf 675616915288408076) (lf 1761491) (lf 1761491)) (node (lf 1153054011731837104) (lf 1071953475720249392) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302667) (lf 1117018060974129252) (lf 1302667) (lf 1302667)) (node (lf 12752216218) (lf 9150666034429723279432) (lf 12752216218) (lf 12752216218)) (node (lf 6510288981) (lf 101165002129428) (lf 6510288981) (lf 6510288981)) (lf 3449251)) (node (node (lf 1261056276323024904) (lf 116558702215196) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 125907840311491) (lf 9150666047623862812768) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1071957876451164182) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 15235113123) (lf 16643981352) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303624) (lf 891787497707929608) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642341) (lf 104458973855776) (lf 66528037642341) (lf 66528037642341)) (lf 3482023))) (node (node (node (lf 581639) (lf 918844280247222283) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237781) (lf 76971182915596) (lf 121510599237781) (lf 121510599237781)) (node (lf 16510632146) (lf 1071967774337515594) (lf 16510632146) (lf 16510632146))) (node (node (lf 3288473609) (lf 16644104312) (lf 3288473609) (lf 3288473609)) (node (lf 106115691405471) (lf 9150593979034708475980) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762026697) (lf 7969786154746709934100) (lf 136903762026697) (lf 136903762026697)) (lf 3260687)) (node (node (lf 1286173) (lf 864785690750451752) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1117024657037197418) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 882790193923620890) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 26940786663433) (lf 900814490588217388) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 7969786148149640167432) (lf 59928820162573) (lf 59928820162573)) (node (lf 109412288167125515646877738) (lf 7305703377987562766374) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506557))) (node (node (node (lf 1138699) (lf 1117002668079775816) (lf 1138699) (lf 1138699)) (node (lf 1080961229026328720) (lf 125357211287616) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511405016791359471638) (lf 7231916387398939181068) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988264583272) (lf 891820485338775620) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 141300197695665) (lf 8855401042256591503444) (lf 141300197695665) (lf 141300197695665)) (node (lf 120960373571738) (lf 81370840432660) (lf 120960373571738) (lf 120960373571738)) (lf 3490077)) (node (node (lf 990878240020267148) (lf 1080973869248479272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466154191170060422) (lf 122058139721822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676963) (lf 792718202181648410) (lf 15906676963) (lf 15906676963)) (lf 3359063)) (node (node (lf 102815948431523) (lf 8265105209906579554348) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 882780300735184904) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 91266445082662) (lf 15906676909) (lf 15906676909)) (lf 1116978478555529244))))))
set_option maxRecDepth 524288 in
private def p27166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6a3a0c7430e811c963a187248e271d0c38947018e861c023c8c7930f211e063c987808efb1e4c3be47698f261da237fc7930dfd1eae3df87aa8ecf1efc3b3479b8f7e1e6a3d2c7e30f491cde39b87b68f171cdc3c547758e6e1dd23a6c7370e991e263c487b48f471e243d147878f661e1a3a3c7d50e8d1a763f0869c8fbb1f7c34e47d78fae1a723edc7dd0d391ae63ed869c802f1ae400b4fa980ba3ea277fc08d1dfd3bf60468efc815f022405740ad811202b21e8c08f07a1077603281dc841702341054203811a080a102c08d0409081e04682069d73023475c4209811a08221bec06706f902ae04480aa81530224054412780c6049a03cc06100f10576045815c86ff019c1bf438180ce0e021bdc06706f53b6618d8ed89d8f012476347238f7e1c8a7e3c6ad0c853f163588eac9f87136433886848deb02140c782b30dea05227e0c6b11d5d33461438cd09ef71cd416c438380ce0e0a398c6e70e611bd637a81fa9ed714f4791c43f09fd1bd67b586f48e6b1e2439a470d9ef61c32384c23d031e0acc79182d90e121f0c39847638e6e1d8a7dfc03306b53ef61d9859e9f7706d40e54fb986e612827dbc24f0c411b7e030804900f102ce36f80b280ef011403080769e3f02e40628f1e9f6b012477747058e0a026203ec04b00f93ece31484289f6318144de4faf8e9e1b127d6c059010e1af47cb4fab86220f2a7d4c2371e453e9e3a8875d8faa1d727d2c08d0486034236cc05901661b643e986c500e6001c7c44fa384ee03427d0c0eb1f3f019412280d09f3b0e7c2134f9b807602627a2cf4501653e5e200805906223e5a7ccc0591f2f0e4c1b146dd8dba02ca7cac76b08513e4e38280949e7702341278f3a8dbb1b7436380728dc71b8c0594f9188c213aa1e5c5d907953e3e2a18ec29f1b097412f89789f171b640594f899e5607427c3c11508d51b5636a870c9f0b0bbc1354f838a8610b27a2cf4503a91cce3d987329e6b1b9c37946b7802e02cc79a86b69f0303e4144471b8f121c6a7bfc2490c413df603181a10916049a3a4c7c30e911d6639b87589ef71e2437b47058e0a02ca36dc6db01653cde15980b31e6e0522761c0b3085a3b0c36c4f79849218e27bbcf6105ed3dd6075827a83ef0acc0fb4f7383363dc612382e89edf02140fb4f6d8596096c17b472f8fb21cba7b5c7b30e313da615382a09ecf1dd439b86d69ecb1c6c36ac7890da93d8e075822304f53d3604480eb04463d327b0c7c90e751aee35d87749ebf0a9c1444f5d8cfe3d6e34e87c70fb21f5a388c7bf0e213d6611581ca9eaf02e40628f488d871b0c3be47c98f961f22370c6e101651dde3ec87769eab16b475b4f538f861c22363c7c30d8d183e314860e80ef03a403b4f4780b602cc7a3811e8e5b1f8c39646cf8faa1b3a3e0cf2104cd195e2bb86570f821e527a6c04f01511c563ea87149e8b3d143844f4380ba3d32382c6d90fa61b3235ec7590d7702cc35e86e28d6b1c1438686b50d761b143ab8f429ea31b740594f439e8601ca7a7c0b306c61b743a9c7c30ea53d360d981d09e970c4423d83689e93011c03b46e78f861b9a7a3c6e71e8b1f0c36e472b8d761caa7a1c00906c53d063d986f49e5f3cbc3824f3f84a20a8a79ec7d30e091bc63ea86f09e7706dc105474f8fa61d3a79cc0b31e6f1bc479ac7d50db53cce031806505453cc605c827a8dd31ba43d9870a9e5f1f4c36247c18fc61f02794c08d1e513cb635d870c8f4f1f643d34f2b8e1a02cc35d86e09e5309341034f27803a00c40e54f25876a01ea791c1b3039d3c8605987270fa61b6278fc04900ed01ee030807a9e3b0aa434347bd80ca09440da81dc8d831b043de4f1b819a0ba278cc3430a3e11920dec1bd0cbd1b0e36187ce9e2f14240d385489e17027c1fe46bf8f921afc39d82f08f1b068c78582e88a971a742a5878d0fad3c5633982a90d110aae33986ab05561a22789cedb006d3c461318a0e9e1f06dc02781ca9e1b10dc290811508cd3c2e067853c8f1b1f643c646818cc21a02784c5150d493c1e37e87798f961de2377c6c30ddd3c1602981ca9e0714740be477f8fc61dfa138c27904e20342780c031006615c277fc1bf049e0812132c69d0fb61afc3cc8576835709940d582f69dfb092c102478f8f921f2c3c74efb8b0a1a8c2324ef9803a00cc1aa4ef7836e0b0a77ac2bf05863bce04681b7049a0812778c49909260412777c06101da01da1cac39518120e44601468d8d521a321cacee918160e546004eed84ce3bae38287d30e4d3ba61d3838f18093b9e033837d0cea0dea772c7551dc71ecc3744ee18186032401b4edf8cc615f476ec69d0f321f2c3ed4edb8372197a76cc067082a0dea76bc6390c86092476ac41f01a13b4e32c865d093d3b46337868a9d9f018403b47838fa61e0a766c0f902313b2e28d83fc9d9318043524ec780c203b403c4ec58e9e3b0e3e9876a9d83092430f4ebf8d3a0bc43eb87d90e713af60e481c3006d3aee29186a49d7306ec1014eb78cc219fc2bb8eb58f8e1e5e3ec87969d67084c758c69d0e461efc3ee4eaf8c023ab628d86a4964704441444a298cc219ac25c8680923b247458584ab1645247625884bd15fd243e48e82c5059a243a48ec91d059228a2755c43b087a00da754c5ef04be18ca753c25f0bde084a33ec6610cf9) (q (ReplayFast.packedGroup 6 0x2240468c1d02c2314a881c5cd0cfd22262f48888a203023c045851321f943fe21984ad089d43f621c84fea1df17ec1154cb1811202340458c451aae05a46584d5d8456330606080b5050520662e385bf103122e645c85eb0bca233a45cc8b90bc622f2624cc4921de33040b28c58989331246ae4f23811e022c79150fb8d86113a87cc6710d1143de06080b504fd43d636087daa0a3414435c5073a0e61132879c6610cfa1f1c878c7970f5a19342bb4c49996a05a462450ef82c2058c61150ed82ca3182875c24b03760772874c24521c1439e02880ac837f06fc32f50e58cbe06fc16150e3810a08bc37050e1836a077286fc58f06cd43761e890db8a2a420a86cc08708161e4a86bc1e51bdd435611e81971ea1434e2a0852aa1a3066c15d815ca19f090c10250cd8486086410350cb806642947558118a19317142df8ab4a18f16cc2dc85ad155d431616582f2892f110424b831f0cbd430e1b68036a18315842bd50bf80ae3fa285ec3d707aa309285dc2cb04be3afa81fd03f0bb942e631790b78d821f3285acc2d02663052859c03b21630f5c04b4f65841e02547b28f6ea15f091c13d43c98d9a1d0c1e450ad8f221f72855c08d049a0342854c51702fd429e02b8036a14b15b4851c6770cbd4286208858906c5427e06780bd03ba007c03c509d8c5209aa84dc41b070141ee20a907aa1330b4484bc1ef0579089e113828581d602b213ec285017609f284ac2db0579424e29180a7030142462af8576a11f10cc253844e8caf157c32b508d8d561a92845c5190d49422628c9032a10f146423250858d4e1a1a841c43f09f5420607d815ca0ff119432e85849e3310e478c507d8872119283dc31b06f941e63cc87a8a0ef1a9c352435d8bee190a1a9c35300420d721f6c05107da41d618a8354a0e71df43ee50718d521a92837c5130872119a81ac5e5206941b60a982c2a0d71ddc3cb85750ca21132834c43908d5419e33c84a2a0cb19e415050638692418621b8468a0bf1ab42ad47ab8fb61eac2ef505d8cba161402b831706a9416e21b8466a0b31ac418250558a2e415282bc6ff0fb941560a984fa9df70d2477d50538f9e1a02828c779089d413e12682e88e8f0ccc3a3876ca09b1abc352504b835a15321f2c4230bda0f92824c11308d5411e2b58569006d40ee284903aa08b10e427c4fa384de3e8a7b0cf6105e5410e12f82149eb73d6c33e5041836e081281ec087010240f281ac087010a40d281fc7c90f5140f621183e4a077020c0409039859a06a40b850378f921a0281ac5610bbd40ce35886a4a06301743ab87531e5a3d4400681d0a05f021c2068792a05b145427f502b86260ebc1bd4faf86c63ebc0394c7d846a090463e47cb80b611ec3e58ee5023d0b5e11982ef05ad40a601e80df03ca0e94039473584660bbc370873505ad409e06c83d900820262812c0d920470f640208704a04314740c0501f808a02aa80ec539087e13e280dc19901fe057280cc60107f5156605e80bb0c3915562ac86a10aa9405e21f85110a5e13e27f0c31309323f8280ac0db00820f6c04c501382ba040c27c5011834614f2807c5910b2e197a806c5710cbd402e044817ea0131484352500780ee05e2802c5230159400e18f831d0cbd3cde04282391e6d3cbe79781d0a00314840be42ff85fe1a927ffc27f0d5e0c127fec4050f253fee031819f01a10a0612482810bf218dc3524ff9803a3b3a7fbc01b1d9d3fd611d8f509fe717e43524ff18a3e1a9216fc2df01a13b560d18ed49fdf134421b8f189fdb15142134feb861a0d827f4cf8306b13f9e285869c9fcb074400a83629fc70a6432f4ed584aa3b527f0c41b06f53f7e1ed80969fbb0a1c0bc4fdb8a3e119a7ecc0bb01720ba2114c2290d493f5e01a83569fa71e4c37186c50eb23f4a7eacedb03953f4e039800906c13bb6118858b0c4e3bb40e84f9588f6047a381c7931f2906be38181ae9fa30c4c1c14fcf8d8e01ca7e6c0491d9d3f2e2c68fc9861a0d8a7d6c7410d393eae12a8f9d883a03427cdc5eb0f593e6612a82e89f171dac2134f899dba15ea7c2c69d0e820bca7c1c319062e197a7a5c1910f253d260238ece8deb059437a4ee99dd2049a7a2cf531f513ba633c829e8deb03d437a470581021c12753c05d1f111f8e02e8f448fc310247d646b580be1ad237ac2390de91c2602e870883ef02140fb47df81c23e723ecc4051f051f5e1198f848797021c1e547d5810e3eaa3e9c4130a591f2e2058f4a8f87100c7cc47bf81023e6a3dbc3a91dd101ce02c80728bbf1a3c2ef45dd8d1e17722edc68f0bb515e633185788af7198c2bd4149810605220e7c05d039d0266040809883f302140fc414b8106052a1b2c05f06c90d8e02f8362812b020404a43c7810e0f1a1b0c05f06c10da602f836886cf017c1b341d380ba074a0ebc05d03ad074602e81d083ab01740ea411f80b6047a1e2c08707890f2604383c8812f020404b409b8102026a229c66508a511463328450889f199422741fb810a07ea33fc6610cfd0ad634882b485731a4415c42b78d220ada341c6610d051136332844c8f6b0b2c753457d8cc615f22bac6630ae915de33185768f67018c7a447998f961e623d6c7d90fad1c7e3ec871e8df71f6437d40178f86005a3d0c7c30f411e4e3e98f8a8eb71f4c3d647438fa6) (ReplayFast.packedGroup 6 0x450a847c505211d1efe06a87be906317d441851e58d22212275cc24b1d71478e1f7822123c6479405651e787a210e418a846aa3cb007c0108205019e0f428f1c0bb017a081401a83d0a3c3106c243902a8a8f108c2a351df8d8628a22a9c4db0aa547763e4867ea3b7134423251d9a2861e9c3dc862ea3af16c42f99090a3ab1e4c00783609f5f17ac2ba41d39f5e074a85bc633216e1a0a1b2c30d06c91ad67d786b4a2c306cc8b051d39cba39c42ec8e10a1db0cbc8604d659aca43b42f685eb15c543b66b28b4b0be22bba6b2c5e30bce1794572416982d243b46b251d18a32119a336c66d0cd62d728e0c5c12381473e33c867706fd172e2e085b50b962d1a8e6c39319f5472e55c86051579472633b85670b3d3a4e74985b30b9a25f2749c9810b6e2ada1cace930729471e0768282a35f0b0c10c8ef48f6f3a4c60587b7181d3a4e8d78e92a38b2f145d78129173d470e8e08ab10b9a25ea8e0c5cf0b9626b28dfc5ab0b8216fc55b50c79562431c556501f81d2407a8dec0471d9946ee0db81caa37310e427d51b781b6101c38251b58cbe3e0c8d9c56f006d46a6357863ea34f0c3c1ea83c49dfb06ec77e519584f617ec14151918a3a186635691aa8c2f185c0678618a31f09140ee4ec38466039c3158ec2a2b3014405450ad895a12cc25c8b0ca0a71b7c03d80bd200b00841bd4bbb8cd2157c8ac867e975302dc00c90050151169e03180610b4e2ea48c88baa97532ea42d3806307262eea2d3d0530b4e42b40958061178142b609485a6a0a7169c0948ba90726463a35fc6bf0d053146856854c82d305a40b08c508eb71d6c3084e7f8bfa3aea73dc25f05960bda67dccfb073e0e9474a4cfb9cf60eac73f4ba9975233ec0338dc90756371a67dcba9026a169a3c0c51507f111f6335847d0f02414a04ac6cf0129035e0b480d7012d2ea603080670b4e018c5d48129177d30062c2865d08d52e6e1ce8c0097330e448d346bb8f9a1a0a2d3d195050e2e6435d85a700c22e6a35dcb9900c20e4c1c88b9e88571aec2154b9980ce01848d48cf917320eac67d51a9850e465603091a9232a46cc5f45195a3520e4c8ca51a980ce3944030806723522f9a8d9c3991cc93a5e33586809cfb3a5c73e83ad1cfd3a5e1d183a51d2d46c61c68399072e3a2a8d7c39707260e6474e51ad83663a9a7a1c2371e8546ae2fd86a4a353019c1c983ab1cad3a4e74983a907563a5a749ce93075a3a528d3c38b17f546962b085e50aed468e32e8659094146861c68e868b4f0e6467f45a38b4e19642d1519f830e30528cec601014e0ff27d3cfa707893e1e2908f86a3370c441e251998a261a925d9d199170a05945d9519982d205845c151978bf20f428cac06700c22f9c1c88beea32714142a44faf802a001c7d7519180ce018c0308baf07222ea28c7c06700c22f141c88bbea31b17dc2c2518b8be615f28c4c2750611460e03180612305228e33988a2a30f17fc35251238ce2228e1569122911f10cc226486f84c60bda435c86b230e223a435c86f11461324435486f896612dc437518780ce018c21b84a0911f223c26184bf10dd223e44784c910c546165f58131174d460e8c19185172e018c0308129174d4616031918300c22ef28c1d183025e04d46535183997e04ac68a518183ae1ba408f4db3825e36ca8bfc2a900ca018c33982a2a2fb145c0a9817a97770e646a74bb9977207845dd4d8f83c607946c7517b8a2e1a928bcc06500c2331465c81e3172145de6708b9503c6332a69ac06700c6018469a8be7025e36aa8bac1c704fd45ce2b385a485af062416b517184623a9a35ac6b503a145be15f820aa2db06642478126a2d70c341c48360a2b7109c7e7cfcf0edd0116022915a9e4b012c792475f8e921d7a8b4cee106f93d9620e837c9b2736940ef8d928def02f405d8620800b0acc10786f7029200140088f648def1bdc7a0871b0da607dc00380949ecb08bc7b25167831a03dc08f51658882458e191865ea2c308dc0eb464180aa0d5c1ad8461077d18f631e869f0c81457e0ba9080a2bb14541e6901ca2b703a403c4f619ec21a0a449c89302121fda8acc7c70f2e15d28abc6690cf9455621b91538cf2197a8a8c04700f5453e2b08574a29b14742ab514b82fa05ec02680aca293159c2c251478ed21e7283ac58500ae41d28a2c6790939450e30285650bb5450630080a7045544fe19d834d006d3efe00e8fbea27b17cc165825b042d44ee02880aea27319c48915137978e378c1c68de4a26b1e643dd5133919216dc40d51318b86071c460512f8cde448a797cf2f00e544b67088c8f041e389a87fc50d021243fa895c4d921f144a6047808b0a2e13f261dd129187e0f5461d512987ae0f646a151278cde1a1a892c08f011217f41fc51238d561a1a890d0ad0a91445e28d9116a23f0b44182511d8efa113288dc5f70d49446629183f8911317d444451178bf24412418c5e7106144562e38eb6a227136c23250ef8112023413a90eea2231a8c11550018112022c800510f8112022c7814fb98cea3ee2886c519099e416a885c40d0c221e243704ff7816a3fda81bd0370d71335e044808d18e2059466b5109818602fc047808b1e4614f427e51078d4a17dc0e55105811e02241fc4cbb8ac215da658c1f118a702346588c5302c6059465d4c539962))) (q (q (ReplayFast.packedGroup 6 0x4c5693e82c30cf206fa989c6af04e20c22988c6750cbe46ce2b691b2a61f17e41a183f2a61b4a0401b530b82a60afa984c11520dd4c1e2e389a6a60b16fc35d530380ae0d5c01a81caa60319d48da52ff8b8e1aea88ac5610bca445235dc6bb0aed27c625884bd13e126862e389a0a0b7134482d52fd80ae3f5297dc373076d4be62fc83fca4731c7c39c50ed865e48e487652f78882429297ac5f30bca286a979cf67084d1b363a186cc8d771e6c35d4cbb99761a0a3ccc6630d1e1e624fbc5f30bca27da65dc7c70f2e32ea978c1ad178604ac68c5219a43243b28b1c68f22c54bbe05987870a4d4bb61548ed0a5634ac45a052eb89a6416a974c6a725cf19cc78e52e5822a0a22971c11525714b7e13192dea5c3136434552df8b8618ba96ec2cb2545283e0958d2c941b28342f185e90bca283a96dc5610bb94396872927ca5b3145c0a9905509fe4a1c2574edd8d1e3b748a752d78e4a1e7a7cec0671f39279e7c18356925b24b44f352d5a0060e0a914c66324514b4e90c857ca5a3041c252844e952f13242598a96a59f02f429e52cd82a63bd284bc25b0d3a3afc39282d1212e084a965c4411d794b26332924ca58f098c4e452c58e723db2961c2cb0f59493616581ad249a1a72960c25d0c5d4afe220865ea57b041c7af52bb8b9a097485b52b985520a2295bc1ad22414ad652982cb13c518c62118630a567097c3174add8a162b72958c60516754abe34f8308a55b1a3c5b152ab882e0f42954c68f0f594a962b392a4a54f0dcc1df50cf836e433a952c37324654a8e0d682f6a543007c01a8354a40f192c8394a998ace428a546ca8d0a0e2a6281fd03f0cfd47ae58784c7153d2a862658b0e8983096c17844b5879a0fca257c4170a7912a625491eb240e12ba254c4b5098212a225acafb161a12d454c44c189561304550529f86f6168a254caa909522c92257cb01095e2a7294ec5650c0a177281bc661206d4a6e045808d05814a6625c84cd1541402e045900aa52f077c8b85295819e02f413f4eff857a3bfc32f5293869e0c541e84bbb9776179c2f489ee977728742fa8af293d72eec2f485e3144127a64f485e70bd2178c4f55291a522179c2f489eca523286c2fa8af0a51f15ac2b39168a51b10dc2698464a51716942d09289883a0dea943c1a3057d48562fe9214a48f1eb439c82f697772d842f78a1c942b2eec50a4a19a12a0b6c92349e993d22bbc2fa8a1896971424283893093d317b42f789e8941b2d2c2f785eb14192d2e5a585f314314a160d3816ea3df14248f7494d929a17cc4815283848a18ea940c6770ade197a93fcefd057916a632e865b0b5149f616182bf24f7093410245a983b216a27adc6611eb549e6193846aa4ef3ad433e52758a2610e4232906f062a01541ab4a7594ea142448f52738bee4522938c669167549be3348aeca4db19d432f526b8bca17a447f52538bca494a934c2e505792b5e56b85070a1224ba933c50f11d92b5e56b850f1289499633b91b4a4c7498c570850f1295498e2838509126d498659b850715d1497e289843924bb015c029846aa4b7096c75f51a98bf646a292cc639232a18f292bc5f30f59447688e879c9e17148c785525580ae0d62835c32f20d5459633c9164a4a717a44e85239a4721e72928c50b0fb53d562af86691ea93de67bc86429eff3dfc321524f8cee0a8a926c7411ed9492e21f9144a0e71994839524981d618f2923cefd053d491633a83730939490e0d28f6ca483013c05751638bce19943ccc7990d712b8e1909162925b179449647998f3243b2562c2db057d279e4f385f30be227a24f3ca0d0bea2b8a496c5e90bce279a495c92d158a24ac2838938958b14242878ac4925b142c282850d125948fe49e850f159d48f60d48f84a477179c2f28ae6a4731df42294a6d8cd629b291bc3230ae148d6223815b09f548ce33a859ea4630c6c20a83d0a45f0edc02583bea45b17943d6522b85ce0af2914c68f0ac2179413252278ba216e44d45225821a00da911c1a7122d412628f8351209122062d38880a443066c174521f828605f290ec441006d3dde7bb8680a437135c338849ca4331df43ce521786460c542c25215868a4522909c5bf0c5d484620c861ca41f1eb4906c7c70d05482e3d387b90c59482602f8704a40f12c42638a968f6f110c32f4395872a1eda902c4430246419a901c0e70e0548062f28a6ea3ff1ab42ab478f8f1e1a0a8fec605162d47ee1a383fca3f30d141dd51a984ea46a23d5c68f0f5547de2f18b50a3eb1f1c33e51f3849e18f28f8c5a70fd53c1e783816e90c7169c4314d038cc6340a8f7c1a902dd06ee0dd824b041547b60d48a86a3d712ec25e84a71549340e34785e523d533f66618cfd0a86340a8f5c5610f5546c65af85eb1699456e127861ca1bb03848ad40058466001279bc18f1e6d364e20c90dc977716b45dd4d8f9b1e364a84ec0e72139435602e90d4a1a7101486947cb832a1f2a776c1e11dd91f8607087e0a1db1794876486b894a21aa5ccc399173139f68d88e7ca3d306440a550df8822437a864c5ad21913f7e06d8fdea07b17b481e41f7847207da3ecc0e50fb11f5e07187d68fab10243ea47d3832e1f4a889c5192225469e20091a681af00fc06b519d8a4646728c4c6af231143062f290c0a2db03fc8b651438bc6) (ReplayFast.packedGroup 6 0x420a885c517268941f6289907ca19700d48654735810e442a1fbc1890e690fd61fb86a307e9495e0248f12a1e3198c92b42738cc643c2136c27304da03429ddc0551df204629dcc7970af94ede1318ebe9eff3dfc31c53b5a76a2d7c2f68af0a76b178c2f38af4a76733945f5812b1a714ec605e861ca75f022c044817c9cfb022404783fa895339f45fe84a9181d4eb609184a11eb6127a9d5c12305454ea6205919aa74f0a3c32f53a58c2648ca06cc56906821612002c0d90009407628b901ca74704d40948ba490e3132c2668870a743166432f539f83460ba280ed34d09fe40740ce80d0951b2a34282850b151d4e5633b85a4813f071c04f51b7808246da95fc679257d32a60c0817d02164e5204fc09f0bee4c8425d8ca8a73b0a5432f539b83e2084a841c52f210532a62fb93211951291e348868f148d32a6654809f8a2e045404f8180a73310f475e5075868210ec2354ca9995241d45458b21168626fc332850514462d0c9568b630bd249323dbc6750f6d4e560458036961b022c04682c295bf2b7c5868507159d2b7e282850b15bd41d604f9075259a2f0c9cc828709d639a47078e251916083c9ca5399813e145c0c0535ba6b62c3c2858ae09753023c5d45397829e042c0bf539592d617444f153918a0a266a9c7c5050a9941d628b8ca9013e17dc7ef938f20ea3cc41fc905d1fbe4e442b4934d22a614f29c8d393271e4e429c9c0b5018209ea83ac5f720ea4e4c2b4833f0b094e4e0479391a71a3af29c7c0b7018e09ea9c6c10b02a205fa83ac3d10ad241d29c5c5d10b7226d29a2c15126894e2621f91529fbf033c7ef53878486080a9c2c04b00f54e0e1438e68a7030664093537784b607b2798c0cb1e614dbe1659361858a271a857cfd9215d3f7e05e827a9a3301047ef4ca98d5e17dc8bd4bc3836e08225d6c1f11d652ea618a8036973b2eb46618b9d025e32a204fc09f038e013c35785f70d4a02242918ba9015a02e405e82a726252eb65e18bad026a34625e1c12902562f0a414c24d0415027e2fb809f1052148408a846b08da10dc99084e8a6030a8c14f819f024d4b2e8a992b5a3d64b2a260c2cb098120a62fb932110513ba612881dc895f12bc27f482989763ba40e3809f24e6145c044882926dd4a4e12a86209eb7106c1be48299052169c7ad4a97952e288a907c0cf05d1439e330920e9dd3027c2fb85690b09300e1e783f295473ba414e49dd8bd226e2254c38b1805043628b844702a204341f6d2ab09fd043628b934d09f60f440a88ee0813f17dc04f86ad038e4ad204fc0510112027c10689dd021a220404484a907da3af42238a9887db0fb404f820d09520144044802900660c4c19f83172392439c30980b9260214f49a6486b858e0b2c516409f80a202244ee81c7013e04361a7834121ce02dc0e1810c850321ac75e409f93ba071c254856700a201149b08355013e4a4c2918f630502033c1228aa2a52727740e3882909520224022856726c23af431e861323d60dec949536186264a4e1ca89e295474724551837a93bb12a4028808909d614841a7834108c211540e390e7016e02f4075929302f627740a8803693bb00c4980936126ed12a62fb89dd041a12a435692b58c863de47ba486b82160a22254c9dd041a02240288581270213ac02292b501d609ec05680cf067e0df41ca8f5b10d612a295ac9dd041a01449c084eb008a18f437b80ad067e3d941ca84bb1eb521ae8f5867910d63af27adc20d153e4ad455e8ab913062aac56185050d1e17a433485bb1eb54e061a790e701d64dfe37b863ca6fb17d410b537b957216ec4c153798f4a177294cc4cb25314dde21c934ca6eb0a8c9b8c1010cbd2a5e5b181f1149127760288045011217dc0e3937101d602b413d8523069e0cfc06380cb019e0df499085811d7a042c8f584eb02f614f41ca80ff13ba2a5c4e4537387220eac5f353718bee071c32186a10c7a014404488290dee02b419f936f9d7a042c9b6c15102f54dae0858036a69301940639348a6d31244242865ea6c310e49b053678c4218f29b2c25303b94d8e70d8e79056636329b0c51709fe053429e935f883e18f29aec15109fd4d6e282850715a14d665f792f19c4e077c6f751eb8cf21eda67ecdb517de04bc69e410d8a423aac01b810d08cd12ee25d84c523d512ee5618b2109762d0a54bca9725e233f254bc4bf152d4d5e0539118a6ab145c0a684fea6a704948335351858a0ae2838c51d20e14d3e07e865e97b74cfc6ee81e317b53a4e2919018956b3a4c4bf8ab50b762afa9a6c51709f14d2e46f881f0b76232a9a4c063018a0ba414e5347813a05f29a2c44709f54d0e33f93418cd619a4596533f83c207945e342df85ba0b7a99ec51d20654ce626289fc95fb13342628a9e954719d42d04a9ba67a4ce2261ca9b098612b45514a9b95fa12dc54d533ba6764cf626184ad154d4cee54f84b716054ce658084b715394cde1df922f1d9d2cce3358b329053169c414533582a613fa999c31306fd4cc62d78b58a65f17142e385bf12fd4cb62f2850b0f314cae26a92faa65319dc2d053278d1e2c6a4bac5c712e92a4e1978a92a64b135482f53238a3a156a973c6a925cd4c86356851d0d494c7e1568304a63b1b3c04d531b8eba1db298cc51d0d5213842ad4a93865a2a4a98bc52108cd)) (q (ReplayFast.packedGroup 6 0x148c44d87991115051606080bf1eb1005e92c8801103623440fc81e503c6030401682c9002e07740a291c90c0607cc0fa86b105f220d42f481f127361c7439687a50bba194c153911f05690be606180c121de18720fac1c7018202d4046808b04f620d40f88e031aee0a1c66b41f39002206c46880c1016a023445881f310ae06a40e3827b106a07c46ca41f38a120b2446881f3028e178c2f488d921de20d20f9c6652202226a0a3c6030d2223440a388d90b9e21fc3ed92150d8218c444541478d2243bc5d68834828b206c46881f903ca01a446086630b92170c2f2887f11b25034458811d2852215a08ec50905921a440d49246802f20040fc8459023a051400b8089011a022c6b68c6502ca0a1c6644145811e02240458c6f1ae60594668411d8112022c6368d7102ca0a1c66740178bae07e422c808901160e6400b8c6718862da41598c6b05f2440442b889b0a1a504a00bc311081207d40f881f300b202fc03f802b0116035401d8145028e1c1404c86d10ea6005c7ca811d08de049c684414781160f5c6ba4145828a051c35b445980b2023c044807f011a022c6f38c691ade37946eb80d5007605140a38409062207cc0fa86b683f3030c060808d005a22dc22c81dd03f22c3497488d1119221140e3883503e218845e841f988b218dc45b91330ce607e43548f1c83f33fdc33988a30186030430d81f9224a1c863508f1c83f300b406081dd03f220444638851115a221c131842317b907e60fc8721179d07e60468bd1011e32e4044858b0b1207e25e8cbd10b1616246ec4bd19c2e16346ed47218b1a301a31bc4590c6e4ba44714637818202d414188a32265116645b80c1016a47245e89175116e47245e88257018202d404585f724e618dc193943104f6228c56282a711a220d442282890bd24e6c08387210d4a2a643bc850308b210c4228889a97a33fdca1781c7011a4ba458688d11036211441a81f117a2096c42b82a717a550ce0e3827aa863071c45b5133a266236292ccb0d10893d6658682e891bb030405a9258916f3d6446e88b711924ba446385c31021237646285b10b56206c339908511b950be06180c10c393e9e188840907160f647d38362a85b11841ac4f599eb2238aa15c75306c53d6633780c1016a022400d808d005a228c15486870d3e1a9c1418f58a853006c8778fbaa84f1a7c11548339066233c0f88842a81b00bc00d9117077e50341dd54258bfa161283bc5fb20ed508e34785e70a1e1eb2a10c033088a40b4652cca509f1507e93b914ea83b506c0ff82bca83700dc0ad82bea0330cf41e79018a8330b3c28487aca82f1a8c31c5415865e453a909c5eb24254b5e2f9821725ae15ea8a3cfb506113ad675a857887d317c41f491470af9152e292854a9dbb179476e463b89962c1a1c4c6150c75010e02183889e43039c79053cf8cee0a9290bd21707a140fe2b286050b6640fa77fc4f31dfd450e30293cf2285504e34882c51d7d50462438ed8a81f4d3c01b539b858e4e6a943c1ff05853f5e00f8fd69bf7013405742f185960bc26fcd1eb006d377e0ce928683f337e46fd8ddf03f231b2a06c35b09b60d5a68dc18d030a064468d475f861e0f1c3af8332a817107c9ff540981f603f427d54078a4211aa8edc43723b5501606a80729bfb062407286e29bef093c1054cc38cca14343d64cb9997237dc2c48dfc997316342c58e90995f32bc60d4cb7985a32dc0b18cc2995f32bc0b18cb896b350145ac89ad137616ac4d95405a80a501c4d585b31351501e2d685bf136150162dd85c70b9a2d125accb5916a216dc5a34b598b62170c5ac54038b922d42a00c28706114ffe12a861ca30b461409d812f1a714ff628c855aa7f700bc1ab4203837e080a9fcc31108120d8a9d1c01d27f132960ce815c972b32949d18b94988b02140418c449e4308d4790909ca7f300cc1ab45ff8bfe16129fbc0bb1d9d4fd6076824505054e0607f9380a7e7105418d8382a7e33eec9f7c2a700a60a229f6d03106c64fae00780151d4d4fa61ee8216a7cf4f9c53b81a712414f9e0d681a512953fb61c78feca7cb0c5495553e3898a143481b46c38d863a5a9f0c40108514f7e2849120a5c319c497053dd8a321ab42a953db8a1a04242295085855242129ecc5bf0bd643ce33190f30c92191c13253d78cba13ec27f832325554f5628b9076a7a727ec25f8a08a7a3132c26289f2a79f0f5431653cd8a3e0ff29e5c2e3060146a630191a88943110c250520ba416176a9e4c05717514bc60348bdb25e14b5603182bf01fe00da7d9c58f0b16395a3b0cb4d0be22bc238dc5f90c0209f21e4c0e71f6507e62ec8235081a0f5c1e4820f0012001c1e381f90e361d821e4c3d7041e1764073840d0792026236ec0590db90a4e14992d4a2d7100c23a916a9f2b10241888360889706547ca4389861a0e242258330994b04d40978ca4a373144c8dc4db381be01ca69dc5070f592fb669d8db317d922a633c88a88a8f141c2a353c7869246329e2c12b02522f12688c6590545328e032806300c22e8c6888135050e328a87dd0fb0cf94f0e33b8f32a7830d248a453bf837e45ba9dec59b26c947be16691eea13b08d484e538d8a2e4e32749c0a71d254cd628b9334a5b7179496d530f8a3e4c3a9a2c6b12299453e2f2914ea07b141c81e50838a22) (ReplayFast.packedGroup 6 0x307a582c58d186125be03080ed01a123e60c482330f2523b604282391ea123666108291183523267c190a6918f039c1c3876f100a18ac61848c19efa30b245ec1a1024d22de30f8c32916302ec05e861e915b0e1c612804b070a01ea44dc0e100e5225e073862b085922561488c2091230a2c610488b86220c3c6138c25076201f2444c0852359221e1348c2a8f83038c0c582068c1b100c615460b81ce30aa101c203183a3d0c38787370c1a176414cc4f51851080e20d81a300c2093485582bb09e630640c38c15203613bc14c8857040507562c581e11e861c3c39b860b0bb20754614460b8c4e162c118860a840f189c2c581e10f820214041800d183a305c77682bb049a083410347c18462017475387c1036206cc106927b183907560f0888703aa308a443c197031e13b661784f5182d07566158267184e162c0588231110e305c0c68191182a30bc24c84f109da4fcc85181d50e1e4f5c3ba83d30791221e27a8c2f032a3054442c28d18411d6e615858704621ebc36c8403080e10146138c33185e30640978c15034212643ad8ed88f5f000c0068f2e8f43021c20086d88eb70dcc2c881270202428a134cc3104cf08d431480e70806017c1c8875b04ce42740f08c2118360a2c60c8c23031209a4850830b001e0c4476187031852150c1e992ab185d09a63ad8267213a308460c81e118360a2c61181890c52039c11a8269041a100c02f87531ea2021477e8c1c84cf099c0f08c2118360a2c60c82ef1845099e2c48391046a18a4201826706c61d5c2e9c7890c21099e31482350b12100c13387af0c21099e1868c25002a0024314823501ce1d6c133820d0b120e443638f530f4201cc0e885d31702306c2b9804b1f751d6e2c482350c52100c3ad87268f630904203837b06fa11bc24c848f0b0e30bc61681970c22434c3c387b090ef18946154857813a0602429c28910a3014c08c484f8be617c44f74845898a132c582448d891a120c32f48439b622ef40998d14907f04cc09c813b194120f69e893d2907719e424f48358a460fca419c0e11f9e20123afc3d50ebd20b618690a0904f0dc49d24813883a4ef42cd803507050e3e2018545071e10b2408c02106f9203602b835a900f0f5440285d90eda1d741e3480587aa4f82400cbdb26b11ff66c78bb917891fee3fd81ad034e23a23fdc96f034a23b23fcd10901a1186e8bb861b173e077c66a461b8c3607845c947f583ba0a923f8ca53059a0b14485416b82d644f23f6c2cb059a23e23f4c393070e2ffa3f3c0ed00f918de43b8637110d1f9639182148e431a3c46a471d8112022c85446b788461532011c4330956113a00bc0230d6e071c3f282af0e3a1c8400b47e58e3a005c58688430b9a201a390c7210b9a022404581790fca201465888128f3317f440846b78e3a1ada390c089011605e43fe883318a51c76044808b0e3a008c0bc471d80461fd458691e50e421f9c3cc87e9002e2c340118f5f0e3a440433080b50112006c04581a50fda1fc4767880d1766171c2e885bb03ca2254433889705ee071c90a88008fe3008c88080b50112006c0458cbf195a0acc767880d18922e440f1828b195d1fb601180c1017e02240458109195a0acc1748c488fd3005c58680231ebe440406080b5003620f408481a51d9e201c5c885c703ca20fca198cbc8f33005c0118721161a44043fa87988fcf005c0118721161a44043fa8c530f331f9c3f882c5098a44043f887e5161a479400b85c70ba216ec3fc87ed0ff617dc0e38a992292485421883270f3241ca390cf5f0fd2314c586883b0e42071c42981f1104d1c86586883b0e4220b40f88852906300b40e54721802e43bc390482d802e20b42e3880490371ab4845471d961a0b3416782c910761c74412416982d232da3fac0890116440401181790fea14342878509110a445c44847f58fe2142c28287ef222e1fd240cc4db20bd204628f834f1cf9203e1a491da9013136c8e848018e721eb43ccc889106227ba390c84f0b8e202235bc6b7002d1c7600b90ef038e1ade35b880f0b9a22f235bc819002d008e8808023011200bc015801b005a046428b8ca8802f005c4714637811e02241a283f48baf17e431c4017803600ac00b80c3005e175c1c1802d22d218c615492e08bbb1a849d745d78bae1774061802f002e0dec33782a9028a0a842478ed08c37078c0f28cca8bbb0ab489745d78cde1c8497680890056137c011802f003600b465481192571116628886a485f3180475d42b5a73607c49bc871c83f317bc85d41f59b4e04bc6994147873233ea00bc1f9002e228c0a381f38ce6030405a8089011a42141548283284e1a1a0a3c8230ce6228c06180c1016a006c016827b210a0aa497881cb03ba18748e44017a4b207cc40d801721de44c446c4017805a03040fa81dd03f2206c46881f3002e443c45881e50036023441a85e903e20b1c1538f5f1f762dd408a91c9113614140a341f583f2206c0f188d103e602340fa90ef106a07c41538dd683eb206c89988d90cee170c8b988c083e7215c00b881b11a207e40f281e300b2030405a808f011201fc046802d01160514160884503e609ec41a81f11baa38247038c711c0a07741cc84090622035416a82d30b0e3d3a0f9c857108a0b1446880890116071c7ee88c10bca0a249d781150a06)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc638c8887184d0b5e6ca8c170e32309c0fb8c1501e20abc15d8c2308961cc416b43698c1607dc60a81950e32309c23d822d03be2c141b44da782b6082a1b4d03127d60da26cac14303ee364e22381049aeb164c22390a2996f19740824c65820632f238cc1f7182a007438c87b1170122566158405185d1ec65c9807a8e3307dc632400783be32dc00381ce8e1b078c3d787e283ef08b4078803301fe305c04181f71b2a1c64619824904aa093c1298c1f1846307460d860b0566017438687b1184e22546178d75185247a42058f388f6307dc38c8c3304a6306c3d8824f183a06cc116801d0176092460f8c49160a0742624c1df18911ec60fb8719186603fc60b82551846093c60e82b31b2a03c46d387068e1b07dc38c8c3304a6306c1278c1d0366092460f8255184603fc60b822d0b0e30c40f08d930e1a074238cc1f70f62307c1218245183a306c6d987070e32161c7a18fb5199e2e0238cc1f70f62307c1228c1b00ba365407f8c17010608b46d987191ae61b6a6d9c0ff182e07dc3d88c1f048e308c1218c1d056636540788da78de2052a3d8c8d90f62078461847b1975a01743058d9501fe305c041822d0dc21cac6d38c2318321ec43eb4da78c16081c6184d9581fe365460b40df81be30c26cac185183132fe6c78c3083ef22140fb8f4101fe305c1688031197e364e0c780f10566052a6c7c18303c2078c60f896f170135de1e8851509f535d66c98382912b12641c141f783ee35cc07f8c17031e225460d805d0106040411680b31aea30bc61584030802309c6148499201e4fca6bac405185507de0fb8d7399aa30aa65fd16f183907de61981f701fe305c041822d031e225460d805d0e321b847968cbf1ae3162c6184cbf85a2225460d80ff006245bc8b08c1c8e3303fc2098411081a30bc6138c291de24fca0fbc67701fe305c0c782d1112a306c080801d0062197c2b3916f183a06cc159871903ee08340e5471981e21c647a0814a997b16542ce865e845b32fc1168c33048232f26b6c11f1dca3e52699c393115a2e02116c22d197e00c42238cd183ba332e2c993a0997f306c11b8c1d045a00c41058237183a08c460f823d18460aec8d74bb3832a065c60a8885910a308a39bc183024d1c3e0c58bb28c23162c11f81e303a21c3c39b86109973061c60c45a98b524a0265bc1df1b6532c66138cb10b1230c2658cc27061a100c1c283630ea61dbc3ec8625186131c66128c27061a100c02f808f070a33540c1841718e230cc60c83bb00c203b44b78f9f1f4a091c60d8c1d1846163c0c4942b11d931c620b8183049225bc1dd4c6b82024e725e9c89718612dd620e8183049225bc00b8c30916f43a460d46d9830608b411a896f183d187e0f08b68830731c40c18c2b075630c20c1cc2b03061014617861f197e2e0230fcc2b030610046148405185e187c61386d9185a0ecca0846d99856060c2028c2f0342334460a41839832060c5c086d91846067c60a861f184e02e40988c2d07661b7a36cc8b703062e0460c861f184e033405c86d9182a31ac1d9848f196d1b666588c1b1856335411e861f184e2f4c2378cb916e9060e60c81830106305c0cc8cc8830730ac66a88b71962306c0c18c3103c61b6411e8ccb184534263ba842699ab039460c48b78b0e32c460d80cd019630c42c586211865187e6588c1b19aa30540cf8c23047a30ac60c80e5116e2e041c984031a12163c30f8c329a131ad4667c1e31861187e6158cd5182a30640728199182e020c0c18cb1183601740cf8c23047a068461788b717020e4c5d98623019a032c2c3861e916f22dc6674cfb870e3faa45bcc2b0806335460a8199182e020c0c18cb11836017460c80e5033e308c11e8f510ea6068461780cd01960e145d9862319ae30b4238836721be161c45b4cd59856100c6588c1b00ba060c6688c2d1832039466a847b185e068c0ce8c23182e08f40418f510ea604bc5c08ccf19af0e141da8c311f96309266acc2b183203942018cb1183601740c180b9025e2e0466a8c230336305c0418cd719f63d443a98367070a1b7a67dccd71856306466a8c23034630bc2a1840301ca32c460d80cd047e08dc1188c33183a307c67d838506ce1d4c3b7842d0c46456a67dcc19025e3b1c5c04cd799622c1460d4cd59856306420180e51962306c11e8b0517a533460988c18999f02e436f4ccb833e3192664c12f182906fe0df820a997f0684632cc65182932f64488c229973033405c83b3196f401403c4cb19962225460a4cb19e3e32be6328b8098d731ac638cf1f170131b63118ec098d730b409d8c1898cf14642354c65825e3062629c47b06cd1ec63148c2a83ab003c60e83690b0e43aa06fc067002e03448558251048e307460d8c1f010a06cc3d880df22e207541d58c2a8c2308fc1ff861098933b3c5c04383883a0e0a0e9c39903c616340e94c43882e30ba1e3c401061e0f1a603c62b10092f761c283a506fa0c4c61247b1802e16342c58c271f5630ca2e9cc330c52101c0738587045a033c23783730f62305402d819317a6306c1258c1d0ba6438a5e9c19300b6002c7a88f471ea600440eb400b801600348c047b186ee1ec2374c1d70dd2459a5e8c62924052f3e3158c2a977312646174bb3880a3e3a5d6c40718552e4e60c83b316eb04c46164b699d8e) (ReplayFast.packedGroup 6 0x30cc618801700c2002c0768c1f1856100c1c883cb1836166402481b5006e332c464830b064230941b18c290ea6231a1e5c1b1184e30c46158391080603b460f80d3017a02ec1018587002e30646c7823108561cda101c1b1184e30c400b8c190406306c2c683cb017602f406980ed1b1e307c61587370462100c1c8842b8dce467c9f643cb8362309c61882031836163403e8c33002e30640308183079609a460f82490e6230ac0688c2908060e4420f8311185e0d8c76287d884d3306c0d88c31002e01840c181e1085603441348c2a885730c40f081b1184e163403e8c331832093c12a8c1d18463d0c77587d6879706c46138c310406306c2c68267179e307a133c1b1184e01f46198c31002e3064030818304921cc461580d1185233542018391083e0c4461783630a861d4c3b78427217a012c767420380fa30cc12990e08363080c618807d18662dd460f81b1185618ac05d804921c2306c0f082670ee61cac3ad87b11829099e1018c3100fa30cc5ba8c1f185618ac305841d1832099c1be8383070a2e4c3ec838f97723052133c31306363094614839d1009080e1018c1d00fa30cc6188597002e002c0308049036e400c01b420380fa30cc5ba8c1f1862166c60d81e10b0e30ac3158f431ea61ca43ad8c1500921ec20d8c07d18661074618801700c2060c0688c1900fa30cc12a8c23049e30745ba8c1f1862094c60d81e1185618ac3eb8f450e5101f6618801700c2002c03e85870b16162460d8c2721d630746158cd5080e189402481b521c200dc05d830b06260c6c0d88c2518520e1440341b180f2427c408407d985601f46138c3104ce307c76381b1185a01f46138c3104ce307c1c8862519aa30641da8c250c1a32c43a98c2f0ede31c410141b18362233403e8c2718620e443128cd50822017c00b8c19071e1dbc3ba875306c60d9c1888471185230bc27684170db21b8a0d8c07d184e30c41338c1f01da0e443128cd50822180c00b8c190306168c7cf81b1079630941da8c2d071e1dbc3a9836306ce0c442388c4318510f2e03e8c270c06168c0d88c31002e060c1338c1f01da3e7c1c8862519aa30643068cb10ea630bc3b784170407201461441b19862099c5b4407d836201f460f82030c0606c46188c2b0c4a01f460f83cb1832106c617854308562ce42aa83b30c3e427c60d442b8c0606c46158c19083630bc2a1829316750f2e60c841b185e30ac2a182031362268c149d1ff040f1ab4a0b420386e23b1a03ec1b1082a30a40438c19083630bc0c58c2b0a8630c43128cd507fe02f43018257046a18f410189b1102a0dc4215807d2179080e05e80cf1862078460d90e106e21b7a0d8cc31002e018400581b11f6a307c0f08c1b184201240da8037063a0c7c65e865f0cf20a4a0d8cc31002e060c0d88c1b0406307c0768f9e840706c460d8c191122308c0c482ef1856101c618862704ae180c615863d102e205479041b19862005c36c8c19040630bc0c5820718460f2c60f860b0c4e06c43eb43cb840630bc60c818b082630c400b86d900c2060c0768fa5183a35cc4444207882630c400b8c1903061f0460f824712dd080e61880170db2306410380b1031206146118c1710ee080a103cc31002e1b6460c83cb183e182c31381b10fae308c5d6820683630174618801700c2002c39487271ea640bc0e88c2903620c6c0248036879730c400b8061030603b47d2896f183a091c6118f430e0e1d740768709182e13d4614840d11160f2a1b2c75906c91d6e60c87d711091cde11884030722163444b876f0ea63d4c7f24731883209244b7471980161cda276cc190316061427646e79832002c2a18545118230ba306c403070e3f22225cc190806107c61788ad0a862f4a134cc27183608c466a83ff04d230cc20f8c2f1a662ecc58293ec86d3306416bcc210522332214cc2310d8e3d4c003422d83be08c430585870f421d6c61441f7a6d2049a0eac00b0306049c23784990fa630ba00ac18b21b1002e38c8c270c1a35cc0fb8c1519721c6461381d51836002c61782d7002a30cc66b841f160a08b40ea8c1b005632fc3f1401583aa306c38c8c2703ee305402d822d0b1e0a647a887531ea6221c0eb8c1f002a0d8c61583931f6a2e0214cc00b185e365414c8c1685af002c6178d95182e0b5c14cc08705310b5e16b8c1f0176075460d81f7182a016c116801d1ea23d4c3988c33049e30746248fa885af075460d8719184e07dc60a805b045a09241218c33183a163c0428f2b22c107560058c2f03aa092c60e8253186602141168245183e182c0fb8c1500b6094461181930dc61d8c6ca8c170e32309c27a87d51851075661581f7182a0b5c61981d5195d0b5e6ca8c17020600c466841d58e32309c6188fb504ce307a005c00b183607540fb8c15032a1c64613847b1b2a305c11680f11ae63d1c0428c1d057606ea0eacc230e32309c07881f7182a112c37587590dce002c60d819508f6016c1168d731e8e23b40ea400b8e32309c16b8c330b1e07dc60a819508f608b40788d7300163d1a16bc2d7183e09241b48cd79b2a305c01880851b4e30721b4cd7303ee30540ca8719184e11ec11680f11e8d0b5e0fb8c15032a1c64613805b045a00743058369170230643988c3305ae1b8c0988759185a335c03d42d78062021460e82d71bed)) (q (ReplayFast.packedGroup 6 0x2f1a346c4dd0d1920ee1318e26906710ec9cc4817880610a209fc05b00b204fa0e9c1d30b4120560d0853c85af129c16b481195862aac2588aa6900f122c9c0441f883e4a4a3ebc6ab263d1f5641d91450246430a3e9c7d311ee0b1447a47d385960b1c48447c1859e0b244e247b1987635023d7d00306f51e8600f803102311e26088810b23651dce28a83fc8eb7102c1e2417f80a6013c0bf438f83e20e3a3abc0fd24391d3e7db929305791cde852930c8e5717c42f38b4e8e5317ec8cc40ab809a02aa393c9830b8e2aca2e5c2cb042e097c12d89bc8b83111c2228ebc8b5717042d585b512f517064be85c1135116e62d785bd135501f603e85cb0e4e17142dc8b448e4f172c5a885730b964cc215ac2b50b8a49da38cc03504111af641684110d791c4e11d82411b2d1c36024807a8e1717e43568eac8e131abc2fd82750c8507a62e681e922051c1e3268eb68de341940e28123006d1b9e32586470a1a414209ec683027a1bbc3e741ed8b8e17cc12d85770d761e7c3a087131eda04ec0f646d989aa4a9a1bbc56d06ee167a0f4c7cd0e2207a2362c1d923d6232235ace411c220acc6c1463b86e645ca316c5672595187e1b9922f1d9e4a9a307c50d0c1d184612f82f08c1f0424828460b943e282421189ec8a8342b42a084c509962bea2e9c4c50c75166634f83028a8342b459290ad097e2c02295c6250c5238f2276d3b309da329c09c8ba689db04cc0968b9688e3032c0ee444b8bd616ac2af862d226a15d2215c06500150f2e8c28842871f178c94e437589560b5a1b4c115280e0c9c2be42d788660cbc285844c856b17142be4299868613a2135c2cb21e109a67da864284cf4c1c59b42538d421a7c1f9422d8c024d5a0e9c659053d073e2f786050aca0ad20c1cd0b02c630e206fc6a1030102c60728ffc80fb431c86491bf157d01ce10c827c8007000c039400b836a2322001c00b01a601f45c080590e3211bc6158c1900061d3c058813b05ae30846168c1b051a123c6118c27031208f41c991d4816330ac38c8403080a2ee461340398a8614aa001c8d90d8a01f45c08ccf183230ac38c846f00fa2e0409d8c2d091e122c6138c2f0806062c001823d1109000e00580d300fa2e0402c8c2b07263f4c00181d2801b12c425e8a608017099c613800d0016106c5d98c2e801700340058cb91829002e005871880230c4c1bd400b8022308c006800b04ce309c033807d170200e41298c1b03be060c0588c15031a065460b8c2f01163b5406f8c32816330ac0058267184e094c60d803900fa2e042478499185a30bc1d4854105321dbc5e94011801a099c6138193032e0e3a006cc2b001600e41298c1b046201f45c081df0c160044612803d073e02c436e86c5001a3cf40e7401184d230740468c2b0016099c61380670072094c60d823100fa2e040ef860b00b2060c18980111ea2021c614841521560344611824f186608b42c385d30f5e0e1476c422d84a6306c6b888cc802309a460e808d1856099c61380670072060c116801106fa42ac068837b1846093c2e940119ea601f45c080590072182c0058253183608c41338c27082a30a404386db0de2077c20d8c2f21b21c9c615841d186618a413582eb04d230740c183691846413c15782bb039e305c008814a86d300e41298c1b0462182c03e8b8100b2099c61384151852077c20d8c2f21b21c9c615841d186618a43eb8c1884d330ac0058267184e00e41298c1b046201f45c081df0c160164042888921c63d442c387890d8e02c46128313045a41ec7b28c2918661764307422d80fa2e0401c825318360e1414c40b1807a0e7c44d400b80fa2e0400590b5112a099c61391e1090e3094615807d170202c41338c270072094c60d8401073e30a411693f28017099c613800b0306049c24c889484cf30ac01c8253183608c403e8b8103be182c1c98403160a1ad2129c07d06d22e0201ccc1f007230c20eac03d073e20ca0e9c393113506c67d889b8807300e42c388b70072005c0c1858b0b1a30cc61382491f3900e601c806300e7305403e8cae807301f45c0803903c6074a01cc1b11866005c03e8b81030601cc01c8c1b0b4608fc1298fa501a230746b98247010a3d0c611870b1ea61e1c13381d5182a064c5d6870c84cf01f45c083a5075a309461691e1175a4354617403980e606c4619801703063e7c01c8c27185601f45c08399002e002c0da867711923094306803d0eb21b2c44d403987fe002c20d837506f20dc4617826700720764770426780fa2e0461583ab0c4a335444d86c90d961e8c3ba85d5085a19ec29f854109d230b2039c073116d080e0de81dc80e706c4619801700fa2e040c1823f04a63e940688c1d1ae6091c7a18c230e163cf43c386c500e6309c208820280e701f45c08bdd00fa2e04039803d03aa309485a8313075e0df2129c23f00fa2e041ff8d730406309c20d8415185630bc614862507561e843088191032e06cc60b8c23183a0aec866420387321ad20d8c017030609240688c2b00fa2e0420c8c29083a309c7cb87571e5a0ffc66a81b103a70da460d41b180fa074c5c0407d8406161c1e5807d04ce307a03ecc2b0796080c2c381b1184e01f46198c31002e01840c18403072218ac134825301a210642258c290ede0c44a1543cb8406161c0d88c2700fa) (ReplayFast.packedGroup 6 0x343c6aa8d4b187201040c28407046a48220c1c0491d9e02ec870867701a602f405a80771f6a002c1c2806117a2167c0c182890ada46cc61c810b105930e61e98c3b07a235041ed8c3c97a3012476780bb21c219dc05a81b50b2a0dbc71a8288905b012476780bb21c219dc06980bd00ee3ed400583852392167c7dd82a10ada060c48e882d12eb18043b9482d9a2a18f41e8882d0a7e1fec4ba892f034a295a4bac5c30b8e32e248ec0771f6a0b6c7724183987e02040c1482d8c7a345474884270ede1d4c416862b12ea0694499482d9a6234a44168d268307345c6a88d2b1a9234346a1823500be061435e41318c023b2a005c385009201841d883b51ba6005c7da8ecf00ee02ec06990e10cee002c0988bd101f24d3c07d85670b26468c7dd82870c7a08340878ed11f7e0f4c69b891d0a7e3454692862b085e30e40c1931d0ed9247668d8d311a5a189448e4bd197a20a2268dc62b123a34e25e8cdd3002e012476780bb21c23bc433b806107623ed40058077076a0a2c5e88d1b1aea472478e8fbb1f7e087c3c04d1b9ba6005c0248ecf01764384778867700c206d41d88fb51f0601dc1da8f13037e3c725e8c3b520dd04c60248ecf0176438433b8dd3002e01841d88fb51f0601dc1da8385023604c45e885670b263eec144828b1e3a50744484c8b8236061c68d81951acd2f466e980491d9e02ec030801721c219dc00584470cbd04c60248ecf0176438433b858700ee3ed400b806100164d3c07d85670b260a1c0878fbf02622f4472884071cb12f4620184111ccd04c61e98dab17a211d41b387551dc604c48b38d5a97a336c402d81871cd638946458e61046a02045e84dab9ca604c46d541bf9dfa45bc27b941d037d3c7633b91c90b3e0a840058fbb0cba0a1c8888467045618047df499d895612f44ce4735830e1cd2748c403080e10047484ef185220a22775c0491de125a64dd896904be25da4baca7b12ea2a1a6e9ceeb1ba60ed414482911956354c09b8d1c9e2f00fc0b290b0812b02543a84f13809201840da8ba91aea4d92787c4070c5210b2778d3f703b93bae7758dd3076a33140968dd09dd70ed47758dd3876a374c778813127051fbe044808b193e3a6c6c683d702c61fba778c0611de21ecc07c829b016a002a778c2871a793bb607c8f57024d374e1d88dc91b9a100c1da8dd1009206d40308fb51d9e01dc6d280b50176034c63190e1010219dc46480f101f203ec07e8d1d1ad2332c23a818d1ba608d47a34eeb825204c46824ee586121a7c76ec1bb04553b1633b91c90ace400c71a4eb98cd240fa59fc50724cd2cc63488a48923b247459f8b31094e2c726b1c1871ac535ae0c681871ad53ac675c8f29053d3ab63308f5c9d4f10641e84e9f82b6364a603c0e7073a301a71ec0831e95005620080e5002a3e2a6c7cd8f1da5348e02d805d1a4538d60308047281d012e025835a9c2f01f47344e099ce23ecc6f74e07a47e143428589349c0b10e4223811897a3101c5e84ddb9d3e189c71a44bf964212fc5a14dd9819602e40cf8fff1e61375619b8bdc9b6f02141178f5098eb02140408c749b6747bc28490569b4f0fe48ac83f293db27b457385f5142127b62f985f113d92d3697a8a110bd22d326cbc6631db932d600d93fa996719a42dd867e995b32d465982ef1959365609181049b1f3d6c8d1440b8106102c977400582ca00126b9c6791e7e41926b8c40d1e8d1c161eb87049a6710dc843470588021c12685c509247933ee08291b299eb2d944df82631515335e49f8509161d33566628cd1a78a34725a0cb1f0a0a2d02667c9890bd62632539d20114e533265b085e516a508f611e82391bad32fe9f3854896eb2dd453981a5128d32e659f91ed12ad32c648a81ad1249329665284fe995f147c7f94ca78bde4aca484c5f1121116e62da85b898a7103c62947e987221fa2638c513203131261e79420988b17a49cd43c9880e0f22086c0310219310e26d8f189867142481c4005831e0012618c1df21ad30be204919a878f0f541e347298d5e1ca2616c40319f530ae3008f0886ef19d41bb4c29843a3c3a613c0491f751cc60478730984b02247d04c2380765012610c41922b5307e2689062983b144c8224c1b8102311260cc02f2195305e0309256982b10fc80e43f781c60fda086c01d0219300e28590ec97e317bc95d4bdd8a2a300a54dcafd15350f9628383e497a715a49474bcf8b8a489a5dcced907f12ece0298f12975b102c1ea8543234e4c6c3ef4ba785fa1a92127c24f208120b61c5882c972f196c1514b938c260dc48e44b818a3617f41a283f296eb069c0d6891a8f1f132c3c78f168d6f141c35b4b6985f24b3259cc5fd069e03648c6865d0ad6501c824922486bb1abc13c835c813b02740774b058c5236da581c3c11fa20efa580c4df1e312bee048921e955719948284a618d624c8a4d4d0b90cfd2426285906a8c1f1994307449d86e619d421b849c91eb042487d48d9859a4eda463c35319e9008e286810923be008a2abc6ad0a36155a460c43924be3f5245bcb5d16ca18145b141f583ea2f8a456cdb71a7e04bc5f8489b8bca17cc4ea4895859e024c2878eb1042d22462b7820a91170d148c64889898a2c0a443c05528592216267852f0aa921de2b3926c84a30a8415182510405210e6c88d1f025e))) (q (q (ReplayFast.packedGroup 6 0x6d47758f5f051206d4145804900c205a494d82bf18ca19dc0bc91c90b3e3eec2b6941c82f319dc52a4169851206d40058fb50e0a262414585870306046c1c2804900c219dc0ed82a91d9e01dc05a80bd01a605a41db84a502f224ac49984d50cba159c2c991b31122419c7dd824b0c7a03c40df898d05da08ac292820d0fde215c2f08adf1662237435e819314ce255c4a484231269299e56f88dd1662092c16693e71f09237646e891e9257012433b81b51256018476780b5121d296e12d8263143d24ae144800b0306046c1458077055226240b483b70cee076c0248ecf016a3ed40bc84e52042129406980bd01721c142c3838500c2159c2c991b3187622447dd863d01e206fc68682ed041a08ac3f785250bc2381c598895b0496237416686bd032633d475f48dd94ce28ac52e8a7d15060b248b1424b8cc619945894179836a002c7da804900c23aac52b865f112226320b4c049051206d476780b500ee0aa4382806106e60ecc2ca836f1666092c01b90a302f210f42a0816912b51c163828049160a3eec3f7c6011f6a01dc76e470580922c1452d81b50306046c03088dd0fde3b3c33b80b50e0a30ec487473580821c4e20083d7084e3d9c04c470580c201240da800b03060a2414589890cf60ecc7da80771d9e02d405c8fbb1806034c05e81db0cee08343308587070a06fc4878593112218f44c68d6510ae295c8098525148e1af417681930e0a04a46dc8dbb1b7a3e9c6e0470580b6325c64a8c591926189463e873485db0214040808718ed064e74887050252064c02d8c5518c60bb4761470583263a4402d803f02520bb43898ec304661c146e547139b3e36846d28fa71b390bb60c9853f09ca24ac23791211e8e0bb438982391c151af6748805b0006020461f8193184e1af429f82ed05de24ac8904c3f99d633c46748fa719d9309e02d81930d7a3b0c1778cc48d7b338c66d8ce119b2090435e4c038cee03c407980f7236600dc39b8cad0b3e24cc21d8cb88fdf23740058989076e018402481b5197a20b404780170e3a1fbc6e848dd80c201240da800b094a0edc599900711b92cce0458c6491bb06d400584a5076e012465e93bd160a3eec030901f166611b475586a30d42023406088dd238e08aa599c00b094a0edc1b9824b0cf61502582c00b00c245243518b05076e092c65e91090b812c16005927300920ecc76781db2762472252dc04900c23b3c05a8a5b184e170454c4a5b94b6092c00580772042129457281c7026229a452f8a7f150a24840848c028b3b17ec7e3424b851206d4005828b00920edc2aa93bd197a13cc2ce86a30d42147428d91490c72407c7dd93f50495167600583b70b2a16740da828905160124030905f0ab64fd434f91491f76092c044890e849708ac125916e95cb136c28c846c94b72624024806103763ed47678077016a26340c08a5b036a20b4665863d27ce2a246628625198d296e0308049036a002c76780b503763ed403b898d14ae060453481091241295e755846a931b002c35191112292309a4c4c0491d9e034c05a8289036a002c33b80771f6a0a2c0c1806113120ecc33b81b5131a29562c9890e931b016c1c2898d030e04a466e8cff19e633bc67c8d01000608cc04086bc931b016c6e68dc318be373c6df8dc71b46020411a81930d7926261db8595121d24ce95f8df8921f197c416c44719f507a65828d9a8307060c14880491d9e02ec87080b5036a018414480f91dda4bdc01b418380923b3c05d90e10cee01dc7da800b0306228c15492e905423b4434383b31fb21a7c350914907fa3eec115855905764f5c2cf41838306012476780b5001606d4030828703d23aac3d8c51308d507a6005807700923b3c0308fb5016a02ec05e90e103060a2c41681b518ca06fc3d883f5076e12940f4898f121e040c67d490f8cee197c6658a990aba18f44c48ccf260a26320dfc1b50cee0c840df83d1242a3eec300822a86430c8485241e9905a060c15382870516012476780bb21c202e405a80771f6a002c0da806900c20fd43d88c65076e12940f492f7006e040c8f58ccb1532157431e8d65121e2bd497f8ae4921f243c52e8ae704c6170c697490f987e173435d8a5683d30edc3d883f50cee07342729021121e295449981e914ba24d413181a51a25295631e8fc714aa17ec77f4933959a296c4998109034a3282487c3b709ca40843d883f5039a32e431e91c9148e359457c81e9121e2b344998b3327c507a661f81e898cb0dbc63280369a1b19dc1db859f239213944488fbb204244448094cb98b36332c1db810309ca40840ae482d80923b3c05d90e1016a06d4030882d199632e467dc445006d32e60c18c41850e364a52acfc70d4647fa0f4ca550cd607a261fc2630b9a34ba416c06100923b3c05a80bb21c2060c1438c3b0cee002c0da8fbd105930ee32e8cfa905b0edc1b78d93006d1ec661d87b1105a30f20c1c183030b012476780bb21c202d40308185187346cc07d8288830b012476780bb21c219dc05a81b50cbe0a242228e348307012476780bb21c219dc05a8077001606d403081830b36164c1db8ccb1d560a249a7875702323c0c272418397a2060c0248ecf0176438433b800b23923eec10681850ada167a416c3db1a9906160248ecf01a602f403b8fb51a8e353c6978c411a3a) (ReplayFast.packedGroup 6 0x170217fca9d15262ac20fac1c5003241b482a81ff105903262fc8eca818f0064088936a818b1ab431c40b783b24ca2033c0f9024d01969b88126803345fc00c4063861a0cc2030c6470c9e43ea014c5fd1f89006600c881e804f1a8418440258d620c2200cc88103ea0a9c79988a911be07d415393c31ebe00643f988b30962041c465934b22ae1f1c3bb908f113a117c23182fe8033018c06380b700ce01840148019068619048c14019818e01940fa80611002018c00c8027016e072c1128ba704320af43f980c9018a00948ed92e50a7a05748dc40b783ea1d6406381c7016d0bfe03380610771031e063806300ca018417f82870fd2186a3acc6af2235031e030806300ca019c1dd83490fee2d642d180c9018e187217fc1f500ce018400c802705fe1d641dd47f783ea1abc00c80270fd746ac0e5406380c607d401280190fd50bee17d86a48dd717e482640638fe607d403180611ebe0a9c79986790dd60f2a3f9c7f70fe61c240fa47f383ea009400c87f30fee07d43588019004e441a3fbc1f5054e07d4358806500c202dc3fb86a5044a20023fbc1f5004a00643f9c5190a3a1fae08c8f5e816f031c05b827f0fd51fbe143822920411fae032806110011f2e2878eac8ec70a1c5ce4759869208940e546c384c6484a2d3c51320d113865078cde83eb018405b80c7103e138413d806503ea0a1c30d80630ffa2e5409487cb03c2328a270c81f0fde1d8c8bc87eb09c2071c8bf85a71126171c3ff81091131169e8bf87590fde071c270806300c21d8c3618b9d04ae169c42c87f310e61fdc45f84d1059a3ddc33588a48fe7207c3f7876322f21fac2e388de8fd7018c0308cd089c31d8c0fa82a909c11d8e14381f489c31d8c3f780c70eb213842fd806700c6018401480190d86424c0e38b9d1ec6037c804835b077613aa3b1c4e10bf64c84270870b0bf6206c3f7881f00ce01840148025003204648bc87630b4e1fac08488628fdf21640d688b3034a13842fd806700c200a400c881b26421c2c8f887638776071c1ad475989c217ec7e3876289c3207c0fa80c7016e019403082830eb2071c14388bb0c36138446b85c70fd31ff43e5c06300c204a409a8bae89c3031c05b82830ec6169c43d806700c213841df4763903e21640328061116606b43fe475990b2207c131806500c2031c05b828303ea018c1438b950ff91cd63028ca68e0b100c1b046eb822a1392344c5b30d111b0e0318061107e2e840968b908d7b045420846898cd2178c30289a88b1f12ac361850d0d7907d603080630d122fb469a806510861bac0fa93c31196163c20f88ac8dd7019403182d105391a2629280250d1200648c1811900c601945cb905526911a26440917f10b20324062806300c20f2c8c18d3509a2136c08a88b3035a345434488a708f614f45f6468980c622cc0d68d1500c20f2c2528d3500ca032414e8f3305a2199c34090110fa22fb43a0847b05e60b343f9466f8cde1a222a9c5190aa51af6255888e8d0b146440c460d858e0b2448245af8b5e18345a385c9156d18362de85b1156116be4c089ad0b5e26ca2acc5591816468474a4559a39a1fa4602452b8bfa0d3c28f8c00885b0d2426f86850d3e1a8483f44118a4211b2206c6590cb6137c77d43c993e227fc25589f286cb0f5c3df41bf8c4a18ac71d41bb8e4a31120c9c193265e470c55785d11355064e0c98abf280626ea0c9d1c12386170c4c0418580161c320c1c081010e313a00ac543002905a62e6883a823f288412d8a88801705a4143811f00162f441db411f82d2002c02481b500c23ed476780b5017643840c98fbb023e18f497485fb1f8e164c665893308ae139208fc049036a002c0b48ecf0176438414383b31f6a19dc0c181931f7608342c380d3017a01dc1c2811f0a7e04c40c281bb0c06167c2b683d106ca06fc1e486d71c42405463d43c9880e1d643ba842d0c4a38c49fc8e32837f101c11a8f0f0ed6016c1e48187037e36b21e4d02f0f26020c6c0436580b6388c11a8daf1cb6391c6448187081a408a0dfcda918ae1cd46d741bb8306046c0b481b50016012476780bb21c20a1c33b811f07663ed415081931f7601dc098820d017a0e149ff85870b3e15b41e88e5f1cb24fe43a886cf1c9e38a48138c90823f01240da800b02d23b3c05d90e1050e0ecc7da86770306046c15081931f76161c05e80b51eae01dc1c28061082208ac0df81bb07920aec9ff859f0ada46cc078811f0ee60f4208fcd6b0a5611bc08f8d6d0dd60d94740452b8a7a397c3e58e6e87934ffc72c41bf82d23ed402481b500163b3c05d90e1050e0ecc33b818302360a840c98fbb00ee1044106858701a602f405a8f5700b60e1403086030b3e24742b691b318721e243b983d101e206fc237853d19160f247218559080e4f9c6cf8dc518b608d481243c988f6398c2958e4b0c1a1d443a986cf0ede40544028c9c837f0f241b387550ea63b8c3b79167023e06fc0c38d691ab2357c6038d608793390c2ac83c90dae1bac80a91671899156602d8e2f19363a3c6e38235081a061c81243c98eea1d8c8d38c991c5a0f6c1e44411809206d400581691d9e02ec87082871f6a19dc0c1811b0542064c7dd869f043e0c240c282c31fb10d9e2088366837f459c6b1811e832702d476292730ab105e68d1893282d3)) (q (ReplayFast.packedGroup 6 0x15bc068804b279e0a8c9cf835f123a056c620435f802e007403a88c90775012e1b980170246122c917891c804705fc2e28677172219ec1af84e50046184c1b88c3f0862167a011c17f0cf60d7c2728b910b8a008c0ed81d90862012c08dcb910cee171431e811b002e071448743779ec60fe208dc27b076e072a025c813030a0efa011cb9106be05fc33d8541002e13cc30a85c509ca012c08d80231fb23fec63e8b91272a19dc151865f002e14cc63d867b09ca15041bb85f90a9e0ec43b1454f878201dc3b94377a6b60dda011cb9102fe19dc33d835f0a8213cc2e284e50096046c16889a118f61a043e887410046005c32f8533888e2f42011cc7d259a008c9f385c7218a25aa1dbc017003e007403a88c90781046e63d86770cbe1a043e2877f0235012e30a80170cba15b42c883bf076e48bc03b804b123a3b3c2fc80ed0c861a841fc8d7702b64e0491093ce89e72e4433b835f02fe19ec27285c5002e168431e865d0ada13cc28d93cf048e48846bb85008a37146c7988121038a247228dc12711023c9a279c6770b4215bc32e863d002e301417382e512de22041e090e502b62322218c5950b260efc9178eef0c790dde523892d26de40da08dc11b13410dd617282e701a10d7e5c885c50cee005c1ba835f019e03344138613187e0ba431e856f0ada31642188fde86bf17141af83770b260dcc33b801700161b141dd43778cee0dcc0ec81db240a005c1bb9233006e19749a980d100ea10ac1dd435f97220d7c2e243758cee005c1ba88270c2630fc31e856f0ada31647ef829708630a44378437586e6481400b92f706be076401b8b2305160af40e28efc86bf0dcc90280170b464e5430a865d123a4d4c0688075189d05fe2e286771722005c28d835f0c2618542ab87eb03b2204c2c98431094a153c66584f302fe14cc48780d100ea0eec1a3837482ff05fc48747eb8aae2e441af86150b8a146c356867711264e7c15281a1024e1444018801d0fd5224e5c885c50a361ab43858511235610c425292cd06e9155e5c885c50a361ab48a68555094a155a2ebc0211125155e2ab837488fb2e5c42944318a22417a1afc01717221ab42e2851b0c7a031435185fb0cee175c7988fdf23fe300c62f81db12de3094292905f094a316c218865d0b3e0d7c23e89a098b7076433b8017197a429432f83bb18b64f5c7df815c98bf076433b8c5f24fa0a2c6328289214a056c49a4c038b8a2e4406286a30cee146c35685d70c7a17ec798905f094a168c2d092310cba32146014c8b851a32267c0812698073dc460184fe990b4cd41bac375134131f64bc85c714fd0dd60118e970b8e1f1c4cd89910eee0dd263dc66b134326845954c65a15e13cc93e451b802e0dcc26a83bf076e48bc28d804b1f7e2ce2631c65d0ada183c2334c5fa35649fa307c1170c1d20ee29e819d09fd1c9e41d82be8ba30b343e945c58e4e17442e289ae96472c8c4294c5b818e0602373c2cd0dcd316632e85950945315e16681a51e0d315632e84952729313e02b83ba989b1334553488989722222011cb150046253a61fc61306e2168a593c4b909962c9a5d9c031053e2ecc15146e782121b9a61dc339006d30e69f983ba984f0a9c9724b91972230662df85c713792ac63488ab0982b214c3d08179824605e2603c52f249522562fa88948c1f043c01b447f8866183a08dc677086219749ca82a506be046c23f41d38cee091c12481d2980b0afc601d381054930060ec939497db10e4940940706960d0c19c810d006d2f460e281c117512ece1718126975320b439b4ba18d1e2d3a5cbc0f905452e569ba930097232d4c2e689ae968f0b346614b3988822422599c0fb023123d626288f4960b0cbc2be4adf838a00da55bc4cf1a65156e28890328a371ab428d855a95630b1c8784aaf814e148c0be4aad8d663aea22fc45f05112a4e02b8858951f16ec55647958f2a1e9496d4a67886e242252bc85908cd29560d28e7a924b09f46cd41e983d236ba491c9230a1e14245474923924a141c4914a0f88d627fe21e843b13e707144f8c1c1006d27262908180936726cc4e483d707aa32124e4ce4507b6321a4d9cc891cb60f64723441188d6104421b84e8931b064c7344989a70205ea4c0c66b1d59006600c8a5682f300640bc490f8032243a416c0191059252600c8c3a92670064499493580322eca419c019106524ae00c8b388c5b006431646c580321b12378c0190de11d5e00c8756923b00648d9490980324c423c4c0190f111f5600c87d48e6f006439b48c98032232246fc0192791237600c941c91af0064a0d48cb8032411a3fcc0190ff109b600c826c917f006460a48bb80322ea2459c019256922b600c8ca88503006414048a980324b2a16fc01905bd229e00c9312914b0064932489d803246d244cc019227d224e00c8c18911f0064855488180323e8a43dc0191da909c600c827090e7006476b486380323af2068c01901a100de00c803690b30064755485784c620fe16681a505ed20ee9c082a08fdb1fb448a82cf13911ffe0f782572281192e2df869b065e1ffc324864b223a3eba40fc5f91e111ffe48491f48ffb0c9c8ce47e9898a1fa20ddc1bb23491fde78a92d1257106ee0dd879e8fe7171c2d6897c8fd3242490646418d1e2af22e0c0af2276013423543318032) (ReplayFast.packedGroup 6 0x24664a88cc3162d24064e98901059624624e9c2cd059e274a43dc04f10f52b6616789c695a304542d34acd95d2142c58a4a7794ee14145344ac9818e0a22435c86b26c2276249fcac9127e142c49b4ac98a1a143c5684987967e261c28488ea95230b34165890694f3179450e489b9136494c53c4a8f80a600da535c5e9169d289651282889273131449c494da4d62532512cf2710a127de5a5894693bf27dc4fa85e91621276e34789548c7719d431d498b83523db2477c8ef0a1e262a13dc521022a41d413d84669387270c4ed85e713bd270e2f485f5152126863008ff0933b088c31e4147828e2e645cd8bf893274dcc5f483991ca125be16789d092bf193c22648bd859e0b344af48938a1a14144a5481589ce0e52409c2c9058e23923f9c2c50596270a3e2c6ad09d51ec607c88bc8b8f16043f945bb867e50922d9d34f0231155e0278053030110f621b887687bf110c409438990b211921c1d0172462301a1aec5c715b2142c583433186622c2c2838acc8663141456e42e98d1e2d8213dc43d10c509a61988a98849b131425c89928487032c05c827e815f1a3c4dc4023804602bc12185cd0b762d6a121c9b50b6626f208dc99d0235008e01185670cee005c0e181c9121d03160ed861c815f008c0e380230bee02bc3568f79018a3f1c121827b11261bda121c0230bee02bc1268fc727de3d7c15381c3104e03e412190e9053a14445d342439ebe17dc9f781c3104e03e41ae867717260e241718f6881b3183c23540af804617dc12680af278e15ac1a4865d002e036430787b0815f224c011824d0cf6289440a85f7002e07240e381c3104e00cc17484e5015e031c140824327020a5409080650b02401c1e042438bee090c03b80ad017a2c0a121c0df04d22e72057c023049a17dc0e481c3104e071c057821182b63bd2102c205048647ca057c0230392071c33d824d102a02bc449838305d213949a08a2512de291c2ab8bc327ce40dc4d08d9918c208441ef42e9804617dc12681c90386209c09188930cf21f141438e9f05d1229647982cd12f10ba601185f7112619e412681c90386209c09181c70cf60e0c17480cd1149209e00b8a6a87bf0f7c4f743838bee005c1ae93ef0386209c272838314d72264465858487071abc0198382904f070c9f7835d002e19e44138ecf10c622644e0c36d07750e0e1c1933692df25bc2e385050a0e16ec4c2496f92de0efc28585bb15b126863308bbb18a22702174c9a1019e077417482a49343005c535863d11022682535d3651f320a921c1c3830c71298e0ee93652505289626284cb12dd27069389036934342bc8c782a492f709dc31e496f960e16ec4ca492b8d2228ea452c0cb1e624d9a449c6770046093400b85670bee45241a681c3121d12ae1d8818522e500360068a6b0956298a448c48722152056445856b0ad219741a29215002e17dc43181c9038e1dcc03b887b078224ac063881502a2041243dc0a91e9a4dfa413c2a71ebe03e43e2481589ca222c2b486590cba048c2478c1723f1204e33c93ac8fe7115432f46f1821e218a126c24d0de11fae00b88cb119246323e9c8630ad222a23e2c2a30f7a0a823bfc5691b1d1bc69c5937a849b008c2fb80170cee49cc2b380570de21dfc06c824d25151dfe01185f70efe417454c477f8de2008c93980570ace19dc00b833f2516076448746f180461b162b393888d03049c150464385960b3447f43bd830a0ef22e8c9d1058e28922e3c5050a0e2b222e2cf0123d516b60d382cf27bd16a62f88d3a8b27050c86d43dd87ba08522abc7d30ba20b2416789c08a7700d401081ca8a67285c1638a448047008c299853a8a9f46e420b84f28a7726bc2dd8b488a6716b42e389b4829b145c0a6914a893b2f3c3f98bcf151e25ea011c02317221c2433b82a727de4fc40e5849d1765146e15393f1053d13ce21c8513194a03ec27f449d8cee005c15393ef1e4e4fc448e82a30b424e5462a900e8863322c15143898d5e005c138838901a10efe282850b130d0ede05c92ce84cf21ec31e424d83b20932011c023077e099a1bbc67706bd099e011867706be008c2e2865d0f620d0c00b80230cba1714193837710121574292851320de2fb482d84a518f61a043e387cf0f2e1e441db8cbf04cd0dde0118377077f19dc00b8117021e24741af4377802e17140118377087246e460e851308d6066c82d834b068622949c091e71d3e483a1bbc0230cee0d7c5c880230b8a0ddc2688c7b094a4f7400b865d0aba15bc2b6860f2372144c5f6938108d64f3c19385930c7a1a0412b87c70fa21e5c3a08c7d27ce0bdc34c82cd0af6253a1dbc6970af62b5a1bbc6770046171424e835f0046171433b8b91002e15bc2188c63187e0a9435186a10a36190a1afc4390cbd011e1a580470781093642c90a2808f011c234400b80160eea0bfc72b15d1046e4c984b11329012e12688908047171433b8b910046012c06780bd0c260dc420b863d0b52167c8ca856d0c721a8406780bd232a3f7c0e28ee11d9e0eec1bb8fbe809705fc33d835f09ca012c0ec81db0b8a19dc5c880170862046c409922f121d0d7e9c48b910b8a012c011837303b2076c29d85930c7a005c4b788810776015c0e5404b804605fc02590110cee2054152404b972219dc2e2801706e6168c9ca86150a76))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13261048027068213744f386b11e2a4fc421893330c2e0e5426444dd841241f410483410512115c26e80270b1a2a64337909b1db23072337c617028e2a9455a8e708b331ef487483028b1b137429d93f108620dfc30b814709932a94630445f9e9a0c221a0c34104121abc657802708be4c0c88d84631ebd117e104845f09d241f222fd2e90683163410487d708be41f41a084b71c2d117e104858d0cde12dc22f84c90683070c1a0910112ad1326337898c896f1324408445f93660822013c7090412117c01381c70d1a422411285990f7a20044c184b71c2e08244f386aa896f133425b49e788c23d7a22fd18908bd26ce83e858d914613a222fc027038e082422f89b3055641f424e9333072a204430b8aa51d49117e10481c7004e089422f82ab20fa4ccc1ca88111c2d117e274845f2119009e1048027038a070404789570066279a013c1c50382071c10480270b1a180465a93a313cd16361048f5f0382071c2c683fb88c60cf4882860e804f0fec957802690f3474c43c402787f600941fd81c5038208244d98a95011221640138464952b0a2408781c5038208ac04689e790b21cda355c8011556260a337c6ab0cdd26ce63284e887f7071c1048275044a3d3484483fb1ebe08940e3846307f2163633b89e687f7082489784e903263d341fd89b3152a2e3c264d29909910fee28f83fa826737ac0998d1e8b1316242c5858d1cb116266f285891be131f67328e4d07b6323a63dcde5072637a2632c2ad0d560c225f4ce8b1d060eac5fe4bd980aa16ca439c05506b108263868208840b06dc10244e190e6077c270487399a604ac690420984123d7a13cc21d0585082610486af050e014ca009189023209e4512802b0bee2f64357830525d20b8c27388730aa92f661438c5f09c60f2a5afc0531db6197c49a85690395130e11b823f17b1082610484c317d20aac5af82a71cd12d7e0118b5e97d3228c2734be58bb23a925e7c03300420462104c2a704112e3e6078e8b073e3a72104cb8f041112a675284a915492e3e33d8a9b09ce2e2e0118e689713086486744318cee0a7c171867708612afe8018ee10f5d15665c48b8f070e2e2a0a3c1470ab112de25b899e95572fa455583ab073a2f92555cbef073e3932264c4c9096e2c920dfc1bf1d4a38e43148e9c954b472c5604a9d88f639624c9c99317de39941c98e568faf1f5c156912f145f0ab433982e105c6438421849bb8ada15bc4abc60f0511082699d88a304122afc2f182a7153a249c0848aa50866139c672885301f62aac5628a2e84130a9c4ab88a309ce26ec0e181c71596082454b8e0e9377470473449579146139c1538b1d12ae042467289bb22a22f3a631cb43034e256a630c07d1ce10fd6044808f07e9317e14480531d99316e2ca82a298b339646f8858d1ce12aae286869105922aaa627c38d1b092d7e55d8b5f0b9e26da5f4ce6517d20e94723438389aa0e0a624c4b916553106490850d14d10fb621c83ed062a13fa14cd06f0532169a56dd3f307e525164a2850b0a0a2b6a61fc08d01123572407c513101d28c62838a308fff1a3c3ff4c258b76218a572cae5038220221f6c43907da46e2603c519101d2a862628aa0980b144430c4c038bd232ea4e7c1a7139d2fe612e8e26979f01c45f541af81c606ba584cd3d0256339a45dc523014e07149cb919d045a070445d4045808a45440c04acb83860a2493e81c9166529be8ce88bb04592516565850716110186084850d00c2330a48bc1351ba11ffe2f494188eff2f3c3ff868882e725140b94659922e06949118a6e82ab00ac0aa42458ace1dfa0e9c24503a516be32c8c5883eb44a40fa449d893a16ba5f6c0db1e2d08c632382308073101401c4bd18cba2f425e7c5e31d7123e60728bce90674004419427ba00209ea05bc56f016d22ce28a8c48821b00cc08645bb8ad216ea0c1c0830305092e330824a83e7228c0f947078bc6482a349c65d116508c63498706800f08c400340e381c623e2058c18b016100e60c5803897a30c8c6bb48d7a536235a5e7c4031fd929ce94d92d491bb4a6c46e494596ea179448b81a5244629ca48bc917035a25125d9ce4d1cae0e1c7324a919522248416789d8944f289c4ea82cf1235289e16582cd120524364868a270592246a5cec2c51485243616682c512192e6e2fd881a8a9f253c1668a7e89e713cc1e880cd2102153a5ccc5411cd12e4e7c1805506b5279e0e289e6969720248894b3f850e006259ec12b1aa52426791843f12112c8e58a850d129d2c4614392790af92c2e59e850516352c1e58a8505166d2c0e6828dd1026a303a4fbcb1b198625524aecb4b13ee143c56d480986960ce43078859101111b6232846d0876183a473c2c712d5204e40988e7059e25724cad147077506fe0df8dda930b147481080fb02f91b9e33086e727c50ff626a83fc829b02e40a643bf877e2654283898495bb10ec4314833822a20cca03428584460a12498caf70a162c7a297c36f07750ff621f852f24890b7e28a860107fa0fcc05280a1079a0b7c46e47f38fe624ec28589308fe714342878aca89471344830415982b2377c27e4155857a0afc0fe815501a1127e24f83af094517463f985d093a722648c6441f883e18f24b7c4c5162923a62628b168c87190c4b78916917b22f447482cb11c9) (ReplayFast.packedGroup 6 0x192c7564985858e0b244834969889e28ea190c10b0382031c46483211d2518fe31f896892af3e0c482493d8b86469249cc50f04c9237603b8fb5045520367c1880c90f3237419b8878923f0bfc7244911859a342a31fca5b150e296c31f48838bde220a3cac7952349241676d900c91fb400408a8a0f06960ce44f845c793322c4c2e18b1c850b013c142427b84f6171c4194761a4761d8247dc4cb127118fe12e89d684df17ec137863e8913440483e848920dd233e0e089569127280c0498ad2894f070c449411b823626944cf84a71331224e46589d2910709744d4487f8a2a1baa43ec11714cd20c6418891f059228aa43cc60117ba2372184d1b10bca47da03cc0b500f10bfe18482fe90eb198c7c4486793f62b3c049893c90c304a46e8400380062e140958c349093286c6cb8a1090630b3416289108faf4e2491b90168f831c2c3db434186820afa3dbc4e517311e662f988fa8713043c08b80371f060e2229ac1ad0a69192e32482648b67224c66b45378a1628da0b7c1a502dd14d60d288fc877b17c42f989ca85570aac1de89d6892f41ec60e8f5b092e426a1dec2ab0779133e2fc84af86864f32244c3390c1d120623084a880fb01f450f85eb1421055e2448480820b055c08244a9979e21ca13ac11704e90e2608b838889130b1c1658a2a8903271416289d686530fec28292b1161509fe13f832916a10fee58f91fd16350fd62af8578877b0b34482432b865617c42f989e4865b2fdc73b83931ce90ca62f585f115e90c26184832916250cae4fa85f5158d0ca6194832d15cd0c26195832d159d0aae16782cb123d09fe2f685eb15cd09d642c8b4a84cb198c1324271802e4d8c4244245895e13ea104c36f1f060ef42d241bf8d4205f203ec5ef0be62d42013c70d004e0a9c1228271048a01f40df92e9013d06fe153807d23124fbc418807d0d5e09147af810b004e19e49f782a7037e43e47dd8b5f090a0a8a0dfc0270cf24fbc12282a725ca3d7c08584bb09d63eec5af82a318aa082203ec0270cf2091415392e527de06fc0e38fe900fa023c74988a309761edc13f407da7de009c33c8245054e4b940df81c71fd209b497b9003114601f20dfc2451ebe042c01382a725ca09d43e980c101861874451808f21ee12ec27581be84eb4fbc418827484ff21fc43e886110ea219c546864b27b109d69f780270cf2091415392e51ebe042c5af8fbb0cba0a8c9b482ab0976263203ec617097613ac03e84a884e3009499e8225221e00941389059048e298413f80eb268a40844c2848109122d7a136c1c11591091612286b1054e0c2412286b1054e009c18282e304ea19e49f78f5f10a616cc62f802b054643a42b385af144a14d41364275899e4ff2122c2a7004e44e412281c7038209d4013867927de3d7c15383fb1fd20fd43ab853718be094229bc6790a6e26ca1fdc245038209d430080270cf23d7c21b851f021e0fec73e87d6848b009c9f78f5f04ea0a9c33c8245086e043c76d8b5f0f32072a0dfc017011a06fc2c688ce8c1b18343e089108faf3b6c5af88c90cbe24d4300832307e510f6300910484eb228c013867927de3d7c1538275200610f43eb8f5b09d616cc62f8ed28faf009c1538f5f27de09d421e86790a6f16cc62f8c5a887b19e4801843722aa043c76d893517a645a4046808f002e32d465e900f249e123c1cd887884eb09d43eb8f5f0a6e0a9c55a861708791f5e01393ef1ebe0a9c3eb9155137614dc44147d7823200ac4d94537828e14dc1ca443d954a39c213ac275054e44e401342758d5e0a9c01387d704ea3d7c9f78679087a09162758c5f144a09142d949b389d6305221ec679086e043c76d8b5f0396030c2fb843d1efd245e5658a24902308fc11b8e1c8faf1abc15383088f6f19bc275839a875b303c14383ac84e309c49a2468d9a0a2cf4607466f886e3e1a2c6ce9b17ca386a29bc46127751376167809326f909c629b853504e1119e6e683931b91117e0c983a1a38a0e8466a441f89762c0a1d6c9171a090e8609a812f19550e6e1cd841f075a0e841d38bfa800b38e46c68e1b1cf234140028c9e8753117c5d743a38f6e2ce401b439b883e0ea41d1839b18150ea65ff83a91d0d0cfe1cf8c4e844f00cc1ac40278e1a228c1138027054e4b9427342278556009c2c684670a460a9c113833f224a0a02113c0270b1a0a9c9728a61096e015c1138359005e00cc18b87371c2d119e2c6802708ce09ec77c81c7054e0f2c0938dd92795119e26e8353196a3f5c08a8a9308cd163601386bd15360a9c20f8b8b158510c615393f10861107e5f4841f073a0e7c607441f98120e9474e4227844e009c2c6841f004e139c274866f0d5e32ba337c09f23224c0a26ec5210a460d4a113c58d09ba009c113841f855a44bc97284e3145e4162113c6af004e139c274809f20020454a039021141e196c32e843b0aae32bc3528fbb23fe089c945841f060d163601382a705564b94384809f05562a6c9f884310411137628b8026899332bc1ab4027854e009a22fcd4f073e351a013c70d004d0d069c0829c8413127473440c998f62f1a013c4c904120d0428c86b1004e0324657911b2605032610484c906821464358911b04120d0426480270d623d7c22f80c927de14ec8dd909509e5132626e82090682146426485832065)) (q (ReplayFast.packedGroup 6 0x37a406980bd0ed6109c1ed83d71bc6379c8158ed91bd60ec409d8bc680eb37b40c580811bd2101406992ef070e02d402c8bc7074e0ecc1d880750aaa228497d836d0936125476d89d6874f21a4436848f0aa90e1e6f483871bd60e9c6f7448b877e379a1c3c3851bd202f41c38def07560e745e38de301da03a4189902b23c237746348d9106fa11bc24784831bda150c0c58d1f00b6122c11a900f1be1122e6f484050102034c9774387870a37a40648de5070e4e146f143bf82c613d46b7435d80ce347a198c843026a122c3d88ccc8653019c66642ad81ae33320e7d0a50f79028e05181cf147208342d992cd14ee2c4458582ad1472096c2d9935b041a4b340e7827d03e20ca43598e7f168228e45498b06865319cc1548eb11c05028e97480a2855b29042828a3a8147028c0118b5081474d6c51c85b30a06028c5a88b071542300c58540a3a21217e404f85bb14ca222c051856b145e031c9b641cfa6b60ab40e786770a0644242d98a39041a0a9c144878927122862156c1cf242a009a0e7cb1106520ab40e7867b16b21a5c5838aa10d760a9c2ae93890f6d0ca637585b2855b140c3ac8b410a061d6419481cf147217344b287bb0f921a0c65985d2839f2d4429b8a390a0628cc15683bf225e0d7455387590662251412e81ce9467140c57a908c8a6f140c519908d0a6e2bd62fe8aa68a6f16cc51c820d259a14da519ca39041a16cc9668a32952709742e181ba947f185c7384a39a6b616cc57a81c5014e4e340e085b314de2bd2519ca390a0a28fa518c82d26ba00da2bac7fd0ae914de5188537146528c62828a3084932f7c1248a9297bf3cec8a04bc18bde07e484c8eb2977f148408a8a0e829f053c13c93969763199434e4ba38c02028c5374829854e06dc5c4882906012e1616d9095054e2e241804aa7855219cc891912f17092a767378a9d1a7d1d6e90a921687b30c3c1ec875b0d9a025a53dc3a914f62e8c2c58bb094f70eac1d28d4294d711541ac454d834e14242a64467810a3fd21c8c46714d60e641c88bc094d7371c1d58bbe885318942144a2f919650924b8ca6b14251a6e34d93e892cb17bc960466d954e19b424e8ab915662af4561855f145d1e863d0828891071734441407992ca29ec4b8825d13a1006e00d8078897f008c561446788ce2f12090caa1097d041609081048e8f0f54402830f0e8d2f2e14380de940b28140d489d0975f0b2c92d41e1804619dc2b988c1022a40040e081e1038a21641939317094a197c2ae8eb50d052e96011864a968b4b345e14a65868a027a4fcc66524a120ce1a4883287c3198c2fa87970e3e1eb48c583e1042d19c6338868a8fbf10041ea87de902f0e1c40b468d81961a324e6c9f904c609744e649f993f2096c532468d81720a0a30dc22504f9051e386814689c30eac1c88bf283c31484507412d8c361a34270812d02722e940f08ba289c313845e581e117bd1a36346812d02722eba2e7c6a91d5d089e00e82268b7312041ca45ab8b56173c2dc85c91689265e3318665132d16ae2dc85ab1361293665881a7034a29325f3c05900be2f9a60ac01d1fd12cf68d78f708cb7196c59e440f9bca103c6f64c0f802e023c468c08d23a623422b4c28900a6070c2b488a89813413c7b8822a9357008c31f496592ca096c788496592ca097c4d546eb8a461baa238c6730512070c2384bf783524e3a5f4c67317092f968758ee9057915a632e856913af19e44eb803697bb19e49d54bd38ce61aa43434bd18bde43d49604b9996b218fc13e8b9890fb043c43e4b998c2e2e62573c67715cd2e6645b8e3e972f46249f781cb172b06e49c44b8f937e16c45ae45a98cc616a2340c6730d02134c3454681914619cc3404b8b8d22271a5c2cb85051207042384b859e4e2d7e98087bd21c20a84065812694330a24088810b1f764c023d0c7a108e311c477489c5972e4c02238c2a1053e11c4033498980ce2622463ca190cf227121a5c4bb09d60bfc463411382260d2ca034b51968614145904b4b85c60c1259ec65d172906869c081a104892ce690c845088d33f6c1ab8468963b2be41978b20848b144c1224b138a3e0fca122c4390489195e331865696234e444d34af5941614144fe4ae7a49e03e49804ad988863652567c08d011208aa340c02b017e05143404131814a0d1c0984acb83b24c02563c2db053d20d661c88348147148c05191fa956b053c161476388722c421e5c76307952a563cb91a516352a4e908822c896b12d40684a378996131451b4a8d8cba319a530c5f304c9296e2f9864a945f179475b42df961a009c3008dd505bd1d0e3a18f8a87eb0c9c1fa4a2b95020b344a84a1b865e4ee24c6c96f21cd114619784508e77198439c873b131a1eb24fdc093227927d6287864a87db144c1f643df80660f7a4f3c19f191510b620c8bd0881b103421649e58bda450a47ac2cd1b6511fe256847e8817143447a41918322102a387c0e50e1d192e118864a89fb022c04784fc93af048c128471381b61c4a4e9c4b91899257e330895f0f8e19f4323920692bf1ddc4af49cb819e3c6a4e2c2db212a3bf41a041a1834246e24d9c4cd13c526a6348896c87cf143c1f3498d8c8e47724afc95f0f59082e05d820a87bb07c41ee498589aa298222cc6ad08b11b9e26286e69227261456c89128c97) (ReplayFast.packedGroup 6 0xf4041818b01ba01640348b731bba08cc0718f510dba1d143a98bdb00c60cd41b083630be211dc23c865705620fda009c19f0196103c6f6818b01ba01640af81150076004c2728673053d00ee0af8de11ade020c29f851d20b205f47b18ddd05de06ba009c0691bc235bc207805908de121424893bf002500e60218069027637ac00a840f1bda062c09a8ccd108603e406e8059024e19e4237848526d200ec6348089009a232c0448de51db630a47ea82231192375c6ee8de3226e00e46db403b81f2049c9b484850cf235bc6f680dd0076058c02880171bdd014676d893511920c8c6f183d91bcd010e034813b1bd600542078ded031604d4666884301f2037402c8001011606649c08aa308de014463480810086057c0d3815d21a20dd46eb92ef0a4e08ec3c38df10ee210646f480c91bce0f5c21340518116457c0ba837522ba02aa021d381090a03e4034803b08de19e40458de51db6014c3e988c91faa378c89b820d012a3faa01cc7531fd5004e6f28dd71e6e23b4009875301920d82007c3db25e63462004c133178d00066c88001178e003c09d8dea8003003c6f58001070e37a406980e918d236442a280091bc60f6c01c83bf1bce10043a191a6807303a46348de90012378c1ed800f1bd636442a280ed1bba0e1c0698d190dae1dd4028842e801300246f280ed1bba00041c38de9017a0c4c1d88f5b06f6124c6f7900f0c5602c2004c0e918d2003c6f580011bd200e46f1800907a60f5c9f28de6801337a42018d9101d231a40078deb00020e1c05c88f90ede1db43a9875d0d9e035c666804300120d84237847506b9010e0748c6900be364201ccd9101d231a41c38de901a60f6c02088f90ede1db43a987490d9e45ac0318043012e347c2248ccd02be46f2007c0011bd2034c0078de5007231a403a80ed1bba364404d8de307b601046f7862b102e1db43ae86cf00bd02c631e8ac081373c9403ac0150001017e0698097185e122a01cc00101d200566c88331178d003e00083871bd247842438de31bde003c63480e901d62f1c4008ddd205218ac36481d50f46379c9f9858700461752007c0bd000237bc8f08de3090e0e1c6f480d307b6003c6ee80ed178e005402f8df100724fcc6f38c6d1009017e20384288073378c6f483db00020e1c069900f09e2379c20084270a7e0eda00acd910eda1b3c1e382ac801f00046f48091017a37bc243838704ae18ac00783b301dd003e84d87af1582165c31e40019bd237b400085431b2100066f680011bca003c6348d910102017c6f48405070e034c0c580150e1e3d4401c8bc701da3774028c62b1bdd005600a8de9080a01445e380ed1bba08cc1178de11bae083c3b6875d0d9e01d46f3831107ae0f1203acde901a602ec03a81b7208237dc10682bb08e6026a03ac3d307b63a9c18a8de280a3062c6f48405016200e603483871bd202e405a87530276210c09a8deb199a03e4033846f0cf21214382830b126900566f880151bba03b45e38d9100be0e1c6f480b900a201d43ec876b0f0600e4421813508de0ca203ac0151bba36440c580ed178e37a4202860900ea02c63c2852880eb0e1c05c875306ce314c2378d1f026a0ca2028cd911be202046f483870e1e18946f740158102017c6f48387046a18a43878d90801f00046f2805f1bda0e1c6f480eb1bba36440078de7010e00546f882350c521c3a00acde7062236440758ddd01d22f1c02f8de91bda10141c380d30c0600546f1805107a6109c3b6875d27510056202803d0fbe0f5486e876f0eda005499f87490eba08bc1d340519bce021c6c8818b01d637740748bc700be37a41c380511bae08bc3f080750e1d014602880eb1bba03a41c38de9016a08740db913b237608146f788010c5625fc19d8ac880eb161c31188b0801f03ac6ee8de9080a0e1c03a8d9101d2017c6f48405070e034c3b7876b0ea6093c0588e3d001e210c6b7836108de4e02127c0eb1bba03a45e38de9017a08d41178df11bae093c1e88035061637dc3e185870e9d093e0758ddd045e375c11a824f1be100066f6800106da379c18d849b18d203ac6ee8235045e37c46eb8ea7049f0284127449b9bda37a420285050dae1dd41078ddd01da364424d8bc68a0b37b4000836d1bce0c6c05a8505178e03b46ee8d91046a08bc6f88dd71d4e0f4c06b8515199a50240db8a8e8a0b364424dc3c7026a3332239c1631add0f1e6c88069017211ca1b6cde9080a02e41b6876f0eda1b1c3ae86cf078e377407580ed18d236445e383d701ae3334239c13b108637ac2478066878f0e1c6f48233046a08bc6f08df11bae0f1c63483d7036e469c6f1805708e62f1c24d82ad1b21126e05e80b506260ec401b837d1dce16449a744739862308a1e3cdd7043a3bca1d3c3c70f2a0cca1b6c3871bd2034c21383d718d203ac03a8ddc800337a46f68405000231a407480eb1bba083c5e380591b2237a420280d30ed638f409d88431ade45b46f5420f870e01d46f440019bd237b4202838701a602f404080011a3e016c0ca87930dc61dac3c5842707b6378c293846f08e640ac6f540018002364203ac8971bdd00060408de91bda10141c380bb00ea11bc1b680b100b200045e380ed1bba0e9c6f38713041a083c8208dd6874f01645e38ed927e60ecc2aa8def1da2008c457436d870e))) (q (q (ReplayFast.packedGroup 6 0x3b6c1c44043803a010a082c4470209062e06d90b282f30c5c535416f870a16aa0b1c50b08a1058629088fc823f0b2c08f41598ade30020a5d101014504ee2b68208826f022c1384061898a0182099c25504dd04a6166816e823f17bc82141198392129a078c2cd0dcd0366347922c81770d3c28f885901b102be08f89bc80e70ea40958cff073e33da028c05102a64c2c83681110216045458682871dea0704136882d0252073c099405180a63814078821102320a1c8a88073161a009c39b8617092e04dc01a853b17ca16ec40080bb11de02bc4b3897300a226c209bc0f1042204645868e050e6e125c1439151126a218c33c89930cd903c61068e0522a201cc58682af050e071c0e0819317de04dc61481fd191e04ec307803710e62ccc62f80f11b0634f40c6814b1e821b4c63e87be827745440398b0d00662f3c5d481dd0c2e125c40080bb136904de1438e27161a0abc15e82c31c2203ec1178037039e000440081b31ede1c5c7a981d10b0e06c451f413380e62c340138d11249e24cc54d84e71c4a385c73481c7135504a60db915100e62c34094813325ee1f4c33c81931192400c4008bb30c2e02ec4be413393ce0d02094cbe5052e0a6c97b872680e7009c763827d00e608640e382c303260a240298b0d038203ec0a98ba910a2185c24b8e7113262a92039c02704fa01cc0e38193057a0a341438ec70741046e9d188c880e7009c0394049859e0122077c673217d03b6449894281d7036c00740e9821e045c25340d78ac221d205cc4db09a2137c08a8298815317dc22c404f8182030c31040498a1e17d435c400d801a1454024804f25f1012600680b9103e094c05480b9103e14543569109259a00341298211079e00dc02480d7122e06e482093a70579012600680b9103e1ab428a91090d5e17e421c85a70422497c39b8b13079a0f3c3a7860f01ae4be47ba863c801b02e440f86ad0a2a4424006843906a2084439b8515103e1ab4884800d06a20cf405c834f0686084401b86a7092e012460e83cd0e9e18f43f380c90cda13a41ca40c983724552024c81f0d5a02e402480c881af080493440c981724b3428a85f91b4e1bdc06440bb8b123822054c4f71de901261e684f501760122006c0570a2a207c35685f901720034054843f017640b40ad890922ba4b343a780c91b4d03566128358819317e49248780817710fc27a931481534b341db805701521e041e684f50093404415f400d8a2a48d4006843f09f22e5446f400d903e1a9c064824b0d5a028c05c92cd0d5e003401182ab169a4ab43ed879b255a2d3412580a3064e015c8dd82bd05a201244d68a11175e29f2024d0c116c5003640f86ad064e02e496686af0d4e015c8dd82bd05a2092c05180490176035c06a800d023622f487340d787921a0c3e3879701ae190c47f89d1140a3d8206bd1a5143902ee1188ba0801b03540518baf017600345368a27283e190a06ac94d13be17a42f9858f165102ee7568baf14d901261558b4d10924ab405d8baf0091032628a9235103e1ab48848c2481772a0c53e8a751b2d02e661586ad01aa032428a9109017602840ac80b901ae220413382bc81af032405d822301ad038e5458b430352256a06bd35f01710356064821d0175032606483cf017213d404780d39dee2b7a064c0b909e20f3c1e684f5011e1454018801d11ae377c161888f1102028497c8c2b0d5a40449c4867902462b640778581120a0a1c0c2924e8173145427e80b90a2a13e422284fd0176029491a89f0817717e43c040b98a2a48d41e789f28163134c33840ab95ca070413a409b865a1384739839917e902560a182d1057d01d65c8868280d3132492a4063854e00ec3db405f80462602028c25f05960bac106827d16ee2f02024c9b70d1e26949668d0b11e100ee024863b0ad20124000803908de022c046807f0112023c00b8c8f17de384472e8d8301aa08dc01d805f1a7a39c40c680f71ae100ee1c28039009218ec0288001011a005c708823717de022464780d50116360c0478e5d00ba18c4237805f0076303c24784991cd239b4265819080bf030c06080490c761882028c08f002e39740448c8f0c6e0f5c7324049807211bc1c280490b0e0dcc5f3805101160234044808f002e323c5f78e111cba395c6c180d527f210243aa87531dc6459c69e82971c82063c47640518c5a012687080c10ad100e601c80491d9e02d43e94043805600c40bc403b9f66316201cc18517ba061433c8123054a0a9c14380491d9e3a7c7ec4015817e067465b803680271b341e240019b2200040098bc7002a347c0948f49199900566f7801500262f1c01d80391bd100ee0098bc7000237ac09b87b3199900e6072938108de06648b68f25100e37946f18ded081e0e2c61685430ea61dbc44b87d9084e377431283d51be21cc46f3401580262f1c0008015199a04dc6f58ff91e4a378c6b78ccd02c23df46f68039070a0ecc6f4840f01ca150c007807718d100e600086de802b004c5e380010f65004e03481350276210c6668deb01f200546f68013091e049c57380cd1fa24fcc6f18de7175a37a2009c069027637ac00a8ded026a33344218de5081e010c01c801318be11242308de3226e00f40cf8de11ade020c0c580dd00b20afc01d8f4d1bb24334634820d047a058c7c9403b861a) (ReplayFast.packedGroup 6 0x11483886a90106021c38d85f92646135c154812f03060fbc6c04183810602040c18c4b1706311c76c833f040104be0ba9381025e13d48a6412f810e020462e8b8d025e30f211ec8a311c108d60158033119e3c9a0d7c1af16ba4ae4029867305522c3411a823d03822f9415180f9006e2b8c129819908824cd2129c1af16ba08d411e82510ce6070495c82a917ca11f2128c015033108f611a81af16ba4ae402986731faa4b347024235835e2d7495c867305522c340e1819117ca27120d7c1af046a09443e887410f8e1c7c11e89b5142e130416882bd03de285c10287b516b50946011867f0d064d042528f0d11d108d60118b0d046a094433f868316924d0425281910fa60f7c4748287183d09463e88741047a06bc4da89512486285a11acb85047a240401189b512a2285c11a85f30c96143458b8885268244545ab423d84a22bb4011823d04a2094c5c2823104aa17c451587cb12a10956324926f145625442f8893884a7071c5a44251847a25445c28a2b136a06bc0d282510fa21d04437800d16b509460118a290d062cb400a88e8847b22ec01181c716922bb42f887e9162e005407a8521165a4d04193814f09720ad40b08ab8835f2e1454040b98cf609440d78023047a17cc12a87c70f2e02e2128c1af047a08d42f9820d0ae623cc7aa89510cee0944490835f0aba07b2128c0271e4e0a9c9f88fef260106be2f9820d04a2498c011864b152206bc4894251841a0944129826715da141c13787c715624b34522426f8996008c341426783c208f212ac683094a3c34593425384a208f41068573167619dc46042518be63d5205cc521022a15f419386bd0172104211ec251041a15cc7af82a727de4fc48dd909504a617cc106823d1eaa2b9c2994253814617cc1068573004619e41288f5f054e4fc40838ac7047a0b1c51b86830d761f1c328877712d1094611e820d049f21ac9668a90847b008c0518a5a846b008c16785f3041a15cc32580a30a1208d40138f5f054e4fc4127823d1d6d093e05185031eaa008c324867f0f8e1e5c2be832723b62b9c59d4235859e17cc011864b01463d5411a867f047b199c46042358a12028c2f987c70fa21e5c3a085770aba08d4047837714e1023e0478f6c846b028c1bb89a2837b06f42f88023047a08d416789f4846b06f44a585f10a0e08d211ec1bd120e17c4287823595222e920deca13135e2cdc53f894f0352096c7b6923909b906364cc84ad133d061e16e830681330b84180401381b60f5c009809880b739c469e8c8f1c4e36d47268c7d1cca016c0c38235236d02d66ff8df3074a2f2200dd287006d00560e38015003619e421b8edb09a2255c7dc8123119202d430f401b89a241f200ac015038e19e421b895701ea00540e3818d0cf210dc0138957156e006c24e93e71b69006e21b8679038e00544ab82870b4d00560e28015037a006c1438bdc8037455433c801b134206f400a8123054a180428f8bdd05f600ac0c6910d1292066c0ad8f990d6618044ce8c08837b006c300851f220a299a00dc015086e429433c81c706ae144c235810f126a006c0de8287044a1aaa0dec935050e022c05f8acf004e2cf414f40158a2610dc00a846b220221f200ac679086e3b6c0e3925d004e06f46659155214a0d5c3008ec9002a441443e4015886e49740ed818d221a0a2435982910b5e00544bd87f8837b19e421b8edb038e49748aa81bd214a3b8429c9204837b400c0de8cbd0ae1068e7468ea1073e30420c6c18d034616048aa418d847a4bac269867905521a040c6423d8346134c33c84370d42118c7c18fc300ae11a20d1c4d3251a1a8478a419d847a09442688fbf22ba00740ce823d0cf2110c7ea419d8066048c01581a315b219e4221849f033a094c068824f04a2135411e84d11f7e136430084ef09ea0fe435286b3133a1854482425384a208f42688fbf0cf2048c0d18ad90886127c1298601014213d43c04253847a110c33c801d1fa9094609184431f72171411ec01d005600c411e424f9ebe068e12781230cf2068c2218fb9050e09420d1c24f09a2135405184d9076a129433c84430246127c07d8107003a0c9c1438d7317ba419401d90e11996428c0d18fd517261574129863d19fa008c18485c708a61dec3cd857b16a9094e3008b3d05fa3c22127c01d005600c4127823d0901093e1ef8679024612841438443197a2f7211ec5811265013e00b84eb009d08ee00b8089011a022c35a912d1049013e25d804e846f157c2d88a60845f216498b4163865e4b4c0b1421d9112274c252907d06923124252907d20de08741f680fb064e015421c9101045e008c8a787370f361f349a1422f89722cba10ec889094a3c644e9420f9282143457f420996ee3afa100c9831582097496341d58512175c467418f88e206620b5c2cd1f5a20fa0b2c2c510dd052629a89cf11ed03d68008bbe811f0b2c2f9871f02d609ca027ce6908de022c0468089011e363470d8c9f03aa354c148828d1c0239e49b181b3031e4e0c68280f502ca1bd40a4858d0de63d4c027858722c1075673481d5050e34120eac08b1b1a459c37286cf011e3a6c0448c9f17da3a72002c08b011a02240a29393000907463318f9a839f1464404846c836f17c450d41b1804619fa0d7c2a7118d06661548be8832318b42b4418d886e)) (q (ReplayFast.packedGroup 6 0xaa495c81c704da233c254406d961a07f40688313239e07fc02e8065003a0c4c0e38c29025e255c113835706f2147c5dc4065961a07ac0e38c1480bb2c34464404b809600d4019802f063a008402e8737063e24cc1c080cf03ba033455180bd0dbe400c339839b09ce13a428c8b3e80bb012c010807b15560a3c801404b8e1a087c1028065004e0514154804b017a0df41bd8483090e403c43b805d09d621f42d3405d804e3f6414682a90526014422f404b80ca009c0a2804b06ea107420d83ff05ca087c102828d05160aa4036846f06f201740d7806f092e13aa037ca7b004e02d403780510c7a081c35691950d4901be0378073179902d62da85bd093a02a44de4073808a068c5cf8c13032a03cc11f8f4701ca2f12037c3ab00e501b68e7837f09ce13a494580b70c1e2a3202ec0b5083a106c20a83ff08de0de40d78a7b00da0174743858b1d1101b6606858b1815017615783a503463a8c74c819500ba386415d8d8901ee459c79a91e880bb011411f805d036617640fd87170e2a3d4c36d806f1f51012e10f820500ca0a3414582a9004e272c1be837b0b0e11bc24184870406454c8078877016a012c114806d1a9e0e945d5406d846e0e940368195034508de0138c0b09862f540c981b30c7a1ba47b98bb480db01741d281a31d46386420991611ea601b42334229808a3a1c7448bfb1d0a350c11f841303c6065403687e28407087c013806513960dec243848308de0df42c38205051a0a2c154848d1532403c0258203045242bc1239195050600543e286388453011431e81930752068c70a8e2b17fe37d40ca84050366039c94b4203873e0e741d48bcd1822348c0ca8405182620445eb916103663d4c3748467176e039c7b98be080cb080c829839b04060dec06682050552473c27384e9045201940338a8c84530814154820309ce0dec061905306fe4a248e78027054a32f40ec885908ae07ac0e48fdf0c7a117a101d1cf043e123c24182a504360df40678202843f1c341cd421b891e12342ca93ce84130e8c2b381ca840b1c3455541eb838a21620efc2a91b35061e9c4938082ef2de4104412f843e46ea076c45509cd036e3b080a92769010688080db021e2b7402040db869207240e1851300310106020852501d20d248898833038e144c40784f903421bc41e7831b1bf60a1c06d93c10d3e2654071863f1249036e30b88b719222a740764041821e218c08780e9022e232c1a49113101e144c41981c70ae60a1c02080db064a0dac41d40db8692444c40783b71f9a0c6c1dd4041861641f4252851322260e142248b7f09f22df472583cf06364a446fd8e55191a010419a87490da21dbc731860b0806036c1ed8d190b5a109a065c0cb05c6438414e411f911602a425d40878cca3f9a042c2c717a101fe167823680e30b6c28d405980ba01640f5404591a601fc022802300e101fe4698045010a1ea43e481b1118619a403f88cc810b021446688c300ff01fc1344085810e02142b285df118617a40e388388107178c9544081a12a2e240c3904080e3469483c9034808b08f442d804500e220e2022c821008a0b340418081010a096c097811f042a1a5c0b886ff0e7e3db2097c1a50089047e391873d1ed90116022880280e3047c03888b4823f0114401823d10b60b344708087010a1aa428885cf230e223446188d30a1e340a038c821047a216c0228803059a01c442388e10a1240ec0d487010dfe1cfc43788db0d4e17ec006919911a6223444f868f0bce2ec2038c045100601c445a92e711c101c603882c511c2020c0428509207606a437e86f90dfe1de4396873f0572195408f889f0fee2084353886f11b5047e470804500fe071c15481d504a101c611e885a8037145c0a9906d038a053c0ff882d00364cd48b292d8808b238411e804500e24b34154811f0106021c0408c870436360208fc071025e0204042886b10b620e40bb87390e3e047c10288da82ef22d4410825b254504be09784f5010602141548d78825f05dc09781df043705d495c41df810202141548c7282ef01c45e1412f80e22d1404180851afa22d404180851af6150c6ab407180e2145c097815302f904be038807f02ee077c6388439025e41240a889f083bf071c04380850146216c42388c311a60b1468141778a2e41dc0bb88b483070a1c136412f8a2e05f2038c0710bf64f52038c071116a236c053812f08462232097c083010e02146c38d7b043630846bf8d8b0c4e3622038c0710d4e22d40a980a7111a04bc42a8841014e020c0428691058a236c4468507207a17b43b287670e5a1f6c32282b882ef223446d812f91a6021c04083e50eca1e9439685ed010602142ef884710b6194c9a8407182ee08a2022c6a90a3a011411486a905f20204042807118360bb49188c7509ee13d490d8c79270230dc23d88aa80e3087c8384045847a4ae498c8045022a044483886a9010e0204042858306a60d641f583f118ee2da438c4045822a41c42f0851d26320114097818302ea094c410807104aa4ba413e407183be01c4040855883bf021c0408085246231dc5c68efd03be31ba12ac087010231fc6418b87071a48c4640425381020214320884b1056260c432885f0596096c3f289f8830714740be90710552020c042818323c635e20c1c083010e3602097c51d2632) (ReplayFast.packedGroup 6 0x1c340168011004e19cc154868b17a64b8c95c868700aa138c029810b0bba07043ab8737005e28fa025c05d0022012c493405d8022057c561804b85522f4c02540318bd6198c131816a805b00c46028011006200b4974870d004e293402e84bf1b6a2f146e882870272331202ec4e9002a13aa02bc057156500c60088027005a1fb497489830c8201740548a4d0062270c4918ac30046439c39d89b31eda294a018c027002200b402e80a9149a070c0e492e9130619042dd8031002e008c05d8a5113c22aec55484eb0976028c2f48b71249900c6013870d00620a1c29584eb083d017697480111306009c5598ac313c62af42b08068805b4ba438680111306009c04f8ab3005a0174015870b232214749818ac300ca2004143817b0b4e278c034855d2712061c273812c80d307b4529406580224ba404f802d0e1a01740159321232214ec0138fdf0c6a465c80b929f0cd9017600892e9097d00b6974809f005a464428e85571f7500b600892e9013e2acc02e870d0056005c01681b5038a019408a822e80cb1c34015849d0cee008c00b802d217e12ec0328289233a0d2c14882ff17fa04ac6a240658cee42fc1438321123d01760088ac300af02e44f1405584fa0804713404b8022009c1548031949a36d2017c01100564ba4552402b805a00ac25b8f0d097500b627484eb0cf210dc00a866f04f64bf2015c3ad1cd1007e33b9395018a167a00ecce1026a2f82008c01d0022051a00ec01d0022009c00f8677005600b41489172805b159c33b8a9905123e0c0e3845b17b20a045868145272608ea015c01f0cee4e14008815900563e0c0188017119208d485f402b805a007c01580110cee00741489395063200bc0258065217e1ab400a84e88097007c008801d05224e5432e867725f900b60089385072a007c008801d270a056401581930cee3e0c01882910b464e542ae865d051a009c19384a500aa015c85f802d113a0d5c539845d002a03fc12489a10c0213a42a8842d01360e4403483f900ea088c3e387970af229fc1778e3100962f8202ac65d25f900c672b8bef072e39a44438288805719dc15480ef1da21a0422a89bb0cbd007e015801f055203bc0588be8803f0154015938502de007401882951f06007c01383270022015c85f802d06ae147c02e81c1002a07ac52b93810cbe12942ae817b072201a403a87c70f2e15e453f81a5129d01a654581a512b5017602b938500b900c6144801f80aa00ac9c2816f003a004400f829b05223e0c72b8bef110e00c200fd385003a004400f828d1325007e00e80f900aa00ac0b79385002201a472b8bef15460e5c092801f1c2d01a600e802b270a004414a8f83110e0e52015d385003a01a401582950022160432f839526d203b2034c0110552264a02ac06900aa4e1400e801125d201b424e806f022a3fa41a98679052a1f02037d38500224ba42dc806d81523e441ca4069803a01a414481c30b02009c974809f01524e1414a806d01c6008c63588c9017e21c40fb8b0280db0a540e1858100ae4ba40548c6b11921fac05f88e310e207dc6e84069803a0a2414a8f8324aa0074144829525d200440348015086e4bf2034d385072a3e0c27486ad00cb015c034404f829202e432c404b872638da017d38500220e5200ec02b055200bc33b8679050e4e14008839509d200741d0402f809e160432f804f004e012c0a29385005600bc154806500221a4c40a404b804e4e14015802f0552013c032858100220a9487080c1009501960e1858100ae01b415290e101820192036c1c3028a019642c865e809f00bc02b93850022013c02ecfd502f20e52027d0bf005a07040f58956805f015c0178fe9005e0044027805702b2072a027c02b005e00b414393850382046c0f582a9002a01ec7ed402d80ae00b465a81cb0a3e10f2017c58106be1604008939503b6167c0e3805700560a1c154802700ba00bc061801706aa1874054811f009e13a4002405d8b02004401582a9270a012e454881480630e5c734402ba70a00444c9401f88c2139a00ec023016a2d72008c031003e012c18991cf004e004400e8145119100760258313004e473c02e801f00620074036837d00220a8410d82a91192023409b84cd11c500760088313239e015c55f4011862601748e780270056007403280112666272c1528595121d019602e8313239e009c032806d819e272c1bc87f480cb0c4c8f5801d00560df42b38227002a0822018c04b0626473c01893710626473c03240318cba012c7f080311db24e0428040318096007c091803106260df42b391cf217e159c32e801525f900c618991cf0186232200fc04b037200c418991cf003e019603284950cbd019600880cd024d007e18991cf00ca0df40ec82a3054a007c9d34065806200b402e8313239e009c4e5842b0549007e018802d003e0c4c1be837b14ce1a4c1ac405d8626473c032806d04220172036c06d083a2c3418980b706fe0324018801f01aa4a82036c01f161a0c4c1be837b250210dc316835880cb0c4c8e7806d017a0df41bd81c1002a01740328877182901b618991cf00da0334173922b02aa07fc02e406d862601bc5869385239e01b415e82c300e60a240e381c1051a015c464822706ae040c00a846900f713a4385845e80e70b0c1898b0d00aa03ec4f8406f961a)))) (q (q (q (ReplayFast.packedGroup 6 0x72c0dc81b51eaa06bc33b928115ce493c24a85a481c317c458240d589b64c22064c9ef0a1627f2062c4bd0a91009606280250d6214743f740c58a3a089481940c3809a0042060c309001a1d8200dc51702a64c2c0fa801b0a624d1c1ba40bf844205f202dc05b002101be013806f0a46053c0e08ba280df009c7e082df068e02fa017ca8b137e180447181c7014e2d5401781ad155e424c5a1811102161c2c5b285eb0b862d8c2b085750f2e1ee496f88b70e6e13dc88c402f838e2d540538523151626fc017870b16ca33d42f585c3018229240e2939700de1e7c3a082f505a20af40ff8a6e8183071c5aa89bf005e1c2c5b285c30bd62a2c0b2873916c61e5c2b08574805f2d0c0e38b550cc62a2c4df860107a6030409080a3155a4ab45b18623001a179452482c52452314489085c9005d03060538115139102fe013887f16ca030428a8b4312b6013459086010242318c05f887905f62e9c14488510a2a48d4a0581e88183178c5b140bf94920b2459881090a1a199434e847f22421c0459a85250b264a1205ec3b9002102ee02680a2816f20cc008402f880a1eb47c286ed0e72065c09f92a30466098401740b396ca24f45b1407b859e284a03bd0810489016e0e384df25da0942026c04d0c0212bc03b834300b602ca02ec69900ba05ca02dc04d0c0212bc052851f068639f4507805b13fe119202dc10f08ae1cda026c04d0686310c58084390b4e44047f7925f050e043c0d087370c2e30948dd8b5919fa01dc7da912d00b50136621930f079a0d0c2d384cf009a0034880851f1fde21fc0748115050e06847dd807b053902d61538ae681670eec1a1851f1fde2b6a03dc4390f1a01ec8dc940902b902c632e8932815f2b844c8898b13dd027e92e8fd48137284c26089ae811319cc343407ba022066c27d4075829e0582039c685002101be3fe857c80db0aa497684df144901a62fb9215068a21ec3b94065880a00ba02ec1c700ba43bc45c405d83824fbc0328037038e2e14459805c80cb071c55382a71ebe178407d80f9158a20a446e87090612008c67e405d854e46246b240578f3224ba02ac72b15d24694579405180820042003c0e7080a001a002c5670cee0d7c02885670cee008c33d8011038e070c0e48001054e0a1c27285411a0a001409d803718d621846a940518152071c0088001054e09f414392150392070c2b3867700861f1c0118661005a2dec0288055152227a43d640558022000414381c90386159c33b851d2016243a028c93f0e3a243a021c0230d0608740d8866900a2010c02a8ab7221a004408a81af1fde0ce4279405580a201547f7801080ab0154028804300461a0c252901707fa49d202ac0510086301c008405180a2008c0d886690d0623a41fe8afc808706c433480230d06010c2658b3a80871b14028801500461a0c25281b10cd2015426380570086285c05c8b4880ab2cdc023c0b91415010e1b981590086440421b804718764bea028c02315421a0a025c70b101a4caa022c0451bf900be0228702802f0114059400b808a1e4a003c0450dc100062b3802f0002005c33b804b00160dbc00388628097159c00080170cee4dd48b9836f10c500be0178001069a19dc2b381590b06001c413402f8cee12ac19d8001002e2a642b383af005e218a000c56700024e540c28e5702b2014402583ba80030004028921524623974732859b06e2159c02a83af076646342c28e4d0d3e0f54893898f00ba200202ac055076201442cd8001069239a4768837306e20194054854080cb39a4768805d1002063202ec1d30c390156028859b06e2159c33b918d27fe0a7a028c0010cee472405b8e650ace168490a923100aa0ebc1d8805080ab397490a85670bfe16147268efd0d3e0f548e9912715e101462b38ed1078223448518899005f04049a784ec80030004952802e800300042b38159272a395c005804b830a2fbc2c18e650096397420c875a8097100c1c2858727f20c443a8875d0d9e159c33b8a99009622640448c8f078a0d94049818a809704049a78b08800f4d3c1444001807600bc3018567242a0dc41b7859b0002399410e83850ae639a41d783b30b0a39345f785e107a200f40708e5d0e8e0c3c1ea868306661f343a5874d0d823cb436580070c5d00be2b39215070a15cc33b8e710b4247240c2837106de2fbc7328407043a39a41d785ff1c9a3bf41e8803d23a61d7c72e402d815e3e344ec826312d500ae20380ea803b042c5af401180220aa40154011802212fc00e402b805a00444c18ac1003a170c5598017032209a4238401d802200b45608983004e00bc33d802b003a01540e38289156601442f58f550fe22e940258169109a2454527850d03aa292a025c0551e9a1a3410c8c8f21023dc46c186b502ce242a00ec02b005a00440178ac11306190400e81c7156617ac0258263125220fc01880f10e72140c54f87970ec5012e008802714a50076143802b005e1c34008802d1582260c01387ed04fa08045f08ce1003a04e434187d10e8221bc529402b8022009c529802f0cf600440168ac11306009c131802b0512389c02a805302160144660868d03823dc45518ba921d100ae017867b0e1a00ac0168027050e012c13e82232041012e1438011130600b456082630e1a00746d2402f809600bc0088ac2805f) (ReplayFast.packedGroup 6 0x1c00689a7015226ba006c9a7001a015e00381c7135d00360068023000e26bc00889bd180e25ac4cd85ef098a1a0c3e3898511e60b3c030400d8022003426d80550386208c0e7400d849a008c0064055800e26ba006c9bd0d061f1c3d38007135e25ac4dc8005170a26d41c7896c800f017421c80070be2008c02187c70f2e46942bb855d2122428c5ab4007801a2bcc02187c70f2e001c2df91a4800f003401180430f8e1e5c8d28aef001a001c02a870914bd015602b802300ba00340038af7146a17ec40d8055059a24dc008852100e90156006805d0ae6001c00a8ad515c212c4335867f0f8e1e5c02f926300aa43ca02fc43925b1015e16286910046003402e8007002a010c3e38797011e2bcc56a85e5229e017c19380f500ad023e006805d0a32004440c8af680bb008c02187c70f2e4694006805d01c22bca02ec02300862a543e3404f804200d418d8323017a24cc272400d801a004400386011ba900f619b919c801b010c3e38797004646940278011000e010c3e38777011e070401e805d170a0034003867b0d6630aa02ec04d026200dc0ad908312aa2c6c87f8b2e807b001c02187c70022023c02686010cc2291c01e8c050ab6243402e869713ed01764868a470f921f1c2b980af0d7100f60038011009a013c047803d0022013c00380430f8e023c04f804d0382029401b80990146024452386fb0f9218043308515088e21fc1f9890d16ea0f3435c805d020a02846bb814302e22552050c4f515b214f202ecb750146010c3e787910f8e1bec0038573020e502402e8525128e23ec8c9893a8133001c05086010cf630ac28a86b3054e3d3404c93cb096902be0e88cc8813f001c008804d009e023c4ba803d800e071400880430f8e1ddc3cb8023064e00f42bc857d043a194434b844d1635023e0e28065814e148c0e088ac809f010c3e387970046469446a403d833a27c2003c03d143a00f400380430f8e1e5c01185730be602e40088f5f27e242442be832716ae4cac05a403d80861f1c3cb8023234900ae15386b1268a154c429400b8d620a9c18193f11e4e090c5514007807a001c0158c1900861f34360800b194e0192005c0430fa21d043e686c10e22001c05c853f007a013c1e98011070a306401580e7005a0bc417b824103120194754840701ca109c3b5800b00b22072032c0430f8e1e5c01e8c19234a2d82015c0430f8e1e5c01e8c190055001e01e800701ce15cc33080111716019429f80430f8e16a44f7804d014628343d6406593b201940088385007a30640738a21005a282c41b896b0bd6013c1e9804d00861f343e893390d821d040d586bf216e1b0c43782d3080e34240224065800e271a01ec007011e00f429f80b9138e023c01e853f0172241c047803d0a7e15cc0de801100861f443a087cf0f2202e431180e713b214241c2853f0cf606a441b80af12d60bdc179804d04b2098416a89fd107a2fdc03280c4811f023c06c8007148e025c07386610192028c04f40c98e16023c06c8007148e025c07380c8811f03640038a4700861f443a087cd0e22008c04b871f0f2e039c05c851d0022037404780ef234a13048eb825b227a079c16883e1012207348ff932515d640843d893ce81df008c4c881b71335037638580b881b3030c0f08023012e1e5c2b9892d01ba03641938ad081bb011c05c40d9a29e2852064c5730cc224b406487ac812f1f1c021408f8022008c02187c70f2e035453481b7234a2962027c03d008e010c3e887410f9a1b0438887c71832013c53481b714bd013e60c804f15ee06dc58f404f80220e1402789ef04be329c75486111cf6101c0728427048206243b5800b00b2202a027c00701ce06dc49589fd005a0f82023c0d5002100f60238011007a013426d884f00861f1c3cb80230afa0c9c83e403d80861f1c3cb8023009e00f48d2891a807b013c073890700861f443a087cd0e221f1c38f8797004617cc479918b0982475c7b6825b26ee44f4118857707c2084c0f3803d01ba025c2b182390daa075a027c0430fa21d043e38023000e013c06c808f01de26a413540ef8a1a266a06cc0d90a1a27f206cc0071716010c3e380e70cc2027e53c87ac809f29a428689d900861f1c0038ab1145900ae8d28a84800f00ac02187d10e821f3c3c887c7004615cc05c80e70cc2027c06c92cd009e0abc48189d5105e281c17982f709961e3c8258233032e3dec003409f80564b3405180c300af010c3e38797004646944ae402ba59a00ac02187c70f2e008c2b99389210615740a1809f00ae0034506857681db19843d686470c9e276c205932680af010c3e386fb0f2e008c2b985770d2e17c419583bd00ae03ae0848128805700ac04fc4390a3215cc04f867700861f1c3cb8023002206bc1fa91128057010c3e3802301ce03ac385802b00861f1c3bb80ed00861f443a080e7120e03bc53489cd107d03be02187c70eee008c03090ff0bd62802076c8e512c243fc4b1402b8e1614fc07385f3174a010c3e387770f2e008c015820f234a254c87f8b18805703b4262802a81db010c3e887410f8e1c7c534861105a20af40f787b480571a540738011070a17cc02187cd0d821f1c38f87970046330c0168c4111e62fc4909918b005644f2075c797234a15cc49687f304e5039e4358a9122fa0a1c08886990ae6)) (q (ReplayFast.packedGroup 6 0x1260028a8a808f00145b24045800a2be2021c005149100f60028b34805b00145a1402b800a2c82011c00512b500660028a02802f00144bb400f800a2d8a005c0051445001e0f18bea800b001c0058005001b00441538000800b003400380b700162e14006800b000a001c00882a71ebe203c0d080cb00ed00360058005000e008c33d80630021002e02187c7000a001c0118661038e07240e1800b0bc21a8c2fb85830c3600340168e2716f60a1c3d6814b0032028a005c007038e002c2818515001e2eec127802a801f001c28a8503038e010c3e3871f0cc227a400687ad0a2e1a3c4ed802d143a1374579400d800e071c127400b800e071c008867b000a002c00780690019003e0058007038607240e38011000a003c00b8a91038e2eec015c1c70022010c3e386610f5a1c8452382110231005e0a58060801f19ec006c6b30d49002e002867b00161acc8bd400b801a4ebc0058007038607240e380110232042c02e86f70c7a0a140c0400da75e002c00380b7038e072400880ad001a046488d810b01bd003600280a3259a291c02187c70cc227a443587ac8017001c0088005068a3c2c7e68011068a485405b80a3038e4b3452380430f8e198443587ad13d604648fc883511220f02002c007015200142fe800b13d600340089215068a3b2c048933d005a010c01587c70e3e172c01e8a88801b002c0028007001e030c006400f80522a42006c0070152002c4f5800500460034007804301da1f1a007c0970d2a27ac00b8cc313fa2c6c0078b1e802f1a544f5890712aa2564007c25d0d1201d448c4005800e071c00380a9004600441c18005002e00b4007802b943a28843448a16802f14443589033054e15fc8a385990cb60c147f18cfc801f00441c18007000a4d040e180171776010c3e380a9001a1984022800f15e600ac576404595120ba449892c2801f001c054802d00861f1c38f84dd00220e0c002821d070a070c00b8bbb0f9a1b0429f8023001a259431983fb084a108434d800f059600f2007c217001e257a01ec007150a21740e481c30d120174540402b8c0a220a00bc4db0911002e0e38007800e002c4a7802b007a005c023402b8056011400580070092221456b4049818600aa022c0450021011e02187c9000e2e8433089710d7101160038ba10046087400b802b009a198446086670cfa1f24509804915d100f600b800b000e00f2015c0170016001c015803d80f6253a015c023000e00ac01e8ba1000e263201ec00b000e2c8a015c017000e25c200bc00b0046001c4a7802b162a005c10e8b2b0cd619f43e3877721fd005e0058011001a005c1fe81c10fad00ae005800d002e001c46280ab0021005e0038b4f0046005c0038b37129e069c26586830f8e1f3c3c88007166e253c3308011009a2ba4a1186b70a9e1ca45a94017800e253c59b8509169e008c3308b15097a1a0c3e387cf0eee1e9c3c8801715d205fca11854f034e04249ed854d0d6e113c1ea8b530ca246a42ed40178046001c59b8b1500220e144a783d3097a1a0c3e787910dde1f1c3bb8509000e1e3c0d3810927b643fc2a68141027a113c202806b032a10d4199852d0f061d12005c02b000e2d4c5a788c5002e003400580250022008c0218f5f27de0a9c61387c70f9a015c0e08107021609b458a80a30eee1e9c3608453007a2ba45d489e51691002e0038a1316a609740058b851485002e0038b4f142607c41638a0d0046011428e8c27001625bc16886830f8e1c7c397821515f60ada022c011000e2e84011805721ce02ec9304017800e00ac011800d0cc2010c3e387cd0fa21c7c38886c10e82011c506807900b200441c28b4f142629fc04d8b5312ca3aa41658f6d25ba090430380830356062402280170eea1ccc21383dd05b1011e01580470c0230fc0e280a7000e2d3c5a9877f169219dc8ce822d271a227427b8aae808f00ac008810d02c2010c3e380070cc223145a78a7f16a62b3400d8b9d010500ae0278047009e1c2c08684590bc2464402187c700aa001c5d086610056174456687ac80571c2c8c8910f029a0044153802b0a62229a02ac04f0a3a1864966404f80aa013c586801a809f004402a804f01ea0584026815107d9013e02a85fb0382017c02b851722120714416867b009e01949aa8a311f0619e42728989079501960e281c111be0c540328fbe809f01542fd81c100be145c88481c5105a19ec8ce810d006e013c9aa934d011e026406789c11075026628b91090ff222fc20d84e50179023e13b809c80bf3f3410588dc80af001c252821d1e1a211202ac011259a001c02187c700ae309c02685d100a9015e02b80430f8e4b3433d80071742198405188450f5a17447af86af054e042c5a59147172e139409383ca80af010c3e88741001a1784496852300ae413444d4057800e2cdc00381ad1eda284a02ac0071742198449692610f59003602b800d00aa4b3433089b912d623cc3ff809680ab015402f800d0a7e00440e380b7135201340118813130e25ac4c885f50996439a02fc007135e25b40e388e7038e26a4006853f0146266c4b584bd13ba017a03ad2150021017e01190e6801b003402f89a680c3028c07483490031017e02a8979002202a44de81c700be26d400280390db1017e02187cd0d82008c4b58735137101761048004801b) (ReplayFast.packedGroup 6 0x150401780031ebe041c051870900622c3c027805900ca001c219800527e200242274031805600bc0018f5f020e1c240058057007a001c847800527e200263bd879b23ae02d406240078006009c0178f5f00ea1abc2fb81c30232000407c8a6309ca451c3db8007001100be0178b97000500be001803b004d006600b8003008e1c2400c8027130a02a45124019808e005c01780470e16000c0238709015214ec9f791bb001e005c015800506b600c400c806b00c207c41978e0c8063003c02380a9000a000c95e843301820112017c0a900061c240698a24802f0a9c001c05d008e00ac01780230092199401780b700ba0144166810900aa00c4001827d0132005c02b88d902ee0a1c5b6401785a20afc0a1802f016e005c01e405580a2026c5a3873910ae015a017c05100d200bc024802b008a19942858055001601e40fc82d100be4c2c021405f8092015400580ef001e01e4043872504be311202ac0490026010c04d82c513f21e6c02b805f001e505402a402f80ee017403480510022003c03e80c5010600bc04c80b900ae01c42db83c323b101f60089215000a00bc00780571526002a03bc0d3008501c62fe8b81155901a602e804680bf170c02a405d80ba004c021805d038e0014015806900ba30140518051001e1584038832700be01240228013013619943ee86ff0f5a1ce460285fb0a2a46741f983c30f5603241798023056603aa02fc013015e0b148ce805e80e3017460280a300a203c406b4069801e012402e81c7000a0b1499640638242114a02ec05d0e16002c03c8049014601440158057259200b202ec05d015a015c02880450092002c01580230126490403180a901923db439c8b671985018e02280930092096c0158051000a02ec4fd92d70e4a1934043405d80ae01440228049001600ac285825b0cca002c069809b013e01ec7594055838e0012028c051000a179400740038062000a028c00f0bd203ca025c143078613fa01fd24101e9006e0a185252371004e0188c05038e001400785610bca01e400d929b0cc602fc05b820d0046012401c802d0192012c34e84390e020af415f81c503de07fc0a1815b006e1eac47a8c3306160f0c01f80130a960392025c02d0056012405f8023038e001400785e500f2198c08480948063071c05f80b7000a01240118031008d00e601182cd009100c603c803100ad005e62b90fe8007000c0238003002e026413e804b0cca0144073803880a3031402b85b716f5012e00a802a8073026405b80ad0f5a1ce406f40178d8a000c05b8015000a092c03e800f00f2012c05687db0f5a00e43cd8739001624f402e8a55002d012e33a8070807326f402a909700c5000e00a800301521c2c06c8039009601440624039800a02dc01380ab015a035a001c00f161a000c31680050ac2028497b867501023c9c03f8327087e305c00883730775000e0408079161a00540628051011a00e4034807724823bd408c81c301fe03ec5f28679054a032416880030196199406e408d801e015c04685e9001502360568079011a00ac011800b0092330c962405180f2014400240818d5e0202025c675002a012a06bc00f00f2035a03fc57b0f3e1d0402b800b009203247b64051816e015c005807f0045005600a8051081a0042028c051002b19e400a843701ee045c7ea41018e6e02f207bc679002a10dc00892fd094503d6049827d01322dac44a40f3838e002a078c2c5009103be165804881a74b3405fc153017e147413c817c817f02fc0a980f2817f22ec07781530a2e02fc21f84ff09f64bdc95540bf8a2e03c435986a502a6034c27f84fb082e404405f82c081a701d4222844701a503c60a98ac481df03c428b8153018a071c00283d301e6011c076800f010603bc22583c321fa02ea079c01b057d03c645d804481df0014062855f008e03b40418b590e0d03b60238423005903a60e38b59257a020c30b8e71050e341a073c00b0bde011a072c51309f1038e06280050b62005c3848b58816302c43ea40b5816a3d7a036c06d002103462f88162802710040094041881a0102060c50b1671025647a8095122102de06080c3016d0306011850f008902de011850d0055023601380c88037006c061801b038e001404680d105a21c2405b801101822ad40b040c18cc6038a00dcb0d0036034416881c704961c2406080e380f20372046c00f0d1e023406882d10e12071c00286630bca006c06ec02d0092244401140d18b3a0b9c2fd86ad026609dc58680d104ae003c06e86ad015200145cd8eaf017617ec99080a9000a1c248a7879f0e82037e024883f0045037605480050d5a18e430980bc81b7129495b4005800a2d52060c005018101be002806e805f001401740b3800a02ca028c00500a1036600280da8083001402040cb800a219a064c00501c503160028b5c817b00145c740bb800a2c7205cc005173102de0028760815f001441840ad800a0aaa055c00505fd0296002827e80fb001403e40a1800a2d3204fc00502ad0276002860c813700145984099800a18fa04bc00519e9023e00289ec8107001445b407b800a2a5a03cc005255901de002929080eb0014471406b800a28f2032c0051649018e0028a8680c30014569405f800a297202ec00511e1016600289a480af00144df4055800a287a027c0051411))) (q (q (ReplayFast.packedGroup 5 0xc168867325d2004414f82a100124bb40ec84df09b2022495c8c5f00a6019c08585dd15922474066836f003d002600182d10ce60a8414f800321d6002400880070332005489584d90246049434f86a110a643a40da90e1275e4ae406780531e0a031c058822b22ca05d47b5400980060044339800125c2103495c801d18bd001e9738002800b077c001c003000a01040084005801200940078017005a00940118007007202dc0028009008a17c400180190cc6003400580130136144c21c80210b4e119408380db003623d2010c003000e00340058013008600940118017005a02dc00286630072002402285f1013610e42898019023a095c3ee87690dfe17ec1938021012218f40e08df704550086619804b07cd003610680250019005e00880030d0a009400b400f801e0084005400f804a083400740258006004401280d50059009600c80d300860b1404d8003000a002402285f1002a00f403a80110cc6141c3ed879b09664adc29284392216044c0808368801f00240074017802e0024010c019000e004c0118007015e02940028663016e026c34e8741000e069404b82f68033001c024401780120034005800f800e00143318023007e0112006c0090046002c0228093000e01240028663000601cc064800d112a096c02b400d8006144c21c85c116cd00260618002800f000c00a8027009a010400282a7170a4b9404d80070862023c062855f017a027405b8264800f1c241538003004e01041758007087642940718617010639c2003c2a700064b945c28f5f004e013427940038006001c02b80090b6e170c062800d0009002602b80070012002c12e800327de005c00c80052376425402181bb001d006600182a7004e001c31180010105005e00182a7004e0024003862300424a5400b800103862e14760938700f6384a00bc009000e000c9f7802b0cca015c00580172376425404d80188043000c1538057000e00245fc800a8033021402140178006001c05180170052001400780b701a6002400580571526010a00bc02b0a160112004c0570056071c00280070b86002402280e10f3a1e443be87690a1602ec00b86910c46000c0288edf0592008c01280ed005a0f8c16b83c3007a145c21f84f90a4a04842a340178012011400381c7000a170c31180510a160cbc070879d0efa005c02180ed017e0fa401180d702da018a00bc003004e001c31192bd01d2034421983fd007900260048665005500260048057004602dc001806f00860b2404d80070c4601443ed879b038e02cc002400985f2029c5e5800904da00d4019802114dd002604581be800f011c00b8019005e) (ReplayFast.packedGroup 3 0x4ae47828c3f00a606143398005085614bc01b400580060224005801325721a840c2800f000e03ec08580fd000a1e3427d40058016001c00691af27ce36d400281e51779004e001800f0ce60a8c14f819f1911003e00192e100210036001801125c2000c0068289021600443398b5f15964c040008f05030a07cc0c188c90a5d0036001800d25d226f4007800b0012001c00981c7132e1fec4d78b6f0bd625e44528f848027000c00780110ce6004c97087a08027000c008800100d9003e0018011002a4b9402d840d001d00360068011000e028c284850725ca0134475400f80da0662006c007134d002e45180028013)) (q (ReplayFast.packedGroup 1 0xaa4001800f031e000c0098185001e003400592e90ce6002495c8001054239045f1806703ca1a3470f400180060044044869f25d2002c00981b50002) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27166 : (runProg 6 (evenMask 217) (s27166,get4 s27166 0) p27166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h91 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4116,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1060,Z5282,Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R Z6864 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z7628 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1232,(R (R Z5646 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2216,Z6985,Z2216,Z2216⟩,⟨(R (R Z3094 u28 28) u64 64),Z7807,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4932,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5759,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7166 u104 104),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3458⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5136 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1816,Z6713,Z1816,Z1816⟩,⟨(R u82 Z2596 82),(R Z7356 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1112,(R (R Z5311 u63 63) u127 127),Z1112,Z1112⟩,⟨Z2033,(R Z6891 u28 28),Z2033,Z2033⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7689 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z289,Z4593,Z289,Z289⟩,⟨(R u91 (R Z1390 u89 89) 91),Z5673,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2239,(R Z7038 u80 80),Z2239,Z2239⟩,⟨(R u126 Z3202 126),(R (R Z7846 u104 104) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4990 u63 63) u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u65 Z1703 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2393 126),Z7223,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3530⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,(R Z6749 u80 80),Z1832,Z1832⟩,⟨(R Z2661 u116 116),(R Z7438 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4411,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),(R Z6915 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7739 u28 28) u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4688,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5706 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2256,(R Z7073 u80 80),Z2256,Z2256⟩,Z3335⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5026,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1746,(R (R Z5851 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2459,Z7266,Z2459,Z2459⟩,Z3619⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5222,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z6788 u80 80) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2678,(R (R Z7459 u80 80) u116 116),Z2678,Z2678⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1199,Z5608,Z1199,Z1199⟩,⟨Z2177,(R Z6942 u80 80),Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7759 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4731 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1584 91),(R (R Z5737 u63 63) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2285,(R Z7126 u116 116),Z2285,Z2285⟩,Z3388⟩,⟨⟨Z653,(R Z5063 u84 84),Z653,Z653⟩,⟨Z1787,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1787,Z1787⟩,⟨(R u57 Z2512 57),(R Z7301 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3668⟩,⟨⟨Z977,Z5256,Z977,Z977⟩,⟨Z1942,(R Z6837 u116 116),Z1942,Z1942⟩,⟨Z2772,(R Z7588 u28 28),Z2772,Z2772⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4140 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1074 u117 117),Z5296,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1990 7),(R Z6874 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2832,Z7637,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5651 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2221,(R (R Z6996 u28 28) u104 104),Z2221,Z2221⟩,⟨(R Z3120 u122 122),(R Z7811 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u12 Z453 12),Z4966,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5770 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2364 62),Z7175,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨(R u7 Z713 7),(R Z5142 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1820,Z6723,Z1820,Z1820⟩,⟨Z2619,(R (R Z7390 u104 104) u116 116),Z2619,Z2619⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4206,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1121 82),Z5518,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2053,Z6895,Z2053,Z2053⟩,⟨Z2888,(R Z7696 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z294,(R (R Z4618 u63 63) u127 127),Z294,Z294⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5691,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2244,Z7049,Z2244,Z2244⟩,(R u126 Z3302 126)⟩,⟨⟨(R u12 Z547 12),(R (R Z5001 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1723,(R Z5803 u117 117),Z1723,Z1723⟩,⟨(R (R Z2425 u45 45) u63 63),Z7241,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3547⟩,⟨⟨Z774,(R Z5178 u84 84),Z774,Z774⟩,⟨Z1836,Z6757,Z1836,Z1836⟩,⟨Z2665,(R (R Z7445 u28 28) u80 80),Z2665,Z2665⟩,Z3805⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4420 u63 63) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1165 71),(R (R Z5586 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6923,Z2136,Z2136⟩,⟨(R u57 Z2939 57),(R Z7744 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1510 62),Z5712,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2260 12),Z7095,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3357⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨Z1752,(R (R Z5856 u63 63) u127 127),Z1752,Z1752⟩,⟨(R Z2477 u64 64),(R Z7273 u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3635⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5235,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R Z1895 u45 45),(R Z6813 u104 104),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2682,(R (R Z7472 u80 80) u116 116),Z2682,Z2682⟩,Z3860⟩⟩,⟨⟨⟨Z141,Z4477,Z141,Z141⟩,⟨Z1206,(R (R Z5616 u63 63) u127 127),Z1206,Z1206⟩,⟨(R Z2186 u122 122),(R Z6961 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),(R (R Z7764 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4908 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1603 u127 127),(R (R Z5742 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2293 u76 76),Z7137,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3427⟩,⟨⟨Z663,(R Z5071 u84 84),Z663,Z663⟩,⟨Z1791,Z6049,Z1791,Z1791⟩,⟨(R u121 Z2541 121),(R (R Z7305 u80 80) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3677⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R Z5264 u117 117),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1950,(R (R Z6843 u28 28) u104 104),Z1950,Z1950⟩,⟨(R u62 Z2781 62),(R (R Z7592 u28 28) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4172 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1086,Z5301,Z1086,Z1086⟩,⟨(R u7 Z1996 7),(R Z6881 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u63 63),(R (R Z7650 u28 28) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z247,Z4564,Z247,Z247⟩,⟨(R u91 Z1375 91),(R Z5659 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2225,(R Z7000 u28 28),Z2225,Z2225⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7822,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),Z4977,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7189 u80 80),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3512⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,(R Z6733 u80 80),Z1824,Z1824⟩,⟨Z2651,(R (R Z7413 u28 28) u80 80),Z2651,Z2651⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4240 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z5532,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,⟨(R Z2902 u64 64),(R Z7716 u116 116),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1459,Z5696,Z1459,Z1459⟩,⟨Z2248,Z7056,Z2248,Z2248⟩,(R u126 Z3306 126)⟩,⟨⟨(R u12 Z553 12),(R Z5008 u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1734,Z5814,Z1734,Z1734⟩,⟨(R u109 Z2429 109),Z7247,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3609⟩,⟨⟨Z811,(R Z5184 u84 84),Z811,Z811⟩,⟨Z1848,Z6763,Z1848,Z1848⟩,⟨Z2670,(R (R Z7449 u28 28) u80 80),Z2670,Z2670⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z5596,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,Z6928,Z2161,Z2161⟩,⟨(R u57 Z2945 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4716 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1553,(R (R Z5716 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2270,Z7101,Z2270,Z2270⟩,Z3375⟩,⟨⟨(R u109 Z632 109),(R (R Z5050 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1756,Z5860,Z1756,Z1756⟩,⟨Z2486,(R Z7286 u104 104),Z2486,Z2486⟩,Z3644⟩,⟨⟨Z940,Z5241,Z940,Z940⟩,⟨(R Z1920 u117 117),Z6818,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2686,(R (R Z7484 u80 80) u116 116),Z2686,Z2686⟩,Z3864⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4488,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1217,Z5633,Z1217,Z1217⟩,⟨Z2194,Z6971,Z2194,Z2194⟩,⟨(R u121 Z3047 121),(R (R Z7768 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4919 u84 84),Z387,Z387⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5748 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2332 109),(R Z7143 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3443⟩,⟨⟨Z676,(R Z5121 u84 84),Z676,Z676⟩,⟨Z1797,(R Z6333 u80 80),Z1797,Z1797⟩,⟨(R Z2556 u117 117),Z7325,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3692⟩,⟨⟨Z1032,Z5268,Z1032,Z1032⟩,⟨Z1969,(R Z6847 u28 28),Z1969,Z1969⟩,⟨(R u62 Z2789 62),(R Z7596 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4180 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1103 82),(R Z5307 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2019 71),(R Z6886 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7680 u104 104) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4582,Z270,Z270⟩,⟨(R u91 Z1386 91),Z5665,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2233,Z7016,Z2233,Z2233⟩,⟨(R u62 Z3192 62),(R (R Z7835 u104 104) u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z488 u76 76),Z4986,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5783 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2386 126),(R Z7198 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3522⟩,⟨⟨(R u71 Z742 71),(R Z5155 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,Z6741,Z1828,Z1828⟩,⟨Z2657,(R Z7430 u80 80),Z2657,Z2657⟩,Z3778⟩⟩,⟨⟨⟨Z35,(R (R Z4251 u63 63) u127 127),Z35,Z35⟩,⟨(R u7 Z1143 7),Z5549,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6907 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7728 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4680 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1472,(R (R Z5701 u63 63) u127 127),Z1472,Z1472⟩,⟨(R u12 Z2252 12),(R Z7069 u80 80),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3321⟩,⟨⟨(R u12 Z561 12),Z5014,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1740,Z5844,Z1740,Z1740⟩,⟨(R u109 Z2438 109),(R Z7253 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3615⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1866 u104 104),(R Z6780 u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2674,(R Z7453 u80 80),Z2674,Z2674⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1187,(R Z5604 u117 117),Z1187,Z1187⟩,⟨Z2169,(R Z6937 u80 80),Z2169,Z2169⟩,⟨(R u121 Z2955 121),(R Z7753 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4724,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5733,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2276,Z7120,Z2276,Z2276⟩,Z3382⟩,⟨⟨(R u109 Z641 109),(R (R Z5055 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1762,Z5866,Z1762,Z1762⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z7296 u80 80),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3651⟩,⟨⟨(R u91 Z958 91),(R (R Z5246 u63 63) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1931,Z6828,Z1931,Z1931⟩,⟨Z2735,Z7571,Z2735,Z2735⟩,Z3875⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4500 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1228,(R Z5639 u117 117),Z1228,Z1228⟩,⟨Z2206,Z6979,Z2206,Z2206⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z7792 u116 116),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4925,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1637,(R (R Z5752 u63 63) u127 127),Z1637,Z1637⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7153 u104 104),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3451⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5126 u63 63) u84 84) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1808,(R Z6495 u28 28),Z1808,Z1808⟩,⟨(R Z2584 u18 18),(R Z7333 u28 28),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3710⟩,⟨⟨Z1046,Z5274,Z1046,Z1046⟩,⟨(R Z1974 u104 104),Z6856,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2812 126),(R Z7613 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4119 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,Z5283,Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6865,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R Z7633 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4512 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1233 u84 84),(R Z5648 u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2217,Z6986,Z2217,Z2217⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7808 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4933 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1654 u94 94),(R (R Z5760 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2348,Z7167,Z2348,Z2348⟩,Z3469⟩,⟨⟨Z705,(R (R (R Z5137 u63 63) u84 84) u127 127),Z705,Z705⟩,⟨Z1817,Z6715,Z1817,Z1817⟩,⟨(R u82 Z2605 82),(R (R Z7360 u28 28) u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1114 82),(R (R Z5312 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,⟨Z2878,(R (R Z7692 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z291,Z4594,Z291,Z291⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5676 u117 117),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2241,Z7040,Z2241,Z2241⟩,⟨(R u126 Z3207 126),(R (R Z7848 u104 104) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u91 Z535 91),Z4991,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u65 Z1704 65),Z5799,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2394 126),(R Z7225 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩,⟨⟨(R u71 Z751 71),(R Z5173 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,Z6751,Z1833,Z1833⟩,⟨(R Z2662 u116 116),(R (R Z7439 u80 80) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),Z6919,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7741 u28 28),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4691 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5707 u63 63) u127 127),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u12 Z2257 12),(R Z7078 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3337⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨Z1749,(R (R Z5852 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2463,(R Z7267 u104 104),Z2463,Z2463⟩,Z3620⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5229,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1871,(R Z6789 u80 80),Z1871,Z1871⟩,⟨Z2679,(R (R Z7463 u80 80) u104 104),Z2679,Z2679⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4474,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1200,Z5610,Z1200,Z1200⟩,⟨Z2180,(R (R Z6944 u80 80) u116 116),Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7760 u28 28) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4732 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1585 91),(R Z5739 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2290 u76 76),Z7127,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3390⟩,⟨⟨Z654,(R Z5064 u84 84),Z654,Z654⟩,⟨Z1788,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1788,Z1788⟩,⟨(R u57 Z2516 57),(R (R Z7302 u80 80) u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3670⟩,⟨⟨Z980,(R (R Z5257 u63 63) u127 127),Z980,Z980⟩,⟨Z1945,(R Z6839 u28 28),Z1945,Z1945⟩,⟨(R u62 Z2774 62),(R Z7589 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4145 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1075 u117 117),(R (R Z5297 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z6876 u104 104) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2847 u63 63),Z7642,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4548,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z1372 91),(R (R Z5652 u63 63) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2222,(R Z6997 u28 28),Z2222,Z2222⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7813 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z472 90),Z4967,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1659,Z5771,Z1659,Z1659⟩,⟨(R u62 Z2365 62),(R Z7178 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩,⟨⟨(R u7 Z714 7),(R Z5143 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,Z6724,Z1821,Z1821⟩,⟨Z2620,(R Z7391 u104 104),Z2620,Z2620⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4207,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),Z5519,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2054,(R Z6896 u104 104),Z2054,Z2054⟩,⟨Z2897,(R Z7710 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z295,(R (R Z4619 u63 63) u127 127),Z295,Z295⟩,⟨(R u91 Z1427 91),(R (R Z5692 u63 63) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2245,(R Z7051 u116 116),Z2245,Z2245⟩,(R u126 Z3303 126)⟩,⟨⟨(R u12 Z548 12),Z5002,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1724,(R (R Z5806 u63 63) u127 127),Z1724,Z1724⟩,⟨(R Z2426 u63 63),(R Z7243 u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3550⟩,⟨⟨(R u12 Z775 12),(R Z5180 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1837,(R Z6759 u104 104),Z1837,Z1837⟩,⟨Z2667,(R (R Z7446 u28 28) u80 80),Z2667,Z2667⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4423,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z5588,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,Z6924,Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z7745 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4706 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1515 62),(R Z5713 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2261 12),Z7096,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3359⟩,⟨⟨(R Z625 u45 45),(R (R Z5041 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1753,(R Z5857 u117 117),Z1753,Z1753⟩,⟨(R Z2478 u64 64),(R Z7276 u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3639⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5236,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1897 u45 45),Z6814,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2683,(R (R Z7477 u80 80) u116 116),Z2683,Z2683⟩,Z3861⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4478,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1207,Z5618,Z1207,Z1207⟩,⟨(R Z2187 u122 122),Z6962,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3021 57),(R Z7765 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4910 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,(R Z5743 u117 117),Z1606,Z1606⟩,⟨(R Z2294 u76 76),Z7138,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3430⟩,⟨⟨Z667,(R (R (R Z5072 u63 63) u84 84) u127 127),Z667,Z667⟩,⟨Z1792,Z6059,Z1792,Z1792⟩,⟨(R u121 Z2542 121),(R Z7306 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3689⟩,⟨⟨(R Z995 u28 28),Z5265,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1956,(R Z6844 u28 28),Z1956,Z1956⟩,⟨(R u62 Z2783 62),(R Z7593 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4176 u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1098 u18 18),(R (R Z5302 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1997 7),(R Z6883 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,(R Z7651 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z267,Z4566,Z267,Z267⟩,⟨(R u91 Z1376 91),Z5661,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2226,Z7003,Z2226,Z2226⟩,⟨(R u62 Z3181 62),(R Z7823 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z484,(R (R Z4978 u63 63) u127 127),Z484,Z484⟩,⟨(R u65 Z1689 65),Z5777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7191 u80 80),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3515⟩,⟨⟨(R u7 Z722 7),(R Z5148 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,Z6735,Z1825,Z1825⟩,⟨Z2652,(R (R Z7421 u80 80) u116 116),Z2652,Z2652⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4244,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z5535,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2904 u64 64),(R Z7721 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4670 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,(R (R Z5697 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u12 Z2249 12),Z7057,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u12 Z555 12),Z5009,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1735,(R (R Z5815 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u109 Z2431 109),(R Z7248 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3610⟩,⟨⟨(R u1 Z823 1),(R Z5185 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1853,(R Z6764 u80 80),Z1853,Z1853⟩,⟨Z2671,(R (R Z7450 u28 28) u80 80),Z2671,Z2671⟩,Z3823⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4456 u117 117),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1174 71),(R (R Z5597 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,(R Z6934 u80 80),Z2162,Z2162⟩,⟨(R u57 Z2946 57),(R Z7750 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R (R (R Z4719 u63 63) u117 117) u127 127),Z334,Z334⟩,⟨Z1555,Z5723,Z1555,Z1555⟩,⟨Z2271,Z7103,Z2271,Z2271⟩,Z3376⟩,⟨⟨(R u109 Z635 109),(R Z5051 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1759,(R (R Z5861 u63 63) u127 127),Z1759,Z1759⟩,⟨(R Z2501 u104 104),(R Z7288 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3645⟩,⟨⟨(R Z941 u27 27),Z5242,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1924,(R Z6819 u28 28),Z1924,Z1924⟩,⟨Z2689,(R (R Z7488 u80 80) u116 116),Z2689,Z2689⟩,Z3866⟩⟩,⟨⟨⟨Z164,Z4490,Z164,Z164⟩,⟨Z1222,(R Z5634 u117 117),Z1222,Z1222⟩,⟨Z2196,(R Z6972 u28 28),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7777 u104 104),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5749 u63 63) u117 117) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u109 Z2334 109),(R Z7147 u104 104),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3445⟩,⟨⟨Z678,(R Z5122 u84 84),Z678,Z678⟩,⟨Z1799,(R Z6411 u28 28),Z1799,Z1799⟩,⟨Z2560,Z7326,Z2560,Z2560⟩,Z3694⟩,⟨⟨Z1038,Z5270,Z1038,Z1038⟩,⟨(R Z1971 u104 104),Z6849,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2790 62),(R Z7607 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4184 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R Z5308 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6888,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2874 u117 117),(R Z7683 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z271,Z4584,Z271,Z271⟩,⟨(R u91 Z1387 91),(R Z5668 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2235,(R Z7017 u104 104),Z2235,Z2235⟩,⟨(R u62 Z3193 62),(R Z7838 u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z493,(R Z4987 u117 117),Z493,Z493⟩,⟨(R u65 Z1698 65),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2388 126),(R Z7199 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3524⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R Z6743 u104 104),Z1829,Z1829⟩,⟨Z2658,(R (R Z7434 u28 28) u80 80),Z2658,Z2658⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4372,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R (R Z5550 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2926 u116 116),Z7729,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4682,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1487,(R Z5703 u117 117),Z1487,Z1487⟩,⟨Z2253,(R Z7070 u80 80),Z2253,Z2253⟩,Z3326⟩,⟨⟨(R u12 Z564 12),(R Z5017 u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1741,(R (R Z5846 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u109 Z2440 109),(R Z7254 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3616⟩,⟨⟨(R u65 Z849 65),(R Z5190 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6782 u80 80),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2675,(R Z7454 u80 80),Z2675,Z2675⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1193,Z5605,Z1193,Z1193⟩,⟨Z2171,(R Z6939 u80 80),Z2171,Z2171⟩,⟨(R u121 Z2956 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4727 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1580 91),(R Z5734 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2279,Z7121,Z2279,Z2279⟩,Z3384⟩,⟨⟨(R u109 Z644 109),(R (R Z5056 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1763,(R (R Z5867 u63 63) u127 127),Z1763,Z1763⟩,⟨(R (R Z2506 u80 80) u104 104),(R (R Z7297 u28 28) u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3661⟩,⟨⟨(R u91 Z961 91),Z5247,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,(R Z6829 u28 28),Z1937,Z1937⟩,⟨Z2740,Z7577,Z2740,Z2740⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4502,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1229 u84 84),Z5640,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,(R Z6982 u28 28),Z2207,Z2207⟩,⟨Z3071,(R Z7798 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1639,Z5754,Z1639,Z1639⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7156 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3452⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5132 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1813,(R Z6527 u116 116),Z1813,Z1813⟩,⟨(R Z2585 u18 18),(R Z7338 u104 104),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3712⟩,⟨⟨Z1049,Z5275,Z1049,Z1049⟩,⟨Z1975,(R Z6858 u104 104),Z1975,Z1975⟩,⟨(R u126 Z2813 126),Z7617,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4124 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),Z5292,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6867 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z7634,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4516,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1234 u84 84),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2219,(R Z6993 u28 28),Z2219,Z2219⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7809 u104 104),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z436 u89 89),Z4935,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5768,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u62 Z2360 62),(R Z7168 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3498⟩,⟨⟨(R u7 Z707 7),(R Z5138 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z6716 u80 80),Z1818,Z1818⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7378 u104 104),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4200,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1115 82),Z5515,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2046,Z6893,Z2046,Z2046⟩,⟨Z2884,(R Z7693 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z292,Z4598,Z292,Z292⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5678,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2242,Z7042,Z2242,Z2242⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7851 u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u91 Z538 91),Z4995,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1706,Z5800,Z1706,Z1706⟩,⟨Z2401,(R Z7238 u28 28),Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u12 Z770 12),(R Z5176 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1834,Z6753,Z1834,Z1834⟩,⟨(R Z2663 u116 116),(R (R Z7442 u80 80) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4416,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R (R Z5580 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6920,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2937 57),(R Z7742 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4692 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1504 62),Z5710,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u12 Z2258 12),(R (R Z7080 u80 80) u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3351⟩,⟨⟨Z602,Z5036,Z602,Z602⟩,⟨Z1750,Z5854,Z1750,Z1750⟩,⟨Z2472,Z7268,Z2472,Z2472⟩,Z3632⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5233,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1893 u45 45),(R (R Z6791 u80 80) u116 116),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2680,(R Z7468 u80 80),Z2680,Z2680⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4475,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1202,Z5614,Z1202,Z1202⟩,⟨(R Z2183 u122 122),Z6959,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4904 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1590 91),Z5740,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2291 u76 76),(R Z7133 u28 28),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3424⟩,⟨⟨Z657,(R Z5067 u84 84),Z657,Z657⟩,⟨Z1789,(R (R Z5872 u63 63) u127 127),Z1789,Z1789⟩,⟨(R u57 Z2518 57),(R Z7303 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3671⟩,⟨⟨Z989,Z5258,Z989,Z989⟩,⟨Z1948,(R Z6840 u28 28),Z1948,Z1948⟩,⟨(R u62 Z2777 62),(R Z7590 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4152 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R Z6877 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,(R Z7644 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4551 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u91 Z1373 91),Z5653,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2223,(R Z6998 u28 28),Z2223,Z2223⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7815 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z473,(R Z4975 u117 117),Z473,Z473⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2367 62),(R Z7183 u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩,⟨⟨(R u7 Z716 7),(R Z5145 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z6725,Z1822,Z1822⟩,⟨Z2623,(R Z7393 u116 116),Z2623,Z2623⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4232,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R (R Z5520 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2055,Z6897,Z2055,Z2055⟩,⟨(R Z2899 u64 64),Z7712,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z296,Z4656,Z296,Z296⟩,⟨(R u90 Z1433 90),Z5693,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2246 12),(R Z7053 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u12 Z550 12),Z5005,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1726,(R (R Z5810 u63 63) u127 127),Z1726,Z1726⟩,⟨(R (R Z2427 u45 45) u63 63),Z7244,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3589⟩,⟨⟨(R u12 Z777 12),(R Z5181 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1838,Z6760,Z1838,Z1838⟩,⟨Z2668,(R (R Z7447 u28 28) u80 80),Z2668,Z2668⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4424,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),Z5591,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2157,Z6925,Z2157,Z2157⟩,⟨(R u57 Z2942 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4707 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),Z5714,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u12 Z2262 12),(R Z7097 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3372⟩,⟨⟨(R u109 Z629 109),(R Z5043 u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1754,(R Z5858 u117 117),Z1754,Z1754⟩,⟨(R Z2480 u64 64),(R Z7278 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3641⟩,⟨⟨Z917,Z5237,Z917,Z917⟩,⟨(R u109 Z1899 109),(R Z6816 u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2684,(R (R (R Z7481 u80 80) u104 104) u116 116),Z2684,Z2684⟩,Z3862⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4485,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1210,(R (R Z5624 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2188 u122 122),Z6964,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3032 57),(R (R Z7766 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4914 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1608,(R (R Z5746 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u109 Z2323 109),Z7139,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3433⟩,⟨⟨Z669,(R (R (R Z5114 u63 63) u84 84) u127 127),Z669,Z669⟩,⟨Z1793,Z6127,Z1793,Z1793⟩,⟨(R u121 Z2547 121),Z7320,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z5266,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1957,(R Z6845 u28 28),Z1957,Z1957⟩,⟨(R u62 Z2786 62),(R Z7594 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4177 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1100,(R Z5303 u117 117),Z1100,Z1100⟩,⟨(R u71 Z2016 71),Z6884,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2858,(R Z7665 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z268,Z4568,Z268,Z268⟩,⟨(R u91 Z1377 91),(R (R Z5662 u63 63) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2230,(R Z7007 u116 116),Z2230,Z2230⟩,⟨(R u62 Z3182 62),(R (R Z7825 u104 104) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4979,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1692 65),(R (R Z5778 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7192 u28 28) u80 80),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),(R Z5150 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,Z6737,Z1826,Z1826⟩,⟨Z2655,(R Z7423 u80 80),Z2655,Z2655⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R (R Z5541 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),(R Z6902 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2908,(R Z7723 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4671 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1469,Z5699,Z1469,Z1469⟩,⟨Z2250,Z7059,Z2250,Z2250⟩,Z3318⟩,⟨⟨(R u12 Z557 12),Z5010,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1736,(R (R Z5816 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2432,(R Z7250 u28 28),Z2432,Z2432⟩,Z3611⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1859,(R Z6774 u104 104),Z1859,Z1859⟩,⟨Z2672,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2672,Z2672⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4459,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),Z5599,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z6935 u80 80),Z2164,Z2164⟩,⟨(R u57 Z2947 57),(R Z7751 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1556,(R (R Z5724 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2273,(R Z7105 u116 116),Z2273,Z2273⟩,Z3378⟩,⟨⟨Z637,(R (R (R Z5053 u63 63) u117 117) u127 127),Z637,Z637⟩,⟨Z1760,(R (R Z5862 u63 63) u127 127),Z1760,Z1760⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7292 u116 116),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3647⟩,⟨⟨(R Z942 u27 27),(R Z5243 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1925,(R Z6824 u104 104),Z1925,Z1925⟩,⟨Z2691,Z7567,Z2691,Z2691⟩,Z3868⟩⟩,⟨⟨⟨Z180,Z4492,Z180,Z180⟩,⟨Z1223,Z5636,Z1223,Z1223⟩,⟨Z2198,Z6975,Z2198,Z2198⟩,⟨(R u121 Z3058 121),(R Z7780 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4923,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5750,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u109 Z2336 109),Z7148,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3446⟩,⟨⟨Z683,(R Z5124 u84 84),Z683,Z683⟩,⟨Z1803,(R Z6453 u28 28),Z1803,Z1803⟩,⟨Z2581,(R Z7327 u104 104),Z2581,Z2581⟩,Z3696⟩,⟨⟨Z1041,Z5271,Z1041,Z1041⟩,⟨(R Z1972 u104 104),(R Z6851 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2792 62),(R Z7610 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z1108 82),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2022 71),Z6889,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7687 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z287,(R (R Z4586 u63 63) u127 127),Z287,Z287⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5670,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2236,Z7024,Z2236,Z2236⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z7844 u104 104) u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u12 Z494 12),Z4988,(R u12 Z494 12),(R u12 Z494 12)⟩,⟨(R u65 Z1700 65),Z5786,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2390 126),(R (R Z7200 u80 80) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3527⟩,⟨⟨(R u71 Z746 71),(R Z5158 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,Z6744,Z1830,Z1830⟩,⟨Z2659,(R Z7436 u80 80),Z2659,Z2659⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),Z5557,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7730 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4684,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2254,(R Z7071 u80 80),Z2254,Z2254⟩,Z3328⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5019,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1743,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨(R Z2452 u127 127),(R (R Z7255 u28 28) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3617⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u116 116),(R (R Z6783 u28 28) u80 80),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2676,(R Z7455 u80 80),Z2676,Z2676⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4468 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1195,Z5606,Z1195,Z1195⟩,⟨Z2173,(R Z6940 u80 80),Z2173,Z2173⟩,⟨(R u121 Z2961 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4728 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1581,Z5735,Z1581,Z1581⟩,⟨Z2280,(R Z7123 u104 104),Z2280,Z2280⟩,Z3385⟩,⟨⟨Z646,(R Z5059 u84 84),Z646,Z646⟩,⟨Z1764,(R (R Z5868 u63 63) u127 127),Z1764,Z1764⟩,⟨Z2507,(R Z7298 u80 80),Z2507,Z2507⟩,Z3663⟩,⟨⟨(R Z966 u84 84),Z5251,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,(R Z6834 u104 104),Z1939,Z1939⟩,⟨Z2741,(R Z7578 u28 28),Z2741,Z2741⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4504,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1230 u84 84),Z5641,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2210,Z6983,Z2210,Z2210⟩,⟨(R Z3092 u64 64),Z7799,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4930,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1641,(R Z5757 u117 117),Z1641,Z1641⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7163 u104 104),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3454⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5133 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1814,(R Z6557 u28 28),Z1814,Z1814⟩,⟨(R Z2586 u18 18),Z7340,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3713⟩,⟨⟨Z1051,(R (R Z5276 u63 63) u127 127),Z1051,Z1051⟩,⟨(R Z1976 u104 104),Z6859,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2815 126),Z7622,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4136 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1073 u117 117),(R Z5294 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1987 7),Z6868,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2828,Z7636,Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4536,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5650,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2220,(R Z6995 u28 28),Z2220,Z2220⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7810 u104 104) u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z440,(R (R Z4936 u63 63) u127 127),Z440,Z440⟩,⟨(R (R Z1656 u80 80) u94 94),Z5769,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u62 Z2362 62),(R Z7172 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3500⟩,⟨⟨(R u7 Z710 7),(R Z5141 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,Z6720,Z1819,Z1819⟩,⟨Z2613,(R Z7383 u104 104),Z2613,Z2613⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1118,(R Z5517 u117 117),Z1118,Z1118⟩,⟨Z2052,Z6894,Z2052,Z2052⟩,⟨Z2885,(R (R Z7695 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z293,Z4614,Z293,Z293⟩,⟨(R u91 (R u90 Z1421 90) 91),(R (R Z5679 u63 63) u127 127),(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨Z2243,(R Z7043 u28 28),Z2243,Z2243⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z541 u76 76),Z5000,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1712,(R (R Z5801 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2423 u45 45),Z7240,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3545⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1835,(R Z6754 u28 28),Z1835,Z1835⟩,⟨(R Z2664 u116 116),(R (R Z7444 u28 28) u80 80),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4419 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6921,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2938 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4700,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1509 62),Z5711,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2259,(R Z7081 u80 80),Z2259,Z2259⟩,Z3353⟩,⟨⟨Z605,(R Z5038 u117 117),Z605,Z605⟩,⟨Z1751,Z5855,Z1751,Z1751⟩,⟨(R Z2475 u64 64),(R Z7270 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3633⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5234 u63 63) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1894,(R Z6808 u28 28),Z1894,Z1894⟩,⟨Z2681,(R (R Z7469 u80 80) u104 104),Z2681,Z2681⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4476,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1205,Z5615,Z1205,Z1205⟩,⟨(R Z2185 u122 122),Z6960,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3018,(R (R Z7762 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R Z4907 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1591 91),Z5741,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2292 u76 76),(R (R Z7135 u28 28) u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3425⟩,⟨⟨Z661,(R Z5068 u84 84),Z661,Z661⟩,⟨Z1790,(R Z6043 u80 80),Z1790,Z1790⟩,⟨(R u121 Z2535 121),(R Z7304 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z5262,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1949,(R Z6841 u28 28),Z1949,Z1949⟩,⟨(R u62 Z2780 62),(R Z7591 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4168 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,Z5300,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R Z6879 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2849 u63 63),(R Z7648 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4562,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 Z1374 91),Z5656,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2224,(R (R Z6999 u28 28) u116 116),Z2224,Z2224⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7818 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4976,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u1 Z1666 1),(R (R Z5773 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2368 62),(R Z7186 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3506⟩,⟨⟨(R u7 Z719 7),(R Z5146 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R Z6726 u104 104),Z1823,Z1823⟩,⟨Z2632,(R Z7412 u80 80),Z2632,Z2632⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4237 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z5530,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2056,Z6898,Z2056,Z2056⟩,⟨(R Z2900 u64 64),(R Z7713 u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z298,Z4665,Z298,Z298⟩,⟨Z1447,Z5695,Z1447,Z1447⟩,⟨Z2247,Z7055,Z2247,Z2247⟩,(R u126 Z3305 126)⟩,⟨⟨(R u12 Z551 12),Z5006,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1729,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1729,Z1729⟩,⟨(R u109 Z2428 109),(R Z7246 u116 116),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3591⟩,⟨⟨Z782,(R (R (R Z5182 u63 63) u84 84) u127 127),Z782,Z782⟩,⟨Z1846,(R Z6762 u116 116),Z1846,Z1846⟩,⟨Z2669,(R (R (R Z7448 u28 28) u80 80) u104 104),Z2669,Z2669⟩,Z3821⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4448,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1171 71),Z5593,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2159,Z6926,Z2159,Z2159⟩,⟨(R u57 Z2943 57),(R Z7747 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4712 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1520 62),Z5715,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2269,Z7100,Z2269,Z2269⟩,Z3373⟩,⟨⟨Z631,(R (R Z5046 u63 63) u127 127),Z631,Z631⟩,⟨Z1755,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1755,Z1755⟩,⟨Z2481,(R (R Z7285 u104 104) u116 116),Z2481,Z2481⟩,Z3642⟩,⟨⟨(R Z938 u27 27),Z5240,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u109 Z1902 109),Z6817,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2685,(R (R Z7482 u80 80) u104 104),Z2685,Z2685⟩,Z3863⟩⟩,⟨⟨⟨Z160,Z4486,Z160,Z160⟩,⟨Z1212,Z5632,Z1212,Z1212⟩,⟨Z2189,Z6965,Z2189,Z2189⟩,⟨(R u121 Z3046 121),(R Z7767 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4916 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1614,(R Z5747 u117 117),Z1614,Z1614⟩,⟨(R u109 Z2325 109),(R Z7140 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3437⟩,⟨⟨Z675,(R Z5120 u84 84),Z675,Z675⟩,⟨Z1794,(R (R Z6311 u28 28) u80 80),Z1794,Z1794⟩,⟨(R u121 Z2548 121),(R Z7322 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨Z1023,(R (R Z5267 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1960,(R (R Z6846 u28 28) u116 116),Z1960,Z1960⟩,⟨(R u62 Z2787 62),(R (R Z7595 u28 28) u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4179 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1102 u18 18),(R (R Z5306 u63 63) u127 127),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2018 71),Z6885,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7672,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z269,Z4572,Z269,Z269⟩,⟨(R u91 Z1384 91),Z5663,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2232,Z7008,Z2232,Z2232⟩,⟨(R u62 Z3191 62),(R Z7828 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z486 90),Z4985,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1694 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z7197 u80 80) u104 104),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3521⟩,⟨⟨(R u7 Z725 7),(R Z5151 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z6738 u28 28),Z1827,Z1827⟩,⟨Z2656,(R Z7425 u80 80),Z2656,Z2656⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4249 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),Z5544,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z6905,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2913,(R (R Z7725 u104 104) u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z319 71),Z4676,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1471,Z5700,Z1471,Z1471⟩,⟨(R u12 Z2251 12),Z7064,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3319⟩,⟨⟨(R u12 Z559 12),(R (R Z5011 u63 63) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1739,(R (R Z5842 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2434,(R (R Z7252 u28 28) u104 104),Z2434,Z2434⟩,Z3613⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5188 u84 84) u117 117),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6777 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2673,(R (R Z7452 u28 28) u80 80),Z2673,Z2673⟩,Z3825⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4464,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1182,Z5602,Z1182,Z1182⟩,⟨Z2166,(R (R Z6936 u28 28) u80 80),Z2166,Z2166⟩,⟨(R u57 Z2948 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4722,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1574 u27 27),Z5732,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2274,Z7107,Z2274,Z2274⟩,Z3380⟩,⟨⟨(R u109 Z638 109),Z5054,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1761,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1761,Z1761⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7295 u80 80),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3649⟩,⟨⟨(R Z943 u27 27),Z5245,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1928,(R Z6827 u116 116),Z1928,Z1928⟩,⟨Z2729,(R Z7568 u28 28),Z2729,Z2729⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4496,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1224,(R (R Z5637 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2200,Z6976,Z2200,Z2200⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7789 u104 104) u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4924,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5751 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u109 Z2339 109),(R Z7150 u116 116),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3447⟩,⟨⟨Z687,(R Z5125 u84 84),Z687,Z687⟩,⟨Z1805,(R Z6493 u28 28),Z1805,Z1805⟩,⟨(R Z2582 u18 18),Z7332,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3708⟩,⟨⟨Z1044,(R Z5273 u117 117),Z1044,Z1044⟩,⟨(R Z1973 u104 104),(R Z6854 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2809 126),Z7612,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z1109 82),Z5310,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2023 71),Z6890,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2876 u127 127),(R Z7688 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z288,(R (R Z4587 u63 63) u127 127),Z288,Z288⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5671 u63 63) u127 127),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2238,(R Z7032 u116 116),Z2238,Z2238⟩,⟨(R u126 Z3201 126),(R Z7845 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4989,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1701 65),(R (R Z5787 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2391 126),(R Z7217 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3528⟩,⟨⟨(R u71 Z748 71),(R Z5163 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R Z6746 u116 116),Z1831,Z1831⟩,⟨(R Z2660 u116 116),(R Z7437 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4400,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1148 7),Z5570,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6912 u104 104),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2928 u104 104),(R Z7732 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z324 71),Z4686,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5705,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u12 Z2255 12),(R (R Z7072 u28 28) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3333⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5020 u63 63) u127 127),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1744,Z5850,Z1744,Z1744⟩,⟨Z2454,(R Z7256 u28 28),Z2454,Z2454⟩,Z3618⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6786 u80 80),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2677,(R (R Z7456 u80 80) u104 104),Z2677,Z2677⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4471,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,(R (R Z5607 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2175,(R (R Z6941 u80 80) u104 104),Z2175,Z2175⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7758 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4730 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1582,Z5736,Z1582,Z1582⟩,⟨Z2282,Z7124,Z2282,Z2282⟩,Z3386⟩,⟨⟨Z652,(R Z5060 u84 84),Z652,Z652⟩,⟨Z1765,(R Z5869 u117 117),Z1765,Z1765⟩,⟨(R u57 Z2509 57),(R Z7299 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨Z976,(R Z5254 u117 117),Z976,Z976⟩,⟨Z1940,Z6835,Z1940,Z1940⟩,⟨Z2744,Z7581,Z2744,Z2744⟩,Z3878⟩⟩,⟨⟨⟨Z194,Z4508,Z194,Z194⟩,⟨(R Z1231 u84 84),(R (R Z5642 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2213,Z6984,Z2213,Z2213⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7801 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1650,Z5758,Z1650,Z1650⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z7165 u104 104) u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3456⟩,⟨⟨(R Z703 u94 94),(R Z5135 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1815,(R Z6559 u28 28),Z1815,Z1815⟩,⟨(R u82 Z2593 82),(R Z7348 u104 104),(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3716⟩,⟨⟨Z1054,Z5278,Z1054,Z1054⟩,⟨Z1977,(R Z6861 u116 116),Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R (R Z7625 u104 104) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27166 ok27166)
