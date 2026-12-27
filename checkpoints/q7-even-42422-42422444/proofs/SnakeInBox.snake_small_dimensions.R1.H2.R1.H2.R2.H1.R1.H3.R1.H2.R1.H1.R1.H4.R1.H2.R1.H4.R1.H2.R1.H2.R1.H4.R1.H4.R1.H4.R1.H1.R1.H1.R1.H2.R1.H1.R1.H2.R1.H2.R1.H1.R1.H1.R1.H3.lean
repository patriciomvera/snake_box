import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s35508 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 12282388643) (lf 7379562420672666271798) (lf 12282388643) (lf 12282388643)) (node (lf 7449747535) (lf 1130500274499485732) (lf 7449747535) (lf 7449747535)) (node (lf 58830516477995) (lf 6493992586751244533782) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 5436219409) (lf 125357211287616) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 7822320312737077985344) (lf 1564735) (lf 1564735)) (node (lf 66526963769417) (lf 1071971068376105040) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956185305) (lf 8191327234213792120864) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 2214846487) (lf 9150404801462079504412) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 119860458373196) (lf 125907840311491) (lf 125907840311491)) (node (lf 15034212570) (lf 7674638242969750470664) (lf 15034212570) (lf 15034212570)) (node (lf 3326229) (lf 8560081977201117233194) (lf 3326229) (lf 3326229))) (node (node (lf 1333122667527831560) (lf 7527109346167288709164) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128107668971721) (lf 1130496974085505032) (lf 128107668971721) (lf 128107668971721)) (node (lf 130307497435301) (lf 7969687071156861091852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293515) (lf 8191237178713918963774) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329734856) (lf 1130525563401519142) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315693645) (lf 8191210135125922136086) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981046450943836164) (lf 1671244) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1441187619047702560) (lf 116561118134336) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765570287955625001034) (lf 720650709317615624) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105595) (lf 855785095276511268) (lf 2105595) (lf 2105595))) (node (node (lf 12886220956) (lf 8412580074508629049372) (lf 12886220956) (lf 12886220956)) (node (lf 8412670172895966150788) (lf 8634058127770183745620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 7969849198544423469064) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326241) (lf 8191210149419573297200) (lf 3326241) (lf 3326241))) (node (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094859710530) (lf 1130493675819008012) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 131407277777123) (lf 7969759128750899150860) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359063) (lf 8781623061066245931070) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13422895236) (lf 119858310889516) (lf 13422895236) (lf 13422895236)) (node (lf 9076653869361651826838) (lf 8265006138411358617658) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 909823889604427824) (lf 1744981) (lf 1744981)) (node (lf 16040935654) (lf 7010555466210603302938) (lf 16040935654) (lf 16040935654))) (node (node (lf 10404368998033204142098) (lf 128657893703776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1597507) (lf 8043699260418551283784) (lf 1597507) (lf 1597507)) (node (lf 6510321755) (lf 7010483398720960593928) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 7969786164642314584102) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 9150503880653881835548) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852103) (lf 8634085152666482901082) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005126304) (lf 7969930263337716285448) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309873) (lf 882809992917844030) (lf 3309873) (lf 3309873))) (node (node (lf 792728653582860428) (lf 8412670155297269645356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132458688581) (lf 138004682096660) (lf 51132458688581) (lf 51132458688581)) (node (lf 8781695141208057757862) (lf 747682203089190932) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 8191291226307494019142) (lf 3375461) (lf 3375461)))) (node (node (node (lf 112161729912964) (lf 1490998) (lf 112161729912964) (lf 112161729912964)) (node (lf 11584834534455803985946) (lf 8265123232001670463546) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6376022087) (lf 1130534361105285182) (lf 6376022087) (lf 6376022087)) (node (lf 1126035161941164210) (lf 8560036935707285307424) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 51129505521691) (lf 7527046286976412385308) (lf 51129505521691) (lf 51129505521691)) (node (lf 8338874188302428700867) (lf 125357748158536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 828753600028393480) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 8781505954281794551846) (lf 3178765) (lf 3178765))) (node (node (lf 1324114369164140578) (lf 8634085118581622439964) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912455614661) (lf 128658162139236) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772442819) (lf 101164465160204) (lf 15772442819) (lf 15772442819)) (node (lf 3440961) (lf 1071965575314260038) (lf 3440961) (lf 3440961))) (node (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 1130507970409906202) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608659657) (lf 855780690384781332) (lf 128108608659657) (lf 128108608659657)) (node (lf 3482023) (lf 8781695132953935151192) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 12416606373) (lf 8265006136212335362102) (lf 12416606373) (lf 12416606373)) (node (lf 6375989319) (lf 1130514568150859812) (lf 6375989319) (lf 6375989319)) (node (lf 130307900334283) (lf 7010555464011580047382) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 3422724115) (lf 112163608428616) (lf 3422724115) (lf 3422724115)) (node (lf 4228341815) (lf 109964048269376) (lf 4228341815) (lf 4228341815)) (node (lf 136903762026697) (lf 1071978764957499486) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315186392) (lf 828753601907441700) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4228112411) (lf 8043618171436002656284) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342661) (lf 8634085144969901506636) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 855785093397463048) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 8191210146121038413866) (lf 3277079) (lf 3277079))) (node (node (lf 1342130966025822242) (lf 8412553061706957799468) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8560262142083443769540) (lf 1130511267736879112) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1062975421309026468) (lf 7231844329804901122060) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457357) (lf 7969885257028256448574) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (node (lf 135802505339063) (lf 123157516910646) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034097864) (lf 1130507971483648042) (lf 15034097864) (lf 15034097864)) (node (lf 15906726093) (lf 8560172038198548529174) (lf 15906726093) (lf 15906726093))) (node (node (lf 3691175955) (lf 125358553464916) (lf 3691175955) (lf 3691175955)) (node (lf 141300197744825) (lf 119859653066816) (lf 141300197744825) (lf 141300197744825)) (node (lf 12765570287405265141786) (lf 972852292208459784) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105565) (lf 8560145024297365651492) (lf 2105565) (lf 2105565))) (node (node (lf 123158188531868) (lf 7527172387765978988572) (lf 123158188531868) (lf 123158188531868)) (node (lf 12027736546106405347394) (lf 8486511196778003169364) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 123710025113761) (lf 7305793433487435923464) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408169) (lf 7674728336952530599984) (lf 3408169) (lf 3408169))) (node (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 1130507969470382092) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407277777095) (lf 936849886958714892) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277145) (lf 7969885260326791331908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13422895236) (lf 128654404042796) (lf 13422895236) (lf 13422895236)) (node (lf 136902151184567) (lf 105565599039546) (lf 136902151184567) (lf 136902151184567)) (node (lf 102762974726248130400632852) (lf 1130525564072607792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 8191210137324945391642) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 128658162139236) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 8412670170690432434248) (lf 6644359235) (lf 6644359235)) (node (lf 6510321749) (lf 8191075019440519381000) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))) (node (node (lf 6778363941) (lf 8486457122796149047324) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964745) (lf 9150612001129799385178) (lf 48933166964745) (lf 48933166964745)) (node (lf 6913040483) (lf 8191327221019652587528) (lf 6913040483) (lf 6913040483)) (node (lf 3473719) (lf 999903583229689918) (lf 3473719) (lf 3473719))) (node (node (lf 1062946280693858444) (lf 9150539918246993887276) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947140) (lf 1130496975025029142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 972862187813158932) (lf 1908841) (lf 1908841)) (node (lf 3539301) (lf 8560262136579375169606) (lf 3539301) (lf 3539301)))) (node (node (node (lf 647185) (lf 112162668904506) (lf 647185) (lf 647185)) (node (lf 105015911211163) (lf 119859250413626) (lf 105015911211163) (lf 105015911211163)) (node (lf 1540282755513466902) (lf 1130525565414785092) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 16712130791) (lf 891813892027105312) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537319477261) (lf 8412490002516081475612) (lf 33537319477261) (lf 33537319477261)) (node (lf 55530505183301) (lf 9150639012831959007304) (lf 55530505183301) (lf 55530505183301)) (node (lf 8265136760400524181660) (lf 7674593206973476683784) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293453) (lf 7969885243834116915238) (lf 3293453) (lf 3293453))) (node (node (lf 126456052375714) (lf 9150611967044938924060) (lf 126456052375714) (lf 126456052375714)) (node (lf 119311039013063) (lf 136355146301546) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731139018789) (lf 909804095509004300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 999913478834339920) (lf 3195205) (lf 3195205))) (node (node (lf 1369129474381414416) (lf 136350985551916) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130306155323533) (lf 1130534358689366042) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080093924) (lf 118759604551700) (lf 136355080093924) (lf 136355080093924)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 1507492) (lf 9150449851752004452406) (lf 1507492) (lf 1507492)) (node (lf 44535523156041) (lf 1130500274633703462) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234498218) (lf 8560081966206000955414) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 5570256915) (lf 125357748158536) (lf 5570256915) (lf 5570256915)) (node (lf 12953575611) (lf 8412634137495366893632) (lf 12953575611) (lf 12953575611)) (node (lf 136354476007636) (lf 5682227753418909384712) (lf 136354476007636) (lf 136354476007636)) (node (lf 1153058409375531192) (lf 8781397866791225835556) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375858207) (lf 8633913981795782049820) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 125358016593996) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 936849886690279432) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 891813893100847152) (lf 3195163) (lf 3195163))) (node (node (lf 15772000427) (lf 9150422824656682041388) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 1130522262853320712) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 61029942616103) (lf 7010501415318493364236) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244369) (lf 7969903271426765963326) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841239) (lf 8634112154473037873206) (lf 105015642841239) (lf 105015642841239)) (node (lf 745555) (lf 1130522265135022122) (lf 745555) (lf 745555)) (node (lf 15906480301) (lf 8560289131788860375062) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237138) (lf 136353669906516) (lf 1237138) (lf 1237138)) (node (lf 141300197695665) (lf 8634085138372831739968) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245066907) (lf 6493929528659879837704) (lf 122610245066907) (lf 122610245066907)) (node (lf 25636487262) (lf 8560262117887677497380) (lf 25636487262) (lf 25636487262))) (node (node (lf 3422904355) (lf 109961632350236) (lf 3422904355) (lf 3422904355)) (node (lf 126457260597442) (lf 125358553464916) (lf 126457260597442) (lf 126457260597442)) (node (lf 123709890896033) (lf 8560172030501967134728) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 8191246178216592326704) (lf 3195179) (lf 3195179))) (node (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 128656552321218) (lf 1130534357749841932) (lf 128656552321218) (lf 128656552321218)) (node (lf 128108608413863) (lf 8560145011103226118156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473755) (lf 8560226106682844512324) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9887797112474236461060) (lf 109963377180726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 34638710399019) (lf 8043699252721969889338) (lf 34638710399019) (lf 34638710399019)) (node (lf 990910679573217476) (lf 138003206307928) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023635) (lf 6125057710773940551712) (lf 2023635) (lf 2023635))) (node (node (lf 119857237680274) (lf 1884262) (lf 119857237680274) (lf 119857237680274)) (node (lf 13624713411) (lf 9150539933640156676168) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 828752500516749320) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 11611185285) (lf 8265123215508996046876) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 9150639022727563657306) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181492323) (lf 8781695088973470040072) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 936856486981271620) (lf 3440955) (lf 3440955))) (node (node (lf 1958065) (lf 119858310889516) (lf 1958065) (lf 1958065)) (node (lf 121510062301387) (lf 1130525562327777302) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755017) (lf 882793492458504212) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 8191291228506517274698) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2214731789) (lf 128655343566906) (lf 2214731789) (lf 2214731789)) (node (lf 1126002723126591642) (lf 8486529196882861523002) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385289) (lf 1130525565549002822) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 8191210140623480274976) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 9150359765465805717532) (lf 121506840682651) (lf 121506840682651)) (node (lf 97926090784102505085681668) (lf 8412670172889455689804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 794719) (lf 8781397851398063046664) (lf 794719) (lf 794719)) (node (lf 3244303) (lf 8560226090190170095654) (lf 3244303) (lf 3244303))) (node (node (lf 3288653833) (lf 6863008545114027376684) (lf 3288653833) (lf 3288653833)) (node (lf 119310502125705) (lf 138003608412254) (lf 119310502125705) (lf 119310502125705)) (node (lf 107598678076771388835266596) (lf 1044912086343385100) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 1044953873154637912) (lf 3162439) (lf 3162439))) (node (node (lf 3959873587) (lf 7822257256844736544822) (lf 3959873587) (lf 3959873587)) (node (lf 8117504253868195217548) (lf 1130500274231050272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136355080077512) (lf 1044943972181000212) (lf 136355080077512) (lf 136355080077512)) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 94568469331996) (lf 1597603) (lf 1597603)) (node (lf 1396149973036711974) (lf 8633995060882726027318) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 12396644407632502292496) (lf 1130511269750145062) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941613) (lf 999900282413105174) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 116561923440716) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 8043735284817523802176) (lf 1581121) (lf 1581121)) (node (lf 1794139) (lf 7010393326728413020168) (lf 1794139) (lf 1794139)) (node (lf 893021) (lf 7305703376888051138596) (lf 893021) (lf 893021))) (node (node (lf 10625756950164884652048) (lf 7527136358968959959068) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172896167502018) (lf 9150639015030982262860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944727638820388896) (lf 1071957875511640072) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178785) (lf 1044936280431722544) (lf 3178785) (lf 3178785))) (node (node (lf 15772115115) (lf 8265006130714777223212) (lf 15772115115) (lf 15772115115)) (node (lf 58829979623499) (lf 76973665845260) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208364209916567371846) (lf 7010510422517748121612) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3391829) (lf 8560226103384309628990) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 7379562422871689527354) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916691) (lf 855780694075883568) (lf 14295916691) (lf 14295916691)) (node (lf 7449960527) (lf 7231844337501482516506) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269787) (lf 1785946) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119024) (lf 128655746220096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224371956933029675162) (lf 828747002958528520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 8560054953404329705510) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013838499) (lf 8412634117704157593628) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 9150639019429028773972) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345375905) (lf 8191246156226359771144) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326251) (lf 8191327243009885143088) (lf 3326251) (lf 3326251))) (node (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 138000118136852) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 8560262104693537964044) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408225) (lf 7674755370644922777670) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112711552835717) (lf 123157516910646) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638576050203) (lf 8043735281518988918842) (lf 34638576050203) (lf 34638576050203)) (node (lf 120960776315076) (lf 1130514569895690302) (lf 120960776315076) (lf 120960776315076)) (node (lf 2056371) (lf 6494001599448057430048) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 8634085142770878251080) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 7969732104954111623176) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 7305766428382346068006) (lf 3211529) (lf 3211529))) (node (node (lf 1026915284114751620) (lf 119857237147676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 128657893703776) (lf 57730333810761) (lf 57730333810761)) (node (lf 15369789603) (lf 738667307118788620) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 936857586492899398) (lf 3211583) (lf 3211583))) (node (node (lf 1564839) (lf 8634085127377715462188) (lf 1564839) (lf 1564839)) (node (lf 130305886871749) (lf 1130494776270176282) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121032805) (lf 792724797103849492) (lf 8121032805) (lf 8121032805)) (node (lf 3244399) (lf 8560262142076933308496) (lf 3244399) (lf 3244399)))) (node (node (node (lf 3288473609) (lf 112163071557696) (lf 3288473609) (lf 3288473609)) (node (lf 4094124061) (lf 126456320278586) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 1130525565817438282) (lf 8120901705) (lf 8120901705)) (node (lf 141303956299961) (lf 7969885240535582031904) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 990879889489084556) (lf 7822239228152575868956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112713432342723) (lf 9150539935839179931724) (lf 112713432342723) (lf 112713432342723)) (node (lf 6376087631) (lf 7010555456314998652936) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 8781650069469870669862) (lf 3178773) (lf 3178773))) (node (node (lf 7046832165) (lf 8264961094718503436332) (lf 7046832165) (lf 7046832165)) (node (lf 114912455598217) (lf 1130488177992351752) (lf 114912455598217) (lf 114912455598217)) (node (lf 125909316706469) (lf 6125012663782550487052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342663) (lf 1071984267011932264) (lf 3342663) (lf 3342663))) (node (node (lf 1532083) (lf 8486340043499488362550) (lf 1532083) (lf 1532083)) (node (lf 8707854109071898083468) (lf 1130525562998865952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 59930564976683) (lf 1044953867785797652) (lf 59930564976683) (lf 59930564976683)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 286725) (lf 286725)) (node (lf 12282388627) (lf 7527136373262611120182) (lf 12282388627) (lf 12282388627)) (node (lf 5302214727) (lf 138001058660388) (lf 5302214727) (lf 5302214727)) (node (lf 13355938164705535475786) (lf 6494001593950499291158) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1204243) (lf 126456722931776) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 8043681241621995257920) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987481672) (lf 1130534362313244752) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141303956185273) (lf 8560262115688654241824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128799) (lf 7084387479601361141788) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 9150566957436944203852) (lf 125908377182403) (lf 125908377182403)) (node (lf 15034212570) (lf 7969786148149640167432) (lf 15034212570) (lf 15034212570)) (node (lf 3162391) (lf 936849888971980842) (lf 3162391) (lf 3162391))) (node (node (lf 1400875) (lf 7822257251347178405932) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 1130500272620437512) (lf 119311039013001) (lf 119311039013001)) (node (lf 1062977070778040516) (lf 6051252709085342334988) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342667) (lf 8560172060188781084734) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 112160655638556) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957911) (lf 119858981978166) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159329734856) (lf 1130531060959739942) (lf 123159329734856) (lf 123159329734856)) (node (lf 7315693613) (lf 8560145016600784257046) (lf 7315693613) (lf 7315693613))) (node (node (lf 1243039678052057092) (lf 136353133035596) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1441187618913386528) (lf 8265123235300205346880) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765570287955625000986) (lf 747672307484491784) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2056429) (lf 1044936279626416164) (lf 2056429) (lf 2056429))) (node (node (lf 15033704604) (lf 8486367050803601473564) (lf 15033704604) (lf 15033704604)) (node (lf 8412670172896167501956) (lf 119860995244116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 141302345490649) (lf 8191210127429340741640) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211559) (lf 8560145030894435418160) (lf 3211559) (lf 3211559))) (node (node (lf 33538393350187) (lf 7527172396562072010796) (lf 33538393350187) (lf 33538393350187)) (node (lf 12175328519692063703115) (lf 1130494775330652172) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 128108608643271) (lf 7010555458514021908492) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424599) (lf 8560289153779092930622) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13422895236) (lf 123156845821996) (lf 13422895236) (lf 13422895236)) (node (lf 9076653868811560468630) (lf 8412580091001303466042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133264076869) (lf 1130514568956166192) (lf 51133264076869) (lf 51133264076869)) (node (lf 958547) (lf 882806692369694746) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501156891) (lf 1835104) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4765294659) (lf 8265060189303468556360) (lf 4765294659) (lf 4765294659)) (node (lf 6241869909) (lf 7305631303900850290696) (lf 6241869909) (lf 6241869909)) (node (lf 3195139) (lf 8191147093527231856678) (lf 3195139) (lf 3195139))) (node (node (lf 15235113123) (lf 8043735265026314502172) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 123159932829786) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445746397715736690848) (lf 8191291192222633558024) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3359031) (lf 891817192172601406) (lf 3359031) (lf 3359031))) (node (node (lf 1062946280693907620) (lf 8486457131592242069548) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 42336231399437) (lf 1130488178931875862) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076843046387410583718) (lf 855768595756695572) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391845) (lf 8560226107782356140102) (lf 3391845) (lf 3391845)))) (node (node (node (lf 112161730035853) (lf 136351656640566) (lf 112161730035853) (lf 112161730035853)) (node (lf 11584825526706189451290) (lf 8412697184591615311930) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376022039) (lf 1130512371275055172) (lf 6376022039) (lf 6376022039)) (node (lf 991349) (lf 7010555469509138186272) (lf 991349) (lf 991349))) (node (node (lf 15944730714125) (lf 7822194192156302082076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 7010510420318724866056) (lf 14832804045) (lf 14832804045)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149))) (node (node (lf 15503515811) (lf 123155772080156) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125765) (lf 136354743648356) (lf 119310502125765) (lf 119310502125765)) (node (lf 15772442787) (lf 855760899175251980) (lf 15772442787) (lf 15772442787)) (node (lf 3522881) (lf 936859785516154954) (lf 3522881) (lf 3522881))) (node (node (lf 4362477613) (lf 126455380754476) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 1130512368456482842) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 972874282441244692) (lf 136904835915977) (lf 136904835915977)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 12349489316) (lf 8412580088802280210486) (lf 12349489316) (lf 12349489316)) (node (lf 7449731143) (lf 1130525563267301412) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962059) (lf 7305703369191469744150) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570207763) (lf 116561655005256) (lf 5570207763) (lf 5570207763)) (node (lf 4228309023) (lf 7822338327135587500096) (lf 4228309023) (lf 4228309023)) (node (lf 136904298930377) (lf 1130534363252768862) (lf 136904298930377) (lf 136904298930377)) (node (lf 1153058410315186360) (lf 7305658340891777351716) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6375596059) (lf 8264979100320919928860) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 123158993305676) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332690051105) (lf 882806691161735176) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293463) (lf 8560262121186212380714) (lf 3293463) (lf 3293463))) (node (node (lf 1342130966965354539) (lf 8486340038001930223660) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 7969930299079227113608) (lf 1130512367248523272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1062977070777794724) (lf 7305631306099873546252) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490125) (lf 8191246185913173721150) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (node (lf 101717107859607) (lf 8486529194683838267446) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 15906726061) (lf 8560181045397803286550) (lf 15906726061) (lf 15906726061))) (node (node (lf 3691241495) (lf 126458065109076) (lf 3691241495) (lf 3691241495)) (node (lf 106115691323553) (lf 9150566950839874437184) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610379350171) (lf 1044909887320129544) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 8781505953182282924068) (lf 1941725) (lf 1941725))) (node (node (lf 1335331) (lf 7822320292945868685340) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 8634085149367948017748) (lf 127007083520195) (lf 127007083520195)) (node (lf 141302345490593) (lf 7453367386077380771848) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457321) (lf 7969876242132420296752) (lf 3457321) (lf 3457321))) (node (node (lf 90673421238059478307651620) (lf 8633977040986658373676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129207314784459) (lf 1130512367516958732) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407277777063) (lf 972878683977744396) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359067) (lf 8560181070686570725444) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 1409068) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 119311307530437) (lf 1130531061630828592) (lf 119311307530437) (lf 119311307530437)) (node (lf 1666395640378834994) (lf 8560145018799807512602) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 120409073885339) (lf 1867876) (lf 120409073885339) (lf 120409073885339)) (node (lf 5570650179) (lf 8486457146985404858440) (lf 5570650179) (lf 5570650179)) (node (lf 6510321741) (lf 8560009900915381501960) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163))) (node (node (lf 11611185315) (lf 8634031075386093895708) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 8634112174264247173210) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181475939) (lf 8560262102494514708488) (lf 7181475939) (lf 7181475939)) (node (lf 3522871) (lf 1044939579503476798) (lf 3522871) (lf 3522871))) (node (node (lf 1450155) (lf 8265123224305089069100) (lf 1450155) (lf 1450155)) (node (lf 100344827939107644646129676) (lf 1130500273559961622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 738678302235164692) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408231) (lf 8560289158177139441734) (lf 3408231) (lf 3408231)))) (node (node (node (lf 647199) (lf 123157785346106) (lf 647199) (lf 647199)) (node (lf 1126004372998078634) (lf 8412724206189379584058) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1540282755110715414) (lf 1130514570432561222) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 16712130743) (lf 936849888300892192) (lf 16712130743) (lf 16712130743))) (node (node (lf 51129505521677) (lf 8486276978811053899804) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 136352864600136) (lf 55531042054213) (lf 55531042054213)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 8560181054193896308774) (lf 3326221) (lf 3326221))) (node (node (lf 3288653861) (lf 8634112140179386712092) (lf 3288653861) (lf 3288653861)) (node (lf 128107132035271) (lf 137997837049864) (lf 128107132035271) (lf 128107132035271)) (node (lf 107598678076773038304280644) (lf 936825693675880460) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 1044949475108126800) (lf 3227973) (lf 3227973))) (node (node (lf 12953460909) (lf 7084387493895012302902) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 1130493677161185312) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542600) (lf 127555697704980) (lf 128108541542600) (lf 128108541542600)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 53331750395977) (lf 101166210785318) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 855785094336987158) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403111059) (lf 126457259802696) (lf 10403111059) (lf 10403111059)) (node (lf 12953575607) (lf 8486421113790339317824) (lf 12953575607) (lf 12953575607)) (node (lf 136354006204616) (lf 5903588682303826657288) (lf 136354006204616) (lf 136354006204616)) (node (lf 2056427) (lf 7010528450110397169700) (lf 2056427) (lf 2056427))) (node (node (lf 1318945) (lf 102265050841116) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 9150611993433217990732) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 972878683709308936) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 936849889374634032) (lf 3244315) (lf 3244315))) (node (node (lf 102815948431523) (lf 7379562415175108132908) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560262142083443753096) (lf 1130525561388253192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293521) (lf 8560199081786545356862) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (node (lf 105015642742935) (lf 126456051843126) (lf 105015642742935) (lf 105015642742935)) (node (lf 679955) (lf 1130525563669954602) (lf 679955) (lf 679955)) (node (lf 1067481769849749676) (lf 6051252716781923729434) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12215050386) (lf 123159932829786) (lf 12215050386) (lf 12215050386)) (node (lf 141300197695649) (lf 123158187999296) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245001371) (lf 7969669054559328321544) (lf 122610245001371) (lf 122610245001371)) (node (lf 25636487230) (lf 8781695104366632828964) (lf 25636487230) (lf 25636487230))) (node (node (lf 6644129827) (lf 7822338307344378200092) (lf 6644129827) (lf 6644129827)) (node (lf 15436677319) (lf 9150611997831264501844) (lf 15436677319) (lf 15436677319)) (node (lf 141302345441489) (lf 8781532959386884407304) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244331) (lf 8560181059691454447664) (lf 3244331) (lf 3244331))) (node (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 128657491853515) (lf 137999044263956) (lf 128657491853515) (lf 128657491853515)) (node (lf 131407143526599) (lf 7969876222341210996748) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 8191327254005001420868) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9887797121270329483268) (lf 112162400469046) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638710399003) (lf 8265060181606887161914) (lf 34638710399003) (lf 34638710399003)) (node (lf 120960776315090) (lf 138004280049768) (lf 120960776315090) (lf 120960776315090)) (node (lf 2023603) (lf 6493992592248802672672) (lf 2023603) (lf 2023603))) (node (node (lf 119859250954395) (lf 1917034) (lf 119859250954395) (lf 119859250954395)) (node (lf 14161584323) (lf 8265123239698251857992) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 7010501413119470108680) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 8412697168098940895260) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 136354072559706) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504023779) (lf 675616911396077580) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 972885284000301124) (lf 3506491) (lf 3506491))) (node (node (lf 1400999) (lf 9150566939844758159404) (lf 1400999) (lf 1400999)) (node (lf 130306155323595) (lf 1130534358420930582) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032807) (lf 891800691847462932) (lf 8121032807) (lf 8121032807)) (node (lf 3391851) (lf 8191327257303536304202) (lf 3391851) (lf 3391851)))) (node (node (node (lf 3288473613) (lf 1523770) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 125356808634426) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901717) (lf 1130534361642156102) (lf 8120901717) (lf 8120901717)) (node (lf 1693419988130267224) (lf 8560145022098342395936) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 121506840682637) (lf 6863008536317934354460) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 8486457149184428113996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338079) (lf 7231889363602151653384) (lf 6510338079) (lf 6510338079)) (node (lf 3260687) (lf 8191327237512327004198) (lf 3260687) (lf 3260687))) (node (node (lf 7046832167) (lf 7084369473998944649260) (lf 7046832167) (lf 7046832167)) (node (lf 128106595147913) (lf 1130480481410842632) (lf 128106595147913) (lf 128106595147913)) (node (lf 107598678076773038304034852) (lf 1071933684510261260) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211591) (lf 1071975470918910040) (lf 3211591) (lf 3211591))) (node (node (lf 3959840803) (lf 8043618185729653817398) (lf 3959840803) (lf 3959840803)) (node (lf 8707800064226900869260) (lf 1130507970812559392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 936859778536783892) (lf 1925227) (lf 1925227)) (lf 3473785)))) (node (node (node (node (lf 106663500726404) (lf 100066027552796) (lf 106663500726404) (lf 106663500726404)) (node (lf 1396149973036711958) (lf 112162400469046) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 12396644407632502259728) (lf 1130512369261789222) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7315742821) (lf 1044936278686892054) (lf 7315742821) (lf 7315742821))) (node (node (lf 14161240211) (lf 123158993305676) (lf 14161240211) (lf 14161240211)) (node (lf 35738356260897) (lf 8265096213702441074752) (lf 35738356260897) (lf 35738356260897)) (node (lf 51133398212635) (lf 7969624018563054534664) (lf 51133398212635) (lf 51133398212635)) (node (lf 892989) (lf 7453277329477995986980) (lf 892989) (lf 892989))) (node (node (lf 87046201075363972919820304) (lf 7822284264148849655836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7822338331541218279556) (lf 136353133035596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025212121) (lf 7231979435594699227144) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211553) (lf 1071957878195994672) (lf 3211553) (lf 3211553))) (node (node (lf 129205167022243) (lf 8412580083304722071596) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979639883) (lf 137998104690700) (lf 58829979639883) (lf 58829979639883)) (node (lf 13208364209916567371814) (lf 7969741114352389636108) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3424597) (lf 8781587032269226901566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899086345) (lf 109962706092076) (lf 4899086345) (lf 4899086345)) (node (lf 9076653869361651925158) (lf 7527136375461634375738) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 1130507971886301232) (lf 14698569923) (lf 14698569923)) (node (lf 7449927759) (lf 7305631313796454940698) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231119008) (lf 9150639008433912496192) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224371956933029609626) (lf 6125039683181291503624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248821441) (lf 828759099599880230) (lf 17248821441) (lf 17248821441))) (node (node (lf 15235063971) (lf 8486421093999130017820) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 136353669906516) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445746397716005191888) (lf 8560181037701221892104) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391789) (lf 8560262124484747264048) (lf 3391789) (lf 3391789))) (node (node (lf 130304007577765) (lf 9150503889449974857772) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 138000520839188) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805189808295) (lf 693636807732150292) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440993) (lf 8191264204709729747014) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (node (lf 32439015923739) (lf 8412670162993851039802) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376071239) (lf 1130517868430622782) (lf 6376071239) (lf 6376071239)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 6862963500321660567580) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 123158724870216) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 8560027915313891016712) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 7969849215037097885734) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 9150639026026098540640) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772475619) (lf 747674506507747340) (lf 15772475619) (lf 15772475619)) (node (lf 3309887) (lf 972886383511928902) (lf 3309887) (lf 3309887))) (node (node (lf 1958055) (lf 123156845821996) (lf 1958055) (lf 1958055)) (node (lf 112713566560397) (lf 1130496975293464602) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047258185) (lf 101166210138132) (lf 7047258185) (lf 7047258185)) (node (lf 3285391) (lf 8560289163674697580624) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5435957257) (lf 116561118134336) (lf 5435957257) (lf 5435957257)) (node (lf 4362575917) (lf 128655343566906) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332425) (lf 1130531063375659082) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456473) (lf 8560181050895361425440) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120956816408716) (lf 8264961085922410414108) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111478853827) (lf 8265123241897275113548) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087583) (lf 7231916385199915925512) (lf 6376087583) (lf 6376087583)) (node (lf 3195157) (lf 8781695105466144456742) (lf 3195157) (lf 3195157))) (node (node (lf 7046733833) (lf 100067101294636) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906181) (lf 1130491476527284232) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307766132933) (lf 7010456379322219577356) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 7305793463174249873470) (lf 3162443) (lf 3162443))) (node (node (lf 1466531) (lf 8633913996089433210934) (lf 1466531) (lf 1466531)) (node (lf 5436465227) (lf 1130534359092019232) (lf 5436465227) (lf 5436465227)) (node (lf 61030076801099) (lf 7010456384819777716246) (lf 61030076801099) (lf 61030076801099)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 12550824099) (lf 7822284278442500816950) (lf 12550824099) (lf 12550824099)) (node (lf 6375989323) (lf 1130507971080994852) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164705535475754) (lf 828753600967917590) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1543675923) (lf 128655746220096) (lf 1543675923) (lf 1543675923)) (node (lf 4362592315) (lf 8265042170506912530496) (lf 4362592315) (lf 4362592315)) (node (lf 123709622493385) (lf 1130531064315183192) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956054201) (lf 8560289137286418513952) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 6375612447) (lf 7527109337371195686940) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 8412724216084984234060) (lf 117111747322053) (lf 117111747322053)) (node (lf 1835231) (lf 8191147077034557440008) (lf 1835231) (lf 1835231)) (node (lf 3211543) (lf 999900283755282474) (lf 3211543) (lf 3211543))) (node (node (lf 58827831877675) (lf 8043618180232095678508) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035209) (lf 138001058430984) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062977070778040484) (lf 6125039685380314759180) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375437) (lf 8781532989073698357310) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027423944) (lf 1130534359494672422) (lf 14027423944) (lf 14027423944)) (node (lf 7315497005) (lf 8781505945485701529622) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243039678521843716) (lf 119860995244116) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 106115691389105) (lf 8412697187890150195264) (lf 106115691389105) (lf 106115691389105)) (node (lf 12765570287955624935450) (lf 792708304429285384) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2056413) (lf 7969849213937586257956) (lf 2056413) (lf 2056413))) (node (node (lf 123158188531868) (lf 8633941003393546321948) (lf 123158188531868) (lf 123158188531868)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 8560145008904202862600) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 8781505959779352690736) (lf 3227943) (lf 3227943))) (node (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175328519692063694914) (lf 1130496974353940492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 128108608643239) (lf 7969786150348663422988) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490135) (lf 8781695118660283990078) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13422895236) (lf 125355869110316) (lf 13422895236) (lf 13422895236)) (node (lf 12953526455) (lf 8486367067296275890234) (lf 12953526455) (lf 12953526455)) (node (lf 48933972254741) (lf 1130517867491098672) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 936849887898239002) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501148690) (lf 136354475212896) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 5033730115) (lf 112163608428616) (lf 5033730115) (lf 5033730115)) (node (lf 6241869901) (lf 7674566185375712411656) (lf 6241869901) (lf 6241869901)) (node (lf 3219847) (lf 8560081975002093977638) (lf 3219847) (lf 3219847))) (node (node (lf 8338730055520019054755) (lf 8265096193911231774748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 9150593986731289870426) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746396616225063072) (lf 8560226073697495678984) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3408183) (lf 936853188446388286) (lf 3408183) (lf 3408183))) (node (node (lf 1062946280693907596) (lf 8634031084182186917932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388872717) (lf 1130491477466808342) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 882790193923571732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424613) (lf 8781587036667273412678) (lf 3424613) (lf 3424613)))) (node (node (node (lf 918828892453707908) (lf 105565599039546) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11584834533905444192282) (lf 8486484160886587736122) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6375923735) (lf 1130514570298343492) (lf 6375923735) (lf 6375923735)) (node (lf 958565) (lf 8560081971703559094304) (lf 958565) (lf 958565))) (node (node (lf 18143888187405) (lf 8043555121041219354652) (lf 18143888187405) (lf 18143888187405)) (node (lf 42336097181763) (lf 126457259802696) (lf 42336097181763) (lf 42336097181763)) (node (lf 14832803997) (lf 7231871349203642138632) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 7969876236634862157862) (lf 3244301) (lf 3244301))) (node (node (lf 127005875298467) (lf 9150593952646429409308) (lf 127005875298467) (lf 127005875298467)) (node (lf 128106595147973) (lf 128658296356966) (lf 128106595147973) (lf 128106595147973)) (node (lf 8634112179769926238370) (lf 882782497342128140) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 999910180299456586) (lf 3547567) (lf 3547567))) (node (node (lf 3288702993) (lf 128654404042796) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 1130514567479771162) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 1044931877552914452) (lf 136904835899593) (lf 136904835899593)) (lf 3391859)))) (node (node (node (node (lf 1161964990027153412) (lf 3383707) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1507506) (lf 8486367065097252634678) (lf 1507506) (lf 1507506)) (node (lf 7449862223) (lf 1130534359360454692) (lf 7449862223) (lf 7449862223)) (node (lf 129207851638955) (lf 7969786155846221561878) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 119860189937736) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893935570974) (lf 8043699256020504772672) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1117015867454554312) (lf 1130534363923857512) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1153058410315055288) (lf 7969741127546529169444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4228112407) (lf 8412553052910864777244) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 9150593979034708475980) (lf 117111478853765) (lf 117111478853765)) (node (lf 53332690018385) (lf 891813890416492552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231))) (node (node (lf 1342130966965346338) (lf 8633913990591875072044) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 8560226109437932765320) (lf 1130514566271811592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 7969714092754625363980) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8560181067388035842110) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 126454307012636) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669479) (lf 125356540198966) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 1130514568553513002) (lf 696403) (lf 696403)) (node (lf 15906676941) (lf 7969930271034297679894) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252030385236402194) (lf 128657088397396) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 141300197744801) (lf 8412724209487914467392) (lf 141300197744801) (lf 141300197744801)) (node (lf 121510733373595) (lf 6051207670890045292552) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754267504860) (lf 7969930278730879074340) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 2885984291) (lf 8043681221830785957916) (lf 2885984291) (lf 2885984291)) (node (lf 13423403202) (lf 123159530176596) (lf 13423403202) (lf 13423403202)) (node (lf 123709890961617) (lf 7674728314962298044424) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522857) (lf 7674737344151785357360) (lf 3522857) (lf 3522857))) (node (node (lf 90673421238057828838834188) (lf 109962706092076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129207314768067) (lf 1130514566540247052) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805324288199) (lf 1044936278015803404) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391835) (lf 7969903274725300846660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42334217805837) (lf 136350985551916) (lf 42334217805837) (lf 42334217805837)) (node (lf 136352328261814) (lf 109963645616186) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510330785989) (lf 1130534360165761072) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056439) (lf 8191327230915257237530) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868947) (lf 136354743648356) (lf 120409073868947) (lf 120409073868947)) (node (lf 6644392003) (lf 8634031099575349706824) (lf 6644392003) (lf 6644392003)) (node (lf 6510321693) (lf 6125057697579801018376) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 116558702215196) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 126458467762266) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806339) (lf 8781623031379431981064) (lf 6778806339) (lf 6778806339)) (node (lf 3359035) (lf 891820490707484740) (lf 3359035) (lf 3359035))) (node (node (lf 1450151) (lf 8486484153190006341676) (lf 1450151) (lf 1450151)) (node (lf 100344827939109294114897932) (lf 1130507970141470742) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273498697) (lf 747685501624123412) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424615) (lf 8781650087062056714310) (lf 3424615) (lf 3424615)))) (node (node (node (lf 148439304486928) (lf 125356808634426) (lf 148439304486928) (lf 148439304486928)) (node (lf 1126004372998078618) (lf 8634085135074296856634) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777753) (lf 1130517868967493702) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7674701306558673305632) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 8633850931400998748188) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042086981) (lf 8043735291414593568844) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338139) (lf 8191102041038283653128) (lf 6510338139) (lf 6510338139)) (node (lf 3162383) (lf 7969930279830390702118) (lf 3162383) (lf 3162383))) (node (node (lf 2617548809) (lf 126454307012636) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614601) (lf 137999045009434) (lf 114912455614601) (lf 114912455614601)) (node (lf 107598678076773038304280612) (lf 972854491231715340) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260741) (lf 1071971072872398928) (lf 3260741) (lf 3260741))) (node (node (lf 12886352044) (lf 7379535399074901999670) (lf 12886352044) (lf 12886352044)) (node (lf 130305886822541) (lf 1130494776672829472) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117020816129425608) (lf 1044939574134423572) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 34638307680279) (lf 8043699250522946633782) (lf 34638307680279) (lf 34638307680279)) (node (lf 101553310987325458780586000) (lf 138001058676774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224435015574619766954) (lf 882806692101259286) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 12013723795) (lf 1638472) (lf 12013723795) (lf 12013723795)) (node (lf 12819325111) (lf 112163071557696) (lf 12819325111) (lf 12819325111)) (node (lf 136354476007624) (lf 6124949611188743929864) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056411) (lf 7969759141945038684196) (lf 2056411) (lf 2056411))) (node (node (lf 53330676293661) (lf 9150422815860589019164) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 126457528238156) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738600517712) (lf 999900281473581064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277083) (lf 972878686393663536) (lf 3277083) (lf 3277083))) (node (node (lf 129204227498147) (lf 7527136367765052981292) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 1130531058946473992) (lf 1663051) (lf 1663051)) (node (lf 61029808365639) (lf 6494001588452941152268) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342673) (lf 7969930293024530235454) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322647) (lf 128655075131446) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698586323) (lf 1071950177655177258) (lf 14698586323) (lf 14698586323)) (node (lf 1957999) (lf 6125039693076896153626) (lf 1957999) (lf 1957999))) (node (node (lf 1491095) (lf 125358956118106) (lf 1491095) (lf 1491095)) (node (lf 141300197630113) (lf 125357211287616) (lf 141300197630113) (lf 141300197630113)) (node (lf 120410684874907) (lf 8559964864919107715080) (lf 120410684874907) (lf 120410684874907)) (node (lf 25636356158) (lf 828755801064947750) (lf 25636356158) (lf 25636356158))) (node (node (lf 11208532131) (lf 8043699236229295472668) (lf 11208532131) (lf 11208532131)) (node (lf 15436669122) (lf 126458065109076) (lf 15436669122) (lf 15436669122)) (node (lf 123709622460577) (lf 7674737322161552801800) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260715) (lf 7969930285327948841008) (lf 3260715) (lf 3260715))) (node (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053962173263995074) (lf 137999446966292) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 127008828350631) (lf 7674737324360576057356) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 8560262135479863541828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95118293049477) (lf 116560447045686) (lf 95118293049477) (lf 95118293049477)) (node (lf 33539064422427) (lf 8412634134196832010298) (lf 33539064422427) (lf 33539064422427)) (node (lf 118761551708356) (lf 1130511271360757822) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056419) (lf 8191093047033168429088) (lf 2056419) (lf 2056419))) (node (node (lf 981886983818403986) (lf 136355146301546) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 15235326147) (lf 8634058121173113978952) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 7305649318299359805448) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 1044936279760633894) (lf 3383707) (lf 3383707))) (node (node (lf 125905692565637) (lf 8486484144393913319452) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 125359358771296) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772459235) (lf 693631310173995020) (lf 15772459235) (lf 15772459235)) (node (lf 3522875) (lf 999906881764573252) (lf 3522875) (lf 3522875))) (node (node (lf 1564843) (lf 8412724198492798189612) (lf 1564843) (lf 1564843)) (node (lf 114912724082829) (lf 1130491477735243802) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274569) (lf 972865486348091412) (lf 7047274569) (lf 7047274569)) (node (lf 3457387) (lf 8560262138778398425162) (lf 3457387) (lf 3457387)))) (node (node (node (lf 5435957261) (lf 136351925076026) (lf 5435957261) (lf 5435957261)) (node (lf 4362575931) (lf 9150611983537613340730) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 1130517869235929162) (lf 6510288969) (lf 6510288969)) (node (lf 206716307144808) (lf 7969876233336327274528) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 87971467575436) (lf 7084369465202851627036) (lf 87971467575436) (lf 87971467575436)) (node (lf 97926681115941660810297348) (lf 8634031101774372962380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338127) (lf 7969759126551875895304) (lf 6510338127) (lf 6510338127)) (node (lf 3293455) (lf 8560262118987189125158) (lf 3293455) (lf 3293455))) (node (node (lf 7046750217) (lf 7527091331768779194412) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013061) (lf 137997836255240) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474425509) (lf 828744804203675660) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227975) (lf 1044957171689521246) (lf 3227975) (lf 3227975))) (node (node (lf 3959840787) (lf 8264979114614571089974) (lf 3959840787) (lf 3959840787)) (node (lf 8707854109071898132620) (lf 1130512368859136032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030211084363) (lf 972891874627551252) (lf 61030211084363) (lf 61030211084363)) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 1396149973036613654) (lf 8634031089679745056822) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 12396644407632368042000) (lf 1130514568285077542) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7315742797) (lf 7305766419586253045782) (lf 7315742797) (lf 7315742797))) (node (node (lf 945853788618670227) (lf 125358016593996) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738356162593) (lf 8412670166292385923136) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909840411) (lf 8559919828922833928200) (lf 52232909840411) (lf 52232909840411)) (node (lf 761917) (lf 7969786163542802956324) (lf 761917) (lf 761917))) (node (node (lf 10625756967207516225552) (lf 8043645193033766928412) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412634141899923931268) (lf 8265123246295321624660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025212113) (lf 7305766411889671651336) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244321) (lf 7453340386469849055280) (lf 3244321) (lf 3244321))) (node (node (lf 1053944578930204834) (lf 8486367059599694495788) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 58829979607107) (lf 1130488178260787212) (lf 58829979607107) (lf 58829979607107)) (node (lf 13208337187768711561254) (lf 8560036924712169029644) (lf 13208337187768711561254) (lf 13208337187768711561254)) (node (lf 3473749) (lf 8191327250706466537534) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1188989885118226436) (lf 112161729380396) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 9076653869361651925142) (lf 7822284280641524072506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 1130511270421233712) (lf 14698569875) (lf 14698569875)) (node (lf 1648378493627318350) (lf 7969714100451206758426) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 50031738740763) (lf 125359358771296) (lf 50031738740763) (lf 50031738740763)) (node (lf 1153027620231053472) (lf 136352327729216) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9224362949183415074970) (lf 6493974564656153624584) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141303889002688) (lf 7010555472807673069606) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12013854883) (lf 8633995046589074866204) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 8412724223781565628506) (lf 57729259987013) (lf 57729259987013)) (node (lf 8302034753247350751392) (lf 8781541966586139164680) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3457325) (lf 8560289146082511536176) (lf 3457325) (lf 3457325))) (node (node (lf 130304007577741) (lf 8043735273822407524396) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162635) (lf 138001460477972) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266394310) (lf 720658405899026452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490145) (lf 8781560015069509140550) (lf 3490145) (lf 3490145)))) (node (node (node (lf 94568470126724) (lf 126456051843126) (lf 94568470126724) (lf 94568470126724)) (node (lf 11584834534455804051498) (lf 116560715481146) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376071191) (lf 1130525565012131902) (lf 6376071191) (lf 6376071191)) (node (lf 1859763) (lf 7010510433512864399392) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 7084324429206577840156) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 9150593976835685220424) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 8781388844198808289288) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 8191210143922015158310) (lf 3260681) (lf 3260681))) (node (node (lf 3691307043) (lf 8412724189696705167388) (lf 3691307043) (lf 3691307043)) (node (lf 57729796874249) (lf 136354475212896) (lf 57729796874249) (lf 57729796874249)) (node (lf 15504007363) (lf 765688905285664780) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935))) (node (node (lf 1958079) (lf 8634103141776224976940) (lf 1958079) (lf 1958079)) (node (lf 121509793849485) (lf 1130500273828397082) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121032777) (lf 972868784883023892) (lf 8121032777) (lf 8121032777)) (node (lf 3309935) (lf 8781695128555888640080) (lf 3309935) (lf 3309935)))) (node (node (node (lf 3288604689) (lf 119859653066816) (lf 3288604689) (lf 3288604689)) (node (lf 4362575901) (lf 136351925076026) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769429) (lf 1130534361910591562) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775456441) (lf 7969930276531855818784) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120957017759884) (lf 8412535038512355262492) (lf 120957017759884) (lf 120957017759884)) (node (lf 125907571876035) (lf 8412697194487219961932) (lf 125907571876035) (lf 125907571876035)) (node (lf 778319) (lf 7305703361494888349704) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 7010555475006696325162) (lf 3227925) (lf 3227925))) (node (node (lf 7046832137) (lf 7084387488397454164012) (lf 7046832137) (lf 7046832137)) (node (lf 119310502109321) (lf 1130493675550572552) (lf 119310502109321) (lf 119310502109321)) (node (lf 130307766132901) (lf 7231817308207136849932) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 7674728344649111994430) (lf 3195211) (lf 3195211))) (node (node (lf 1466515) (lf 102266795671606) (lf 1466515) (lf 1466515)) (node (lf 5436465223) (lf 1130494776941264932) (lf 5436465223) (lf 5436465223)) (node (lf 61030076801067) (lf 8191048005539336503318) (lf 61030076801067) (lf 61030076801067)) (lf 3375485))))) (node (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 12550824083) (lf 8043645207327418089526) (lf 12550824083) (lf 12550824083)) (node (lf 7449731147) (lf 1130511269615927332) (lf 7449731147) (lf 7449731147)) (node (lf 13355929156955920744490) (lf 8560036930209727168534) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1812111379) (lf 1572928) (lf 1812111379) (lf 1812111379)) (node (lf 4362592311) (lf 8633977051981774651456) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930389) (lf 1130531064717836382) (lf 136904298930389) (lf 136904298930389)) (node (lf 136904835801273) (lf 6494001601647080685604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080595991) (lf 7822257242551085383708) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 8486511192379956658252) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827034) (lf 8560081958509419560968) (lf 1827034) (lf 1827034)) (node (lf 3227927) (lf 7969849217236121141290) (lf 3227927) (lf 3227927))) (node (node (lf 1342104577746755618) (lf 8264979109117012951084) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 128107668906121) (lf 1130507969201946632) (lf 128107668906121) (lf 128107668906121)) (node (lf 1044961022799544484) (lf 7010483400919983849484) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391821) (lf 7674737351848366751806) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409392645) (lf 119857237147676) (lf 1409392645) (lf 1409392645)) (node (lf 105015777091735) (lf 8412724203990356328502) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034097868) (lf 1130500274902138922) (lf 15034097868) (lf 15034097868)) (node (lf 15906726117) (lf 7969876227838769135638) (lf 15906726117) (lf 15906726117))) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (node (lf 106115691389089) (lf 8634058116775067467840) (lf 106115691389089) (lf 106115691389089)) (node (lf 12765561280206010400794) (lf 855758700151996424) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105581) (lf 8191210142822503530532) (lf 2105581) (lf 2105581))) (node (node (lf 15033958561) (lf 105563585773596) (lf 15033958561) (lf 15033958561)) (node (lf 6912811079) (lf 8412724220483030745172) (lf 6912811079) (lf 6912811079)) (node (lf 141302345490641) (lf 8781505937789120135176) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 7305793455477668479024) (lf 3309863) (lf 3309863))) (node (node (lf 24741897609229) (lf 8043681230626878980140) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 1130500272888872972) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726957799) (lf 8560081960708442816524) (lf 135805726957799) (lf 135805726957799)) (node (lf 3227993) (lf 7674737355146901635140) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1638537) (lf 126455380754476) (lf 1638537) (lf 1638537)) (node (lf 16711622839) (lf 8633941019886220738618) (lf 16711622839) (lf 16711622839)) (node (lf 102762974726248130400632900) (lf 1130522265537675312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811059) (lf 972878684917268506) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 126459138850916) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 8265096218100487585864) (lf 5033746499) (lf 5033746499)) (node (lf 6241869853) (lf 7969714090555602108424) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 855785095410728998) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 8412670146501176623132) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 125358956118106) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859683) (lf 8781587002582412951560) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 972881985465417790) (lf 3424567) (lf 3424567))) (node (node (lf 1062944631225090188) (lf 116559775957036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132458639373) (lf 1130494776001740822) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 891797393312530452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506533) (lf 8191327255104513048646) (lf 3506533) (lf 3506533)))) (node (node (node (lf 253969) (lf 109963645616186) (lf 253969) (lf 253969)) (node (lf 105015911276699) (lf 8634058113476532584506) (lf 105015911276699) (lf 105015911276699)) (node (lf 1540282755513466950) (lf 1130522266879852612) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 958549) (lf 882806692772347936) (lf 958549) (lf 958549))) (node (node (lf 33537319477269) (lf 8264916049926136627228) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734412161093) (lf 128656283091016) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 7305658325498614562824) (lf 14832738461) (lf 14832738461)) (node (lf 3260685) (lf 8191237165519779430438) (lf 3260685) (lf 3260685))) (node (node (lf 15503646887) (lf 125354795368476) (lf 15503646887) (lf 15503646887)) (node (lf 110514274869385) (lf 136354877866086) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 891789696731086860) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 972891881070067792) (lf 3178821) (lf 3178821))) (node (node (lf 4362477585) (lf 9150638997438796218412) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301325) (lf 1130525562596212762) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117020816129425608) (lf 114361557975060) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 1458340) (lf 105565330604086) (lf 1458340) (lf 1458340)) (node (lf 1712209) (lf 1130496976098770982) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234498250) (lf 8191147084731138834454) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 3422773267) (lf 123158724870216) (lf 3422773267) (lf 3422773267)) (node (lf 106115691405495) (lf 8265060184905422045248) (lf 106115691405495) (lf 106115691405495)) (node (lf 123159866671304) (lf 630578715964833800) (lf 123159866671304) (lf 123159866671304)) (node (lf 1121531562716496056) (lf 8560036937906308562980) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375596055) (lf 8486340029205837201436) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 8634103159368411021388) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690018337) (lf 909828288926007304) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 882806693846089776) (lf 3162395) (lf 3162395))) (node (node (lf 12550774955) (lf 102266124582956) (lf 12550774955) (lf 12550774955)) (node (lf 8560262138234951729288) (lf 1130517864806744072) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61029942616135) (lf 8560009903114404757516) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211601) (lf 8781541996272953114686) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 128653330300956) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669463) (lf 9150611981338590085174) (lf 135802102669463) (lf 135802102669463)) (node (lf 6107603027) (lf 1130517867088445482) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 8560262110191096102934) (lf 15906676909) (lf 15906676909))) (node (node (lf 12215050386) (lf 1736788) (lf 12215050386) (lf 12215050386)) (node (lf 106115288670369) (lf 8486511185782886891584) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610245066955) (lf 6124994647185017716744) (lf 122610245066955) (lf 122610245066955)) (node (lf 7449862207) (lf 8560226089090658467876) (lf 7449862207) (lf 7449862207))) (node (node (lf 2886000675) (lf 8265042150715703230492) (lf 2886000675) (lf 2886000675)) (node (lf 126457260597442) (lf 9150593983432754987092) (lf 126457260597442) (lf 126457260597442)) (node (lf 123709890961569) (lf 7969876220142187741192) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162411) (lf 7969885249331675054128) (lf 3162411) (lf 3162411))) (node (node (lf 90673421238059478307602444) (lf 7822338316140471222316) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119860459299010) (lf 1130525561656688652) (lf 119860459299010) (lf 119860459299010)) (node (lf 135805324288167) (lf 8191210129628363997196) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440987) (lf 7969930296323065118788) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9887652997286160605188) (lf 105565330604086) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 121510599237829) (lf 138001461477438) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023651) (lf 8560262112390119358490) (lf 2023651) (lf 2023651))) (node (node (lf 102265051635858) (lf 128658296356966) (lf 102265051635858) (lf 102265051635858)) (node (lf 13356277955) (lf 116561655005256) (lf 13356277955) (lf 13356277955)) (node (lf 6241820749) (lf 6493992579054663139336) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 936849888703545382) (lf 3449251) (lf 3449251))) (node (node (lf 15369281699) (lf 9150539909450900865052) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 128657491050586) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778806307) (lf 8560289124092278980616) (lf 6778806307) (lf 6778806307)) (node (lf 3391803) (lf 909834889216999492) (lf 3391803) (lf 3391803))) (node (node (lf 1564849) (lf 8634058105779951190060) (lf 1564849) (lf 1564849)) (node (lf 114912724082885) (lf 1130514567211335702) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274597) (lf 855771894291628052) (lf 7047274597) (lf 7047274597)) (node (lf 3457383) (lf 8781695123058330501190) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1140957193) (lf 126456320278586) (lf 1140957193) (lf 1140957193)) (node (lf 1126004372998013082) (lf 123157785346106) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288981) (lf 1130522267014070342) (lf 6510288981) (lf 6510288981)) (node (lf 136356019617974) (lf 7969849211738563002400) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 88521223397517) (lf 94568469331996) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021381) (lf 8265096220299510841420) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338139) (lf 8560036922513145774088) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 8191291208715307974694) (lf 3211535) (lf 3211535))) (node (node (lf 7046750245) (lf 128653330300956) (lf 7046750245) (lf 7046750245)) (node (lf 128107668906183) (lf 138001460928574) (lf 128107668906183) (lf 128107668906183)) (node (lf 107598678058756990325784612) (lf 999876089398591500) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342661) (lf 999917876880851032) (lf 3342661) (lf 3342661))) (node (node (lf 1466419) (lf 7527109351664846848054) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1130496975696117792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136355080093896) (lf 1071961172301299732) (lf 136355080093896) (lf 136355080093896)) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 34638307581975) (lf 8265060179407863906358) (lf 34638307581975) (lf 34638307581975)) (node (lf 12396576851988690042896) (lf 1130507971215212582) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9224444022773874507946) (lf 936849887629803542) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161207443) (lf 136352864600136) (lf 14161207443) (lf 14161207443)) (node (lf 105565935583414) (lf 9150503900445091135552) (lf 105565935583414) (lf 105565935583414)) (node (lf 1117015867454554312) (lf 6493884492663606050824) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056379) (lf 7010555471708161441828) (lf 2056379) (lf 2056379))) (node (node (lf 10625612834976808796176) (lf 7379562406379015110684) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377182341) (lf 128656551526476) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944728738600517664) (lf 1044936277747367944) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293467) (lf 999900284157935664) (lf 3293467) (lf 3293467))) (node (node (lf 129205167038635) (lf 7822284272944942678060) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174317131) (lf 1130534357481406472) (lf 58829174317131) (lf 58829174317131)) (node (lf 61029808136231) (lf 828753600296828940) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 8191291221909447508030) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221798021) (lf 102266124582956) (lf 13221798021) (lf 13221798021)) (node (lf 135801968320663) (lf 136351656640566) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916739) (lf 1130534359763107882) (lf 14295916739) (lf 14295916739)) (node (lf 7449960551) (lf 7010483408616565243930) (lf 7449960551) (lf 7449960551))) (node (node (lf 12215050386) (lf 128657491050586) (lf 12215050386) (lf 12215050386)) (node (lf 869299194036617376) (lf 126456722931776) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9224371956933029675210) (lf 5903651732698609958920) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018081) (lf 7010528451209908797478) (lf 17249018081) (lf 17249018081))) (node (node (lf 11476967587) (lf 8265060165114212745244) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 128657088397396) (lf 1646665) (lf 1646665)) (node (lf 141302345441441) (lf 7969885227341442498568) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309867) (lf 8560226095687728234544) (lf 3309867) (lf 3309867))) (node (node (lf 130303739125925) (lf 8633995055385167888428) (lf 130303739125925) (lf 130303739125925)) (node (lf 128657491845314) (lf 137999849668628) (lf 128657491845314) (lf 128657491845314)) (node (lf 135805726941383) (lf 8191327223218675843084) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375457) (lf 8560289157077627813956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112710479093893) (lf 119858981978166) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638576115739) (lf 112162668904506) (lf 34638576115739) (lf 34638576115739)) (node (lf 120960574963908) (lf 1130512370872401982) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056403) (lf 8560027928508030550048) (lf 2056403) (lf 2056403))) (node (node (lf 119859250946194) (lf 2031736) (lf 119859250946194) (lf 119859250946194)) (node (lf 13624729795) (lf 119860189937736) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 7453223270889304653832) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 15369281669) (lf 8634058096983858167836) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 126458870415456) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369789635) (lf 720652908340871180) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 1044942878038360132) (lf 3162431) (lf 3162431))) (node (node (lf 1958059) (lf 8486511174787770613804) (lf 1958059) (lf 1958059)) (node (lf 121509793849541) (lf 1130493676758532122) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500738633) (lf 1044923081459761172) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162479) (lf 8191327260602071187536) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2214731785) (lf 109964048269376) (lf 2214731785) (lf 2214731785)) (node (lf 4094124077) (lf 8634112156672061128762) (lf 4094124077) (lf 4094124077)) (node (lf 8120967257) (lf 999910175803162698) (lf 8120967257) (lf 8120967257)) (node (lf 206716307144792) (lf 7674737335355692335136) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 120957017759898) (lf 7527091322972686172188) (lf 120957017759898) (lf 120957017759898)) (node (lf 97926681115943860034904068) (lf 116561923440716) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 778331) (lf 828759097586614280) (lf 778331) (lf 778331)) (node (lf 3326223) (lf 8560289140584953397286) (lf 3326223) (lf 3326223))) (node (node (lf 3288637449) (lf 7822239236948668891180) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035269) (lf 1130485978969063432) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307497681061) (lf 6051225687487578062860) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293511) (lf 1071978769453793374) (lf 3293511) (lf 3293511))) (node (node (lf 1499315) (lf 8412553067204515938358) (lf 1499315) (lf 1499315)) (node (lf 8707854107422429315212) (lf 1130514567882424352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030211084331) (lf 1044949469739221012) (lf 61030211084331) (lf 61030211084331)) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 105015777091763) (lf 116560447045686) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085556937) (lf 1130517866820010022) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315742765) (lf 7969849206241004863510) (lf 7315742765) (lf 7315742765))) (node (node (lf 1243008891726479364) (lf 128656551526476) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1441187619047702576) (lf 8634031095177303195712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 50033349713947) (lf 693629111150739464) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711431637323710524) (lf 8560081973902582349860) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 123708011454621) (lf 8265006121918684200988) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670170696942895236) (lf 8412697198885266473044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025212065) (lf 7674701293364533772296) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089))) (node (node (lf 1417261) (lf 8633941012189639344172) (lf 1417261) (lf 1417261)) (node (lf 12175256455500821782594) (lf 1130491476795719692) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 13208364209916567142438) (lf 7010528436916257636364) (lf 13208364209916567142438) (lf 13208364209916567142438)) (node (lf 3490133) (lf 8560262132181328658494) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122436) (lf 116559775957036) (lf 1122436) (lf 1122436)) (node (lf 9076626847213796245654) (lf 8043645209526441345082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 981901281160872082) (lf 1130512369932877872) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16040943847) (lf 828753601236353050) (lf 16040943847) (lf 16040943847))) (node (node (lf 10404224882845128286226) (lf 126458870415456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1153027619828400288) (lf 7822338331533634011208) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1810525) (lf 828750301493461000) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7305703377987562766374) (lf 3162371) (lf 3162371))) (node (node (lf 15235080355) (lf 112160655638556) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 8486511200076538052698) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005191840) (lf 7969903241739952013320) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522861) (lf 8781695110963702595632) (lf 3522861) (lf 3522861))) (node (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 138002265882644) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266394278) (lf 738675003700232212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 7969930297422576746566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112160656171140) (lf 128655075131446) (lf 112160656171140) (lf 112160656171140)) (node (lf 11584834534455804051482) (lf 9150539925943575281722) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973270551) (lf 1130531062570352702) (lf 5973270551) (lf 5973270551)) (node (lf 1728691) (lf 8191102054232423186464) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 7379472334386467536924) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235375299) (lf 8486529204579442917448) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 6494001586253917896712) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 8560145025396877279270) (lf 3326217) (lf 3326217))) (node (node (lf 6912663591) (lf 8486511165991677591580) (lf 6912663591) (lf 6912663591)) (node (lf 57730333745161) (lf 126459138850916) (lf 57730333745161) (lf 57730333745161)) (node (lf 15504007331) (lf 792710503452540940) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 1044943977549987910) (lf 3408193) (lf 3408193))) (node (node (lf 1071961176731369638) (lf 125355869110316) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130305886871693) (lf 138001058578458) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835916005) (lf 1044926379994693652) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342703) (lf 8560289168072744091736) (lf 3342703) (lf 3342703)))) (node (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (node (lf 4094009373) (lf 7527172407557188288576) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865737) (lf 1130525566220091472) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 8560226086891635212320) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846491) (lf 100066027552796) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 8634058123372137234508) (lf 117111747289283) (lf 117111747289283)) (node (lf 15034212570) (lf 7453277314084833198088) (lf 15034212570) (lf 15034212570)) (node (lf 3277077) (lf 7969786166841337839658) (lf 3277077) (lf 3277077))) (node (node (lf 1333122667527847972) (lf 7379535393577343860780) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128106595131529) (lf 1130494775062216712) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474179749) (lf 7305604284502109274124) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 7969876249829001691198) (lf 3244363) (lf 3244363))) (node (node (lf 12550856883) (lf 9150422830154240180278) (lf 12550856883) (lf 12550856883)) (node (lf 6376005711) (lf 1130496975964553252) (lf 6376005711) (lf 6376005711)) (node (lf 61030076604459) (lf 6125057705276382412822) (lf 61030076604459) (lf 61030076604459)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p35508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fac89b86950d260a9c0ea812101b2447486a90c900b643341d990df227e01e486c8b8116f240ec2ff81e7154d437e5f28bcf171a023403c90dea23b1a540348401080e10342058bed224e1b04370911d18ea40ac63c511d8d2a1a4c1d98bab0772007c02850d58d2e0a9c14b821303aa43541ca911d00da1bc4364872502e22e045f6913d825e165c0b050d5a1aa05c45c651198fd21c9286ac0d90d2e0a9c14b821303aa44dc89e90cd21aa17fc88c913f82e22ddc5bc808d21bd446634a869300f243645bc903b03ca273a86fc69500da1bbc0b886c516f2141c3889031018143565e490df2232435289ed13b00da1bbc37886c50d921cc4383913f1792437c89e513f825e17fc0b88189034a2dca89ec0ad179144ee03c807316e544e60b5817116f92ffe0d481a517fd2fae5f582a7024200fc882800f21292fae01f802f02d62faa89bc227016944d60b88b80a2671c7436dc7e90db544c60b88b78a25f05c45bd51278dda01b4203840b02e22fb634a8693171a41745c5411ba166076434b9127225e089c85182970532075460780af214a2f645f680ff22561a9434a8693002e0edc5db80f7183a036c2ff895700da12743768c210d82140c38c8509023544be0ec8bc721661a5434981d5181e44942838c1b1842417460e85ff225b13dc5a7512b8d2a1a4c203840b2253307482e8c1aa24f01e40398b7f21562e8a892c69508ca141c6105123810201b2890c80d0e99447e29a8126a23b01e403990d921ea2dca5d5c6950d2641741d98bab07aa31b288dc07d00f22dea86ac69521aa2f6c03686ef0d8a1c44060849d0a0e30ca88cc1d500fa020403c807317de30bc5c08ba5054e00b40208061083e049a88bc101020e2f5288ac1a11741444e3498a34a22330742cb8c6aa21f1fec37150178c961a7c80b87e290171ad434f9017101540ee81d8b7aa21b00cc02e510b8ff61cc2884c11f057d43ce34b869321e62d92883c02d00b944163529103805a03ea880c407081631aa366c06d0d9a1bda87fc6c921fb1bc403650fb858643e603683290de243de3f487748e4f1c9c3da8776a1eb1a5434990aea1e7061453c50f18d2a141a877c597065143b68668bf0a1d703fc0808bdd214a2f2a874c6950d26101c20590e79886417461f50e58d26278c31b89e4a1c718dc46950e1a0ba31c286fc083011a42545ed50dd805e40da365c6cb08022e3a3a0c74100d9436e3f487068e831bcc82980ac8d9743640f4c06d0dea07a43658740a1b3020403c8b8ea1af196410650d597b6041c5e447038ff21c0a84fc06d213e1b5a869c7db0e29434614c8213052d433e08380aca19b03bc85e50cb8ff61c42864c6a303aa07123b8c7f90ee1431e1fe810b00da1bb4360878d09da1052862c7fb0ddd430e377806ca1831c6408c50bf822e01b484f8718a17b1a5c34a80d2a17705c461250b9822e027c85bc71b216b1fec37d50b383b2073c6128c4d02e205ac5cb8c0d216300bc01f50af87aa0eca856c6cb0e4d42ae016803ea153203c3e9c8010fa5429e11380aea14b1a5c34a90a0a1471a5c11382a7052d428604980d6a13f1fe4376509d8d2a1a4c2048405213731cc82e8c7ca1331acc8018672a12f00c481350958d2e1a5406b5093a00619d2848c3050e97138c22846d38da61d2a09fc13d027e1982847c489211b178c34446d18da21fd2845c6d50fd541e683c874c8d9f1fbc3678761053d42260fb820ca10f19ac123868c849319ac35c82490d194216825801a8dab1b5440586b4a10704dc01981588e8720343a150818a2a1e6440087b8a0ff1364356479b8fe21e6a83ec0990cc11d4e3d987bf0ea541ee3cb87ab901a1eaa83cc80d0fd541de08f85448f4320343d0507589c618b418883eea0e7121c35b8688a0e318a426c83ab07dd41be33985150f771fbc3f887baa0db160c3558450a0d70a1c10c50698cce11c42168446a0cf003c00b831aa0cb04e409b8270a0c709b40ea8270a0c30e1c022505f85ae0eba82ec2d7076d416682c8d41068634da82dc6b70d21416682a8d45068e34d282bc6b70be109c634b82708eaf1fe43ab505586b20d0469d50538fb61c222d1c5a30b5a1982828c1f90415413e3328573209b1a7c3e287f11005412e09c813b0cc1412634983b6a08f1a243348334a08b0e0c020504389be0fd2820c6b90d2140fe334868ea07b0df4020503b893240ac818503989be0fe281bc385008540d631886aca06717c42f586690d1a1a84330453986fe010a298c5390a621ab2293c5270a3a1ab2818cb8d093a2e4a812c2d1204940be1b0902d859e0cba815c5290a0540a61b6832ea04f0de40205025879e0eba811c36d065940861b68428a03f1a7c14f87ff10021d7a80ec157029e006a80dc4e70d59406626283990c3a128434f87ab202f20343fe50158cc619d42b690138fda1f0e40087c2a0231314312900f83561cf634f873d0fc22012806c6312017137c3565009898a0e6425350078cea401635990038fd64006406880a9fff026c0684ffd8cb619442e181db0b793fee23b8ff988e62cb233bc6630ced3fd67fa8ff784ea09f44894ff5924e09e45244ff3954209ec4e34ff184fa3fbe13f89a09fdb249c13d88ee9fd710dc21c801a9fd307c41418fe784ea09727f2c4c109da10c42504fe382be05fa339c6630ce5) (ReplayFast.packedGroup 6 0x462c82e83b321ea0f3c1db82c123221a4c320858d230e102487f8c18a32301e40378ba698331dd4194833f183205c461e518f984e46360b88c0ea317076c0e89184a18f076c0e8849d0d2a1a4c8c2905d07660ee486351898f1a105a863d0c7183f307c0b88c44a18f431c8c3cc1b02e230fa8c2cc43230705c460e5181839e310a8abc1a522ad431e03d8345218d45fe12c86930d2e45f62ff8870a2f714d42145179991611945e95177975e43d463f4bf584b203125d5cc7317ea440420080dd175545d619b803ca28b1abc8a25173a2ba30a237bc6f700d904c626382590bfe127424f839d031606341d08b7104fe04c28b8cbd1093a2f3a8b7cc730d5e31c284dc6950d26426a8b6c6950d26315c62e905d093a31628b5c465186545768ae8c36a2d30ee41d94131826604c43129016a2cf046c5eacbd517d10e962ff83a4a2cb1b6c3c8516384fe405a1cec2590012002c062839d031945863578c48a2bf0c042c4515d8d5e30ca8add05d18f144068808c73080631f28acc6ed00d9455e14e825912f9455662585a9187d454e82e8c56a1c3438463c515197b205c45ee514f8bfe299a3f2c8010fca192a8a6c2590519452e00f804ea2930d8c1965147859e0cb2894cc37225230328a2c5ff18f12ede0108bb6a28700941ab803c978b1a543498bc4a283144420d509d881a427237ac6f5030e1cde3da8736a27f44fc5f45129826e44a289fc259186d1dae3f4876a8ef31d743bc5139804201dc06d9135807a44c637d809ea25f309c12c8c3aa2531a4c34b81b10339449e36d86e4a23b0234056511784b2061a88ac4c1086243ce27684a2a1b30734121417f8cea05fc39587f28ceb198c33a50d184f6078c15150a384ea0a1414f50618d462f360e488d58396071a08dc4fb21a2046a3a7c8010e9d07d63ed873482372db485284fb0cb2193408d823d03e7076411f411b89f6084c349869721b221c4442827521460a7c0be8171048e235433190070cea18d43f6811b10022f343a7825f04c207cc0fa9060a147428c3b150e58f2a1d7437550d98d261a5c87246e98e6e1ed43744bdf837244325b6cbdf21e62f5c5b690b116f12db686c8b6d09f61a4c34b824710e2221446a828504ea2f841128bd902e205d414f867522271fbc3b046cd8d9a1e52879c65921d7051c10750e590e20a1444250dfa20a00fa86cc4fb21a31964122820ca12719d43ddc69f0fda20043ff472b8fc21caa27dc4fb21261eea85fc659007e00bc10750a7807e003c01680fd01a9424e349828910bd1eee349869710e11b46368879e8ea31eec28b474d82d6301227dc6930d2e21c4349885f214e13ec349888489f7435c86886950d421a4c34b824b09f62dbc5f088d5116e1d3415e8c3b01ae034c007811f007e23045c384ef02fa424c35a474d979a07c4157875104be1d343aa880d0eca1fac40b8677119f117435a47518d4a1a4c13b8279109220bc0dc80fc89f7092c86890a70d2a195432686930d2e0a9c1528751212a034c00788d5116e03640ec81dd007e198c85990d502be233c2df85c909f62fc48758b8321d201dc85f50d5823630423a8c1f10d4a1a4c07b8bdd105e09e45ce825f006600fc3a88b790fe205c43a38218a1a3196410750c5901e1eb640087aca14f09d488981f104be1d54851c765102e1ad434a86932259418614f82a103c604040c480ad21b61cca3f7c7f10fdd40c637a806c979b2f848528bcc8f3320043cc4c7b97d2314e3578be69807047c15e4bfd89e21ad25f5cc59080e31825f2c6930d2e067400a909497b7172c80a46d583e20a2412f46c182b2083a27dc1e1050219d436087eb09f61b5237dc6fb0ff61b625eacbdb0bfe2f9205ec1dd03b242cc05e8c1502d605c40b98c03170a314c01786550c9a010c1b98bea976b40c45bc40bd817a2ed25e2c409080a44a25dac1dd02352ece0bb8bfc973b2ed45d98b9b01b62e725d9c0e501ba2eca5dacbb517aa038c5cf40bd83ba2a9c05e8bc5212a301e007803e978b00fc00791051742429c5e24ba1854e048205ecaa703aa1a5434986971742273c4c6817102e644e405e8b81172a2de4097909503120054007801701061ccc0ac904916ea1fa42bf8b8d0d8e2e24162802b00192e8655390b303aa301c63d906117412f1688b8bc301fe2f12830caa7180e429489880ff225d31ee5f780ff02022f6c8528bc8980f2a9c85981d5214644d45d0c5ff02e21a543498b77171a041c1db8b79002e4252553c1e10d811cbe0c486cb80da431439846c58ff21cba360d0b302362a9c03e86c50d9631ec03686ed0d821b84830801d005a00bc01881d517fe05ac5d08c070786014a5ffcbff222a2e92830c03f0d8931ee362811b20c2011c349869520ba0dcc0b98c7aa0c3076485986950d26195432685c720c20edc009803ea0c34444468503b805e4182365c6950802101c206840b0d96141c63846cb8d2a1a4c82e8c750d930db402346c5a166046c0b886c5080e102c5f646c5a166046c553817100fa07640ea8b8100da1bbc37886c50d921cc439286cb207643445c685ff0d26234a868c6950d261954326839520ba2fb42e3859721e540ee09786950d26195432681890bfe2e3482e8beb8b8e4392365c12f0d2e067c86481890bfe2e345f690f50b2e1b2c8688160954f046c8598beb225e)) (q (ReplayFast.packedGroup 6 0x318462e905d081624b25e2c1db21e22f148c58c1e978b0b2c60f8171178942ee0d28984983f076c0488c3b0e4a0b2c60f8b6f080a458260fc2cb04b6024420184091886307c624472585960244392909d074630dc205840721e231be34a869321c130de61b81d321751dd6165909d04b61a543498c8318fe102c203892d20ba31d21d1d0e918990b2e0488775059646340ec8c6e85971dd412d81310d2a1a4c165806d0dde1fec38887310efa45bc86a9153227e318462b905d18b217fc1d283a30012002c1dc80c1031203640cf81a500c62ea28a9d0d522de096c165877500da1bbc3fd877d0dda1fe437081310d2a1a4c8a98c5b18c20b3462c90f5232e2ea28a9d1af21a944fe12c8c6ca25f0dac880c5b10665435686a916f03a6439e34a850722e543563ba916321aa439c61290f1227d439e0b88774a1ab096c8a982cb821203fc8cc82ca98e30ee4212477584b6024409886950d2631143ba90d5189a27345b781d518e2309a4e6c1d91822313434a86550c9a1a8c3498697064a165c2e38b4b14ca44040c185ff030a310c4e690f5038943563ba82810c6a466a3bac09122b6024461d810903ae44bc613425b84b61dd25d5c259042e27ca5b7c6950d26439a3bac09117561dd40ec8b6f18df05c486a4b6f96de02445d5877503b242cc6379186a2c343c46244c6f98de44060ea8c2698df1a4c34a905d188604c4638477597562dbc098869522c2074c8808c6f0d5e1dd2637cbab22c2074c0988b6f220202e46375161a2c2458c8b091690d5e05c48788c20a2d32eac85d9160a2031a543498c6118ae30a482e9100a27f1abc6104c6fa27e31ba8b0c0911756456e61d8c87989a43c48b04bab83ba076c5b780910d262eac6438c16975746bc5b7915b01221a4c0ed8c8718212dbe09886550c9a0c948c68b6f03b242cc2e38baa96df1a545b7918d234a074c09883450d2a1a4c03686ed0dde1fe43fd878d0efa46a46308c29059a105c8b48c58a35346348d281d300da1bb43fc878d068a46a48d7c25918dd46a634a8c3708361abc284850318654696048918d02620c9432686550b8e1a542839195175642ea8cacc3b22c231328c6c1dd22df02440ed9153021246528a9d153225e31bc12c916382e2305a897c09100da1bbc3fd8711030604c489780c5010602340588bcaa2a7454c8adc1d72319454e048914f83ae309a880cc5918e317fc5a74c6f826231b634a869714d1318e624846517952eae34a8693169e18dc5a64091839a02425b7c50705951dd628386950d261a5c6388c331916417412c914f18f10b3616383a4859704240858c5c84b70ff487891a88123073c04842558cc6401a048c1310d2a1a4c048825503a22fac2fc915284ab024434a82550a0e317212ac09116de305c09886950d261a5c08581d118c201b437787fb0e221cc43be85f918ae417462c81cb185204bc2ff83a514ce06241d1800905960b3412d82550c4a030426990168bf3318460b86950caa193419285f881231a5404885070ee924b634a8503026202e43528693220231b41d990f5204a40ac290841f01f2318c5d58c6f06aa24b23bac6950d26074484e8c8b0816101c8ad916e812343c404845f98b8e17e2048c1d1234a04240e8806d02621a54349869701220c9482e8775234e09648a28a668eeb042403686ef0ff61df4398871102621dd484d8259025e0e741cf80c3030e0ee402680d9033e018c5d8409182621a5432a864d0b8e45bc04885f98b2e2d32048c6ef0ff61c4408481310eea096406280871781023e1cf85f90c02134c048808f22c546b63b991ab8ff61df28d4c6950d260ffc1fd90e0a34f1abc0e58c32a34b30843578c24a34703648d0c03500bd467e0e58c28a337077463051998d2a316c8158bf2a32b07748ca50498d2a41228bfc69517e240ac622517d8d2a45dc81581cb17dd45de0e58c2ea2ab072c61b4c6784b245f260fc6950d260edc16885030766096434b81d1183e148420f8a4d06920cfc633512986a21052643c64118d305c40ba9154983300cc0324c0b901e1ac2098d0f102611dd661b81d3184a05b4894472583b607440eb918e8263306427b813123361c9462e9199233d1c963ba810904b21c923bac06f00f645da392cc8b22fe1a4c34a905d18e2102c03686f10fd21c948d091a318921dd434986970c6e29ea3bac06d0de21fa43ba86ef0ff61cc4194817d02ee002c1618c871816061c63481350afe00dc0cf8158a3471a4c34a905d191631c4205806d0de21fa439281cd2343322c6388c21025e165c0b08213042e02d45e8519b89ee30cc0e9919aa2ff1a4c34a905d18e20cfc1a28c69204a31fa098cc1909ee322c63c813100f231240e78c5d039645fc619519d9842322c32a864d0d261a5c63885c70b2e29da098c4f718f204c462e919d233f0764610519d89ee46660e791988263306427b8c8b080e042403686ef0ff61c44398877d233a074c61985ff04b204c40c68007017d467660c84f71916101c084806d0dde1fec3988c21233a30cc2ff8259025e06328cec4f7233730840e5919982e231228cbc1a522d2014a86ad0d51829465660b919382e230ea630d0b318c1014e00f8052a30301e48c04c19983207440ed8c49231705c461050ff87f60b1c863c3450651306686381db03a2127408586950d26) (q (ReplayFast.packedGroup 6 0x30cc06e829d093a2472388c03b0d2a1a5c5c08b8316f62ed412c892c8d870e7436190f10dfd1c261fd91228dff42ac35286950d461a5c0e283f50dfe09643788709188a31fc0d2849d13091bc635181c50d2a1a5c5d38baf093a1bc44c247098d2a1a5c1df898114a2069424e8c488dff1a8c0e28695184e2e946198c2f093a0efc4d886f1a1622ffa361c10900762dfc5c78b81170602041fd8259025e01b437787fb0e221cc40c3819f034a06845b98b7d00662dd402e808701b202fa2fac03b172e126e3578b92873b072c1ce43a3802200fa1cec03b0d2a0e740e886ed0746126c2fa8b8718b231842ff8c4f0d86141c01d8b87064a1a54349916d0dfe0db4021802d220a2e744ab46c3855e1bc22fac6950bea17e663e86af0a0e31e22fac2590cb2193412186950d261a5c2fa85f914ce27342ff8217184917e62fa86950a0e12748b88217184117d612c86950d261a5c4f989fb093a17fc2838c8a89370e8c0e886ed0c9a00ec32a86930d2e171c24d85f9170d126e32681d10caa171c1d186ed0cb20e74121869704b2126c60e8bcf18fa444410b89f889370e8c0e886ed21e2126a24fc8f3050e240a24dc25918da12743618c8a84af095c129849f093617ec2fa90168e0f1964326824300761a5434b8b7f16ee2e1c5da8baa873b0e8c0e886ed01860e7237fcc5d17e61a9434a86a10d26150462d851116811bc686f81208bf3316460b8c5718c217e42cb85ff14ee02ec86f896a8ddb2f545b646c38bfe46721cec03b0d2a1a4c34b8b87171a2e5c12c85ff14ce43c45da425b980e02ba061cc070161023e3be87310e22127401d8b7f170e2dac0978259073a063412d80c5011e030a31cc041001e02c21d1c1d121cd0b2e0168042809300c4024425b830e001c09780c5183a1274610411b813e02463ed86fe807702440ec803b0d2a1a4c34b82cb074500ee04881d90076046c12d809103aa07745f490b3231e17fc8c143a39696096e0e7809180761a54349869701222f8406b801717a200ec048811b04b6305c0e98c290bfe076c630425b84b6464c048c0910d261a5482e803b0d2e0e8c1658be287471a4c34a869707460b2c01d8695178611942838be68747412400b80b08597035c00b83b6812300ec08d86c30122074c5f590a514ca1b0c04881d317d61a5434b80d7002e096c60f803b02362f1c165909b18d62efc01083a30c7201b21d1c6ed0ff21b5c1d142cb8d8602440e98beb0d2a1a5c06b801704b6307c01d811b17d22f1c35082cb00da1014203839b07f6322c641902b057a2fec14e887c859700ec08d81d30dda1fe436b82cb0bfe30ac5dc8021074700f419b832c85971bb43fc86d7178231cc010803d02fa0cdc64685b10661024601d86950122096c5e382cb23062dba165c6c304b62d2c16581830de20e8c2038c368de32f940cf86950d2e035c04190bd01b2307c852806d0dda1bc43fc87e90dc21c1c3848171176e013c5d181b517651c265e5877518210b2e38490f105952f1e3618bc703a643c45e94c0f853a045a5e9cbeb214a00ec08d8c0f139a45ac2ff9178939b27345e94c0f979e119463c4be99886309c2ff8c4c978f1a5428386c317d242945e386c304b62fa4852817118c51b0e0ed825b0d86303c6088c1b187e16a40be8c22981f096c3618b4b0d2a1a5c06b801702e2303a61fc6930c81303e12d8c3f18d20cd2361c1db181e312c12d8c1f03ae1b0c8c24c4b80761a54048c5070121307e03b807921da4642361c2c70806429403686ef0ff61b0c8c78c1f178f44945e34c1f8d2a1a5c06b8083025e003401081711775303e0ed825b169700ec8a8425b8076046c34a86930d2e074412d8be118c2035c00b8b4b0bfe2f461db8c589697467c12dc1cd04b6074434a8be90a0e072c01d809105962f44384c6950d2e035c04190a50076046c20385ff181e2f2410b80ad0e121f6c379806d00ee01bc5f790cd17490b2e01d80910d2a1a5c06b8083214a322c5a5909d0e121f6c37982cb00d92fa601d8be921e2314a12dc6950a0e074401d86950d26096c1db8017212a31ea12dc1d10076046c12d81cb22ba45148529178859701dc03782ca97d700ec8b34bd18d5e31ba5e2c2170e812d2e5e98775184929960868bd3179e27362ff8bc88eeb085c056472580da1bb43fc918885972fec8668bb084b700ec63d41318ee21b5a048c10d02222f448528be680771a543498131012201e403d825b0e4a464462290f52302077485981d9139a304461f81d5184e17fc01d817505962b52392c1cf04b7024403d807900ee096c53281cd0eea04c4048807900de01ec12d8725178a2ea46308c1721ea31642ff8b4b0eea096c6308131012201e4037807b0e4a2ea487a8c590bfe1a54349803b02ea2b541b58c5e9697305c63086950caa193434985c718ae165c5a54bc5a35e1dd6048807900f6096c03b877514cb45fc8ca4775a33e024403b807b22fa096c8d391548e4b1a5432a864d0d261a5c6228c5b190645dc12c8a670bfe18dc63a8a6520ba07342e342cb86d6312a12dc1d1012201e48a791af1875024604882cb04b61c9485981d9074605c4895472583ba096e165809102621a5435086930d2e1c945e2909d07461dd412d825914ce18e4645902b057a2fec496c29d147d096e1658bc5213a096c34a869317d6) (ReplayFast.packedGroup 6 0x1b40604b899712027a406c07d01ca009c4064b9f878a01425cec4e308a520360d2880c972f144c08c4b95841219825c9c6870be12e460df86ac971f0b3c18d4b8d80320c725c5d04b02b12e2638186f8970f1efc8604b85888a02825c1c2cf06692e062c6833496ff0b0c1944b7d8a62049a5bdc3e900c12de631581c296ef1d8c34f4b75859e0d9418f4b738c521ab2325c7a50c952dc60278b6f8dca1bf404f4b6d859e0c725b5c3e500c12d2e167831e94ef1cdc0c4480d809e1ba40c448098d3e1d8c15042d585aa0b4c3304807806606fc1f68060900b14ac356480190061ef428a47ff8d0e17ba120c4290de6109211cc2390ca60902393c72706511fee03d91288ff30ffc8a047f1810e44e23f4c5c920b11f8634b9062874704041d147df87fa431a3eec35b20a915be332856e8ae319942b844498cce1122223c667088d1f6e7f88fec8ae719942b9456b8cca15aa2b6c6650ad91f363f887cc8f471fc43d147478fe21d1a3e2c7f10f891f5e40087fe8f0f20043c3473b90021cea006c7e900191e9e3f487a68dfb1fa437e47bf8ff2456235fc7f90d7d1dee3fc87d68ecb1fe43bd47638eca1d8a3aac7650ea91cfe3b2873e8e5b1d9439647bd8f7e1ef23d9c7bf0f651e963df87a48f3f1efc3cf478b8f7e1e2a3eac7e10fa91f3e3f087ce8f131f843c446c7901a1b1a3e8c80d0fa11d763ae87de8f2b1d743ca476f8eba1dba3dac7b50fb91ea63ed87a88e3f1f6c38f47698ff61da234fc8090d3d200e403869e8fff1ffc34f47fd8ffa1a7a3f3c8050d3d1f8e401869e8c971f9c32546c78fc6192a006c6c700191afe35f800c94cf0964084828c94cb0234867470781fe1c1a52cc669211d1846349861084db1a5c13644b98d2a12e230ac6930c2912ee34a84ba897b1a5425e44b78d2a12da309c6930c25185e34986168c1f1a4c30742738d2e09ca137c69704dd09ae34b826a807700ec5f64a5185ae0cb2503c02f008527ee018903c93e700ec5cb49cd80762e424bfc03b171525ae01d8b88925b00ec5c1478380762e023adc03b16f51d6601d8b768e9b00ec5ba473580762dca398c03b16f11c5601d8b868e2300ec5ca470f8e3a045a384c62d0d591c1e04380db017d1bfe2b0801a8deb1af435646f387d214c2378c6bb20151bbe31881c28ddb1aec80646e38c620fba361c109042e44722fcc52f0a6e1ab22fac525024513ee2928128893718ac0e241f583ea1c52208c7b50eb50e6e4f98285140d095e3ae8782811f073c020406d8ff21c3a020c39b008200ec34a8697011e035c007803f171a2e1c85e80d9219a429401d869517062ddc89d8b7316ea04340138257009e1b8c3fd86ef0e1201b45c7840520562e4a12bc03b033e06945f28b80811f010401d8257008200ec208839b0082023c852803b1706446c5bb8b7b021a0a7401d8695217a036408b871f0fb61bcc03684050a0e2e4a208c08f17190e8e04280ac873707340e58041214a196432682430d2a1a5c06b800f01720e6c27d439d80762e121cdc03f00762e345c085ff03a22e5a12bcb87011f1a9434a8697214d0106047804103a6076c376408f811e01040e68c3b00762e1c0e98c2918b21a9435190b1007e30140e1802d220a00c40d08bbd1752095c62a408fa17e01040e981db00762e340478b9684af0fdc07183c311c1079609a815881f300c401f404180820e745ec8bdd00762de4858816b17ad01061ce8041182e30ec01d8b8721621d32020d0f10081023e01d86930d2e319c5c04041873a00ec0208b8d183a310c85881e480830e74047804101f2095c35186930d2e0e6c85881c9074606721cdc03b093503e607c803b172e42c420840f980761a4c34b8b83216203e4008802d20c2067207cc03b007e2e0a020c08f04ae0e7407c8041011e0e6c8b9404180762e0c61380410dfd10462088c2489f30a144fe40f9811e1a542fc839d011e321c87880f8882305ac60640f9873a023c07c8257a15617d207cc6a1057a1a9407c825717f61abc5fc42578d2a1a4c34b829d08221abc5b88baf01ba247448182571249104634a8c8b1762127406e891c811f075c04741e582d63022047c39d021200ec0478b8d183a30b4097825903ca42ac6168c4300762e3435286950d461a5c0e28bad034a01cc4c281870e621fec377806d09f231e48158c7507ea0ff44c08c6b08220f144bf836718c90796616825918861a5435082bd17ee0a7428386950d2e28fc27b8c78811f0e7434a86c30e2240ac4968041073642ac12c86952056042401d869716fe1c1c5da8b93025e101404787fb0dde1d6403681e503ce28fa0f2c25902120a648a68213015e020c06287150fb61cd40f28186873709641ce81090d2a1a8c3498697038a25ac37881a500e626144c6849d07363084036812f0de925ae01d86950d2e2ed485d8b728083096434a902b00761a8c34b86571706312424e90b1038630044c281a7174e00b40308041204e41148488bbb187a311c2228a58925b00ec5c08695205630cc86f81230a6a30c422e845b179230ac058801720451c4634a85070e211df6379806c8e231a841ce82bd0e2242ac35286a30d2e071407c877d04b224b44b5849d17f2455c5d7496b8d2a1a5c51f8985053a06945cf492d8d2a1a5c5f88ba71892037424e89088efb1a546138ba517de)))) (q (q (ReplayFast.packedGroup 6 0xb1c1cf4c9389ae1ab2648cc911942323c06e8c9e9923324464980e3196d324607280db19212e960288ba5014147068de8d0ca37f132428b51638c46458a8dec34506a23d328ddc3450686353a8dcc62f0d5946de21684469bff117c6ff4131858604c2745ce8b02ee3afa8dac16b02da340a8d9c76905e13d767ae85971eed46c614386b5235f0a7c40bc763102d32f626d80cb01ed32ee65d817319793bc60ba817d1cb1379626d86ac994b379465281751bb13abe6a28ef102da3aba8d4c5530b85469e0b88f10a34b0e1c023428d82060a328cfc65b0cbe05128cec0130032466e7f58454a3330fec1dd839f05e2434e3b5877e8e2f39940b88e608dd30f6c373c2d1075d02fe04380e30181000e1d0863d0f6a1e02000c259034a000c05f8001000e1ba2001c71721a61cdc37391170006013a8cbc2a704d5465616f8660a32712cc82f519183121ce43ae863ca31f02c4121518d8d2e1ab28c5c2eb2313152c2b5454189c215028c3c3ab07ed45a62a99168991b16142c18037191946160fe820ea307130427784a0a30318c402d81c4a2ff0bf4187801aa2fb188c13d814903c606ba876c28721d945e601a8064a2ef3384764833f1d9545ce31b859aa2e33ad476685ff1dad45be334916d8d721a2a8b5c4df0d762dca8b4c5e10b05459e2c2865d0415458e0a48572a2c3197c106515d8f3e111a8adc4e707e9456631a86b2a2af1fb433951558d3e1d5436a5153890a11428a8c6ab0389453e239913aa29b1ed481851499b9603746ac50078cc60a248035145834e06846d151418cbe083a6c8cd91034a3a5a89fc54b0ad944ee61087e2a27310bc2244dbd9b76354c06e8dbca24f13ac2514de98b4219826e7c14920a9361e32e820e9af735ec6f48dcf01c6361a71bc74f0e8935ee6bd8e369c8f086c33b86d38da61fda6e1c12f0d7d014e00f803d224e014a643cc87088d30b63318c2c9af7370c0728d7a9bd3036c06e8d629b1b038c6c64dab9bd2391c0718daaa25700d403051298c3e18dc892c7d7101e1aca0a0c14102861982891c5250a092f4e1678bd2a23b10143df41b38366018288dc2af03d944467a983511ecd44162eb8ae4a1eb17442e58ae0a1e3404c33a50ed84f60a822b8c54b0ae143a601b8baa8f7719dc13d87baa18b431425150e782e2356a6eec1711bb9438600f83bf00a11ba60d286e89c4f0d6c1a88e268dd3013c3748186a1bf17fc1d04b8580562e1286dd05d20be435631486108df70d5422286fb00790236042808d1aa91bee37d80a0a19f0fa421350cd806e006a863c55d218319b433050bf825a06840c450bb8816163c19450b3812602da302c6050502060c13550a7837a018284ec28f03fe09aa84dc289211f422c33b506d89ce016c07e5063839e0afa830d0010d614166483827d147941562a4856ca08b13c45fe8517207b1ef440a50278f362042811c6b90d59405e26e8c1c9fe313742284fed860a11627e8c64d0d593ee6228865b0b053cae21a90909c9310d42284dfd890e31f2130c27504c10c8e16b832e86330c6400983229bf700d41ed8c8d85a20c6a645c65d0b11321e3cf880299071adc3564c7f89de130428b4c7d89ae10d42294c7b8f321f0c2b58645088d31e627b84a898eb10d422b4261850a0982639c153041d31be0fc820e98cf13642aa83ab096e319c3074c6d89e211dc28b4c6b86161162634c6bb0a75319e31a84eb0d6131963f387d50c0d318e32d85850b0600dc169831a98c30c442c44c5f832e09c262ec4eb0971316e2aa860e98b31aec08f82ba98af0a041364c5589b20eac25b4c4b89b6312a629c79909e231363dc85149897032c25c4c49861641b2623c5590035311627784a498871e7c61fc7f50ced30f63f686768e1313643844c3b8ab2155c00d4c37886a12da253c4c3094d30ce88982a0986318643564c2f832e1842616c7bb0ce530ae0cb826a9853065c613c1f904d5309688a8c238f5e30863f78676983f152c3034c1d8d761ab2253c42f094d306e20387be982f136425e4c11859e4522606c3b3076e0b4481c4c09981a041c6044c0d981a37ec0878e48981b043408481111bf9302608581091c410e8e0138071180a0e8c38186e0980b0394027428d853a0a32600c55b0c1d2ffe14e903108220a325fdc4e101f904c6012833f065204c401e4bf997f23cbc1aa8f2697f30cfc1a48f2a97ef00b402f4bf38126033a2a1c63107ed12c62588ffe8a7b150c354853c97e302640fc80ce8a7300c429c4775821a1dd25f7c57f063a0c841bd84d708a52fb60ac81fb04192e9e3138ba697d7033c069809b096d2fa61c180468dff158c37f4be797ce0ffc2048fb897cf3f441fe8fba8b6716cc2db866097cb126428345658aca198216dc2db05b219825f1c53102512f8616a831a97b303cc5ec8bdd856a1ab25ecc53103da016c2134b7b837a2dea158c2b10d592f5e21784a097ab07dc1054bd386ca0cba5e8c3ff0f7d2f3e294812697970a240c64bc9803e0d441e2803d178f449c0284bc38c5218525e0c5550b052efe26087e2977b1ccc86d86c29777138c3564bb984b201b43628bb7000e06325dbc259021202fa5dac147038d2ece32e820c9763144c20a4baf8b1a0cba5d6c11900a2443c38d4bab85aa0c7a5d4c235046219825d3c5550c292e9637e86e49747) (ReplayFast.packedGroup 6 0x4b0a977c66d0abe1982976c1d304d54ba632d865125d10fe6271805706260fe2975c91d0982247a974c1650b8d4b9e140826ea5cb0d641a983471f4d4b8e32e826a8ea31d4433b52e185c6115a89dc66322754b7e0ff829504d5259696f89410996259296fc4d3099a2c3296ed2dd0996133449c52dd960a134c4ae52db89ae10d496cc03708ad4b5e27787af1022311462bc6b50172315a854c637161e42a435952d58d2e07fc3358660a5a7186c8789188a5a32c3c85492c2a59f188c3eb518785d61f1e3e39188a2bb0bac8c387c7a2ba1f1a94bd2970ce54b363da8776a597130c2648b40a5930bb464352c78d2e406a962c037063d4b0e31b86b0a58310bc6434c7b85da31ea95fc14920294af626184cf09922bea95dc183183d4ae60b58d5a8f17133c13d878aa4df13c43584599864e174423c86770fe61f3c2cc4bdb8a922f6a623c5510c6e49ba3f4c58b0b0a0c5462347a58f7a1e943cf842d09e21fa295bc65d0fc147b6336823ea07b13c481e4c878cce321a632c47f0ced1f164d789c30c3a4ada3c5c2ed0c3a199c40187e318ca1e2c3e283cb034e47b28cac2dd23294ade3f387d5161d4ad630d92b4961f154431b860293bb07fc147826c936f27743118621136d27764ee8625161d4ad630f861d136906b639e81aca5670134401878b0795251695992b51266132c4a252b5899a134c57752b3899e13242688936a56300cc02f52af929e134c57c52ad9516134c48d52ab822a2022954c28705414a9e0f081c2a54b004c02f52a3a02619ca950cc7b22ad4a7e21e80cd09714a7634b81ff218d4a6e16b83b0a09b152c30d904d0ad94a6623c8890a52f1fb43d68fe4a52b19a42e35293822a22f2250c4f709414a4627b880aa51f138c1898456989b1eb46264c1f8c36307a946c2870d654a2e3cf87c68287050c09b8584984711f46119278a4bf497c408528988fa11fc56c528788fe2b6a942c30722d14a0e04980d0a50302e4136527f8bbe154c33485bca4fb18dc572527b8c6e2cd293cc42f23051fa62238467067214523eec7e90fb949de21784a720f741ec223527589de479a939c0810e4949c64109111a222344a3dbc7ab0f6d49be1938598a37f13c428b503d97fa40f48df526d8b8e16fc2f1832ca4d71fd43395269883e122c29d5267860e1622932c03707f1498e18483f8a4c30c540aa8588a4bf1fbc33a525d8fda19d292dc3271105492623d847d15d1480e1c083690b8105fe0af817e98cb186c2a58c64a33311dc89d4003880e000a5f7c03717dd319e3148c66814700ac051514580e2480a778c2c523311c5e77887169b2345146c8520780ee04628f6c61b2491477620791dca3d7021c90351d5869647528c5d1eb23d9461e30d918aa2a713648c351058b9644125cfc075173d30160138c0498f310c463c4c45898231125e4c07517911fe603f87f8874b101c1d242cd88060b3267fc4dd22a5088626d8cfe827b04f4110523787f648da904c0272411471627391c48ae3186c2b85259812602c274dc2870d69316e3138c5a99ff032c25d4cd799fe335c0b88e9a99ff05ac0b68cfea4af047c2a05255890a10d47f852538b9e05243119054814711140514221844205a2928c13502d1493e2aa86270b0949360fc826ca49704bc0b05059a0b209d413c891a9b1b130c6c6524985da15c271ece3d16c2188458b4e3d8c3a186c5884d8d89a2133c49a4d819b02363471e524789ba114a922c8a5098e20928f4c8cb11420bb445751dd868a48323f4d0f50fd11f7687a8d450fba352a87ad1e923b92b8e6658c9d196a0e8c6554adf95c643d456f5243805a40da920c383059548fe09b8158a47b10d425c523b8cc20b5491cc55f003548de16283bb073d482e2d4832e9d173a2c0b8920a91ab23540f652358c5215841d4860e846f17042de8237016d48ce0918c1d024148c63109014a45f139c07e522d8afe48ae0fb820ea453138c22b522781de017a912c4c3085e111a911c6b12443400c33b5203804e480a66dccef1a0e05ac66d46cf8d9e19ca90fc521243b126427f521b89660342365c5210a09061e3658186a43310fc3304d8181ca036c6c052178c5a406a90ac6510cbe090a7bbc3cf08493c167bb8f650bfe3c12909c5330a5a1ab2908c1711dd5483e1e7902518fa0c6a906d20d06a20d5c7e1520d9f4e0d747d54c3f88ce1e9461f520b82da3a62904c0e500e20142903c02701c60282902c6fd0e25480e0728baca403009c0388ba4a3ff160c8fec65b08ad47561a191d4a3f7356c8fcc1711abd47de36684189e9b47dc68683551e9947de1a4833b1a151b463688446a3eb05c478a51f3868e0d4c69451f1868a3d9a8f7c35b1eb147b68f68fa906be3eaa8f6c35506ae3f228f5c33f06960d247da51e986920d141a58fd8a3cf422c33a51e59a760cec69851e3867633f28f0c16b19f9477e080811ca273130c89c50618ce641843f551dda3ba0d6c1ae8fc8a3bb3efc1af8fc2a3b7148421451d98ce61b1c3f551d78da219ca8eac33d1a59474e2a5861b0ad947462a98584a39f17c42f785530b1147368d58722a3973bb42e2c16d1d5917062e2864f0b8138ee19f8f50974b03945d24d7f9afe38ec0718d8a9aff039406d8d7ea3930eac30751c78966140a8e2c63100b60fe28e1c2850d6932de27284569943)) (q (ReplayFast.packedGroup 6 0x125c02283ef20ba34da1e4c60526824d545ae81f926820f2457c8ad10fc202e425243c9a62a2bac1e48b1a8f7318143dc86bd25fd2a0e05c924c950307e431687e1018e4dd49a885830b0a0c0480e4a7f89de132423e8c210f5e204487986b513b302e4140924c935311ec26481f926ea1f8405c90f30f5e1e6c91282e326d51ee69a087b9165a1ee49a9934126aa181453f89a916b62ac45848ad913b24a24173934c94ff199c56989cb154629fc5a249a9a68218140fc93550f722b6c33393530fc202e44d48b0d151e26cc53fc47f0f7526a61cc82e715ba49da4d2c5c9167612044d1c6730fde4b5a400d08116311ee69a093550c0a07e43f080b90f724d6c45289a309de2bd44e28acd153e2ce4209827b0cc6120440049a3934612945458af9135e198c24087ba894b13bc1cc841315ba12924d1ca81157e2694568839904f6198c97347b9a68218140fc87e101724d544d18b4f249213bc87987ad0f72145498c8b1693474d540fc87e10172268c580935503f21f8405c89a315062b5a4d1c42f25f2199c27790f30f5e1ecc3d687ef0f36200c3dc89a308f64ddc2238515069e19cc58d49a393520e6453f827b134526a66118aea8c0b18144d3c1f90f8b092c1064605950a07e430292ff0d060832302d3410c0a2cb43028b430c0a2c2c302934115de02e49aa89a88c0b2a1421093410bbe181459192f90c8213bc3e28b3724f62bdc2098c811fe64dba3e2cacd157e4c345654605a6822bbc05c935503f22a142ef8667134e4be430287c4934f4d0454285df26aa2bbc05c8ac1134e2a3413d89b0934f4d0454285df03f24d5457780b90cce2b044d38a8385ce104c62949a795aa269c541827b0c092b060fc8ac126ee43cc3d9881525e141a6123908895832b048794aef83f21f82560d2f915ce1ecc40a87b10faa4c5c5724a85950a4d2c9b68301028718b40a181f904e2031c80e87e8950b2a149b9934126aa2b049a98aef13662bec54781f90cce10bc13d87e10ffa02e427b8fd38f56128a560d341150a22649a09355150a4dcc3338fd3151a4c3c4d88ac104f611ec3d288029fa72a149a09355111207e43f08501091e02e423d84ef21e63f7c3d787ad0f361ee49af9224950b4dcc9a081f90fc202e47e988a707724d4c9a0935513522b4c4e58aa305ce11c413d93449353199c1dc9353085e26a4173847124ee321c1cc8ab104f627624d4cad9150a26a427b901984f640627e9c3b9268207e43f080b926aa41a47e98acf082611d499f4fd3a0d24d041dc935526ee3f4c30e862513553f4e9b9934107724d540fc87e1017241a49bb866726ea4dc49a88fd3135609ec5434fd3891e11bc28084ef07720e6480487b10f661f5440a931726f23f4c3538c8ca6f3123c344866911254dde2779080a0d34d04452906911194dd60ab820ea0d30ee4987934126e64d54173847b268a274413d8aa898a711ec6299068a6e74d0435c824b091e1a42840c2e7082611ec8409224a6e31ff43d590f2a6df4cec59152f1962e2c049788b14a6db4d2c316936ba6a2160a590c1d3044a09aa3e2cb2110061ecc59b90f3169d181697c88030f661f14302936c8f8b4dac3e289af073226f29b6c4c921e62742302c4c90ffa1f4440187b30c0a43cc5a6536b8ffa1f443028b34a6d30c3c2c35367899e2c2a9b2c1e32361302e3eb8c0aa3af475c834536385ce41a29b0c40f09d61452894c5530b0d181689486370aa218129aad2bd26a931362778c4d23050f26217839908f60b9c209844707921e243ce535f869e14529aec2e724494d6e9ad86250c3a27129adcaf50c3e26ba9acc06101f540262179008a6af004400c831aa6ab4d5426584c115d94d5657784c5163943062a990c0a61f4c3c30e861f136143ce21790f2a6a74d4c30e861f13654d4e584862513b14d462ac855726654d3e59b861f138d4d3613d92c0a697139c316801300ae0c54992534983c60a7a9a2c42d190d2b7656e846f08ee4d1293bc4c324ed050e0a19332a50f3f6474185111fbd2cbe996826a95bb2cbc9438adc965f2cbc23c8ac6a68f0cb42e04add88e22b728faced123ea344a9a2c47515a14d0e0588238a6834ce418b830303f2083c0a79332a67f44542768c4c894b130428a87b709494cf621c901ca6770e64973533989ca115c99bc65f086e10e480e820ea66b4cb41365333a65a006c998c0c70fc139c623c888e9cdb39b47cb85131ce139b6287850d1cd94cbe7378f950a223e72996c205040e006a995c55902894ca63fe87ab22294c9e09380f6a64b0edc1fb52eda5da090a991c1d704d54c86050931fa16e046298ec2d107614c6e2768c4d1fc94be697c861d0c3e26e298cc41315cd4c5e2a886370c0a1aca98ad3150c3a187c4dd531593ce189458c53138d4e1a22347c5df0d1d4c4630f897aa61f273c3128afea61b0e64968530b8ca2112c34451afa35e1aca95bd2b70b054c2630f89daa60f10ac228530589ee1ac2981c28125f94c0619685c2a50b18b494252ff8c5a4b1a973c4c10ffa1eac3f387d509de31148c180b90c8a181c405818325cd4186278847720c1128621884a0a5fb19ac0ff918f84d609b40e980c7231d4bee883838c964313242608b20a5f32c5c31289e496c32d8431189e4a5ef138c1888456a5eb13342608956a5e70a1c5fe52f189de) (q (ReplayFast.packedGroup 6 0x271a3cec1f90f39150627086ad07d215023cec1430f8e268c643879d0d76138442b479d96761e5c57c89a5086219943d9879d1576279a3d9c9bb152e09ec3d949a593a62692643c14309c21a5c3198c828f8f1f1c46b4b199fa61ff23d9c4c30f652a1e126820a9357092c15d47c78f8e26ac26188ae93571e5c45c47d58cd241323e3cb190faa2a2c3e38665218a10bc3f080b9190e2a1c83d89aa950f10bc332907b24422a1a643cc870285431654f9221138941ee27b82eb20f6128a643c49921891f1e0a18a8b0faa321c24c87e1017243143e389a1102a0a0414392fd12f51f1e24c866524920bac960827b0f8d4926544922184f61eca862c6b709c2141c934504d8d6e122c8464c878cca3fcc3d94b2589ee10c486286b08fab1f5458cc143023e1adc125829105752aa6065829104d91f565458797163219a45a78aa913a2199413d87d70fce203c3ea931716992c663cb8a8b169e1e5c58c8aa9085a274413d8c8705d6050c35b8665041e051c82685c90d12122c56b4b198f2e2c8a57ccb190986131457c4b19964a133c5814abb96722aec58c827b259126964d28b0295b3139422947b389ee1eca0a1c4a515b2050c5aa4ad983f212940a19221184a2b642608b4695b348842728ad90286083c23b84f10cee1fac3fa90010f7a1ad428b82810226309c84180fca47307640e98c26a4431e5c0a184a515b222d453f88a8a333198c8cc44a583f2129289fc65b086e4c02620c55d247115c630d880f10221f0c3d1913f188215c23d9c43110064a443d982812502128a4e7d2ef003512964e784a516b1461e065826c894b12944e78aef10854206261842f203313dc62b4c4b8196136c13682710502060c625501385c64c1a802c2ff08ad3eb601b831d1b6700640ac44a5894a273c5ae4c818c92128a62bc7ed0fd61eb48008c5709452b1630d814915892bbe2a5861b15dd31de03f872498a74a8c2b64c4da4422ff2625c6770fda1fac3e99001183e1ad41ca84eb0975310619e8466984b10d44db49cf841e051c3f080cb15b2273c3f08c2381722d6a4e7c477139e188c45b847715892d8613d93649507186c54149cf939e186c5624b5b88ee30925a8c0b1102a0a049764aab806e2e2a4e9caab04f6274a5a2c14718dd2c362ec90eb15052b062ec854b15824afc41f4aef8bb24afa56dc1dd03b217020d5c1ab053d2b6625288d695ab1d943704ac58bb22a0a560c6230c362712541c673202644fa515c24d04192856126905093b30bb41758ac4910b0bb41758ac290f30a1c14f485f8502205242bc6332319205621884f7218a1ad2252c4a511851ec602b922e8f57081c3f044a5934e050c54187ab134612942808ab5116a07e4278889d0f622324321869707324b448c18c770f660ed416e82df102a198496a8e9b0cd228aa3d8c14315061eac4d184a50f622ad445a885f11391ec60a184a5156a09ec422429b97fa0a6c28b44a582861eac4d184a50f62199442b885f04f6212a42fc4ef09821f5c99d880f1d362ff4981885e90af13bc260883d04f64ca44ec880a8f6312940fc866502861eac4d18a830f62132c27888791596215a43cc287101609ec42047b1936213c413d820d048e4d9450a44a5910a2b043d581f90a9621e41cc8ad509de050c3d589a310f6139499380b9188a1ec43d987d5102a181c25286b495ab11bc3ce4acb848e0832560ca8315511eae0a187ab15172d8430f861b13bd1eae54580b91506050c3d584f1156a2d1c88a87b3102a3a6c35a930314591eae4258665151602e454188870f56130445c47ab84f61ff43d5911511712a2e2739326950b032c26d9326950726dc32f8a8181961f824dbc50518951f1e55a8a8915520bac21785db0f8d166e0af859a83571d7c39d81aa9353173482a479d87320bb491292770f3a02e43ea92bb04e111ee23d9186934b0bb49a249a3a56a26da400c2db06691f16332904c8f730bb4912928b0ae51ede1738faf1f5a0efc6d947a588ea222a3cdc471111d050e0a1879781962bba39fd0050ced0f260f1869f203e1cfc14083c90355181604b80b2894b0a041e4c183184d050e46188b92682050c53f88ae8287234c45c83c9094a18149a58b5d0c5a0c1c2f285830aae050a302c4a516ba4d0459681f90f8a4d4c9a093550cce2c2c55989db04f6078c3fe901f0f560a045419008894b235c4d383c9094a0c1c97f862d0d7a179495b85830b16031c2ab901c894b4d0425281ed26b62a847f989c715ee078c1cc936f07663102252c667085e13bc45088872032212a1e4c3c9169e12941e49341118629fc59b44a587921ee4302934116722ba45a88b5b09921294277880087930f243cb8b4326822b5c2ee8b230992120433987a50fe91e5e1e4860516a50f26302934107921e5c461862d09ce07e426084ef14fe2b3c2408a810bba269433983950fea1ef428a840f07de15fc1074797a6821e5c5968adb08fe2c2c17392250f3e1774935479783f24d0453f879709022bdc1cc85dd13451e5e9a08a7f159d0f2630287b907922d749a08aeb1676129626092ff0c5a139c0fc9375268211ec4d484a5072a1e6c171857f244a41443cb82a90f56493405c90f28f3713bc26083ef0fc2103c05c85150f6e43ca252c47b085e13043169279189a1ebc207879b041e48942bf833906a2) (ReplayFast.packedGroup 6 0x4e961c1852108454e8e1ea805f00260eba9d0c5550c2148f626b923ca73f156c617539da15a05829cdc4cb0fad10ce042843308d14e661ca860ea72f02ec88a539583e208629c9c33f1f614e46264847d0ea14e3e67085971a194e360f8828304314e2e3f68799236d4b8e617819725c530be3158c2ea7130c2c7245387861645a2934c4df24d141ee02d907a8a83186c2a052578d76495a930c63124c1462630d918898c318b463051538c52454a9c2c36b084930160388c049897136c6254e4989ae39225ffc20504d52e960818bfe87e7009c5d243f187e61aac1f8538386a2009401e5085805e4212967c665259d4e0633287d6a6ff13143f15363899e4d8a9bec1470ae530ce6198674a6f704542668516a117422c339537983d607229bbc4ef0d694dce30881d30b8d4c3e8c58d2f261e352a7e3cfdf1f8e0d2c6a453718ca2194c04e536f8aae0c0c2c1400180e600029b6d0cb0db14dae08f8bfaa6cb19b42e152bf862e4afa8ccc4cb23314d7e21a843901ad4d6e10180d6a6a7006c0639334a6373ac46a5816d1de94c662778c569dff055c9814e9583ee431a130c18504c136861178660817b24b405e87349b3f130498d4d93860610dc22b4d9183064c620d4cd911dfa367c0d48e92834f031c07d41a183423bfc6d281a71d3906866c981a1035236826c9cd93034a3a529a8c287050a25c228cc4c90a314d3652885c0989703246254b9f8396074430840bd83aa02f40d28782805300a45cf534b826e06729a4c1f904194d16153924ca6830b4400d533f8bfe0622824d04900810b7616e83aea67718d412a533184f64d22994c41b013e42d43c753198c6a184298ac275050a0a82796c2750da93ca613b86d49a033404794833f1e594c3e19e8d36a60f136c983530d9e8e3dbc3578f72a60f10f406483b109794c0e960820c942319b495b866093ff27fc50849ed850a27b297fc02100794bf616792c09ce311dc73852f19e3e3a940d08f06a5db08fc973c0970cc14b567e591bb1fb54b461a1835d1a194b266c38584a58307ec0fe801aa57f0c0c94452b784024ada5b5c03516d54aee7f08f9f0d5e3f7a95bc20300354ad67918d2502e23b7a65accb508ca34ea761ce1108ca3cca682cd051d8605f46764d0582e605d4682529189964a42525ced31a2a05c478b4a1194960a24508529188261462945c4eb20994a268c2820f03f6006a940cd171e3205c476a527989ca49de7f58452a4d713ac606525f8422083c0fb824ca493054c0e4515b80b6456a7f3c2851fcd48be278922189ee22ca3d2c46f0f49463e3378660a24f28f41448a0493ff0a1c14289fea18b1d1c40850a989c2320a610cc211d7605d467b507b89ce150a826c4db096d3fb60f88fd382be41aa643c4c52521312e21e84b8984305cc0be8ce0981b497c3584b538d8a1c62586c62b0d262aa62708c1c90f721ec2388876914b11cc45247af806601822b8c3f90ae2050c270846d0d76047c29f81f91552141a2b8c14307f211b458687af03fe15c2586c3f916a62d445864b5387f22c345778aca961b1ebc58683f896a311cc4564b0d88da050c58688d69647032c14a924c961b1adc8434af9883e2b362398479159d2b2e239883e957711cc23c8acc952f0f4c35647b3885e130c58c47af87f21ecc3d78a9693cf279c4584a97915e11c444a49e788e2225a3d7c3f908da050c20f81f902861ebc29e87e10196141a3d7c1f9028613843f080cb01de141c29d86a7181a0fd23cec4e11fd9180e0c183950c0d15062a5860287f3050c270869703f21f8406583f9023e1aec35684e101fa18cc28385408b9b17345b343f983f21e740a187af07f215c24e9cef51e7605c46a543f983f21e7410687af07f22a2c1078147028613842428b930bb219cc62987ed0a8e152c2a487c30ae60b8c22b8651086e463c112930116c91ebe3d9879c87f31ebc0a1879d03f21ecc5658b6907f215c40fc820f0fc2032c3d98acb0286083405c933109c214dc07e803302b204dc135822916a62d442628b1a87f3050c3ce87b303f20fe42b8d2470ca20a548c743f983f2050c3ce87b31596083c3f080cb16a61ebc353820d028e1a5c299848507f2415c0f28159003204dc09d826b0452198498084f70ae11ebe0fc87e10196141c3d7457188562d9c575857125851ebe34b814309c21e7435686330f5e274c2a080fc93a707e43ce87b315962da43ce87b303f21f8488f80ef041a050c2428b9301962b2c54584e113ce4a3c18986510cb60fc48c7839520ba0a0411285c313a5279e0fc81430f3a1ecc565820f0fc2447c077820d090a2e4c54584e10d2e07940ac8019026e04ec135828104521984980844b07e20e544e9d0a916cd1ece0a187b30d6e1eee0fc8a2a8f6707e43f080cb0286138434b86ad0c661ecc28387ae8f6707e41068143090e09323d7c45907c614ea3cec7b302861eec35d879d09c21a5c0fc86ad0c662aa44568b4f098610bc61087af0d76047c27080f701fa02e489385408f6707e44e987bb0286138434b86bb0d5a047c3ce86330f662b144e8842f09861a5c33b8c57245e13ac2a049d398961e723ddc1f915161e7454087ba934b2c8c3e3c4c515ed1eee3e387bb09862d3c56289d08f7719944d28b0d0f7627924d2cab9158a268242bc147150d1f1e59b87b3958a))))) (q (q (q (ReplayFast.packedGroup 6 0xd147d7535186720cfc6a04833904a20a423e8832a5032114312889ca3bf188441e4a9d955a11f454e517d82fa05dc7584a0d941a282c1448a42941b0a1c14289f693f32834143828513f143969a88973051225f2504ca090512290208bc077022d3a8e9e7884c9be7139c1f743c5878a37cc1e18d6a878b0f141dd8d689c230b0c85d4e0780320cd26ecc3fd0a260d0420d4dc780260cba6d3c40119b50c8601b832080a701bc0294d9d8776337c2ff8d958f1e46ac1d04cdf87764f4a66dc07b06b6106c8b2803c99a3439420b4cbb992e3a8c76a816d1a2d325e64b817502de334264bce8902f6338264accbb19b6325c0b98c9499b705d40be8d949977369c8ef8c9c984330849404ae389f2213a1d1cca30e2e0e8c5718cbb02e2337a65dccdb1b390e8e65d817502fa380c1d18d94997732ec0b98caf0746325265dd415192e039441647178e2e32ec6654cdd9af6239a1f3c3e7084532960b7817519b927d6142828713e9328e6528ca3195605c46ef4cdf9b4e0e8c7084cdb8746381a667c099019d328e6ec81731945333666d8cdf1b8e333466d8cdf1b8e333a564c569159127b614389ec99bf336c0bc817b02de337a666c173199903ae075917ca84309ec13e88dea83f0d1419c8d30a83b0d3c7df541b991a0c626a1cd4306963f0283cc4d109a62bca224c42d08e611226e4c67720f23fa26c0cd811b91506626e848518d5505e2429246a41b1d8c98a4dd982ea05f46ec51498d2a13543564e878c62406a719c6530cba16f26e5c5c9069648326dfd1491b7d360e6c18e3301c6372a6e3c17502fa05ec7434d8581c636126bfcd7f1b8d505667e859319bd1fa631687e8a827194c10551fd8c5a160a630c4e3062247f463054118c3a134c3eb4c17802e10ec0678c16a81f4a8c8c4540d899a13244a3540ba81629842668908a817131c260890aa5d74bac26684c715454cd600d80cd2669502626584d312154bd602f81c68ab315640a68c6092c34bd44b084c71681501e13f84cd0fad50161769188a80701ec0985401839a16fa251c25309454ffe1ea8424a7fb047c29f53fba21e48221c7c38f07224fe61f291a0a7ef01ec9c153a980564ea29fac66d0485098e0c28262a7e718ac9cac55b0c214c860cb819b02b129ae2718a6aa54f09d41418fe9053e060c953501f84ea407a976c14923a508fe11f92ed01614c7e0ec85c6971b00445c651eb83f6082a837c62f02a6474274fc62f0b0908861d582208da70a242e98dfd0da619d2747c2e7099e18842eb92a09bfb057c9ca4df789ce138426d8afa99b7336c6fb817102da3a7a6fbce8f02ee3b12649c69519251e8e27786b0895313b483743f381ca009c038804f0c4a4822004c44101ca142401383f30a1203940138071014a1bf438e8119020a142407284a9211e11b463e800912b112a608980e51066137435b84871bfa141c29f446b810a040499043f380e20fca004c0e5004e01c400483f3820637dc08c4009886247ac33180e5004e01c435a8815101e204426287ad0f4601448a283f309521b94370806b02020024044843321ee1d9423587e508f20e842a88328a3d7039403891eb01fe4c7a9f8c4d509c20342869c2c50742434c17953ef805a01829f6c5e927ce3cf29f5c28903e209729f4c62d0b1535e607280db1af128365228289141943b6081807f0ded38e627184589bab4a3440b90ec9b13199c26887d69afb35f407180db1b1135f66be80e51c71371e6e38d669b8337046ad4dcd8026010a6e4cd6d1b9203746ea4dc79ba603746e34dc19b8203746e653e7a7ce174c2ec8b5ea7cf2d8c2e78b66a7bb176c5b151df82e2367220cc795083142f61348bea9bef1c7437e80a49b7b37dc1a28df084930924025936b106136ee3ca841a993f12640684c318ce217c22d2c5a50cc1092606c86bb09ba30c4124833727ba037464f90bd0e61327e35683e308491d3600f803c849303949ee86bb09ba1d343568c9f248e121423682490c3203a4075913a993f044c03893dd01ca037406c804b0d760a6426e8509089610e429f84b1193e007c01e86dd0e3e477c0588dbc8493039406e80d902261aec26e8aeb090e092429f8453016a0b4c258832d1b8e36ec22f8dc8a7cb0e5425b4c3182261aec26e8545090e30c446b53df801e4f7a9f1c1f104bd30c69ee80e502261aec26e85450e9a11b407480eb186244ea9f0c1cb184d36d6200840b1b694f7e00b831ca7bb044c35d84dd0062425c021837d0a894f6e31590a891ab1a9c46a4b9780fe2e5a997ce6d265d23ee47d815f12bd4f6616b833497630d045d852cda59a18f29ebc40d080214529d0c62727414f561d58c16a7a70fec20b4c4d88ee31329e8c65b097a0b7c1d852a984fa4aa29e7c843279b11f441f4a6b8d2618a48114a2794d60a2451353cb8f9e204a9e4c3ad096d4f1e1229088a78b09e43eb53c38cc609e42699092a78309145ea507f8d2a41fa9dfc03726814ef635b848b0d111d4e3a984a2a71711cc9c58676a7774cd4049801aa773165c2c88f5ea76f06640c78142a76b18c40f653b38102105a09fc13f02d14ec62d88bd2a6db008404380db00ee03049b6803c900304f419a8801003208b40b453af86c2451a9d6c08701fe03029d5c09324351bee01086fa855b0ab435653a985860cec9d3c44505e1) (ReplayFast.packedGroup 6 0x35b4391943d219635ac90f80c4815b01a46b3840b012e354c08380ac811b13ec046870d002a074c0ec81cd1aba358c6af827308211c360348d6708161e12046c1d9011a13eea1f942e811b16346b1870d1ae216ac0348d671ae6102c04b8d53020e1efc38c808c882301a46b380971aa6041c041845f1ada11946b790310822430c8658bb704b2299c06c8ba5053213ec6ab408d820e07340468d5f0eba35aa386c09700d202e42e481db26e238cc2de865b0139169604c809b0b6901a604b8d5300d21c346ad82171ac6169464781cf23f11c362d28c8f282a16c4385c1cd286e35c22d2d4150b1a01a404b8d530bea355c080870b1ac6085c6ad85a506da02346b5470b8b4a0dcc6b881cf03b2510c6af45a5801e0112164c0971aa6073c6b181cd042e356a056c0830e8101a600b832d015a414c36e82c9191e01a46ad81cd1abe50fc2d28d6b287e4e0c0be8d65276235c22d2c36b06c235c48a18d6480d30b2464780ad20a61b740b8870b1abe01a42d242c9815a1c343ca83370bea0db41b383711aae35ac6b28d6d0a264ae41648d5f0b4a21be0e88b988e1705d46b8836b06ca511c6b540ad812e354c3858d63015a01ac08085a51aae357c2fa8c8f03b2439a056c0971aa6020c056470b812e354c041810d0159169604b8d530106005c0e881cd039e072c6b98d5b1ac6357408685a521fa50f46b5832d06d635c42c8924b215a1c2c3ba45a5a2322e049254273842605a204bc0971ae6076c6ad800f03a209cc6af45a3824e355a139c1712869025e8fd8097012a2e6c2d28d5f039607346ae8d5b180e09cc12d8c8f02ea35c443785a31acd21be20590c3287a01dc6b5911b1aad09ce2d28d5f039a356c0498d55039e358c0e58d5d04b2025413994151ace165c4375415802e0cd2603c0931aaa16946af81cf1ac6072c6ae8259039a356c09791fb0106005c88590cb031a03142f985ff09320edc6b445a58f12356c6038c8f002a025404b8b9b02fa35c46b0822b02d216bc2d251fb8126355407f81091aae358c2fa81cf03b247ec647460b8c160edc1d884d9097116ee0b88c8e8b6b16d42dd86609b2b10042078d69078a4ae42ff82c51b294bbe1b5832ca5d3080497492eea1df100487e4db58dae1efc6d3cd63021a354c08494149b43102c87747d99ace1f646b382c307fa0cdc19490f70f221fe220ecd651ace0b0c1fe8337287a07446b9841d1aae07340e78d5b1ac6165c08190f88fb3165c279c1cd1ab5107620785f5071614943bd8126859350f41648dd91acd080e10180971b410b2619b82c90ff235ba164cd650a2610741b982c9191e35cc0128da6883b0b5c19b851308da50f42078b9b072613cc20e8401077235cc82f87d9095e35640178335258216ca164c513022650f41b985a917a6323c6b293830dba1c7c16481dd1b6a047295cd43d081e35a41e283fb08291f663ec8373257151460b581731ab243746b8544d8586102c19d858d06521de436f80252896355ca268d5b2236513e3c48d5ea89b0094161840b0676163419487790dbe07346af80790079512e03b803ca23717d46478b9b1ab605b46b08d5922360abc5bec1bb16f943ee19c90faa89305bc5038d58a88f4e0c6b2544586e22942a1ec07b00fe50f2a21c1731ab551069098428a87f01f403c943d9aae17d4647543b88ca359aa1cc4dd08ad50de0be8d5ea86b00fc647472787f60b141d045f58e4e17d46b890b128673564a18c179285f07346af502986da373481447279ab61c9c2facbf50bea359a5fac373008d1d763578d6f0a0a14242948d57053a0472046c1d31aba07346af81db1ae6020420086f721861d74865863d0bfe1abc6b48d6f0a0e12642598d55011a2fd2a16c29d0f7e1c648188411042608ac1468a671aa6093c6aa8741022e020ca1242338202040c6a982331ac54b9e04a92e6a857323ca14c17d1ae10f2e1e5863ca84f2fec9d5542581b2033a866c2d52199505692c8d54a63b00c419b8044a57305dc64750ff816e354a5ccc4011ae51f9e6ac81791abd1f660bc8d708f0b076c6b9477b855e35822fac5f50186354a2fac45f08ca35b46b789fb070e14942fa84ff091e139463a44f38102106a0c3c7851ab604d4040877b0f1a1f6487b87b508160d1420d81870b1a07648188d63021a354c0b4822b1ac1061e1a287df21fe061c6b484f303d235ba3e8c36700911e260b58d590f0b05c4a0a4725879e4c72303c4b320b90f2e3da87928593355c08181dd1ac507a61fe81e90fb21dec87b878d06524ecc16082c307720b246b241e981020ff431e85f303d20ca487b87912766106c1dc85090762471c00b8d550212041c6b18d53046602da0f4c2c1076e12cc6aa810903d10b26a118d710dce12cc2578d5517de04240838d591ac6354c95c82330169061e1638d690586359416094231ae202041fe86f720621c943ca875d0e6e0ee420d81870c7a165c6ad82c91ade1b9c2578bef1ab242fc0e98d5c85931abc0f4c1d91ac5068e0bb8d58830f132c16382c30592002c04083fd173218741e587850f121f443f38607034607a413a8186a84705e46ac817d282b42c46474db5853a358a12dc25b0e4f35c40b790b11ab1096e02383370a7235941b983851ace36d42cb82c30e4e44f4109825a9bd3169c6f453cf86ca482a9a8d3511a5e)) (q (ReplayFast.packedGroup 6 0x323c0b181771ab205f46b88d6106d60e041bb8d671ada3594a26874082c702b40b08c8f2852058c8978d66834705846478069173605dc6ac8d61026a4944116823282c705846478163015a08dc92881a2846f0584647816303a635740ec8d63015a0a346ab81771ab235843a086870a6a12520b1c1db1ae607646b180ad0b5e058c12d8d690ee63594161823684b735cc16382378b1a102ca1f8161191e01a45cd81771ab235841198d65067e0ca487b80b121fa04346a9423384124332056cd5f09e602b46b58d5f10de357c12d82371aba02b46b5943d046643f488c924b042601a40e784fb1ac508ce6af81cf1b4d02b66af82331ae202b40e68d5b059a0dac2148273270a4ed40f68161191e2e6c0b68d591906054c2f842cd846635c4056836b059a35cc0e58d5d04e64e141dc825b025e073c20e8d6307a60f8c6b48d65080e17fc16283a10efe1e0488c87371796492a056c25b046635c46b38543059a35cc2d180ad084a09cc2fa83b90816058464781cb1aba10741e983e31ad235942ff833f074246b419445f5858e0b0c6b487731ac902b61bb8d650586058464783771aca009419b840b06521de436f80ac8b4713cc1198d710a86359c0b08c8f0b4635a43b98d65067e359c1198d710a86168c6b487731aca0b0c1668d730816096c0b08c8f065243dc0e785f51ac6355c03b85ba8ee70ddc7bb45f58a8605846478b9b02da07b45be8d588b47359c2a182cd1ae6102c12d8161191e0b1c2d180771aae17d41948773221607b40e5819f1aba04bc99f45f582c2323c19b8349085214d46b645a38a860b346b98d670816073c0f681cb033e369c6ae90310bfe04bc53b45439ace35ac1fe943d00d207346ad81cb1aba07440e78d731ac6369c87e9119227a084c27dc21721fd10765cd82b11ac1096e0e68d5b0b1a08cc6b8825b03a235cc2cb8d67083a0c8c27d8d6b270a40bc0f682730a8513ee0e582331ae207446b981cd1ab6165c6b3858d083a0c8c6b48161191e35741e28bd31ac90f162ff840f080e00941a883c521a6159c2f5441d866e08cc6b8825b03a235cc1b5836f06ca35940e58d5d1ada16349ec8d6b1b2a142428985a284b707346ad858d046635c40b08c8f03a235cc0e781cb0b2e35746b38bd31aca009412d85eb065e0c8c1608d69083a35ac9c282730c5a0fda20ec40702c2323ca1e83511b39096e1198d7102c2323c19b836b1ad650f42008db5015b512c056423382c2323c0ba84f282c305846b981d11abe1f646b881db288505863ec8d7100d205842c685910b1e356c6b381d31aba40a46b5943d0802096c6ac802f026a006c16082cf05ae08cc6b28d69066e367212dc7d91ae205842c894311ab508ce6e3804282c310746b581611ace102c3ec8d71212e359419e82c306521ddc85682331ab613ec3c48d5f0396357412d8d53042e073c6b144fb8fb235c492581731aba08de0e58d5e846708dc0b08d6708161f646b8841d1ad6425c6b2833d05860ca43bc85f51aae1e1411984fb0ded1e163ec8d71039a49443f3423782c2359c20587d91ae210746b590971aca0cf4161832921ee18d42fa8d5700d217043c2802f026a006c2ae82371aa607340808d5f287e43f23c2c6350fb205842e087d9286635c220ec0470f0a35b40b087d91ae2508c6af85f51aae0df420e8d648f0b05846b387d91ae20d0ca1e840b0bea355c6ec87910f2a43dc19482c708be35a46a987850ded05863ec8d7100d22e6c0b08d5f02e605e46ad8d591ac200bc09a801b05b208242da880082c31f646b885f51aae072c0e68d5d039e356c097825b1ac651246a9810306da085c6b58161287a44648774a679b9a482a3ecca671aa62fd46b391a508be35b220ec7d9083a35ba5bfc385008d299e03480b08f0b355c08280ff1ade35543bdd427238d1d761fe833916fd1c2e38583348eaf50f40ec81db1ac635cc08690ee8e171c2c6b6835b287a0b0416782d71aca35a41fd81d303b635746ce8d728e170ccc1b7870a851b50bc1198077042601a40be81771ac235c46ac942d026a0a343ae803d0ef6359401b87568ebb01a400e80251aca1d5e9a093b11ad2100c6b3428d853a1b5c3ae8757049e0a323bdc337067e44046b3475d80d21b5c36e87570e3e299c08b94251aa91d0604b87239ada4944115845f1aa51c362aa85888b77040c87e42cd83a2357c0ed8d5b02e2514464742c9859e4f3a139c42509be10a2056c77b1aad023631581c88107041488e4069802e01a46b3808d1aaa020c205840908060ff46b98d6f1ad235ac25983af238e107c0ed81d11ab6357c02385ba812f1e246ad4083859a356c0568d6f00d2359c04b8d5308be35b4041943d287e35ac6af8521059207440e584ff1ae635742cb924b239a09ca041c0691ace025c6a9845f1ada02b46b780830202448c6ab4083859a356c0418d63039e513a041c0971aa60b346ad8083178910462598506859b02b46b781d31aba076c6b981cd1abe50fc04b8d5303b2358c08686f704ae141c139c08d1aaa01a46b3849909660b346b440ad812e354c034943a811b02346ad80971aa602b46af816b1ab201a46b3845f02e205cc6b68c8f207635c2056c0ad03a235ca056c08d1ab6513c0348d67011a356c04b8d53020e020c0e581cf1aba358c12c821708ca117c89e80ad1ade) (q (ReplayFast.packedGroup 6 0x1d3c3d68c8104bd2f165e288dd04ea236a5e2c27b04ee240a4c8c27f04f226425decde31bba32a20f4c40703d12e9616d832c9737005400c93570fd20c7a5cccb97216e2e125cac0870df52e0601980fa96fb04bc5de911696c718ac8114b4183ee273e74a89ce967f30ec0a980a8963b083470b8adf83fa02ca53bc2db066129b60f790ea94c3054c4dbc6ab257e322c10748cf972a1a2a2e8c43d087640722e6d2c1209219820d8c1b10b9a175c2e88b5e8b9b17345b1486f8c524722391c7230bae4a8a435c019033a075c91a48658ac613ea42fc015001e0562400c27922751ffe0ab8c6e8fcf1f9c77d8eb302da35423f3cca519e205ec74847d99b0e161a3c4c65f26e91de62a985e126d11d5e0a88c6e8d6309f413a89088bfb1a9c15c45fb883e40e22d7c4f1167d13f62778b56894b07fc9ad448d9132226c23e88a288c7076c308441da6a20d4469b42ef8ab615542f341f58c6210920d6c27f0c4a4aca0d3c27f0c4a013426981ac82670c1471c40a98c5e1622001c58d0ca2194c054813303ea1ffc0cf81430be610c427b81a70cee423c91187ed0fd6086c14087ad0f4213141368467017231e41638002834f13940d3421b8862406210ac0b910bd07d63288653026626dc05484e50eae083c2298cb7028e11b417186770fda1f0c10a89cb18e61de459e81f516810856272865108a611b433b87eb0f4240043f687ad196e194c10780370cc6193c21884f70d6a488c2348c5705020854262924d04d61f9405c80c7026e31e420e93bf0bf626cc2a18b0883eb17642a5856e826729bc05487570ca204cc14484e5245e423c0d3c46d08a504ce3ab8289015204cc0c3908e826702a4099818788da31f2099c0a909d648f405c865109ca13f43ab828903e2198c2c686771c8e1cfc3f684630e9e1f944378265026617f48c840ab8be24d32054c8a70ca21d5c05589b708e619dc3f590010152061c35a40a98ca21d5c05589b709d602a40c3c28914dd02a605584db0ca212e405c8757015226dc45e886b08e61cfc31a86770fda1d3c216866303e21f9413281830bfa4e8446040ab815219b432980ab164e2cf423984f70cee423c0fa8a26815702ac83787570ca63fe433b88a7085a061c4e584f70986426c62b8986830f1d5c7fc86770fda229c3a780ab0cd2193c329864d26ea086c34e84bf257a18b48fe901b10ca0c042c286bd203a4c0c0a781a70552061a10dc42d0cee198c327938b05c6160c30c8627229e050c13b87d914c102ae328875701520bbc10d8b43136e136c05585c90cea1fb43a78a6f10de210a10dc4990a02086a177c66915ba11cc2f08b268437172433a87eb200213dc35a86b108621e8432686530ca237a42d786690b1a086c2338469091a480c1c3840b042e0dec7738ced28063bba055c5c90cea1fac3d086530ca216bc05487570cd202ac4db850103ea178456e848d1686086e21884f7211e11a410b8ef283eb2c9c8408b3c8157172433a87eb0e8640043f6879901521d5c53781f1051202ac72391e708ca13dc45e85ad0cda19a432685e10c5e12347c48f5b052e0aa435684db1bee2c749b18ad2815302a43f685d90ce902ae467821a81531d5c06c86630e9e1e6425288a70f1207c41448473085a391c84787e5015602a427b854b0a9e07d434e844927160bbc04f86f90d8a01b40c480c104c907d69f586d5031207d40604789914e1e2432889b714dd1e262398677244210b432988b310d6130c62b44a5894a229a3a0c18503e20a2413b825c894b1e243a787570ca211cc25292cf097e20043a08a5310de4af23a0c789094a4b3c40084bf08e61d3c3ab864f0ca221943a087e710df3ca414480b918ba423a432c4c314c24fac1448183030a1cfc965863521a9200626186510fff26dc45944a588e619dc21686530d3a09dc13d820d0fb2129457d8a8f14a6032c9a28cbc894b067c3ff84a50e8222ca3ffca610e821f9e5628a6c8fb3194c27b8c5710d51e263cc8789114d1ece14393308f1311cc39b47858ca6194465b8781841e1dfe171937c8ef34e7c0cb863504d60a0439f47578cda28a23a0c6510a0a315239bc42d05da133c22347238bae15ca385c305092917d613d92ce8b47003c9ac45438c56065c30a44fb87562f0a279c151041d107600d8feb05fe32da1fbc6a90d4e01741fb43c58cce1eca1d0c63122b50c8e32e864f04750b3603e90fc851b2b8c143828910c9096e35480fc846f01fc5e841e9858a437a0d8cadf220a2baa0d1c0352681061e02b935282c718a460041618a4a471a056c1352199025e0d881ec80d302b404b80ad287e058464780691736076c0e981d91ae635746b181631ad6100411b8d67068a508c0bb8d711ab204d40c381a30b1a16bc31e86af0bfe35846b78d69046607a487d8d648347058464780ad046e359c0bb8d59284635c40d18d610ffe1c8a11bc1a302c635ac0e98d5d03b635cc0b08c8f046e4ec42d88d6506460f146b44237815a0584a1541a382c2323c05681771ab204d40b18d6b00d22e6c0be8d711ac2096c6b38237034616bc119425b82c2323c2d8870a846f35940b08c8f015a35840e98d5d03b2358c0bb8d5902c635ac19282c3071608dc928828d0456355c6a98465224635ba11bc161191e01a42c687df016243dc3ab8d5282c7076c6b980ad02c2) (ReplayFast.packedGroup 6 0x182426d8695055a20140934131880249ca062c0b903aa136c0ee8c070123024430840a789b612f432d81dd0c2d0246315910326b101ce56f820c809f08340fe9089016e013c9a48de71c2e021403987031e264224108820d00660aac958865d027207f40cf81b5037e02447818e45020e42ac688802100f2029c5be82591d9e49442c681db1eda184406286d9218600f42058407066e3d645288f62818b442c865818b018a17fc24c8f6320ba4efc7ac8f51081604c2381c073009e1b0e5ef821080e7379c6d480271c2e021402780731e26073476781cf1e8a1dd438290b5013e038c04c8e4480e7379c6d480271c2e01cc0e981d51d9e3d1410b86c31c8a038c3814a658d760ae2381c08517122992361c04f01332fc410640739b52379c02793491e0601cc0718e45019e02641064073834a01cc6f380271c2e02145b842ab809e4432053c171163a3d12027d349009e08340fe86c32156013c73580d91bce3444010807705563d1438180a71c2d1c0e0818085013e42e437c829d0e063c4c3ba81cd1d9d0aae027820d03fa08449a486c305560b92361c0f501fa136c06b42e5a692422414b404fa23a013a155c1cf1e260764767820d03fa1974329934900660aac15f86a70d521ae407b80d703ba4b04172815302e63dac2f885e90656171a172c03317da018418083a71be502468178c172581013e0538de71a22008406c8e17010a013c04f8e450df21c0c03680911d9e1b0c0b88f45039e3c4a048c1d903a63d145db8f02809f379c01080d9010a027c04886dd0dfa1b9437c820d042203bc6d4806f0e9a013c028819f222e446c7898f51039607341728f031b863b3a155c20d03fa084432f908901b2379c08f80b71c2e02141558e4501de36a4013809f0dfa024437286dd223a344488c806f0e9a013c889819f1ece446c65b848ea23b42c410842ab84220aac8588d108557379c04280d90042027c37c870300da0aac7a286c3176e3b3c0e98f0285570aac7898171163b076476740a7a112029c58e511b827200dc97e81591eb215fc1a58f6aa2270d5488980371ea144666d48d1100de379c01380d9066e02bc6888de71c2e021489a5117810a01cc013809f0df21bf438186e5009e069478181d303aa3b3c3ba8f44a22b08348448adea2270d241aa8f5925fa3d4270ece71112d362e03b806f1b152c4e22d845d1c392786329865d0b7d26ee4dd8b130c4a27824ddc6230c4226ea71bc62323bd0a0e1418e371fd923de47b862111f9282e50586211405441623e9138a203175c3108c2ca1ff174c33a50fb8bc24742879c2851865166e27790488aa315442cd425f89de097a404c113101143be8898674a1cf295c3108a72a1bf240c2638a3e980318fc60047538ea64f8a12fc0bb098e097a5bac0370afe2dd224fd0c9093d434e0718000a1930a1414488f48a7f048429f50b7899a4aaa529ca53099a2412856c4cb09a6258a141c28327c5424e08a9314a10722f430d88c09abf357c33b50819196186c46950779186221c08a8830a0c73424750817702da3c340e68ec6843f087c14b505b943e1b4c59a5053881a4642824c285211d40f632e86532077074c0eb85bea063033c25e502f81320352233c43109ee119a814c28917f931ee3108c7a9ae732046b9501981fe4db26ecc07f1bb140161a1941e982f0e9c60b41178202045a7fcc401276515c62b3857087f3159c1fc479d890a1e72000c109000132862018ca08e4f0eec3934d6d89ba35b26b2c6bb1ac92d8e3498b629f7f18c483f451d836a420a1f3c51d07cd3e9e2719004817b432405e4f298d264f6a3a6c06f0e993bbe06d93ac9dcf1adc9344c3789ae30da5e0c62717813ace349864d0caa19042e1869520ba07740204e958cce453a23dc4c908f53a46334926c8f7318843dc49e7959a279a747c4c321e5391e16782d908ad2b4e2788ad29c2306948a54df7806a0b441ed831c9bd30cf4708441d883a4d441a48341067634b220ec41d1bd20d541a68d349bd33e9c1ad8d28883b10747d44de3a3823d626eec4df0c5a107c6e6c30707dd371e1c2837f238936d687585729b4f132c176847d254135ce6b981429b2b1d1c10c4d738c624b1a387c66924fe076c8d440dfa22a037c63f4469885a11f4264867727221fb43f587f50f321e843de8449236e11a421985150056040404f807f0dfa1c3a6b8c39317060e423bec5e322dd046e08d877c902f045440b414582ca05126b7c647043135b624384528c0b18142294c598d76418c62c4b19898e02ec58c4d6b89c241da6b4c485271131ee2678c7a9acf198c8494d6589c24ff26b1c47f26b93586318918c9abf444c98a4d5d8baa057c77548179d36205c9544d5b88fe3a3a20ec41d1f7d356634a843525b62e2a5b4cb670c6e2da26abc55122e53556082810321151cf613f804d09a61cf40d74d5389b6032c9ac48a782a6497a3d2c61503ae183a3cdc7a50f36229a69bc535084533c675a82591d8d33b61238bd4994b15ec2f54c8f8416194c3464c8b890e416a640c629258d1c36313870c98f31f342cd441787fa105a62ec46f2079315e2a391590c21301e27d865b27a9142e142913b0cee423c3fb850b24190c8e19185be97eb11bc39b49d993b22b3c5e8c2e915ed2f2e080811893571ae44d5480f860e4fa212fc6b5101e)))) (q (q (ReplayFast.packedGroup 6 0xcac2a98587270e1a8c0b2815728850e4637a942b26c20c3c01f867128561bd42488ffb26c20c3c17e92b70aa619b42e489cd07221b462df80b18cda077405893f4872350ac2e4906f0cda50ac2a986f526c20c3c17e92b702ca379c24b8671092217241c881db250a417c62d93551ff62734508842b05c64be49e3913b0cee1b447f95361a856125c37a85530ce217242c3849121620e4a1dac3b528691bd6a1585c90ce24d847388495140e273437a5361a782497a8ffc5c90b061aac22b46f58cda4d8437a4e818aa60c5ca2146f582ce46a224bd42b0ce2125c9428426892f154c2e484210c5a47f41f08311212e125c56e89cd278e1bd2726c3170b9247fa6dbcdb71c9a0374740446383a6118a54dc47708e62a6aa2dc82d022a22faa2cc44b0cc1515e95881c4a8ab281c024858aa85f09ec13e88e89277133c49d539b933609dc5214af38992132c5794a45933a09dc5224bc58c424e6a4becbc5285e09e413f897ca8a700640098158a8a3134c5784b3d89ee2cf2a27c4cf164d250e2628942a89b505c22b84d70a014dce2799372a8931a5421a8660a88f0c3422a54439fd62842a1fc30d08b150f614a823aa87709ec4c35437a4b24932a1ac041044a0e72a19c65b08a5242627b8908a86319b49809365086e0b3c7f8542f84fa2f12a16c27714f150ae2ec88ca88d313c4234542988ee230aa13c2f907dd1cf6312873ca84b121463e542383c6428a856c4c72159508623988a8a83f196c2df541d89a2130c4a943238cda073c0e8832284db07fc1369259048550560b293648e0b0324382540389961324578473f850a1cfa9fecdc316814f8e182939298eb138c1828c74a6d313c423b922292bb5034268895ca6c709f46c4517d8502315a563cd4b263645f40e68f3a92574d8c563892a85574da41558abea7bb4d34337499385222cba3abc1f90eae317c063899284bf09e4144825ea7b709e412f53cf8d2a135460e4ac7a6c6133456353c984fe4b3a9dcc4df0a894ece13b92cea7630eb43074ad389ee2b4a515ca2b248d4486144900122421ad427593e3017248f28aac0bb098e45529d6ca2b08a5359635e901a98071aec6014c59823e316251ccd6523cd28061268f4a93db27b450089ed051228e20a0c14103394e7e01b8fea925f0274947801a925324a426984cd158524a649784cb12514e4e22b9221087210dc9c4c1510296006a9c2cd07053a332a9c1ce33041916869ef90cc847f16ac2d0823ea6fb035c07d5375892a36fa9b9c14b1fd512a626084a8a6e317c470dcae11ee128ae32f8a2a8f93034442f8c6e8e5b052492981e30f921cb470d536d85da22224c9c6ff185d245ea10891704fe264a640cd61190215c29b4c4d1099e24a29b1c4d1099224ba9b0c1f71749455e63d9156a6bb156c9b9535b830618429a8c63100b6071a9a0c05b01f54c8610292e7833609aa8bcc06522f200cc3864269a59609a49ea52cb8c520eac0ee8612a58f370c9e4801aa57b1bfc33052b98cda0cd2058d2e701614ace1258210a55f1ae4955c68d2547194c106516782a618bc8b3526d8c5a1bc2934c62126fd442635d9108a49717c46664d6589d63592910d1c1041d487e107865f196d483621a9228a417083c32f8452a40709fc6b351fb8c561842154c2a90d5937363168dcca3f3083c32f9246a3bf135c63a4e0382da380a8eed073090e194492351d98e2e039464a51cd89320eba8e4c4990181470632f84569f1f3e9477085931f1d3c4e31586ac9c433c4c710475188ee1d428d6c05b0c6207228c3c62f215138362328e0c9b4f18846d3513588e6310c2689134a2e707e48c3515ba2c232da8a7c6690d19317608a8c5ca2974c84613513d885a476289cc86f0cb6315289ac473236d44be0bb8cea9c3f3c4c70f511d833609c2137c19718be09bc32e911b83ba30ba88cc4351ffd445e2668c2c91e309dc13c88f0a00b40146a293931f8538ce32e86530b86076c7195113806e2fb246fc27704f2237a802d1dd200a34ea883c62d0622138c8ff4fe3860e47f27dcc09b26b13dd62f2830b09121a2435386a91f71386e2e78fe29b7f139422c4c498c9e19442448c489b073dd47af84651c3535de6bb8dbe8dc72fdc88384df0dc535de6c180e501b635da7edc4d509ba10fa570cfdb0bb217745704fdba7ba2baa736ce850a263f6a66ed0e51cda3372881c33d28393f267da8fc906723f62257c4af05b943e613580d6a15b02ec40a500383c627a2599c6650cce2cca7c5c4851ef3137422c4f6d9fd6115a781c2c31e053cc622f845d1e613c4e789846508ba3e22789cf8b08be3e72781c40b21f12a5e1e88a9685eb111401582f49cd7005c90d4de78d2a19846e1c43d0876006a6d4c55b0cc1169619585a50035333e31885fa996b17645aa4933926625046c68e94980f100420d4bb78aaa1e921f5c3eb23412d767fd8b3b96ba11bc59d4ba1996a353a5c4c62b0ac606543084b7d832e126a58ec473115d2016856893f099a2c2a3bac0cd0e0b10f404e426784ce333a381d07126c23152304c67720064a322f3c5e71cfe143494345e78a1e4a1a155c4d3099e24aa12cc1b10bce3dc209ccf7927723b52062d2af09a2133c4a0409181222e8488e40a784fe260a048c0b909b6075460381dd014e12e432d8090814f02e40ea80a7018a) (q (ReplayFast.packedGroup 6 0x3ede7db8a3b04f224627e5ca5d04ea2a827dbc27d04ea24126a7cfb71f960cfc6a754a99f1a349419f8f82a94f227c269882ea94b2d747b84bd185d62f42a51c2871e9552867dc8cfea93f1dfc8ad461d8c3a287aa4cc9db16b228a43a08a6ea90b28a42648a1ea8a322e426088c2a857487ca3d820ea5c3051c9708572a82f3ffc3f0528f898e21028ffc4c71acd459e32f8fa715fd298e47e84c71441243648684c714c52bfe94792c092af11b42a28b5c927b2bfc4ab84c512792bfe26384d315fd3ee61868d8d9fd6505a37ac0031acd0ed66168003a856000c31785c902a6161432e8c7280071bd42ee942b22ce1724a4f9485293e1774a1587791b1a47fc001814f041d000e7fd80b1076a050c4fe86770fda1d3c06c942b0aa6459c14c8fb91bce000c234861c9f73172405885dd28563fec1da814313fa19dc3f687ad0f324a142a988af28a20b8c8b494990d56006c9ac8fb90172000c2788e8f213629a2a4fc84b076a09fc418549d84fe212aa4cd2850aa651b4a4c51ff8ef20c2c9c391ff29371aac0a78f6ca2cf50ac05885c90ce209348b383b5016219c4126934928d5526619583b305c13ee635586a31f721982a4bc21b050245cc54c5495839609aaa49c96f04fe2792a48c93f04fe26e2a47c94d04fe271a4c4d48f121a09fc4c4548f84ee09e44745435a86a243413e8a42a91b050ca35548ba902244c13b88eea90309e4a31c27f131d50d613a82791241466623b88bc9d2b053ca064cb5a0da050a515c4c32869187659b89c70e8229721dad4811d2a0ed427285dd0c3a38f49f18a8a8c3b17741da8a2b290250a465a913b23321304a31830523be1872a40ce95076a17745a3c30b267128ae1da8e950bba02c43388807890a1394515920b248e3e2c35d936b0cae201c35643b5876a50aa30ec5d9168d0ed62ee86f5250a18747fd83b5290152268e894878372018230ec0b10bba1bd494285c90c3a41bca438b1d0cee44ec3fb87632912133c50f8aa10f66271aa44ca1b13721ecc54a54879d2a17242ee86f5290b1de4837928528e9520e04d946d203951d608f806117f551b616c8ffc9d2b50ac74a85dd061647fc0a781571fd651d4a36846d2903187489d5475897e115aa36c30b08a93a5674a8830a6cf2c7471a913a9d2b50ac30e88af09a23a5230ec5dd0b9251b430e936702a6203aa36d28520de4be2a31c5d91621288e2638a22963310c427b8b18a5f717645984d8d8b922bf23bcc1570ef12bf6719832b2581254e4a984d315f92bb6514847d143d24ce6c6893309a6131c5765079898224da49dd2fb20f224ea4a1c9431296133c49e494389a2134c57a49338d3a36344a189329c6b518c71a545f84f24552a2ed45d129a1334596545d899213444b15451885a5172a27c82b09a62272a17c85b050e220271acaf709a6253259ec4f116793706338824c9b0b4edc6134a45851a3d1a4c5ca4504f609d44c54d799b8235e46c28e3494b7296c2678a54a737517c9cd45afa8ea50ba27ec4fd0b5d500ea01944f160950bea288946a5f741e44a4499da85e51b449048eba7b24bea3d5c7ab11d609ec49147ab84fa09fc4ce4775819a1eaa103c2070ee9099e133820ca8ff09dc520547da2b60834a3dc30d05f64b02a0fc5c1253612dc328941ea8f351e413d827512e151e64f5827712e54ab695684d1099e2462a3bc85509a2206aa3ac4d1099e24e2a06c1fb041d2c9e009805c92bb50344ae8b26a8e712147955457822a434299ed45703854b462728d9324164cf422949ad935a09fc49851d58c622eea6e5cdcb127e13144ac4dcb89a62c062638b009a6b286c26988fe868f0d1c68e4d299b964754694834f1a693d669688d1106963d62a38cf5b0696344aa37d22f1f8d254e4a984c5127151b613f899a95fb131c57e45dd8bba2252a35d46b04ea09ec4c7546b934209dc524507f8c5a41fa4fec97b04ee27f2a34c97b04fe23faa33cae70c3e26b2a32cd6b16d64daaa31c4d1099e24faa30c4d52061517e13a827b131151661f18318a8ab11547b6944989ba1252a18c57928b14f9618091fca6cf174c24b51d1806603f2740c55323520b3c980461d8ba62d9430e8b149c9b0c0c7404b29862247f2583ca950c4a2682579d04d17e52b3e46184c9115d1e26469861f10951b465798b07099e2ca21dac3b5165a132c57b43b589924d9a058d42b01622b3c1da941907210ed60588acf09ba50ac2e48553076a1a4c3138bc123a24dbc726844b14210ed6a1580b1159e154c26e85c9076a1a8c0fb90c1086e1e24a2181650da10ed6a1585530cda17249c3936f1c9a160ca2a9301256e0c440b29449076a3a028e8c5530b921a4c3138bc1270e4dbca1881651d012b3e56786f498872c3c27593e4959f07dca1585c9159e1a8c0b386d0959f50ac56785c923a2055c0a785530b0619b494281f71bce0b8c457842d08e6310ca2ed225088e50d62678b00959f19b4a1585c923a2053c0fb855302ae379c2c182e30bba2b3c56b84c327151b462a9866d0da149263179248a6c31f6c3eb51ff8b921f62058c0b10deb174c468458783da333224bcb650c3e278a1c8c5dd0ba62b92058d42b0b92154c37a83910616161c858942b0dea0e449c386a30b92154c185866d092e16fc058865f23fd125e37a942b07220c2c24b85c9071a) (ReplayFast.packedGroup 6 0x33ec19c8cfc9a5334a48024cf399e634cc2ff8d2aa54700dc10851e5a31647928f7d1470fb946f6719820e84931c5c1248c949fbb13742be84570cae30727b5c74118a2235a723ce4706593d661a28fdc993b332c1248c9c9ea3281c02492209c770c0c18b857f2511342e7a88e3b06ba0d3c6854e3b9a2e0d447ab4de389ee2d22688cf591ed523166f191bd1c763442420c2ff108111d623a88c49a1b47bc68883411a1947be1a491eea2df281c024915d841e197c22a4c61a61e1f7421083e31775314612586b918a211b49554c519356092c2438c5118c13dae68b8f6b068a3d7a4d5d15d024626aa8aec24b0d72073c09182be93934a8c8b6474193921aec3a0846d13ce092c9554f5388e249ea623d3ad1ea51d0646b8895278e22bc216824b10622184268916f22ba311c46587cb21221d3c9a4884b0e8221ca8b7c5c90baa45bc4684c47885a457462388cb11a2177c8b749c99392092c46b49c991ae123c9574185830a27228ded1bd0672342a98fc1dd263d50461968c1709fd4fa618585e10ef24e1ca4d9128a75b344c19f8f5aa6c7092c957532594c217c2947c62d18393d467b58d1106ae3d42394c729030142460a9821098c3092c35c868d0cd2194482084dd1fe232943564a2b857e073c15d49a5945626922acc55918c1364e26584c509a625422acc31109c618b46c9932500663db42ac805c91c7238c26989ae963f424454684c71231251ea0e8b1f098e251a49bc4c7098a24da945c699161e4b0c1ca928a8e1731f438591de93d7051c2b749738206451247aca0309a623d2479c8f313d5236646c897295eb2bd426784c9161149862399156a3ff0b2c670515f82a618c410791ff0cba457a8ffc153041e4a2432e92608bef401c2fb93eaa123134c262891c90af215c13a943a92671a6449950539b26488418b9288a0274f641c54fed82964a222b5c54b0ad6404c3634dc98622477a530ca6102a62cfc6398d93062e4b02635c62d041e473c18092c08fd3155c80e87e8948f3e2c7dc814b23f121f631691cf27d1215ea3f899890832bfc106460986224ce20aec8d310c2414c304815d10ae372443e80030cea1fb4a58846d0cc62104a60941129860c4471c4841800652c4236830b1082187c6b384bf18d521062368e49000652c440c8841098e1e246b3487d9b92215c304815d000620e440f8a470c3e11b423c8877061639248ff887c9b93215c0ae8b0188da4b4242bc60902ba000c42b87db16025344a604b0182ba182442b87db000619d43f687c308da372430f8d6716023fb40a391d311953fb60ae846d2122197c3388a86960319d43f787ed0cc6513c96982e31c923fb4a088b009fdb209c9bf88229b9319d43f6866310322114a08861b107a359c795928e90af057423686711b91182600186710c1218bc0a988870cea1fb43fb874f0ec64a9c7f688728c1318249d68003110e215c84080030cea1fb49b188ae90af19d43f6882b0c365312304c15d08da532c42b94cf275a05740018609298209f4a68d29908da186c9698d6705c6131c72484791119182630488caa99f22040ae847910ee18262a5861b2996000c3388608a99719c4a658153167e0c0c18b92c1150d532e9d6815d0006532c23691990c364b4c1718e49105209f46b384cd098e22ca414c4771051532e23b887e90af054c8fc46098c1240540f78856a98711e444454c188f220829d6c67102ba11b46e49053963a05727f6c1531429372627293ac8c1319d43f686630a964b4c3f282e329810576a618a35000619cc3fb87632986532c0ae8287266227920aed4c30ce20934a65819f2692000c33987eb0e86400453d938d1b923fb474d860902ba414aa66d4c71655532ea618ab8a93f527c10854c390c2530c00186730fee1d8c338824d110e532c3d9884aa997221c33987f70ec61fb43a7862f02a641449538872a993051c92f5351940e497a8d6d1ad03964d42a63d15b06062632a62c8af26c620c2a61c8cb000619cc3f687c323a6051c338824d042153062158cfea97f281c10854bd8bd23dc26abc15f1aad52ee18192c0a97305c47864b2b8422444c8ad4af595ea132c59554b78c3e2682a5ac27504f62602a59c99504ee28ea9f2c27d04f6238a9f0c07f08d523ce13e827511e5236613e827b11b141e630f9406926b41e449a4b3fa30a2cfc054865d09e54a4e415929311010cc619882d908a12bfe32f8afe86470734191428384ea0a0a640c4e71901301e0408c069c2301bc70842df8cb60b7a254c4770951271603f89c48fd3155c3f45307a57e4ce26b5c6bb1ad545ae349916a9f4f13949054c498bca312277fc017260d2cce35280fc8aaf155c9f24adf8cc62cca118c23115bd367621b8fa697630a449f04b9b87f636720d6c4d303591c3e2ef870e8c1700445cd4237820a08da16fc2df0c1527161fe8bb088f7186c23d498d9dfe0842301d3510c0641ea483c27f1389029e4838279014d241e483827711c523b6476827f04ee2442476c98d04f223b27f7cfef132e09dc51e4fef84f609d44c14a479fde207a4b9c8f504fe25ca4f5c9eb04f223d2520c91f04f229024cfd4b3133e09dc52354b384f609d44c654b184f609f440c54af932e09fc48d54ada95a246413f8994a95b09ec13e88e0a95752ac4cf827f124952ae13d827d11d9))) (q (ReplayFast.packedGroup 6 0x149c26a8d811f8e13dc41342a5854a5252532ca510b52316a433d137286d0ad69a48267813209cc15a82670926219c2aa86271a9a075c091860f22d63232433c273056a219c4f38267055e0914249809915c222546a58f3b02e23bd492881d30ab6076c091861722d6294418c930e90cf09cc15a8267092602644f38c010aaa189c5cf8a651782189c2aa8ba714a2506c1d583cf22d613fc3ee8ad31edd099e13982b50132099c122820909262d8c2aa8627178235340e981d70c1e29449a68f770fba219a6a6cbc10c4e15545d38a5128360f3c69f4b6393ce124c57088951d0637e441880e51b7200cc28e8b63186218545e1862b00c930c6349864f0ab62eac3004b6394a237dc987426784e60ad404c8b6313ce30042aa86271782353415f82b70d76099c0ea8ba714a237eca0d84fb079e14146184d4d8132189c2aa8b9e9a7f1f7444a4c0196c609cc15a89e71c352d8e13982b5092514be37f8610856b092c4e4427381321a4c6d5852f0be217bc2bf857d09260ad415986ad180209cc6db42b59b5614bc24985f10afa026417785ef056a279c5b1861114cb0754532812296c716ac8fa452f9b560ad404c824b0d720ae4297868d0ca2194c327903303ba07542be86108a5f1ae46d582b504960ae4297815302ae15f469f452f8d720ad412582b9013217ac247852f16c6353215ac099055e072c15a8e8d0be217ac334868d056a1a4c247852f0d5a073431381d10bd6156c94a8a510c2d3a360e893a09b5702646d58e19092617c42f7857f0afa3a3435d8c01085236da746c2bd03aa18fc9d04e1984961ae415f4dab8132072c6d584930be23a442bf8ba71b6f29446d9c41d112936ae12586b9145533de0af8d7899e73ed47d7835d1a5d33ae125941322d933660e681d90579224e44991b519b205c474e48939d8244bc74648898a62048a3dcc891111622243dc888c90cf224c44b88670da62142618d22f0fba36dc4104ae999d63b941a88eec95772b748884a8388da2fe48f18cf2935b36ac675495d9e223c3c19f8cf692573d2470c82171da5237e55d8b3908e22ba243ec24b2081026604c88d2906f36cc18f4741839a076415c4099808e0262300c333261d02a618d8421059e1f7204cc0a90e8219c44f38003092602646a589cd0c023ac4108883724da083c32e85850d56237c0bb82af1e7520de3008741000619c424989e7013202a474a93c110fa20dc44a487da25205a498d460181521d0433889e70006124c04c89cd02ae054c30085790b0221f4936941b063601947ea82cf1b7250ec7ec87dd077e222243ec67113ce124c41b892b212120de21491ee8c0302a40a981570e8219c44f38003092602644e6860124da4be40328db9106e0aac6168df901da208241bcfb51a960d442128fd88c031d0405481530ce2279c00184930132198c33987ed0c0224aca3389ad0fad18067da8d4b261e0d447ec84210aae0cb2054c0a901321d04338849313ce273444a860106321bc41f191ee8c0302643a0867113ce124c0018837112a198c9878a511faa0ccc10781ef207a19cc78587ed0c021f9421688ae906f02a435d87410ce2124c4f389cd106e00dc18c831f201a36ca41bc7410ce2124c00189e701323ed405486bb139a2254987832d0032004c0ac900d23d102a63a0867113ce000c24980990152225443e8c6f106d21f633987ed0f320b8ca07895d236e22a241bcd4b1f6a4c3c1a88fd908420cb4a088c170f6f48bc7ef40a9828e1d0433889e700062a0c46540998f6e31bc3a080030ce2279c04c86730fde30c424989cd10fa49b435d87b70bde154c74a866301524be40ce88370af61ab425f948b0fc520de97c86710926473c35588df055e018c71a867113ce124c0d08819100220da46fc6bb084a1512054c0a90c5e237c60e487d8f6e31bc3a0867113ce026400186730fda1e643f7887d05c630c42f787b72492198c9bc92f9128a46dc9385379986219c4635c31518d549c605387e290fb1d0433887b7186221f48e786190bde02649248c6f0ce2279c0018945291630b2924c553015218bc3a086710926279c4e692710562492401a915f00bd49c631788df87d64de23dbc0990e8230c433885ef0aa6124c4f389cd000608242bf857d02ae054c938926d183a019425f84d528fe0a9c29886730fda1eb43db924d01723ffc33085ad083a2224446900911151ede001867113ce19cc3f792f90926198c46f841d14a21f8c053949b0f6e208aa4dc80128c5237e33187e311be219aa3fd2710e8230c42be86710926279c4e68c1d09aa51fc283853ca8ff1d0433889e7092649c4618857d139a50ee1398c1ca68f3ba469552718e8230c42bf8099041219c42f7849313ce27342148895083a16b45d2509180064d1a774cbf902e236ae772833f1dd102661088741013236ac35d82b903b219c424989e723e936ae09180990e8230c40ab857f212219c42f785530926279c15f82b70d76076413381dd085249c41068d810ca601942e38a5107ed02663a08c310afe19c424989e717be3a4404c8dab24e150763f48420a75b07e46f35347a8ce26b461652af83a24d1a802c2db00353a462f88425085249b424989e713993536106865d03b22fb400981dd1d2134fe247852f00ba02f41564d338042007c0344d2b99ea35342ff8d3e99f7) (q (ReplayFast.packedGroup 6 0x51247a8401d912a019412c801d0032092c4d5814f027604d42f88ae10e22269c5c684e30492114c3289301205a1f741f186f1056211d44e9424980ca00744d5814f134e2e342718259049617c45708711029609140fd846d092a112c433916b209618641ec83ed0b2619cc3f687c325c219bc24a8ae10be204dc09a801110fa09241538525232e4ad461b89890dea298c144890c934f0964125801d1356053c2f8801900ca26a422c89a709ba11d24d4c06504b226ac125801d029e17c45708711026e04ec0a3846d092a137460e8e4708ae18646948ffd16c60f4c5e185930ce61fb446587c323a626a45b24b63884a34a24d5d40d0039269e196930e803b007444a474b9a9205f40ba8f39039a3bca00ec06504b200743a5824b134e2b8438889ab006e3fac5b1924708a611d435484e316da31825b1c0651356096400e80371fd6113c3a5824b134e2b8438888670c320564236862b0b2619cc3f687c325c2232a4d5c06504b200743a59185228226ac5b1902d0fba2e8400d9247062610825d0c9ab00ca096400e874b16c640b43ee914105fe491c2104b6380ca096400e874b16c6004c107832d1c652d8e0328259230a00743a5801b059e46f2515c6170c6526ae0328259048a00743a5824b134e2b84388849510ce083c515803514d605a466682af193a20c45f889aa94d730447194a2b841e459c6378245230a4bf40678e3302d2333415790a7193a20c44d5cd7702da35e24d3c06504b200743a5831706060c447f592890b02269c4d5869310ce491c210832d0fb926ae0018592934f0074032825906060c5c94485811fd60c443a5824b0e22219c923847508420afc7ec486784b2092c0328495089e30723a5c24b1c7617c2300c169199917f629a8d288b674504914401d803a450400e8259049601943009220803b0964125806523be16cc433800f0026055c570801d08aa38e422c8fdb084211d42fe874a803b16cc12c824b00ca219c0ab8245001e02cc019801d23be110424a84dd1c8e2b8444a85091a5214d429080d11a9e269c5d0833f1b1638ac6f88d7f08d639ea4d3ce2908ca3eaa433cfeb28a91806a2484548b67096412580650be2055c7ee8feb092a115212cd4bf04b116ae4ee828f24b208e2177c501057e48bc7eb42679a1a099a15fcb6311850966108806505de00dc12c8ba72225096603282bf05de272401b82590d2618ac0a990170b662b844d38c7d041a11d4210874b25fa43d46a542ef80ca0bbc30084950b550bbe4e482bf80ca0bbc2bf85f1057e17aa177c06504b21a4c43385f105de17bc99b862702ae299498182e10752405c2f885ef14ca12542108db29113074c0ed93a090cf096403282bf0bd61a4c313902309ba0ccc5358421118a225215fc6b910ce121c0918a2a84b309641084207840e338212cc06504b200dc5d382bf2226096603282590c031374444425984b208422feccf31a960d447ec4259935601942fe86010b5600dc5d3847504b1180603289ab10ce11d43008037174e219c9b8447588ea38725d3c303260521f62f8815903ca0064957460180ca26ac2d542bf857e08422fecc5100c90ade09182b6857f019430082bf02a617ac64581b10e22405c0dd85fd03b23082300c2bf02a2054c03285eb0b6621f430081b1205a2e9c3ee89a708412e9e70e86411fc22b9e93e8ae68c0321f40d88600934f0bfc98146019c921d2c23a86008e97387456985011fbd16ce4e48494857f019415f85b302a2052c98182d11fd63fc424386bb02a64c945708711202e06ec2fe874103ba4d322d9c2bf03d601940a5815126060b447f585b31c921d2c1d942bf83d605440a98065057e269c35386310bfa0c741678741174e300443385f103ba1702600c4870be24e0a5d3c1eb057e269c35381530e8226ac43385f1184126ae4d5849496c7104c45049a780ca269c86b9016934f05440a985b310ce17c410692fd1c650afe03282bf0d5622268b08456857f07ac03288890d76137480b82bf0572195c0ea8ff1267a14d41f7488983d601942d985aa90cf1ae48a745b3892a048c70c44759ce211d22d5d16108a9164e7b588d287af3d3462342a9855216442c98f6085533b2c2c78ed684e709cc67483551dc509ce1ad834d19c901960238064813348fc297406581320194139849313ce0aa492782b595c22b1a154c27313ce124c03280990be217bc3138a6504220aa415783d68553026413985f10bde2994032862713ce124c15482b507af083c329935d0b56224a15ac065013209cc2f8870d1bf60b44108862713ce124c34982b107ae0ebc25682b48553019404c82730be217bc4f3849318b616ac1548892856b360441842a9813209cc2f881d118b509ce03292b284cf3d6c8f88d12840f3b2c1a28ece80cb0264349826703f209cc03289a72472124c4f39349268a0abc1038bc1055229448168c5b290616ca154c26700ca09cc9a48099134e48e424989e7055e081c3138693111234fa103cae113a50196139826703f202644d38895040e29440329147178101964f3849315c220c47418df901ca36e4019851d18622f0c2a18064840f026413381f904e6269c15a849313ce0a943ee930f27f200dc5be88370132189c3ee88670d260aa415e86bb283a1414103946e85534c3c3ee93f905520f8483380a927e2) (ReplayFast.packedGroup 6 0x2ad227ad3d709ea488a504ca0b27d6290c3108a3a93eb27d45044d958c42188c4d94d8b9b7a32aa6bfc6210c4626526bec4cf13dd2c462678b109af313ac31a91389aef048429e4d6b8d56482a6a8c49f136244d44ff4d4f9a4a3e0c1a88f989a9b2dac2988bfa9a971a5c909439b893e131c1cd82870512437a6a4d2130a420f4c25b4d4789ce2db26a2c4530ca244fa6a1c4e316d934f673a8e7d06a2331a19ed4a9067a346c1a58f7a867b0d5c19e8d1c9123222c9b688909a73188c4ed4d3186ee1512696c1210a892bae6988d2d15d534c67bd8d1b06923dfa18bc317297534b61aa833b1a39344e8908a3a93df27bc686c289050e28ea4f7c9ef050a280a5b1c29716c532fe6e184b896cb0d5c1ae8f7c967301849be4a5f997e2d9473342f985f218a41d4841f1be512f606584db08760eb425e41859672061452f4af5a4f62cda368c6d115ea4a2c9aa45918b22163c76c4cf38ca2193c1704ce993da2b9c7d04ce58d2a379266cc56110d721ac5534cb3a96a52ca359c6b31b2a204264ecf5308e22cda648cc9106820d6c69e4c919a8e0d247e24c7398e6350a645c5490add31ce1ae91bb1a7131ae63992e518d63ec41a08faa98e731cc7e449c19382188431189ae98e7440c7d783431f5131ae1a6833b1f8531861d682e098a334947cc83451f192bc66938f8506a23e6a563c2d70f4927064e0862515e127c600b8ac69363449c142828713e1097e311862111c226044ba89b304be26c2623c4d5253d30c69f294ae9803107c314903897e3199433388a8974f15a49494ba19e4206946d74b8d9f223c1c2ff8fa096e73dfc69083571f3d1e2e450862111950e661cc878a96db1a4c5b94b679f2a34841a28f8896cb0cfc7344afb899a2bea33dc67b1a412b760fc92c110d62b725b1c28d15d12caea2d888295d7348419f8f8895d314049178f9c95bb197455392c0958f0eb4a304abba48a13442618826954f0ea45e14a758a0a12e24e1c94904fe270a531ce37250126ae4258623119526a632c8991940e083a48ac21102a24c0a2d6c5f10b5923c647889911229269e4b48b4914ea517c517490d8afe17b244bcfcf1eb23542433ce171e8a085c767427384e62ba23adc11f0eb6219c601892d10fb0774553486781fe040439890a50eb121062ea8b668fcf07444f0474b95ce19043f346f591960bac45746f198e6054c32e8e9e8cf73e541a88f7e8c1339fc1a28e7a86b33c040b88eb884931f745c78117822e09241af835306b234b22e2d30f231647cc8f245ad95c21c422c9cf3b1c9e3c2c7cf8df921a636e22bdd1d919450ad6097919081bb35fc648833f1afa01a415a80dd1b890c0637387a485ff0d441a28f26856b374419f8dd2822f092408b8355069a351208bcd3106b63ec2054c017063d008e4db9052803b011c00e80230152092c08b825918b2123a12cc84122b5045e00e80a90496045c88484e1023e0844a44936a822f0074054824b0046123c4e4867b09ca1ae4125820d0cb21ab48ad92a325fa1974a63821113922cac2f581bb263e0ae2054c023003a124c0548609003a008c24980a9092a13949b585f115c21c4455483ed07d2391c6948894815300740118493092a4dac27280a914c2414c0ab806081530074011849309ca125408f936b0d7617c45708711155202a401a90a719b2492c5c88fac8153139490f939323a20182011d363004502967168e271965008e12c80a9014a008c180898c8047096415a8037003a02a40528841063e0b4416782d318b211d401188950a0a3f1c826922e814b02a412c801d014a047c35d906d28c9029615a8245003a02a4273802304b211d44e68117014a485c3f482b301ee0324280922f0e963f7a052c475006e2b8441b80a51129045e273906d056640d2052cd4b1bf200844e6803709ce036414c844105fe114c05292790ca2196c21c86fd026a4c04059871d205a38bc08b8c6105663a0a15ac02301520ad431692c8856b00747d389e700460ad2054c01d04b2155c96880230af600dc4f389cd0b022aa405488948af700742c9801d04b2155c9688023249e279c21085ad205a1f742bd45ad84b2008c10791471c6515ee5758003158d155e0328319171a3e9c9cf84528047008c12c85f10afe0842011c2590be215fc6358022854f4c840a14023912a007412285f125a2096483380b30af6279c4e68aa9084215fc06c8299057e35047168ead1bea008c042809f0dfa1c7408b81771cfa0abc79a4259803a09641538dbf13ce225400e8249261e0ccc196906f2252005c2ab87af26d65072153c895003a0a9c3788dbf1ad62aea153c01d1b7e1bc46b5825901b20a642d686a70566473c0a9815704b601846f98a51083a0a9a2d6c01d1b7e1bc46b58add139a096490b889504b217bc00e8dbf0de235ac56e89cd083a16c457485ad0d5a15f415f85c51a8116b66df8add0bde10742d689cd0d56473c1048ba48de3096400e8dbf0852279c4e6926d08490a9e44b888b08d2223a12cc5f1003a36fc15386bb15ba096415386bb08510a9e00e8dbf13ce2734153901b0de235ac1f4936a8de300746df89e70be210a412c42a7803a0a9c2c9c4251ad50a9e00e8dbf13ce10842f88259912a09266798249069e0d446a542499a820d5c7ec406589ca139c18c401d80ca0964125801d22de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21140f5862b03ae070a0d1c1a31002061400e942b1ff638b2466c01725112006422862b1002361c3084801830a21140d18b89278231bc31586750fda1d3c00e8183119a20048c288f70e7f19d43f590010fda198c4028d671c5e21cc9e288ff0e7e2562400c6750fda1d3c466880091ef135c6e8830d244120067fd880083474f0463781a30c6a21cc803886091e324fc9e28a56919b1a6c6e493eb21cd068e4228671030a07ac5c48b0d0c564f3c00e808d0386074c1078bf70ca619740fe860f20be068c9d185c70bd20e32451c6930c56405a422d3c1108a176443ac1851195211600e8845285602ea422c875108a19d43f688a30f86458c0c291e8891b19c424648a3938e19c475191571079211643a8845030a500c4518a631ace09dc6378a54914706143128d6704ee31bc5394875914622bc0c288cd10ea19d43f687c322c623c42218e2c91e319d43f687c322c60bb49d98c6f14ad21d60c288a9030a2c4433a87ed10ea02ec0c28d6704ee23c42368c6f1c3523c651c828114e62ec460148cd908a271c41e8acb22ad21160c2884491770bb42b948a3803a226624291f890eb061453140bb8ce231bc05d486d88fe475a431c695086a2842426c4cf08fe30b240ec6352731080684e89dd03a60802405c4e5001e4df2100d283047105161008144900711cc44c47fd86f634c2187c30f05fa4d4a3cfc37706f614ea39fc28926ed190e23c8894864f27b419389f8862b3a84763816b1e19098e1d587a4830b06143fe8b3e830b31bc915818484bf271ca118a5c830b06143cf870d225205742f0801c830b19c43fe870d04be4c1c0c282632782190c58e86730fee1d8c39f8315099e2a546d586d1a84626e218ad2f928d630b2131c25f260e19c46c38e91163a1ff4386825f260e06142c486ab041e0c5432f86730fda1fac3a787d320021b4434e81ef02ba047c30e80f7099e02e44018dab04c62c5a401c9750daa260218ad2f90ce61fcc3f587cf0e8630b44fe831504ee0a2473e4315862a29e23fed22b0f3d1cfe39f8aa08f3f1e7c00e830f05fa4a223cfc67102ba09346f243b5a5f20ed23aace3525f2359a12fc25f278219c492f425f98de19c405d825f003a4a14321cd871d210c566ab8a7a84bf19c405d815d19b20c54107419d88fe48920c2c5c9249e000a05dc25f030a067410788750cbe23c456f89bb018a200c3cf869f0eaa02ec458886305121b5440588cd017213ac451864316ba1cda321c4d5097106760c2825f041e07ec32f819d003a52844dd88f10c861994466464392ca1ff443a80bb2242218a0cec18504be27fc14b824d1d4223340a4884c830b097c40e80c511e2083c0fe81fb0c86007457e917f0e1a27a40ce8b690c82061453e8a370512449240ec25f041e2504321425f920222ec107890124be007432f81fb294251ec91084550d5212fc236825f10da262440e86771c521fb2436c4bf1ace44ec2ec919884bf1864649825f2332097c33b886d167a1fb4847909b0f5a23dc5134901841e07f40fd8901003a45fc3868ee3128319740fe81fb003a45fc2c486ab238124060fe81fb052e0574126870d1c2e45fc24989e7148922ee71a8a6329162c7489d4643852e09340f686428ea750245294643957a27fc78640bb960602ec4b4895b120225043328289190d02ee05d86650c862c645124643a2aa22ea05dc9a7145e2d246f18643051202ec3a9481da8c62072772c6e718b538ee71d898e9dc74be40018e351d6f522c6b34e939dfa3a4c0b58eb69db31a4c95e4ec1841e25146ac4eb989ca083c4a28eb190be2ce69be803316713ab616a85649d2318b474885849b5f36bc426432185aa0c8274ece8b23c2339a74ac27d216d2af68018abc835709ec0d54e91a4ce17ba746c1f90f9209c22b2d04b0ac92e065c093588b47136c06485a29d074e4c18682fb1cff3fb400d4e7d9bfa211a734c061225639a273dc033290d39a6019921e9b9f263c5398dcf14f1399e403801c9c9f2bdc31289c69c77189452b4945a60e531c9689339041250c212cc24d04b10c86190820e900338ec4a28c2d100238bc49f894d1b4e259a723cb150c422d7a71dca6f14ae29cc6d38a5c9c6f25ec3128a1a96072c0c4ad84c512812c0e26984c7160538be537827912c52bf63bc85e115f938b645088af22ae232a715d1f50412224a532c5e114c938a640093b31031389e0b4925123d538763108af69c3721b463d88689b93188450d4a218c42295a4fbc4f3260523de47b8a2113ed15666e485589c2f0c5c3864daf88ee210a6aec3271ab90a0e05d82829a03199c807409990be026215ec12305792c6e2e48bc1000527a658d89e899f7212c31288a0991336bc9be42ff9a020bfc67d4c35841e18a4273865d03fa2b743d2805707564df218ac62d0cba4b0418a8588830b199c0c28c34981732246054dfb89ba34b2630cc61003537d619985c48bfb13742fe84589be318443098561075d2c6e3128b1a857f0afc44a4da5884a34b26cdcda5193605c46cd4de58aaa189c4c682d10f49374e24894a498c3370c630486b8dfe21ac00d4dd18dfe4ec400d4dc58c46238239fcaf50e7e29721f7d01307dd288e51188fe9b7b298c4a287d69b6f34e431193cc9b6729cc311898e94434e5c5104daf806a2ce26d5ca57099e2972505c9a10c46) (ReplayFast.packedGroup 6 0x6546e144f580b20c248a940a784ba09a427a916b293a097431486750fd640043f687ad0e06029c2ad895908622072053c69b0fd640043f687ad0f861fbc12e8845014e23962a3865d106743ac2b640a78f4618d491a86290d2619c440e80a708562bfc8c747038d3a19d44738277121607e447644f584ba45ac134869d0cea1fd43de87ed0f8619c447b883304fe276c381916b1d4613d2419d16b11ee19d43fa87bd0fda1f0c4b1870322d619c441984f4814f1e8c31a881d0c1e10bc1ca80a703f24b5a422c8e524a6255240ec7a3103a460a134c84504d223c412e945d11ef0eac2828c3684d30074422825d0cea1fb49678d6704d2218447b89cb13d60ad615a887293d719d43f5874320020a240f8828b26ee08642ad815f16992776534891314ba13bc8828e8f01b64e424e5c567135523de4ed893d056b0a44614426984ba09a447b8985127a31d433a87ed259e17cc4e5900705120ad420691e6939719d43fa87bd0fda1f0c52e847d09ea1c0a49ec93d14dd26160cb92cb185124f614586d30ab62d5a47bc25d0cea1fd43de87ed0f8628a438184f508da31f4576470390de18d49b444f58cb6151c32e8703041e0b8c4f5426984ba359c33a87ed259e159c4568d3904d211b47958db684d3359c31485f30cea1fd43de84f5056a36cc131865b0ac2158c381826906124cd215ac6750fd61d0c3f6874f200e0a249f581f10da60ad410c48f191e21304263896291e32d0c2668958915b19d43f692cf12f5228e8828e8f01b631fa434c9cb20522612422d16b04b91d4e21a873f90de315431a926a851719d43f6874f200e4fac31a818321a909762ec88a305160574315856710d202ec0a3873f115a19d43f687eb0e9e40044ee90150c8e315c49e81831f6e09743a98d66851723c405d8147108a1a6c5ed869d0ace007419b873f10d219d480a87ed0fea19142a587c30f7a2c2450c8573189a4da427884770516145428b88f7187d23c633285670e7e211433a87ed114602ec0a3869b202a1fac800893d0d3a23c2422c56710d221144eec5670f1525461718c8a914717642b3873f2922159c5318869108b20146b3473f8bb202ec451814710d248c42a5884511a602ec0a386210cea1fb43e1857305c61fac8009231127a477c39f48458176051c43492310a96211431080bb028e19d43f687c30ae60bb43f590012462228c49e894d2786297249ec62b03f230ac0cb917c9147188443488a31b26359c491d49d106123b610d8950914702ec0a386210cea1fb43e1857310d20bb445186750fda198ca478dbc833b0bac0ce48ad82a20a044ee89ee9147051c47a857290d322842ec88a310d202ec0a8814b0c42051c4568d8d112a0ba48788572915b057405d81510c42051c33a92310fda151c3e1857305da38d46b3905922362772434c0bb114621a431081470cea1fb43e1857305c60ba449148698c4202ec0a386750fda1f0c2b982ed186221a2451c5d9003a188405d8147246219d42a587ed0f8615cc17182ed114624f46b388ed029605446c688ac914702ec0a386210cea1fb43e1857305c600745048d67142a13744518485287e392491f8e8d2915285605d81470c4219d43f687c30ae628246b382ed2462151ca47862b279e2854517c1f918be07ac00b80d0942b209413c8a5c94130b8c00e8337124638d2476c01d11da07e43f087c924aa241e483894a927b250c92a893c92473e2c44a4875872a060c30a40bb817621d2481c66316ed02ee91580ba91eb0b8c8ef48699c6a2892132c0b11acd03862698d668177068c05d80e118de3eda070c0bb034619c40708a151fed03860d18671142a068c0ae80bb12fa176407086750fda1d3c36a905910d209e40f890c9200e1b4c49191e70c6a13ac9f9818304ca02e491e84f7123921a60d18a488dab176493040e198de23ca05dc5d9034619c447a890310d2214c33a87ed0fee1d3c3b18a15050e02ec15080e10daa295a434c90311ea17640d186711ace286c50a85d90cea1fdc3b187ed0e9e18640c28a63254e21a2481c8f50bb2068c3388a030cea240c3f592ad163e28546894903834623d450185d902ba061433a8d670fda35fc3a78c6f1476282480386d3030618d49f98a9291eb28bc26988f50bb234d433a87ed0fee1d3c3b180bb8346057405d862b18de4a9c48948f58bb2068c33888f5145e134c9568b1f0cea28543f59121120528be31085d91acd23d631085d9034623d46b34a2783063f9a512c6211acd27fe240910093d32c1431289d490db0bac436489197a22242471c8e3099e134447049dd82a6452a4ddc4db197d24d66c98934934f00447f649898c4e2eda0a2c55f028924de260893692d3054c59f49658ac22a9a4adcc491ee9250614b8cdc925f3674497423f8cda08fa3e4c7c901a5142e13a850a92030b145cd45e789d6179a47bc07f1e0520063318473227909465ac8b5b169d07ae1d78542834721d42ec8875034607ac00e942b030a19d43f687c311a647a48c441eb830a21d40d18e3d2782200463781eb230a094244cc4771181094633a87ed0fa6201439f8d67086a135c7179031072a234c60f84f123ce0944439484596b22c5c6d38b36900300746378899030a07ae71e86750fda1f0c3318e3511e207ac9e18a7b280a29720f5c96f280a25320d1c8750346)) (q (ReplayFast.packedGroup 6 0xfc2405c66b0d6e1a2a400d285083e3774316830711d640e23ddc6930c4e2aa23d8cc7325a91e8ea5b8ab88eb74f9c2f48abd03da19045b48f3e8dff19945e2461d860a471483d840f0c390c2600a800f002e510c24740578612015c8a94313a4f20c4c22c46b1973a0c7422a461d872a367a2fccd930bf1098e31482628c1f07fc10d45f9926a24dc57d45b7a4a6220a2d3d1530a3a13ea27cc69527f913260ca828a8797064c5ff42f98cb23a1a12cc6931e25094e02a880a84a310842b3831911220afc7d7416383ba0cb42e34073823e057431480a70d2619c40b1807304a214c4836425187420ea4126891480e701cc08f80a70ce20962039c07302c62be4338811f049a057431480a704220944273805724c90946338811f02ba093410890b10ace07b431481e5013218fc2f48c208347139c02b926280e7058c08f815d014e19c40398251049a068c17c891484a3029c08f815d00e6058c31486930bf241b2039c11f014e19c412c8671023e09340f6816302ba159c03981a3066e107c12893e7297909467b38f15077217cc2c6863f1ee610041e58ff8834719c42b385f10bb23dc2039c163023e05743148693014e068c03985372035068e08f816302ba18a434981a3014d01ce338811f049a058c053856700e622542f894bf17f634446858057169501ce0b1811f02ba19c41268629014e139c349856705f2406c108852310be474404c80730dfe2b7491f84fb087e3b6433785a70b6e17646c141a38a66406a0b1c11f02ba18a434980a70ce2359208fc5d9014e094c0d1811f02a2058c35d84e118b200fc9b58b9103721d6a0b1c2530346047c0a8814b003a029c0b1947d09ca3a0c1048feb1eda114c17180b508da503c33a8705013a1fb43f580b90f86400412884c925c1058e3388b5d02c5132631084f88517136c62592c6823f094c0d180a70516138408f91d128e90a2ea14861d0d26094c2b38a630346051c5ed80a7003a314c33985470fda1f0c2b982e302c651f46df87850412477c75c9239245e303431a86b111a1058e12980a70ce61fb414c80d9115e11a40b142538ce2029c129860f003a13245ae860f003a1324145460f80b61aec806811f1665132627393e2851718c4273801d09220a2c6e389cd0d5a41b45ee82b32302074c8fa428b8c62139c6428f710d5a0acc8364253814e139c00e867104a61aec8b5811f1cce107c4ab86730fda1f0c14592ed11a50a2e12980a7003a107c92b84eb0d7632048f3897b0512263a129c567014e139c00e861d0c522db4129947d05c250ac15987b1013218d49178c0c84a73fec30e80a70f46188c14584c904a6029c11086230c5219d43f590010fda1eb43e192530292314c3228b57103a2d32264c547168a314a145c7a30c3a19d43f680a705320364307855b05161eec9d98277290a132449e47bb88d229ba145ca1f14ba09dc145460f8f46188c33a87ed0f86159c3dd92531b9e183c5ab47bba0b629723d1c61d014e1eec3d1855b04a51e8e4e3880113ae34e43d14801814e29fc11089d08f77187433a87eb2002029c14c80d90f762004419846912f120ce144909b015613dc434480188d2261a3ddc9bf12ee260c84d828909de02ac4de47a3968a2f6a39fc3051b7d187605386750fda1f0c00e861d0e0750ac0a391d311a51ac62e3836f0b7d187605381430cea1fb43a7829901b2187423494988c1f13249d944f994362c2c626936920520a0431a92e314ad0e6e7f58ed8856b139c07b935f2451094e31f93b721a90886282822082c72c2c63d8b2c8263094c9a940aba13235e484540a78bb219c405387bb014e0574358855b0ce2097431486930cea1fb43f587ad20021cfc05586bd0736475443081310c1e416452082b504f228fc217881c826319d43f687ad0f320a2c4ee893c8157029c7fa80a702ba1ac42ad825d01560a2c43940ab873619d43fb8763014e19c414b815d0d6209741dc8567141e13e4619829f04aa479c082863502c64fcc0e980ab066e107c12681311e890e6e39f80a702ba1ac42ad825d0ace25f4381828b1b66359c1cd91e71212131c53447038e7e288c381473f8cea1fac80080a702ba1ac42ad867104ba21bc39f8635086a09544d88d5105d60b8c937889520e2107c4fa46b1814e19c43dd87a3014e19c414b85670bd21ac40538ab70da629223d1c0a70ce20a5c2b385e9141e13e45004703814e236445646b1849a528a307c8f304fa09d4358828726ee242a2d9cf8d0b2e3b7a170cf2b090a23da15ac49f26ee2472129c19b165d029e2ec825d0cea1fb43e180a723a64b4c0a382e30b66094a134d19505c1094e12e8253014e19d43f687c323a6051c318826918de19d43f6861b0cca183ca2e82b48c1f4f3c55d82b5a78a21ca134c0a70cea1fb43e191d3028e152c47f826918de244a134c94d03e22002053c0a711a5094e4258aef0cea1fb42b380a71516094c332940716b2094c33a87ed2792131c2b380a7151609fc6c4801d04ba2cdca398b4e84a723bc0538aef12dd029e134825304f20ad4053425384d21a6c33a87ed0f862394419825d04d21a6c00e80a70e0619d43f590010fda1eb412e862912b21e8c27786350d6a183c6178395188a094c489483384ba45ac4b147038cea1fb43e18985182e13d496087030a8e20ca381c4fb0e7e) (q (ReplayFast.packedGroup 6 0x924024902d112a0aac01b820901ba0c6441b8bab0c6219e433f8fd107c21f7206ec2ab0412092401b9251011a225481680490bd6007412691dd01ba052c7f582830fba2e7421040dd803a09348ee803703da056409d80dd0acb1a1433f844b119d037602487dd18fa4fe406e42ab811a22542ed8249009217ac00e824d05560c643058169199a07b41f5879b091e4c6a1f5c6b7201902a600780a88557176c2f5801d049a47741079167027a108415f8eae85071a1433f844f05aa1592124c08d003a09341f586850cfe0aac141820914ee22542478a070bd634a4909852d0a6a49443178b9103760922317ca0724a217ac00e81ed084a0fa41244601839e09aa141c0470505176e2ea85db16bd0a0e04683eb055600741268685050631bc2f5801d0b0f0ccc16ec297051a0cf2141cc6f003a27b414b828302d2048400880150032033c4d3805d13090a0e00e8c6f091e161c14182dc8b0f17ac2c34585803a161a141c62b22920a0c54442ab803a09341f5867f0d0a02342f5848705564944503820923be29dc44a8d2908422eec8ea83e9276a03722accedd1a4605d47d142ab808e007412683eb090e02348ef8c6f0bd60aac107916708420ccc69442ab852e14040948ad313da0aac7538f81174e3e8a1f5c08d0bd60fac5038df5112914ee22a84590ca21aa434443eb8bd600741268c6f22ba083c32986890d6e1e6c023829706020a345b94301852e27b47cf8ea502f6348216ec5eb0e950aae72a8cc902f63a12124c57b11da206a09fc83b10a22d8443b40dd825215ec40c881b103e48bc5b0408d81ba012400e824d011a04fc34386850cfe1bc490b894503da4d5c83381690466333209fc08d003a093409f86272152155406e82ab249e053c10482490d5219e4119866101364c9a124d24f02ae4b4431390a90f36012490b8ce5084214041248ad3057e3f5a155c6270aaa1a0c90b8ce5060104fe04692d1003a093409f81530c5e1bc48c3915f18de1a0c3cd842119ca0bbc29d413f811a4b4406e902d0092007412681ed027e06842c090a902861e6c29d84290fb906866c3820f0b0a194c989413fa5a2012400e824d194a15fc854820f0f3604f4715408d803a093404686870de20374046801d049a1a1433f868703da04fc24781a102ae08244858be0834300740f68049055504fe0248317089650c409f408d81ba007412681a10aaa189c16e81531d3e1a0c8dc83eb173e023216ec1a1111203748168049003a09340f6855902ae15fc16e812910d2256216ec6270aaa1adc16e4559803a07b40d0888901ba0124126924f0d064afc2ac879b11251566313855505bb1e9448591490dcd068606e81a102a618bc8af91a11799068606e902d0092007412681a124a215fc16e453b852e190467442dd82ae00740f689790fba21a421286b712150aae30586008343037400e8049205a09341558c6f03da255416e872527f2190429d8893003a31bc14b81d3034243945c688488a7700740248c6f03da255464e8641052e0a3449b42dd852e0b7424fc28d16cd0b763208c9d19210aae8168049062e0c44107857f23ba108469f40dd803a09344b480dd26720aac34386850cfe123c4758bc10fb2485c2708157041229dc030842501fa34a40898ae710a221dc6ea883a8557037400e824d055615543138bc10e1a19f43418157029e08246f38661242e0b72155c0dd267225a400e824d0c820aac503849f066614ec35b868302861e6c2e2829719d114ee90b8424893f08245038641003a25a40f69339049a260c573849f0d6e24f224fca0702ae03644b4801d242e02d424f829713da3e6c7d08def1e4a3e146938e250102021437d449f8286354c27085070a750aae00e896903da31bc14b804712ad037600e824d11e61a1c342867f11d61f641048a770fb2053c0ab8bc112d200741558d2900ba156424792130a6a15dc4678de712523ffc14b80dd093e0cf22acc4870ab21082155cbc1003a25a448b94671212123c5e08ae70c8200744b481ed0fb24944155829713da3e9477081731e490aae3ec890b05562f04573814f02ae1f8405c89290aee4524592888c9253233c6f3941692132b9c320848723be1564494850115a6302a479c8f302ae053c1048a07003a093448483330b8a19f42ba86611bce505c49a490991e6055c0a7820912d2007412689090aaa2f0433e86611bce505c14b89ed024201747ff89859af6208216ec2dd0f49260e08b841d0cfa29da484c641003a25a40f688f302ae4944573890912f3281c0908959904201742bd4909803a08240a78a0702ae4944126867d0aea19846f39417052e27b47928d2702e23b82479c969003a1c343ec8c6f12120a5c0f688f316fe255e199893112ab190414b8ae713da24de7928eab02ee349a479c01d049a24dc107865d027a1624355862d1a5a1e6c02388f2927b050c3cd829713da3e8209fc13f199924de35386830b1524d614b8931851a2baa485c62d201524264db845888e311c445748ff9d3a3a6247bc471107d0a0e4988ae5142629341418ad691e70afc8e58d4091db357441648eb940e01243ec456584b21592472c0b104a923660f189de915b07749d04891958e318228cc1150a31064e0c9932a90df19044f9472f825e1cba434c42918d601243ee484583a6076413548338596) (ReplayFast.packedGroup 6 0x281c8b98c27249a2bac0db80c728a610fc330855b0c6615c4a1741418cd2007414b8a070b0a225206ec1bb03d9019600e803b18de011c1078065043e0e6406e413f9a9e2d9468f834f1a35037614680a5814a3aa479181771a4902963178cf902f63a5a032c0d5041e07f432f804718de007412686830d0e029403285570d5a0be41f183d907da4df425b84eb027e451c23880dc814b007412686870076172410781fd016619740238c6f037a29442d885a902821e6c0b681df0852087c13980a50cf6085c4fa8a0d136210b423d8a3483bf185c0e588928283007406a8c6f008e083c01d824d0d061a1c8548895037a16a42d8865f0cd2087c15582f9186a4ed40a081de8557109414684710cf505b64f68587043e3a9469081cd02da3b6a0dec01d049a1a1c107804718de225410f893081ab0074126803b0cd203543438685037a0fc432d85530aba0fac1558037063a47545c543f1841219a44678ba51ff90fae0de8209003a093401d866921d20aae0de8209003a093401d8669174a00ec00e824d01aa1a1c0de8209055648e416ec5c115b64c8a155c895140e007416e41bd837a007412680d50d0e00ec1078e331822197c8ee8c6f003a477c9148421052e14043e241bd808e0074126803b01aa1a1c1078e33182231bc10781fd01aa123c32f803b003a09343438e3314a25184817865d025e1a140de83eb003a31bc528848f0556137c35683f107d20a5c146867e87e329441f88b2706590aae0f68ccd03a6076c30b806305550fae00e824d01aa123c1f5803b0d0e083c719903d07321c340e04399839a1f9a155c297051a35ec41188271056207c412882f073220620dec01d024104be33487d91d02076c608927e81ab0074126803b0cd206f410480d50d121aa40978d450a76114c09a80371ffa10e4802412f803a093401d866901aa1a2435b81bd0412281c09782ab21d209465d285c4825f08243348ba50e1d03560de8209003a093401d8683025e094463e856518fa00742ef8a070cd2127c01b82d5063a1ac48ea8bbb276a10e491f83ed07c63a3406a81290a0248bc14b828d16c625045d08f08893f19a471c84210b41094600e812f049a1a0c01d81bd04120aac3cd85df140e19a41289453258a00740948ba520ee0c4a128c79b003a177c503866902a22eac1288fbf0a0248bc37a8fb284a304a42108251252634f2155c01d093d04be00e824d0d0600ec2ef81bd025e35b47bc843709ba00dc356831d07c637ea097c01d049a1a0c01d85df037a082450381470cd21bec91c874b03da514c96282ab05022e9439284df16da1ab46968a8b03aa07741f483d302422254258853f062626b4774812f1a0632a464d8d2b101914fe43d88d311ee078c54144b189623ba467a44b190f623dc0d5c1e303550aaea2992c510be00740f692390a1217245038147249a309c28e84b10772137c5b68121174a1f6c44a8aeb05560c4c6cd897317790aae43d82ab050e51da258c01d0f924fc429f9149096236a4319474b803a0fac2128d2d09aa141c6bb46fb803a093401d85df037a082450386690e96514c96286fa8e970074126803b0bbe06f41048a070cd205445d586fb803a225414b8585851a2e9457541bd803a093401d866918de161434486a90d6e083c32f81fd1c66114c528879b03791616023801d0df6083c12686830076177c637821f10121e6c3a5828d03da1612404c01d18de31f46b58bbb0a0210843e2c28d245e0afc7cb474b803a04a43cd828d15d239bc7df825125251bee023820f23f207f400e824d0d0600ec2ef8c6f0df616c40ec8121019e0a343a584df27721ab41f4867e8e970c64392c895084a107237dc01d049a083c8fc8c6f03fa197432f86830076177c334821f0e4a07b44be88950e962a2c0a087c50d5618cc69683d307d251840678bf1051a2aec37d867f101221ea3e2c01d23f231bc356914909be40bc18c828d0f8a018c298867e8f8b0a340f68273083a29442d48af119ae3a4c2ff88d28e971d2c35586291b491d2e35687a509be294418c89348e4b47e42ef801d07d60c6444a8425083a36943558bcd0e1b4a9419646fb852e0a34978884a8cff35ec418462f82f205f4669460b8cc251b498045a1974a10722c3c9ed052e161678f8ea502ee3482193d213011b07d40f6403b803a023432c89910d2e0a5c02083950e2a0c9c01d4565803a2b4c447882110a2205c43b449f911e2084445885110ee0a1c62e43139cea39e419f8cc6855721ec46982870f8a216a124c35d068634720ded03116c5037614b849e811b023400e824d0bd603741248049205a06f401b82b528a620dc0ac88950276159415586510d610ad6104803702960ad4342867f1d0e168215ac0650aae0c4c7438679175506f606e808d0492019402485eb003a0934107813d056a46b418c855723ba1a143568ccd037a0c0609380fc856b17ac024820f027a1612155c7dd0d121adc214424981ba02342f5801d049a09245038209112a37d4342867f14ee34a415a81bfa15214d415581bf17f50ad624784211ae6447c15a42aba15214d45fd83e90f5d0a0e2729392849317ac00e8047049231bc2c34249808e487c2f5801d049a0924637820f027a0a0c3cd848f06010a0e2f58f290e95092600e81ed0bd6083c09e8ccc81bb02342f5801d049a)))) (q (q (ReplayFast.packedGroup 6 0x38c670806f1d922f245ca8ecf1da21f1629a84268e27376c07181091d8e07540e788688e0f1c1c670838308491c1e3838ecb1bb601dc38986dd0e3e1f1406c80e51b2e017c9d18063002612cc1d88ed308ca38145f990b31077065c96f47c5884e14242908119020a3b4a389c0771bb6008401e833708491c1e76581131bb638fc04380db01fe1c1c670802100ee1c4c38e871b0db6432c01e80c111b245da389c1131d961c1c67080771bb638fc07f80db08da103c1ca81190a12108c19b8d9f20311c1e71f8383274a108c769852d0f8a365c01680f700bd102e6ed80db010e3b444758b8519c223b4764432fa412365a166cddb0e261c1c1668ebb0396073c67842cd9bb6021c07f8713018212644798ed700fa233c08c8ec703aa20ec76882cd1d960b5c1b4905d21b6156c19742cd81fe102c166483b8a12143c41d48f383a2077475d88cf1d8d23b6168803106f2483a475cddb01fe2e5c7678077172a3b249d790251d9612641a4901891b3126481248cf80fa303a447c509111e396c29a889388b63b42447c4091bb6041403880e5170d1f166ed84090a12042c071845b1da214d472d8071170d106623287c486cb10643e88419059e0d94196487b87720efc18d80351b2d0d967678ce100f6376c0108509066e0d9401e86df0f2a106c2008ed70dc70744610441990f63b242848ecf0832149476983ff0dc633843c6c371008d1b8e1a893f700f61e3220cc87b1d9214247678ddb1cb601fc20c8ce106a24fdc0dd86dd0dbe3b3438f879514a24f641b78323016a38145e580db1c7e10443fc8ed286470c8c610441986e2294420c80c38186381220ccec91d9e3b341dd83fb00fe14246ed8101228a365c37180d917961064390488d8596365a0ddd3f722ca06ea051cce127ee1b6485a80a290f73b247688ddb088a22ba012c02528951b361ed8ecd07f60cdc1b38ce100f61b343fd4877a12e3382435cb7b24251fee1dc83db0ff61052434ceb51c223aea432c3610849214684b8ec88fbf1d340378bc6864b33843a68c2119762f7c6cb40059daa0c9467090f70db600f40028c210fbe074415448458a1a20ee27f8ed28b97172c46b482fa7ee0eec162882e906f0afc767482fa3661b62413c1cf18410d761ae889490431abc76b481d824e3fec8208b3a902f01d46688050901b10040e88ed6901342ac6cb42318206040476382311c091fee1fd8ecc8f1b36ec36f4237846e1e323f3c0491d910b260428b6e834b0d541af83491d923b541648eca80a7014c0d281d71d691b2e08286cb1da51f2671f87c5a4b238123dcc76328451df61d589888d8f4f1c08f44c990d604dc432443d84961df400e426f819609ba064c0c9087a4f52110c221028510b621686c680ab18ac0e48b7900aa13223cdc1d103ae46023abd01d03090fde80e83a707ed1d2e25f869918864b0a392cdc314211c3e33486888e1b30ac0ee87568df701dc5c346f58afe0c62300c1f90c01037606e889281ab035470f401f803e009c65546b189660eba2c2c48b083e35c218fc44b063d0d0e2c286b106960d0c66246b19cee0d7466145ab987647f2147c1ff108a16aa100c28f048a0802255c4ab0a0116ae12285aa8d1f19a4347467fa0d200ec9a4467b8d1a19a42f546598432431435a462f82a60612305c247007518261448dfc8b5307fc136cb2104d9168600190148b0f0d142c3415591b22ad20a6c155029a006a2c3cd33007916163048cca8ae3193c32e90d88acb342476381751e9514fe6ba82171b2d14ee66081751cb912c6258853b1a7605cc673453b82fa4842258cf3319fa05d475f449f82c63cba23dc01d049911c695a847102fa05d475e447199f205cc6714417880643f21f8cedf1d5205ac79143ed9cc605cc72e43eb93aa04544cd43d989ca31f456c8dbf087232221e3c11f02b90e666878d15093a32e217ccd9513d10bbe0a1934a85bb11dc94b42b598be19742a142ab8c8e289c62b42738aaa18b43d241af8cca18943e1873b0fae458c1e381ae84a3173c2a4859c83bf00cc5c88158837f1fb43f587ad200220720dec5a9066506ee1fd83bb0ff5068619c841682db058c79c4141825e050441c41639e62383c22d8e0a81bb03740b1816d02d63a7422f8cae82db335422f8cac82c73a2c0bb81711bfd05060f1884a827f271c0f18aa0825f078c44340dd91fe117c7008e03196103565898e2080cb06440e3403b803a00ec34b82970cb2083c503828d0e2900ee00e824d007619a406a80650aa6177c06e820907e2198435486b729064c9a06ec5df025e0682032c01d049a035401d806501ba04fc06e86690412050401b82b502b2079409d860a828332dc29d865b0d0a0fc209fc20f243e29ac7d340dd89ca19a434186870d5a3e9c56c94331b7e31f41048437087200dc15a831d015a48fc1f6937d02c6309a032c01d049a00ec3348065041243a406e813f24722e9416e413f803a093401d866900ca082487480dd140e04fc2478251112904fe00e8297049a00ec3348065041243a406e8a0701aa1adc34481bf112a0a3409f40dd803a0934343868300761724032820901aa05040a3801d01ba2a143cd8d7308420bbc3cd87b881bb48e45038669003a42a427080dd112a16845d2816d084a07540fa81dd19022db41e9853f268e23220b6cba5003a) (q (ReplayFast.packedGroup 6 0x2a02dc00b24b238140b08ed3021e3b3c028807501b211941ff8ecb14a20cdc1b8836f213e0c92029c00b1bb623fc6cb89091d96014c02880e501c6396c71f92591c0a11940b08ed280a7002c484837511ed002e0378d972156002a006c31b1da1002e0058ed300de365c768839500a60b3476782ad0635002e006806f1b2e019c02d8ddb07be0f740058e3f182a01b406d92331cb501b60378d97001a019c02d8ddb05823b42033cddb1da201bc6cb800d07b63b24222802b07aa3b3c1a683b9001638fc043806700ba03645c287010ede0bdc2b38bed0421019e6ed8ed1005a028a006cddb001638fc043806f1b2e3b4403c8ec9001a018c03093ef01b2004c6708b85172a0ebc37c806709322e8a006cddb00f23b24015800b1c7e021c0378d971da2067c0368013005a00cc1d88ce11d1217cc1aa81911d6a04b40c487330db600349fb803d05863b3c1568eca80db01e476484af1bb6002c71f808700de365c7688c1500be03645c286f900da02fc72d80f301020ecc77f93d10932030408381091c0a3b1c5d480ae817f376c768800b1c7e021c5c286fd01fe2e6405f8ece810318ac2f980d9095e38fc07b82590a56064475a8bb91d8e077453a8df080f301bc47f8d968017020476984b3001603649a480d2801701e47678ed100de365c0408ed309661ba4764834d1bb6111401583d11c0a02145c286f90e021b143b7845f1d96417c30383b905e2002c0c680d301de396c28993e0831b17cc1278199031a3ad21e8c0811da612cc04990a1016e0a549a143b78ed61e444e2408180f23b3c0378d971da2143404083b701de396c082807f02321c843ca86eb0ff10ede040806f1b2e0e5403c8ecf059a3b446ed8bf705830f6c7648e39088a2532040c06f1b2e0e5403c8ecf059a00b4768850d07fe376c06c8bf707720f6c764802b088a0d3404084150f221dac3d3845b08ba0bc417b84831d96381416080a717e64ae495b943c810301e4767806f1b2e036404086c31d750b36670807b00a501e60378d97072a30541ea82cd1da60edc25683d101b22fdc02f806319c2014c009807900ee0ec475d8e5b0c562f745f143d1876e12b463e8c1500de365c1ea8ed11bb60f4402f806327f24ac40098ec901760ec4222894f0c56320c21343d1876e30540378d97059a3b4c1ea8ed1072a03bc6258e5b020a0f441d883d319c201dc02943d38be600b49f7801b033e06440958b891d6a06245a988f287a30b5c18d43b7982a01bc6cb82cd1da60f54768905f06350b361ea84b30d6242bc00980610c56149c281406f9da2376c025802700de396c03880e507a6014476982cd1c7e12cc8128ec9088a1dec702846b0a12471a166c06f1cb6376c07280511da2021c07f80bf0dfa2e142058ec90e36409486591c8817f1c74166406f9da2376c05f8ce100de147c76583490e9a0edc71f80e3172a1c4c02888d91d910ede05f839507a23b4c259902b072a02fc1e88ed30966147c765805101b24eac27f83b71c09147e1ca80bf07a23b4c67082d70a3e38fc25986070b0e014406c80d101a6003c0cc89930241161e29491c68a3f0b5c6ed80e311d6242a05fc0bf0d9202fc3e8804b1da2376c02880d901c638fc2c38e0514a2117476991930c0e12cc6008502817f3b2c76880bf0c72117c70240bf9d963b446ed851f11da0e147648ed5088a02fc2948bcf024641046df88b10162000c08f8bc11151147e7658ddb00a203640718e3f0b0e38141db91c708ca3b4a1dbc4651da612cc295921b0a3e005c1d78b6d076d161e9d581210246024c9f88c6887a70e541e88ddb004e3b44038810501ca143c5d680510772116c765836d08490f46670806f00a50ab61ea93ff06d60db476a8ce100f23aec73d8c96824b0da452840539da23b346ed8ce10042014c767850d07fe336a029ced119c2161c2138ddb004230541dc83d507a20f3c1e98d971d920d543ef80d901ca396c0928bdd055a3aec76380531041161e7688ddb19c2161c20f83cf1c723b241aa84451115161e67085870ee63ddc6108cbb06c239ec765888f1b2d161e2848ed11bb600847648f7906aa111401e86dd0f52116c2418ecb25360b5c9778ed517824bea18dc45b1d9502461f0842309ba0c62028cddb0f923b3c6ed80270b0e3b4402886eb01223384898874c8123245c3e889170b0e3b440288ddb004e3b2c40b83b90636028437c806d012202fe22d8ed281230b446ed86b10dce0ec471f84991dde02fc72d810901223b1a18dcecf0b0e014448b82d1102e0ee4018844106360dfc40e8ecf1d960ff42c38ed100a21bac03a8ddb004e4ca240ec4411da21424289881d1cb5205e7678ecb07fa161c76880510dd6376c01388168dd70d044758eca80a3161c76889171d9e01d46ed80271d9a0efc02886e50dfa02844948ce1263a376c0138ecf1da23b341df807500a21bac3ca83fb08de1052494c35b0fbd161e76780751bb6009c4948ce10b0e3b345b790e08b0f24a467089171d9e01d46ed80270096242476591310b0d24a64fd89179d9e3b2401486e50dfa376c013809f1bb61f2604280870f91242e6ed80270e9a1f7c1dc905f0d6212643898e3e92130d8c52848ff87b60b4448a912a91ef0f3c3838d371cb523ae19b8a508e27376c07180870dae1b64036910f0e260302434cddb1c7e) (ReplayFast.packedGroup 6 0x30c07188768187001c76480531da20cdc0618ce10692451c76540c3866e001c3f34079800e3b240298ed1018601e41ad83491d9e3b2c1f288648187022476381031bb6030c079cce1004201dc071d09f2895030e0038ec901123b1c0298ed11da630540618ecf16d60f941bc81f50a4e108a061c10300fe144c8768b870f2a030606c87fb234102be1e19200800f002c76680531da202247638103004a33846ed800700da365c03883c327f6430a003c0531da202247638103004a33846ed844505c63b4c003807f00e201f47678d971d7600b49218b7b1daa022c3b387711bd23b2c1b68a0707ce3a242c584591591022e0058ecd058a376c222802b05ea0bc42b483b91cf63a22003c00b1d9a040c0128ce1058a376c222802b21fa430c60d86fd0ed6442c38c82f107720f0c6cb802d17ee4fbc06c819f119e2e1475d800703664cfc75a402586aa01dc84f80248113014c768800b1d9a075475a808b1d920b140448ce106aa01dc01286d70db61d940ee8ed721fa0e9407f8101093238fc70290a101260a5405b40898112077476b40a3810e38fa044c08b0112075402981cf00163b3475a85ff1d923aec051838521ba3a2485f873904ae31c40f440a39d6a002c76685ff1da23b2476a835301463b2c1b68894814737a42c792cc8117022443b808900a63b440458349275e3b2a045cddb004202240ea8eb528961b64887808b1b2e039470881cf1d75022e36c90b50dae1b146ed802103aa3ad40058ecd16d64fe40ee819f01b23b5c99f8007013d02260298ed11bb63b3c289808919c2008466d408980a2365c0298ed11d9e144c03f800b1d9a376c03680891d96022c76483bb076e02ba045c0531da23b3c0288d9703ba3b5c036807f0a260224765800b1d9a0b1c0458ed506fe028a057c3bb2751022e04590ba81470144446408ba1ee1e446ec408983ba3b5c0058ecd015e07540e78eb51d76301c3c989010f6a3b2431e82cf06ce2eba029ced300a6028c044808b00a2223410340af801607740ea917081173b4c05191da81133b4c0518ddb015e0304670802100ee00f436c910f0112148421183b907ca0cba044cddb1da60304670802100ee00f436b800b1d9a014c76584030112381408087be81133b4c05780511b2e00d40298ecb00163b3420182c71bb60304670802100ee00f436b8771065211b46098c15018603fc11881031c7e3b1c04990b303ba08d476b82d50b2a006c09586bf0112022c32584328187002c76684030f7d030605780a3009101466ed80e500a102fe038807723fe365a057c0af014602fc21440af80163b340298ecb08060b1c0518ec9017e02bc3c78ecf00fe337a05fcec90146002c76680531d96100c6ed85090a423b3c03f83bb03761054670878f221e482444640afa356002c766805b1d9e108c1dc921d073d028e05780a31bb602bc764802b066e002c76680531d960b1c20185090a42122c767807f077606ec20a8ce10f220e1c87b876b1daa1d742e582f2815f0cdc0058ecd00a63b2c16384031bb60dd41be837b1d9e338476a807f004200f400286d70ee20ca415481dd0b763b1a051c00b1d9a014c76584031d92028c1c1838119c23b5403b91430dae1b2c3df40a380a63b240058ecd1d9e0eec03f8ecb03421e3c02dd1ab243a48da029c00b1d9a304476480531d9e01fc02d833706e23384033d3f70dbe1e5466f405b80a6304419682d900b650e41b2405b80b6014c41b405b865a014c6ce8365091d014e29083690851002e6ed800b00b6396c0338d9701ca014409280671b2e016c72d8ddb01ca01440298ec90056002c38383b917d233848bb87de80f33384036c3370595019e03383d51d9e016c72d80791da614441ff807f077201b4040c237082901e603c8ecb00b6396c0058ddb14a2104419b83711c7e33845f2901880f3016c72d806707aa3b3c6ed80531d9201e471f808701fe036c1fe807f0056046a03cc07900ce0f7c1ee800b182a1ab429191c680f3019c1ea8ecf00b6396c03f8ddb1da601e408285110232036c20c8e3e80cf02040338ecf00b6396c0058ddb00da028c765905f14a2464c24c83711c7e406467040a38102016c00580a319c22fdc9f780af0a46146c07b825909660eca057c0a319c22fdc040805b238e03dc26d84fe8147019c767806d0102016c72d8ddb014614248e387f11c7d028e0338ecf07fa020402d8e5b1bb6028c2088e3e814703fc06d86fa8103016c72d80671d9e01fc0298ec91da604142888079023203645fb8ce106a208dc3fc407980a63b24005871d0db64fdc6708079288a3b2a03cc0531d921c7436d93f719c23b4c037c465018501b60298ec9066e0ce45288eca80cf016c72d800b0e0e0da49ff405b8016016c6cb806707aa1f12033c00b1d9e019c0368ecb27b229441b7806f1c0a014c7648ce127ee1b6c7678ce100f6209c763810d1842203487e406f864602d2036c0531d92019c67093f70db601ec005806d1c0a496471f806f0216448c769406f87fa43f2036c3fd0016014c764806719c24fdc36d807b08ca3b4c29291c71c7e041c87e40679012016e029800b1bb6016c71f80e300a22fa4033833714a245da033c00b00a6376c02d8e3f01c601445f48ce11d9200ac3ef83b910d1016e00592591c0a0584769805b00ce11947654067824a))) (q (ReplayFast.packedGroup 6 0x4c245ac400d8bce39b4943400b87da39ca003c1d1280100160028e5b00a20ee40168ec9001a001c1b08ecf00163b341df8d97234200d40158ce1066e376c010807b007a1b6485a80d9244e38fc04380a10dbe1e541fd80251da211bc20d40518056338400383371bb60084006802d1d920d84767807b007a1b7c3ca800b27a63b32016c0251da2001c19b8ddb00563384010800d000a396c0058ecd182a11144178ecf06d63b540bd8e89005a1b643a683251b2e30845ec8e7b0de6433a016cddb004a3b44222802b19c2002c76682c5001a001c0108337105e3b3c1b58ed502f63a240028e5b0ed242d417883b90786365c95880d901de028c5c24025800e0cdc0158ce1001a002c766836906c63b3c764807b00cd001e0028e5b00a23b3c0168025000d00b60288ecf005a3b240158ce1000a396c1aa917b1da100960288ecf005633840028e5b182a00943a682411b2d00960058ecd080a014c0168ec9058a1b5c3b2802480a701446388ece80a3002c766802d1d9200ac67093f703761b5c36c85090eca016c91b84ef1da500b68a3800c805700343e880511da200b4767800d00163b346ed8ec900560b141a683bb088a0bc477887670eda12643b287a90e4e17cc02983731daa000c24185091089014e6ed8ec900163b340168ecf077601447688445069a014c4198abe80a73b240058ecd005a3b3c0288ed1069a376c01584451de212641dd8e391ef2211456140518f1a0032016c6c9001b44547028ecb08ca117c7698ed1000a448c72d40079da614a42824005800e04140068ecf00a201fc2888d97005a3b2402f83b92342036408c871d00a6001c0068ecf0a2201fc0288d97005a3b2402f83b92342036401a8061000a13ac089800b1d9a376c167887b063a11042728c3701ee01ac702846b004247fa035d0a101264cb4999814d0325017e003800d1d9e144403f800b1d9a101408291f680a7001400680511b2e3b2c02982cb040d014e36d800d1d9e01fc6ed806d25fe3382016c005001a01446cb80071d9e14440058ecd037647fa002c007001a3b3c288807f00163b342028ddb066e0014765802d1d9200ac16283bb03761054670879106e21dac9d38ed0805b00147658337001a01446cb80071d9e14440828ddb06ce338403586cd23450016003802d1d920014449402d80163b34003800d1d9e14440dd8088800b0cdc00680511b2e001c767851100fe04141be837b000a1c743c880c102310036003810500163b346ed80531d9200ac006802d066e0e0c1b48ce11d9601dc01e86db082d00b60298ec9000e04140058ecd1bb600b402f8d9709da020a02fc00d00a601bc765805f248245da037c06f0019017e6ed80531d9200ac003810500163b3405f84170db6022a016c02d001a002c76680531d920b146ed802b000e101408280791b2e01bc76580bf082e017c36d91ab073e0b9c045c03d011301b4670406f982a01ba03cc2c50786482456a839e80df0cb4009944107d207d4030405f80163b340038405020a02fc861402d9bb6014c764802b000e002c766802d1c7e021c06d849d00de0282016c00d00a63b24003810500163b346ed8c15085214240418d9700be01dc03e8ce11d7600b4435405f9bb6002c7668007020a014c76484290a12020c6cb800d00be3814920807881070f0c8a24079801a14b42848ddb00a63b24015800b1d9a001c202810509d6338437d90fd01b21b6c941803d096e45dc21d832c80bf0034214852d0a6614246ed80531d9200ac0058ecd000e021423580af01b2365c2328ecb065a005c00980cf00be358402e402589ee0e7a006c00b1d9a014c7648007080a0414768802519c200347688ddb00163b3400380531d92020c71f8405020a0094670807909d6002c60a845b21663b2c196833305b2431c94e8af30949020e04380db093a2e14037d2051ddd01b60378006801b0db41c1800c80a7014c0058ecd000e1014082909719c201b427686fa80db4ebc765800b1d9a01b484b8ce100ee0cdc0298007080a041437d90c30a1246ac65083b9084101b643b800b1d9a001c6ed802100ee00f404186d680d70084a259133240d014e6ed80d901ca4fe46cb400780163b34003840307f63b2c7678053275e3b22029c05300163b3400384031d960fec76784071dae01b47688ddb01123384010944b0dba1c7c36c87690dae1b140358445058a0bc41dc83c3072e365c0eb81d11d6a23cc75d80d9217e4ac4744408980a6002c766800708063b2c1fd8ecf080e3b5c0368ed11bb60db484b8ec9088a01e4199832d037a40fc00b919d1daa2b4405880b680f3376c768844500163b347028085059602bc6cb406d9da20cdc0d28ce1212e3b241a98a671da9001e0298ed1000e3b5c03c81a519c20224028806d1b2d02260038ed700a63b4403c81a519c221440038ed700a63b4403c833706760d4c76581bd1da901e60448ec70206376c07980071dae022c03e80788117001c76b80891d8e040c0298ed11bb643f43df876b0e32030c6cb802d0116036402f83b903a23aec14e811d0a12144c0218ecf20420de476593a91d91022e08187bf0e32030c6cb90fd0ed62e1c4678b970a123aec767842924860de476a808b1d91030e0818ddb01ca233c03cc1d11d75001e0448ec70206376c0038ec900f2365c013807100a2) (q (ReplayFast.packedGroup 6 0x2a6c33b87ed0f322b3c0cf812b165a1cdc10d8a8f04422a8a095c6c701d609ec54d8677159e03840fc8469292e3132075c0eb01622b3c3118d6681d7047c5678623033e17640398d6704f63fcc5598da7152903860a480d9014e067c2b380eb278e0382075c0a7016209fc3118d67099a2b3c9e080bb0cea1fb43fb87c30ec6474c2b6854701d64bac3a98ab081c309fc31180a70162359c5ed94530cea133456786230fda1fdc3e187630ada151c07592eb01c22aba075c0eb21a1038696d8862809b013405386210162069c095827f01c104ae0d3812b028e013405380b1056e247c13d81e3027206bc3f642b78256051c3108bdb014e02c40fb84cb1b4e0994618897d04f61eac09c866d2462356432293191239069e02680a70ce2069c473813909961fd43de82ab09e236bc28b41a7814e1884269826504fa20e2026c3b9133a4b7402688e913360fac0aa83b90cc60a8c3af8a630fad013631283b925ba267409581470cc61a7c3eb87630fda0adc026873d034e078415e81e3153a44ea15ec0bb18324b6c0f2843528a6477c63e8fad06fa2fbc64a42b792421ecc09c88fc834f198c39e81a703063a340f18aa5155a290c9ed813914190a4614882bc85270a4c15b426784ce2252167c6bd04b10b3600c862b0ac6065416342cb836217b450387108087010c1ce42c7875e1852162c1d303b6184a0e4c3cb0285070e46885cf1195061e0c3832c8343074c0e681c2830f0cd42f19046823b15fc87441178fba40b408b40dba15642c40e4406780ce11b40018671163a036c08e818723324b4431788291b5e187c901418788da2c740c3818509ba053c0ab9276830f036c465411d963a22642368479112a036c464830b1fe210e421b875681b7019c06d8567000642046b340db830e036c45b83c700ce000c34d8431225a19d48f3811d0c1e21c20c3c54b0c360f1c0fb90eb0b41036e0c38b1c80cf2c740c382c50596036c262806708da0b1c001889f03424b4a162c2c5058e019c3ce86428597019c23682c5058e0b2c3ce92d125310b2e033846d058e4b4406d84c5113906861718dbe81b7036c23680030cea1fb43e187eb00ce12fc33188b7034229b48e940db80ce0b1c58088b480cf2294262880300ce0b1425f846d0ce250844f3862d060e4a1406d406796a2000c033844325a5019e03387c71149019e2a582c70d32000c560867500ce40543f682e3028e1f4c30142c7858e20c426388b8858f11b433882c7059631f446f42cb858e11b4165806705c6392456642cb858e2b342368e492982134ca61831125310b1e2368b1d1c923cac171830b294e019ca2742c5858a23c42368c7d159d0b16567846d18fa39c423b846d159e22cc262873f11350b0e12393bd00750b060a9820a855b231c4158cf710b505e615682c11cb205e473042c182de05ac73242ad9ca639440b98e568557206441c8115108503ae13d86230e7603ac9c042a98cd2423214dc05f24f10a5626e8fb908b10a3e31087c305da36d213cc05f09290976317884a8493182c346408792b6121c35b84dd1f4e51f463e8dbf041250fc0438ad90dce4d641ec923f10be196c87c918d03ba28aa120d42b28fa36fc1048780846f1a74278846f053508d63e18b450ae508c623f92a08447179440790b103d1081e33987f50f7a46fc83084f11aaa18ec63b851483d31f542c241bda16243ea0ddc2d3063d0196315806480c739a403141b3887627c205fc21300e5025604a80be835b130c5eb41a58abe50520d0c61b0ad5064e6378c34831b137c6a441898d2a3b020bdc48b0039058634582470faa00ea0a6c285055504e6058867480fb01f4397412d834e21d40d6412585fa45a208ec6750fda1eb42518d668237138c7b64119897a263205bc27f016d0426123866b03ee01241ce92a31755037e6828f3c80bf017c24488d680bf11b4084811911960c2c081811d1062046c33987f50f7a1fb43d6805f09523f9406f88a1077a445a08ec119168e232a08cc11d02320a3c092412b877202ea092c46d0212049433987f50f7a1214095883120ee13348df412b823a042424284e5150a4c9c61188b8824b02c408c411d88da04744658125187904765a3811c824b1f0c08e8873021204ac37f88a100e602c40928702825709d43638886824b159c08e8109090a11b437f88a1024a26ac61682e128a10496182810908da187483d83ab11710476439810908da20c413c811d1196029c0588673222e1fb43c587ad060a48349cb88b8823b21cc418810908da0c2c08186730fda1eb49cb811ba3be22e208cc07304ba047c087c489021b0934a3e410b89c61214244942b10be1c2c06b932682131214461410386162c6a079c1d71dc9038e2ef870e81b7107c81c90ab07dd033e31b8d5727964a32061c0c3080a10347de40c39f76101c7e640c1803a497a05fc223016502de26986250fc502be057835f06923e32057c3471a49028ea5c8d0881430aa409c408b9e663bac0b88d3a8113156c9ad4087890a291a041c4b701ad01e662882491f0e0d2c68f4077896a3ffa037ce6b0d6101b61718b1a80d710bc0df406780064b4a02fc311163612a416e840f072a41d202dc4f71549014e6d08597273a1dda028cd1902e23c6a01ece27000900d614288e4805b09ec0f18287235d00ae9c08728804b) (ReplayFast.packedGroup 6 0x51c17188d70f16018e39188ca801303ec0a985810152091c020866d121a08b43278049008600740f681070fba124c2278495220e018c7e8853704b60d0c46885d51b16002464a41078c823ddc3d240fb82a616040548247008219b4486822d045219340248043003a07b408387dd01f635346b28420820f02a412380410cda2434114864d0092010c249844f092a3f4490985230f62023c08e40fb808600743ee8be303e6022a020c0a9048e01240fb8041121a041c2bc820b044a05640838579006e07dc0a7801d1bce01240548041048e24340b2858105c6010c32b8c630466124c4f3809b0fba0f841f280fb17c6360446b8abb27162092105c04901520104123890d020e05940a78579006e07dc12181db1bce124c4f38507257607ce05888d682cb053c2bc8037060605947f585cc82cb053c12381f7044a3fac0acc26f0cc1041e05482470082243401b8049008607dc16582d521d20c740838df7079e1f742258b8b1d5a1984306849b039e15c2083c1f7008202a412382cb21d200dc16a831d09c606c448680490086007408381e502b248fc5c5813b03762f0c3ee83e30eb60a6c03389d2820f07dc16590e9006e0b5418e84e30362052c15b91d50c6249dc756892f08da125416292130a46090c1d08281217a235c1058612808300dc0548247009207dc08380410b5a2eaa020c1070152010c0fb81f3029601049df8df727be059431881d5039e07120f9c037048e05642f881a4808302a40838037008607dc0a581f327be43346208041044a08f20f9c1f7056e010c0f982250472195411ec1dd0b8d08e61128281048e2e7424a846d23aa415c57085c111ae082e31a909883e707dc0b2c16727e9047603c86af112d041e2bc80430afe02b60b39364815301240fb839d020e19b48f68165041602b411c81f3015204742bc868f10160c2211cc1650cda01241ce804303ee02b40f9811d13ce124ca388f7083e707dc72681a6820f012402181f703e608f411c866b282600dc4868d11058207940838017260507ce16685ef03ee19ac0f942cd83b2012441342c1809234441ce82c103ea06c404886ad1ebe345c1a48f710a661252083c7e90849023e0588840808b091c46b4043865a005c0fb82d900260b5c0218041020d010e19682d90026005c0fb8045011e010c083c9cf0665023e16b801703ee08a411382db0eb242540478731125a041c43e41a1a4a2068215ed0b119d50ade2798fea832b052c0b28195233d0ad6125843d00790ac6158840d07fe3f12158cfc108023f3214dc2b103d90a2e0af886080470c2c0118157029e017c8cd42839aae1f2c3e787d310264c5a099c05f026502bea15947d041213cc107814b0535022e4e9808b112a02bc1a4938524b509be349864d0caa1c4475980030b7e2da44f94253849a001211bc537025108c61718282844307e40cb862b18be30ac256828122b2184a0f5c355112905ee0bd9362834f005c4fb885e831318944f1412ba1d6474a075c62d0d263592025c671023e0f1c02580eb0312029a025c0e113b6069c075812b014e2254265862109ca175c1748481082619d43f687f50f0e1ef41e692910096044c07e41a781c201cc0d389b8835f196c21c8435086e0b340f582530035069e08f80a7078e03ac338818989ca0b3a075c12b00e62b3c0d380eb165a22141108a17158631942eb847f03121fb43f587f70d361f0c3cc87430ec6111c322864910f206bc2b7422180e603ac596812b110a2b3c31088950313175c11840eb825622540c48acf01d506be0b5906a831306240398af6831306bc2eb8188835f04ac44a4189834e2b3c0c489fe834f04ac08f8221154201cc08f8a951b4e175c44a412b823e04ac0d78a9b00e6038433b87ed0fd6400411b81a7132a1b544cb41a78f5a01cc1e380a7023e0a2c50181a7205228ea0d3c26f034e2a32145c7ad078e029c08f86d5140a40a451e826f034e2a6211bc1af02560886039811f151e1b5459641a796b6069c7f241af835e029a095c0a7025606be08f8671021904ae2ec8675159e06243f5900101c2289403981af014e047c1e3810b044212343fb876313de41246af90a304aa13ac08981e10c6a2e24095922e844301cc08f89ef17fa29ba0d7c9b325e625d20c4c073078e029c08f80e104ea19d43f687eb0fea40043de81af03122cb4110810b13622ff2110d2f312ed06be13a81af1366042c53741af84ea06bc0858237149d06be11b89ae834f02e41ca82b4831318841768da7046a29ba095c4db00aa4744145410b83f21c32075c5d710d9038636380eb0c46067c33880e10256069c05881390fda1f0c0c4856724be051c2b982e31b7e042c9ba4189834e04e43f687c3016203ac09584e501c2188c0cf85670ce207dc3c2925f03123ac20d3c12b01d6067c338824d2999043e08783d88257029c09c87ed0f86188c05880e1033e25f46b380eb02564bac47a91628257029c09c87f70ec61fb43e180b101d6508c8b188f52815038607580e1033e159c338812b014e04e43f6804d034e20a441181af0bea1c2c5628960835f2b1449241a7833e19c402688230d7a350a095c0eb0c4619c463781470bb219d43f687c30ae60b8c13c8dbe81d71b1c070819f01d609ec13b81a7025629bc2348fee834f247c234891a825707e436380eb04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x527c9a482e50c4227bc7a5419d912a232c2eb86750fda1e6403986710be2029c00e8319040e2bdc175819d11721e5c14b8204840f175c33a87ed0f8619c431082e91ab615cc7ab8147150e07e410f89b11f05081618c89ef1f05076e96c8b8a8357197c15b402d850e00b46c881aa82cb189c0ed816483eb4b9c99a41618cd21adc0b041f397fa409c5fa40cf8b9e033a0efc3af131103ce07982c6811319d43f6874f200e02249f541bda74206ee0ee8c268363066413540898c6a022201dc0090075069e01788d0834b167c2ce86af1add01b6096806d1acd066e6e28938831b0134a5640c18ac600540cd80c109f603420bac0a71195059e09b80ba820b103431e8105229905960e9939482b33d0c44a86f51e820ce419f8f4521ba3422084c4e10211047634b90a90285042634b8c82820f019c1fc40fb803a00240ae40d388ee081a062c15f04a50306102911c8087010c4c74055828e0152056c02508fa4d3a054c4c70fad024e2e48fe30721011e0238d10811f244430f88da811b3e3c2c885b2811736c46cc8175193101e625f8acf1906031202dc24d1e3101167d1850f1ce5010e30f8a7a805f00bc9f480088083281c0248588805f00bc2a9866d016219c40c2800903ee053c3bc85e109222d746f385010f6d00be02082810aa619b405880090bc200bc112933b0b7d010605880090bc2010435181bd0e21010631781850086002401792850ef2053c0fb85530cda01046f3824503ee19c4499826504da25f2021c009250a1de40a781f70aa619b430c92f922d2379c3738988808307dc8608009250a13845c0925902ce485201bc6630fad00be2f0802f0aa602b2017c5e1006e16e40178371064500be01785e106ce00dc2dc8322805f178401b80410b720cac3369129072600bc95b81dd047501062dc85e106da1b8a01bc5e10aa619b40b385be8013225403c805b008200dc84480090086007402292131a522e4c4b481ed02820bfa022c0452112022c1238043011a17c4047409188120ac2047c043001200dc03c808b008a023435586a70c324224123805b0122051c2368041003a34a40d2853503be024c5fd8ae102ce4d9432d854703ba075ca1c842503ea309c0c688d712fa314c4a38c2c811b154c2be80ac808b4224045805b006e091c004849309ba115c21b8439203a4e4c00e80790012010c84482470bda016c054846d011e011433987f70ec61fb43e18873011a0cf406082851071030600e94230b6e2202046c0a9211221cc00e80790012010c69480410116016c01b9213011a091c24985fd08da023c02286730fee1d8c26e84570872477c1098227044a035c25880f724b64434a1183a28153007402d846d2112091c01b808f008a19cc3fb87630fda1f0c004849309ba115c21c84370122022c0a380790082010c2d488d1203a4e4c14085ed1a52484c30c884b20aa4cc44404045808a4222048c6510121024e2de865b012350e4249408ba112091c0604079a112091c00e935080b74224123801d26a242240048247006e016c03c8d2f1ef2279a03cc0090086171484482470be20024021801d12d207b40a08bf880b7002402185c52112091c00e805b0be225a40f6814117f233f202dc33b067e002402185c52112091c00e85f112d207b40a08d028083002402189a912fe25ac020833b1399010635286572112091c0048457092500de8448247092a4224123803708ea011c4e64037a112091c00e803700b604a423a90770081016e01b8009008642249158a07083a091c21085c5003a17c42be8d64808300240218047062500de84482470929002601b80a9008619b40049089045648b48d440378152010c020803717aa016c0204037806e016e12385f0806f00dc336804903ee0e7416a823f034e4ba400d40418152034c021866d009200240fb85ad041a08ac9b280410fba0244a1990e9018101060548043001207dc02480d315c219b42d682d5041a08ac2e093650a8e196c113801d05c611b404580c1028e00dc874923b063a113c049879b23aa18c424a82370a46484c91e87b105be01e41a188d707ea19dc0dc87ed0f8615bc02d829d1e660104683408b8cb607dc04540d38cda01240fb8247021240fc1ce844b17661982054d06903ee083c0fb80a90bd601242ed87110012422411782d5044e00741718043028e00dc874831d09c6034c0a582b723aa18c493b93bb24b2198475686bd0a6e148c23692130a8e4f541a187b100f2235c35785db0cee1fb43fb87c30ec615bc02d8599053a428c53840d3806e17ac02485db0e2200740f68b8b247e217c6ac865b0376309c85087dd07c60f94083852f0b26019c3ad40a9809202a40049069211208ac00e88a703da034c2bc8ccc81a702a484481f7041e01240049069045609bc101822f029e08ca054c5ef0afe33b2045caab041d018e15580e1252501061a28f36801348ac054824700920b8c021801d028e0104328864d0c9e19b4114822d121a00240d880d30fba03ec04588d7011a2e7c033908100c503ee2148531248e5162069c0a9048e007402180410ca219343368229001206c4486864f028e0124171846d0926113c24a80fb01a614dc8bd85251fa240d45b687b10c324ed43ad872302aa3b0a069c14703ee235c03189ab2102052c8368c2b04c6034c49740fb88da) (ReplayFast.packedGroup 6 0x198c3eb8107052e159c11a85a3013219c4126819d1e96479c12a84eb0c6a02cc709845d08ca4c341b78f42813335f44d840358ace298c30c81070ace01cc6d98a8b1416056401a841f034618d404c819280c7018c054c0a70112159c0ac818d027e04cc2428011017648fc0a3813b017e02a43108148815304e43f687c30162198c2b982e31c9202a445c4149820e159c30c86231afe268c30889810c6a00d205fc159031a04cc2b380bf0c42066a05fc6630112029c05881390fde1fb43e1818d02b204cc0a480bb028e041c2b9820b017e0a14482414991ba35fc48c820b22c5043609c87b90fed018e05380b1020e02242b380e1133229bc03190f2820f041c070810d159e059c0a488e709a608644d94149820e012c070810d159e1a6409c87ef0112198c61288b9043205220b3cacf0996130426688b9184a0864470410d9396041c02580b10112359a083c5d902ce041c0868b23117204e43f5900103fe13dc35a8281036108de505810f154104360b3810d0f2e08d633a87ef0ace01cc53180890cc622e49bf8d6709862bda086c1670ce2159c11a810d033908d610c856714c6059c0ac8485027207fc3f687c3041e1dfc6df41db94c609920b3c18d02ce076c10cc13302b1076e21a84dd014e1a5c2b380bb028e076c33681390fda1f0c058815911a2254467f4167831a159c0ac813f1d1a04cc0b3420b85c60ba49bf889524aa22e20c6c18d0416188c05381390fda02243318e350fad082e05380b102721fb404485671596238c1058c7b1079082e4e08c2c831b0634105883f09a223ba105c0a7016202242b389ab1acd063605381390fda02240ac841f259e029c09c87ed0f8602c455d916325da0b8c83888d282932efc9bf89b2821f130c1324089a8d60524044810f0f55022634d808903ee43ac5ed410f8d36022405881390fda043c618823505c607dc14794ad0d2e1f0c336820f0d36159c0a3885f28a6474c2b694ab0a8e169c90c41498d2e022409c87ed0f8607dc058810f0d36159c338925f028e217ca298bdb0ada23442a3866d0cc22c8c21f40898ce209349a4808928f1043e34d85670ce20564099810f009602c409c87ed0f86063413c8240821f0564242813f0bb231f4087413f82b2121414a410f82b204cc34d8567002219d43f687c3048202ec91f8e8d12f902fe17185d90ace32cc05f8a63021e04fc8778236827f05645508cff1ace08cc21a8b1e821f32cc07089b3132a26042858c330a1e479a05fccb30bb2159c5318a95041608dc3678443120502262ec8567042602fc0ce811f014e052433a87ed0fee1f0c3b18089021e298c2b98219027e0bb46598a95046f082c14f413f9fde04fc14f8aa08433084c4d882ed1a1902262ec8213023e029c02585670cea1fb43e1819d029202fc11982370bb202fc10983c70cea1fb43e187eb0e860524315823d0432057c04482390ae5022610983c70d3628843108089162908f632381f1144215b211cc2e30ace19c42ec80bf0426067408f804b014e13841e386750fda1f0c3f58743029218ac11982390296054414b824d122a083400b856103de224410c937d037242ac051423b8ace151c2ad8e470ad908e61098297047209347504239842608de4d88d0d02d7188445d41498bb2084c08f8671078e19d43f58743029208dc146862b0ce2084c0a38a870cba07bc33a87eb0e860a5c10c816b1b822e7c78642378426051c54381ef052e07b4872821902b6093418a4233890a08a2079c2fd0aaa189c80e85a301e5030e5f38403018508560fc8c29042a317a117c4f31cfd08ae65e88b8845336fc7d38ad907b2155ca3d9372844f000c60640d381a62c2a112c14b2819087e7aa8f4f093a390a102c41d071622520c0cb4702b30024023412da586243a055c87302b2235c0ac812d0ace04cc05881390fee1d8c7fa818116ba2b3c43f8c2d050a412484180ab245d060620f853d02264c544434159a0d204b605388d71dce230a082c6270aaa03ca07dc4d91171016e50e88f920f225da023c19d0bba011c02d80fb003a19c444a81050bdd046610d88b8820b0614532858d0c5e07b4338857f267217cc33a87f30fd61fdc39590010ec6046409681e303ce25ec4778e9b251a0414954412d8afe051c0c08039049a257208cc6750fde18bc0c28157029e3fac33189a1124e02dc97b8a9480b71774023819d030a051c07d86270aaa18bc00e86710cc62f04594936f05c6407433a87eb2002016c54a89a1025a249c2d181de80b715540ab814f1fd61a4c5e083170cc200740f6811903c6016a08cc97b251a18d49d08c5b03a64f72023c21f033a03ec3388119008e17ba08cc6270aaa32344c44047833a03ec317821f008e00740f68119040a06140ab8627112a15fc5328225206e25741eb8d4b0a6a0a5c52f829d02b108960ce80fb030a29942bf8205044a2252023c19d043e08140c2815701f619c444a8421008e15fc2f78a65044b281c4624047912a2f045c78046843f0674102862f01f6087c0c24119840a06740c280fb0c5e046410fc15715ba083208cc01d112a0674550847f0ce61fb43cc820501f618bc00e8895160e2a543178d63109a22e43ed811928d5082e0f189b8840f06142e88c66840b19c423d419d919601cc33885f1014e22542eb801d0cea1fb43e1819d049a)) (q (ReplayFast.packedGroup 6 0x1a60348df901d2375c85882af0a6a328c08fc5a5071904566d680ed1bd5043e03e941902b1043645c807d0156038407f800302b200d408392f91ace19d43f687ad291607e43f080b92926043413f89b92012271a086c93f20122532083c62d00bb0c1c02e85fa81ff056435d80ff1c6a50946e540ff826641fc55d40e18c5e01f2055c07d0c5e036405540bf8266011a055c07d000619d40c080ab13ca2cdc05f92f9162e133c6b3827714f607e45408118817f01f40c081590166377494280c9117102ae03e818102b202ac45c80bf1bba4a14064c39509ee000c33a87ed0f5a089c0d68af4817f01f40c0803500064be44d28d6728ea01f400186750fd640043f687d302ba51ac0fb9317034d02ae03e8181030a053c01a80030cea1fac80087ed0fa61d3c05992f9015605740fb802f150251ac6b38dab017e13ac4dd85d101724a2c55b826113c502fe96191c3156d02ae03e803528e901be03e80b325f2061426a80ab000619d43f590010fda1f4c9e785770b0215f44b78e351ace522c0ac8035029e07e49d687750fc24c5c3ab896d065633cc91c806f283e075c0dd40b389aa01f434a862d016630740ae40b382b2107c03e862d060e17ec9428ddd21564f641c6807d02b237741d3862d060e17ec05f8033256e4a1426a8695000619d43fb87630aea4a3c80e80b3181a13ac6238c4b11de249ca118912816701f480e8695000619d43fb87630fd6400406482030eea1c1405940c9931a01f2059c8ef12de02cc49394230d5e04b205fc18500f902ce49380030cea1fdc3b1933111dd02ae0ac807d015310d426b830b08ad029e96e8d6681331334278875101ce1122044c289145901f600788ca80ab2ad400782751ace2c44598405388fa19dc3fa87bd0fda1eb43cc88a280972c6c18385dc806b055c0c2400f806a003c02a804b0cbe014c9b980ba80a7014c0a3807c80a702a4029813900aa00d43f687c301621884118857280fb4504025405380aa012c0078035078e06bc053404b80aa159c3388053033a012c40380a680a7422402a80a90c4202c409c87ed0f86056403e93c7001e02ec0a3857305c633fc094856d0a9a153c2a39055066e07dc3f587a12002084c97091df08aa513435288b908da1984336822d165613f472f930500a6119a03ec4e525c250aa02ac5d900aa02240538035078e17cc08f800f033e286c54a8675050e1fb43f587f704aa479c3a787430ec610340858a571e5a4e3498a8fe9214603fc03e40558112029c01a83c70216022408f867100aa176433a87ed0f86026202ac8730112047c4d885d90112047c55082750cc619d43f687eb0fee1fbc3a790010ec649a414f88b903c2029c01a83c70c5605348e1923109d60152044d3c70ce2022409c87ed0f8602c404c80a9801e228204cd4c902d502260078af7001e04e4044809903fe1e5c45c89a50435026604c93c71f9502660fb8089006a13cc0078e1d02721fb43e987c30fde02c433192690fae22e404c8eff166e46248e983c1028e307c2a0818315ea051427c409982721fb40fb800f1c3a1f0c058809921d6415204cc1390cc61fbc93488b9001e2cd434a81f7006a13cc04c88cd09f206545a0409983ee04e43f687c3016200d40a3814b0476379c3368b348113003c70e81390fda1f0c3f780b1006a198c05d814723a615b482a8547011205440a5809924d21bfc3eb88b9165a250c49d869503661c9204cc089278e4162044c0b1001e387409c87ed0f8602ec0a3856d0a8e41548e987ef006a198c0a8814b11a219b49d688b9145e08049bf894b04fa2a7a03bc27d0fee1d8c3fa87bd08fa04549bd851905420a8c1ff811124e501ce08a8c6c80c70b5c2488204801f01cc0fb81390fda1f0c058812b11a6056401a807302721fb43e180b10ace19c400785e900c602240c886310ace17a403b869302660cd48fd86130a8e026405486bd09222a5c1c440a9883e0e348558cce813318c417183db176a15ba044c6310ace17a403b81330f86074419a80db03221bbc8c0849b028e0e3c248841f071a0b8c1ed856f0a8e2f0a03bd23503ae2592031c69302661bb402bc2451ba5003e01a869302b204cc03981f70cda156c330819500ae018c0078013087d018e01a815900e607dc318866d0ab61a4c3308195278e018c26f80770036026c9a080350ab6056420f8671278e04cc0fb866d0d2619840ca805724be02241ca88b902721fb43d68abb094102263188bc3036a410a03bc41f09be0ea4a1340638d2601cc0fb866d0ab6198401a86310ce23594031854300ee317a031c693006a18c43388d6502b201cc0fb866d0ab619840ca80570a0204cc45c842b027212440df80aa80af13d46f340358d8e026409c87ed0f86018c0708509006a07dc31180a902b204cc2ec80b3020e02240868a5d25da043c53d8057117102ce03180e1017e22e4059809902721fb43e185d90152041c0ac81f700ae4bb455c40578192015c264820e817f02cc04c80890ace086411b40b380c6038428480348133018c070850900e600d2031c9a10112018c14285d90cea1fdc3b18141053d018e083898e806b018c01a809902721fdc3b187ed0bb207dc0598aa1051e2a52059c5d9020e02cc147825e81671b4452b4099820e159c1198158806b17643388567033a201c92e80350112) (q (ReplayFast.packedGroup 6 0x34c58a404391de01cc4ed40258086012c01680b102721fdc3b1804d001e4b7400087eb200200940fb84f30c561a4c33886bd0d5a011c3c58d66808f02ec0a5800f286a088451784e90c9e011a021c04d001e00b409c87ed0cc6010c02d8053133a1f5a029c02d00a620ec000405b80961e2a029c043009a003c025802d02721fb433194350f161f5a021c04b02b2003c021404da78e00b2012c00f004a013417c89b51272515c548404b81c2000c46880010c520564025807d006a0172025c00102b204cc1dc802d02721fac80087ed066e003c331804b040e277c5aa89671662501c03b93c71415012e45c815902660004007804b0aaa2d540298966809722e4000862902b204cc016800f00da012c1ca827316aa014e0298b30809722e409c87ed0f5a012c596922f0359012e05882dc805b056400081750c4e1554016804b00b604cc8b58263117201b404488ae80b700040018175030a00d42aa86930ce2262402d85d1075a4b048c7405b82ea18bc025805b00ce174c03485f91d6d01a60ba862f00960004016805b00ce174c3138693183a12fc75b40679c6e1b4c71d405b800205640018175030a012c2e9814f006a155431386930ce207e4033801b22fe2244034828104aa18d402d8c5a80d30344926406782ea06140a780350002155400186930ce2005c0348feb00ce4c0a034c001000605d40c2804b21fe38d40fc814f006a19c403481188113014c461406da1fe00044a6806b12c501a62aa866f1bcd012e0168175000215543138159000601a4099916b04c6012c45c867500da2524035895e80db2cd40298b5680d3000c58a806902ea06140a3862f0002155431380030cc606240448e35011e09fc036408f800625b2044c069000605d40ac8663020619d43f780b712d901a60ba862f0006278a016c1750c5e000c03489e302ea18bc0018069030a051c0448ab7000215543138003005a1ecc0c48761162a1fbc02586748113000c519406982ea00044448671018a01a40ba862f12f6078c507406982ea06140a388610ba605fa033c209231d011e007819703f230a4138839b0502033459e91e6808716bca128952806f0224539402f8ab6074c31f91fa804b003c4ce80a6800701f40008159250a189c0928003020a45a2001c0010c7e18bc0ac9285000200d43138125030a053c00d85a322f200bc0b2916905c617849c38671274217041b38003279e2d7433b87ed0f322b3c0e581230af600da001c62f0ce207b41268c208003010c03e862f00fa00940c0807d004a011c0998069000202a42fc800325f23ada02dc66f23290006000807d004a011c0c2830b00d200d40a781f91fd6083422b82a50d520a4201bd1b71299009603e862f00d2016c01280370286524a01bc037004b01f4012806902b2019c9428acf0769016e0ac806900b6050c000807d004a0a6494280e9000619d43f68799011e09fc4e3809913b5023e4b184691299016e0218069159e000c01b8d670cea1fb43a7861f131e17dc988403780020a64034803714de52042348a5c806f09dc00186750fd64004021806913fa40a44ed402580d22b3c0018025006e038424b8d67285a278a01bc025008601a403e862f000619d43f987eb0f9e1d0c01b89e500b618244bd4037800600dc53d86d3146900de33a87f30f9e2b3c30f80371acd016e6ab8970806f355c4fe402580fa18bc02d804300d201f400181430cea1fb401b80252926050c0fc869b000651a4141808f16ad00960a18acf0cc61f5c012808f8d2e05640c2803514fe0c1c45c87090eea0fda01bc0030cea1fb40a18acf25f200dc00186750fe61f3ca4994691aae278c13f896c80b7010c0348acf0006198c59686750fda1fcc3e780e10286016c57a934f0fae270c2a8890680874f1c000c06900fa000430c862d011e000c6b38acf03022012000c00100fa01a402184bf0c5e057497c8265011f01f4034862f291a01f431787da808712fc317815902ba04e43f686630266139c26c88b926c202b401287a3269e166c0298a7f011d000603e862f02b2057409c87f70ec61fb433880690cc600040558133159e1af48c6897d0fae00943d180432126508c47740ab800201f431780690ce2057435e92f90d5a463434a897d0bf20992000c07d030a42c403480ab00fa0604317818505de00d40308069159e050c06c815d02721fb43d686710cc61af40f692f919ca1ab43eb88b9125a1e0c05e873510ae3fbc74780010e2902ae03e8181030a056403480030ce242c40558d650e223fec1c089cc8157057409c87ed0c5e050c3318181159e1f4c0ac9285060e37cc1ca80ab0fae1fdc3b180b30f4621cca11884881670564942862f0ce2187c42392850c6e21bc6b240ab8d36267c587898a80d3000c05580e100d202cc06492f91b9601ba064c0b3117201f426f8159250a107c6e68133019102ce03e818500d20384055807d01ce05642f094250fb603a405985d10fb6000c33a87eb20021fb43e987891ace3624469874b166903a6001875481cf01a407080ab00fa05646b48003100238d497c806f8fb6359a034c07d030a0384087810d279e15f42c08577015601bc34a80ff0006056401a810725f2359c60c814f0ce2019c08a82450412379c33780690fc2522a034c06901ce03b46c78db921620abc29a811f1929) (ReplayFast.packedGroup 6 0x83432f81ef0ca607e4030916d01de17242f2837b070208440a381d1006e24ac0888028806f0094027843d003a4d8c2448031143e00dc51990550a92024c3e04029804a013c21e805d27b21ae401880b50e820a0429f892b01220ad4433821700ea38543df86e1005101ee012804f0d720a04004812305750176012804f0d720a0415d80090246009402786b905020aec02e80f100f6015202ec28100123614282805d041a197c0fe808280bb0024282805d00f7009402780090a0a1ae400e9363006202d41408c09015a0ae40e881cb01420e1c1bd83810732087c061807f00f61bdc12b84f71e0a1c9c7b240a1804a02b402780090a0a1ae414082b903a2072c01880b5087a1d048b680a10c9e13dc30b892b1e0a28c2056c025009e00749b1836f1391013e018804e815300942f2928524a2203a040c597234e4e3a027d349051900269a48025015a002405487d524a2013c04089f9000a057c57140ad809e020400480430519013e0408009009e02ae9a48296809f009405486b701560734858839d015a02c42438d090aca0c9c027806d00e63d045ba8f428163009434686691a123d1c03781eb1e8640b47a040ad804a1adc24592aa8013009435b908709160022055c0a9015a054c05540ad804a02ac35b8c4f201a083432f86531ada1a3424583191e82276446540ab82823c32054c0250d6e02a42458c8e8153002400e9051051a007404e800920a20a5c83140a79a123a840bb8f0c813b00eca5f409597821bc40a140438cfe0092020cc9f0fc100e60bc90b10e2d00ae302800d804a1aa401586890ca21a44272800d09ba4d8c094866903da00ec4ad803520ee070c7324035804a4d8c0a0402b804a1aa4955803508aa00942729363012a1f6c020814109c6256c3c5804317ee00e401a84dd02521aa415485c9097e4464843915d24a20ab40a3802a812b00d422a865f087210dc1174043804a00d48ce86a900820aa419a84dd006a138c2138204806b009433e84e50082256c35482a90d4a11345e98539001a2aac01a820e808300ec0204035812a04f401a4041804a1aa4346865108aa009404e86ab0d521a34327804109ba138c02180e317a6099a04ec0250d5200ec33d4035804a4d8c0f680dc801b29840064031a0d20092006c6a9001a0094154860a801b0094834803108aa070c26e84e30f1600ec17d947b2512109c012814700a6137490e845526c604a425f86a505c6027401a8ead0cfa003443f88bd10b222fc06788c0813b00949b18129052e3fd4146904f265e22f2021c02512b61082018d44708aa114c26e8b9d0842009422980310d52010c12480250cd219f481682668087009434486690085026609991670076083200ac0150006412a049c6670859023e02a86ac806b065c3158c2b039e077499e8b7d006a184a00ac015193e419203fc07f1ec5022641688bf1d2a220a040c17b004901fe7b4849d1c8901ae2e4802500d619a4839807f0266109a03fc5c9004a01ac3349073085101f618686c080d72344035830b038501e6001805308a501de1a0889480e70d1444a406f86922252036c351112901ae2ea889480d30d3c44a406786ae2252031c35b1129018625c88b880bb12ec45c405b819a22e202cc0cb1171015e21d88b880ab136c45c405389ae22e2026c6951171012e9688228808f3c74720849d1e41010e08b8894806b030402c83db023500b6300933c8003000403c40258002235a00bce4b1f4612747c9400f989622e2001c4351171000607080010086003c51680010006003c5af8001005a003c3698a728003010c0168025000600042aa80170f7626241ca804b09ce02fc66c80930efa351c33a88b90fda1eb44c682b301ee02e42538c451659005e0268025008e13840008043030a1554313802d0ce2056401a814f01e609344c6801711222ce2026c001008600b43388cd9049a2632023c001004a19c4075867100860094000818502b203cc58d86750fda00b435e862719ca22e40c08acf0aaa011c93a806b1361011e021802d0006198c42b87d71616019c0c44043a78e011c0268a63008602c4016800f2736076c02a8a5a809b003c02380030ce217a402180b1004a000434983b90c52139c0ac901b066e01340f681551aca142420f8f3728423cec29b85231cca4fb403f83ff010101360588671183a015a023c001030a00b4025877d117233644c483950c4e1554231804302721fb43d6869303ee00d4981901d0406011c90a809d0172129c457404b805a00040c289890086009433880350096077c00b82d12162035c02687bb084e018a026c06126b203d42708126809700040c28989004a0eb42d1901c808701f40c08024805b000403e81990379009602180250c5e00b49e387db0099010e029802d0002009431385550c5e012c05d814f00864f1c01a81591b1a04e43fb87630fda1e640fb8699160e393c02d93310502086c23991b7249a22e417181f5019a224202dc25d0049014e01680250c5e012c9e381390fee1d8c0298b071c7605048514053805a009431793c712fa01360128035009602ec0a78159008636349b3404783aa22b2021c001005a00943138555008609145cf82928087010c02580250c5e00b4058880500dd010e0018025005a012c31781390fea1ef40588159066e1a6458380430c4a)))) (q (q (ReplayFast.packedGroup 6 0x45fc078805b00022052013c00b18de42c4238400b805a00c406880b308e2002c8558035004a01146f68e231b623c8c042802701ca01c406e8b70808b11c4855802d0016020407a80fd00aa12ac27b8f2102e63b7201ac03100ba00c405980d11dbe3af40e186f101c100b60188105005a00ac85880f918de1f6406881c307e100b6018802d01a202cc238402d8162000c0188ccd02121f8402c80b90086051c082807501e6038c01a8471184e060c0db80e1006e02dc05384c3005a2c9201bc003050e215442988350cce09ec8084035820a0a040ee8be5006200d4145801d09ee3be201ac0031156130c40a402b806201ec0594023820a00c40869251041d00660308600802b10840334011812a0a9c187400980123782006c8af000700ec001805f001a114a001c0110006194402780c48007024c006803b08a610e432d802b002211643fe82fb061a01e405f81330046000c34b918d18de39fc7f580150c66040c00c402b8076024c0068036800700c400185090056013c01d80cf1b7e02b2015c03b00be000c284804b0076000c05980d100be0034997802b265e003400880c5006a19440358450806b01147cf40038076000c06c80d30006036426e8049006a020c01540498006036404184dd007600de067845880570ddc22c40038022000c01d805f001a116422983770199000e001808309ba004401d8099010e035a001c0370166013c082802b0006033c026804900c5000e006810508a2000c90e80f701a900de01a804f006e012e90e8078806f004401d80cb009e00ac04c8a6f016603540288073009613dc85688fb1db900d600884dd01061512008c037011e00c40158011018201e490e80a1006a041a01bc03b0d52023c01b830d044a49da01bc6a9011e1162008c08f01ee1aa435080bd011e00dca19807d002207ec33084590182000c90e80a10076008c0618367041e03840f284f701bd01f601d80230d52023c22c947b00f900de01d81330d52030c05e86a7011e02bca1980370356114a01bc011029640ec97a401d80620074430402d803a00c401b401d807a007413d819f050e18dc2c6863503c602848d8829f0e5a057c3b087470f9a00b42c788cb11a6222462d93d91d7d00b60af8287043a11940d2401d909603ac2e7802d0c6e007431588d2803b057c14382130c6e16340d08edf039e00740598ec5049e036c0f38cef1bbe00848719175032e1b5c1ac86c5031503ae01688cb0c6e03ac37889e481d7493c0a9884a805b00b404b803a805b232c332854901d6043c0f880c321c621cc42582590216065c31584bf005a085407d410f8fca1d147e940eb850e19240af8fd30cb21d243e7846104a1033e03a800d08a6194403c80c1019e2f943cf400581d60012086c13d000902fe05f8004817b02f4002410984120012049c0930009023e0478004803b00c400e4105820a028c01d4107893e05b40b18e0c80db02ec7198321071901a627b855880cf041c033806900da3492033cd1f00ce3e62083cf7d1a360d747c14105804a01d2081c1d503ba43548e6861681ff025c7f1407f800a0814049838c80ef1aac07740739c0e05a2037c09b20f9018e037807300c601dc68e406f9a3e3e1c0378f9480e734840398f8880330064008807e8187030c00240c986e60dc406440f7801a0cd45c1843708a1022640d8287015500a60148088804b058401240f382120092078c11d004903be014830081db0aa401240eb85860092074c2230049021e043802481cf00a446a40e383d20092070c02902810376014812e81b300a44fa40d7805234b2069d1dd00490346014828c819f4ef401240cda6160092065ca59004903268238024818b1a2401240c38d060092060c6b7004902fe33e8024817b19e401240bb8cd2009205bc029154102ce0148296816300a409040ad805204a2055c029103d029e0148ab68147178c01240a1805207b204bc5e50049024e3438024812300a44d0408f8d0a0092041c48700490206014907680ff04c40e4407ba16231ba03ac029024d0186014809680bb0a2c4684053805200c410b829d109d014601280530006114417d8186809f0094244803b80760012026c00d205a0cc201ec029110d00de5078029804a092c00240099bda05f46534005804a41a40128037039e00f40279363003a076400281dd00a230841b78081004a00240148037007a10f400e93630912073c70c8113159e11b48228b56807b02ac01b401d803a010c14b4037806e00a4004803d013a34240268005039a3c34053817d24a23d2c2d884291e8601cc7a2404d804a027400e804d0052002403080a3085201740f68f451e8e0afc07d8681206900f60128029007a19a421e85e30d163d2c3538061000a0734786814102fa036c68440619e96056c0b7856521623a8201ec029001214147a48061051600f2030c4f1117d01760148009013a10a468480631e8900de004921d09ee00a47a481d9000a073c78b8009006e049c02781711a29013e0129363234a0af201bc02500523d2470c8a4b052e42c48284029804a0024140804f0d7210f415c803100ba4f642828029006e13dc0e882b51eba217201bc0250012013c35c82810a0a00a401880b50e8213dc4954029804a013402786b9003a4d8c01880b50e820a0415c82bb00f6036404780550c32) (q (ReplayFast.packedGroup 4 0x9408281cf0a0a01a429d808100aa03ba003c0bb041e1974003400b8de20282000c00b18de00041408c27001a00440c7885e8023002c63780010502309c006851d005a00ac32780050022070c013822b243a13dc01a4027804e31ba008c64f000a196c63786970aba156c9c49085028615ec008402b801631bc0008281184e003428e924d008600b4015822b17f6096c07e84ab09ee00d40e18d050176170c1b880ec806b3cf477b8e3100a63a12015c00b18de0004013c281184e003428e802d002242c42bd401180620222006c00318de0a046138137030649340a38043005a00c437887ff01c2004432780ff19f6009c8bf85830d5642c43d780fd0af6003471a89230156206433383c8804f000c02d80c7006e003471a89231a020242008c043249a02e46138697000a00440068923004e016c03784f70aaa1e241e24027808604dc0fc8697203a45fc61d8041200a015c13440018016009c00080bb0056154c0ee85be8057077401280bb005a00e42df855b005632d4040402b800622bc46188cb03e62282000c02703ba00040e188d100620a2c00e8efa8003000c01381dd0056002c0fc80430ffe075413893a10172000407483070b562b3c40a805a800331bc0a780430de200b43d7857b000220c45fd80948003000c05c86970b02) (ReplayFast.packedGroup 3 0x160018031000248e406880b3039a02949288025159e008c0048873000a03847048c3919f2398c6d180850202008403880e5013e42e437e901f0dca0fca002c003006248e406880b3039a029492880250176008c084871503a600bc0e2915102a618c407e8321084e005403f929b0a0a20c45f58d7a800300c4000800501a200646374005800600040058bf10142073c00390ab013a00fc85881cb03a201940738013041e071c84080c90ca62784046800500ee00a2003c001001600c40e780070386017476f4007800202840cf81cf020a001c0dc808b001a37b47118e73003e301407282c8801b000405080070372))) (q (ReplayFast.packedGroup 2 0x42c40e081a91095000e00081cd006248e405980d1014a00140198007000600c491c80d101660734052815317e2494409a802f2102009405d81090e2a074c01d850500124604213806d05b616d494d801b0136003c00b84f7008e05f4691400980620344418803d1d2a230a003c03300621ebc0f280a90075) (q (ReplayFast.packedGroup 1 0xf2002c1c3000a00ea001c00310c1001604b8000800700740af8287251a1acc408864718f1000601880b50062000491c81d301a202cc0e680032156) (ReplayFast.packedGroup 0 0x76000c05180008007234400280310006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35508 : (runProg 6 (evenMask 217) (s35508,get4 s35508 0) p35508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h63 h64 h74 h76 h84 h87 h90 h94 h107 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4037 u12 12) u56 56) u76 76) u120 120)
  have u5 := (R (R (R (R Z4039 u12 12) u56 56) u76 76) u120 120)
  have u43 := (R (R (R (R (R Z4873 u12 12) u56 56) u76 76) u107 107) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35508 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1276 121),Z5431,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1987 7),Z6360,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2738,Z7204,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4832 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1553,Z5588,Z1553,Z1553⟩,⟨Z2259,Z6685,Z2259,Z2259⟩,⟨Z3114,Z7483,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z710 7),Z4964,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R (R Z5729 u56 56) u120 120),Z1744,Z1744⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6834,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3420,Z7641,Z3420,Z3420⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z5224,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z1861,Z5984,Z1861,Z1861⟩,⟨Z2605,Z6928,Z2605,Z2605⟩,⟨Z3668,Z7773,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4739 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨(R (R Z2077 u103 103) u120 120),Z6440,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u62 Z2789 62),Z7262,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R (R Z4856 u12 12) u56 56) u76 76) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5614 u56 56) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),(R Z6733 u74 74),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3195 126),(R Z7522 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),Z4985,(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1763,Z5764,Z1763,Z1763⟩,⟨Z2485,Z6852,Z2485,Z2485⟩,⟨Z3475,Z7702,Z3475,Z3475⟩⟩,⟨⟨Z1077,(R (R Z5244 u56 56) u120 120),Z1077,Z1077⟩,⟨(R Z1894 u5 5),Z6048,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2640,Z6978,Z2640,Z2640⟩,⟨Z3716,Z7793,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R Z4776 u12 12) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1392,Z5514,Z1392,Z1392⟩,⟨Z2136,Z6509,Z2136,Z2136⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z7344,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4885 u12 12) u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1659,Z5655,Z1659,Z1659⟩,⟨(R u62 Z2351 62),Z6784,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3318,Z7584,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z854 65),Z5010,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1823,Z5819,Z1823,Z1823⟩,⟨Z2504,Z6874,Z2504,Z2504⟩,⟨Z3550,(R Z7733 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z1123 u94 94),Z5271,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1929,(R Z6168 u74 74),Z1929,Z1929⟩,⟨Z2662,(R Z7055 u74 74),Z2662,Z2662⟩,⟨Z3775,Z7824,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R (R Z4810 u12 12) u56 56) u76 76) u120 120),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1471 u61 61),Z5559,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u43 Z2200 43),Z6600,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7421,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z656,Z4926,Z656,Z656⟩,⟨Z1706,(R (R Z5695 u56 56) u120 120),Z1706,Z1706⟩,⟨(R u126 Z2390 126),(R Z6808 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3372,Z7604,Z3372,Z3372⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5038,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1845,(R (R Z5857 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u121 Z2550 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3616,(R Z7753 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z1182,Z5301,Z1182,Z1182⟩,⟨Z1961,Z6260,Z1961,Z1961⟩,⟨Z2695,(R Z7119 u74 74),Z2695,Z2695⟩,⟨Z3830,Z7851,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z1316 90),Z5436,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u7 Z1995 7),Z6380,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2751,Z7239,Z2751,Z2751⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4838 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u63 Z1566 63),(R (R Z5595 u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2282,Z6705,Z2282,Z2282⟩,⟨(R Z3118 u122 122),(R Z7491 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),Z4971,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1751,Z5734,Z1751,Z1751⟩,⟨Z2454,(R Z6839 u28 28),Z2454,Z2454⟩,⟨Z3427,Z7657,Z3427,Z3427⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5229,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1865,Z6000,Z1865,Z1865⟩,⟨(R Z2611 u122 122),Z6938,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3675,Z7778,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4744 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1374,(R (R Z5491 u56 56) u120 120),Z1374,Z1374⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6460,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z2806 126),Z7270,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u43 Z509 43),(R (R Z4862 u12 12) u76 76),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1639,(R (R Z5629 u56 56) u120 120),Z1639,Z1639⟩,⟨(R Z2321 u61 61),(R Z6744 u74 74),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3202 126),Z7537,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4991,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1788 u3 3),Z5769,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2489,Z6856,Z2489,Z2489⟩,⟨Z3509,Z7707,Z3509,Z3509⟩⟩,⟨⟨Z1088,Z5251,Z1088,Z1088⟩,⟨Z1903,Z6068,Z1903,Z1903⟩,⟨Z2645,(R Z6996 u28 28),Z2645,Z2645⟩,⟨Z3729,Z7799,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4780 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1427,(R (R Z5518 u56 56) u120 120),Z1427,Z1427⟩,⟨Z2159,Z6524,Z2159,Z2159⟩,⟨(R u57 Z2947 57),Z7367,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,(R (R Z4890 u12 12) u76 76),Z632,Z632⟩,⟨(R u1 Z1675 1),Z5666,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2360 62),Z6790,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,(R Z7589 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u20 Z877 20),Z5016,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1827,Z5826,Z1827,Z1827⟩,⟨(R u57 Z2509 57),Z6878,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3577,(R Z7738 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R Z1128 u94 94),Z5275,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1945,Z6188,Z1945,Z1945⟩,⟨Z2666,(R Z7064 u74 74),Z2666,Z2666⟩,⟨Z3783,Z7828,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4815 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1487,(R (R Z5563 u56 56) u120 120),Z1487,Z1487⟩,⟨(R (R u43 Z2212 43) u59 59),Z6620,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨(R u121 Z3046 121),(R Z7446 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z666,Z4931,Z666,Z666⟩,⟨Z1724,Z5703,Z1724,Z1724⟩,⟨Z2396,Z6813,Z2396,Z2396⟩,⟨Z3378,Z7614,Z3378,Z3378⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5045,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1849,(R (R Z5869 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2576,(R Z6895 u74 74),Z2576,Z2576⟩,⟨Z3633,(R Z7760 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z1206 u23 23) u56 56),(R (R Z5310 u56 56) u120 120),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z1966,Z6292,Z1966,Z1966⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7133 u28 28) u74 74),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5441,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2031,Z6408,Z2031,Z2031⟩,⟨Z2767,Z7246,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4843 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u87 Z1581 87),Z5602,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6715,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3123 u122 122),Z7500,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z725 7),Z4975,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R (R Z5740 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2463,(R Z6843 u28 28),Z2463,Z2463⟩,⟨Z3443,(R Z7690 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u87 Z1053 87),Z5233,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1869,Z6016,Z1869,Z1869⟩,⟨Z2620,Z6950,Z2620,Z2620⟩,⟨Z3691,Z7783,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4748 u12 12) u56 56) u76 76) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1379,Z5499,Z1379,Z1379⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6480,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u126 Z2818 126),Z7290,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R Z4866 u12 12) u76 76),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1650,Z5634,Z1650,Z1650⟩,⟨Z2334,Z6753,Z2334,Z2334⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7562,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4999 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5776 u56 56) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2495,Z6861,Z2495,Z2495⟩,⟨Z3519,Z7715,Z3519,Z3519⟩⟩,⟨⟨Z1103,Z5260,Z1103,Z1103⟩,⟨(R (R Z1920 u69 69) u103 103),Z6100,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨Z2649,Z7007,Z2649,Z2649⟩,⟨Z3738,Z7810,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4801 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1449,Z5534,Z1449,Z1449⟩,⟨(R Z2183 u122 122),(R Z6556 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2956 121),Z7398,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R (R Z4895 u12 12) u56 56) u76 76) u120 120),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),Z5670,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),(R Z6796 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u90 Z907 90),Z5029,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1831,Z5833,Z1831,Z1831⟩,⟨(R u57 Z2518 57),Z6883,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z7743 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5289 u56 56) u120 120),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z1952,Z6224,Z1952,Z1952⟩,⟨Z2674,(R Z7074 u74 74),Z2674,Z2674⟩,⟨Z3801,Z7834,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4822 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1498 u94 94),Z5572,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u43 Z2244 43),Z6644,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3071,Z7458,Z3071,Z3071⟩⟩,⟨⟨Z682,Z4935,Z682,Z682⟩,⟨Z1734,Z5711,Z1734,Z1734⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6817,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z3385,Z7625,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z976 20),Z5208,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1853,Z5942,Z1853,Z1853⟩,⟨Z2585,(R Z6899 u74 74),Z2585,Z2585⟩,⟨Z3642,(R Z7764 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u57 Z1248 57),Z5421,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1972,Z6308,Z1972,Z1972⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7156 u74 74),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4734 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5460,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R Z2054 u56 56),Z6420,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2772,(R Z7254 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4849 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z5609,Z1606,Z1606⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨(R u62 Z3191 62),Z7515,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z780 u12 12),Z4980,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1759,Z5748,Z1759,Z1759⟩,⟨(R Z2480 u64 64),(R Z6847 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3469,(R Z7695 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u87 Z1064 87),Z5240,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1879,(R Z6029 u74 74),Z1879,Z1879⟩,⟨(R Z2634 u59 59),Z6962,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3708,Z7789,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4771 u12 12) u76 76),Z141,Z141⟩,⟨Z1388,Z5509,Z1388,Z1388⟩,⟨(R u121 Z2119 121),Z6497,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2839 63),Z7299,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z599,(R (R (R (R Z4880 u12 12) u56 56) u76 76) u120 120),Z599,Z599⟩,⟨(R Z1654 u94 94),(R (R Z5647 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2344,(R Z6769 u28 28),Z2344,Z2344⟩,⟨(R u126 Z3303 126),Z7576,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5784,Z1819,Z1819⟩,⟨Z2500,Z6866,Z2500,Z2500⟩,⟨Z3525,Z7727,Z3525,Z3525⟩⟩,⟨⟨Z1114,(R (R Z5265 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1924,(R Z6124 u74 74),Z1924,Z1924⟩,⟨Z2658,Z7032,Z2658,Z2658⟩,⟨Z3759,Z7818,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z292,(R (R Z4806 u12 12) u76 76),Z292,Z292⟩,⟨Z1461,Z5543,Z1461,Z1461⟩,⟨(R (R Z2188 u74 74) u122 122),Z6580,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2960 121),Z7412,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨(R u65 Z1700 65),Z5689,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2382 126),Z6802,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,Z7598,Z3352,Z3352⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5033 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,(R (R Z5847 u56 56) u120 120),Z1835,Z1835⟩,⟨(R u121 Z2542 121),(R Z6887 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R Z7749 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),Z5294,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z1956,Z6244,Z1956,Z1956⟩,⟨(R u20 Z2681 20),(R Z7096 u74 74),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3821,Z7844,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4827 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1510 62),(R (R Z5578 u56 56) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u43 Z2250 43),Z6664,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3104,Z7470,Z3104,Z3104⟩⟩,⟨⟨(R Z702 u94 94),Z4956,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1739,Z5715,Z1739,Z1739⟩,⟨(R u63 Z2415 63),Z6830,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3412,Z7631,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z983 20),Z5215,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1857,Z5968,Z1857,Z1857⟩,⟨Z2596,Z6919,Z2596,Z2596⟩,⟨Z3651,(R Z7768 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),Z5426,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1976,Z6340,Z1976,Z1976⟩,⟨Z2729,(R Z7168 u74 74),Z2729,Z2729⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1277 121),Z5432,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u7 Z1990 7),(R Z6364 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2740 u61 61),Z7216,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z387,(R (R Z4833 u12 12) u76 76),Z387,Z387⟩,⟨Z1554,Z5590,Z1554,Z1554⟩,⟨(R Z2268 u12 12),Z6688,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3115,Z7484,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z713 7),Z4966,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z5730,Z1746,Z1746⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6835,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3422,(R Z7647 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z1023,Z5225,Z1023,Z1023⟩,⟨Z1862,Z5988,Z1862,Z1862⟩,⟨(R Z2607 u122 122),Z6932,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3670,Z7774,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4740 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1370,(R (R Z5485 u56 56) u120 120),Z1370,Z1370⟩,⟨(R (R Z2078 u72 72) u103 103),Z6444,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u62 Z2790 62),Z7263,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4857 u12 12) u76 76),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5625,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2318 u61 61),(R Z6735 u74 74),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3197 126),(R Z7529 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z4986,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1764,(R (R Z5765 u56 56) u120 120),Z1764,Z1764⟩,⟨Z2486,Z6853,Z2486,Z2486⟩,⟨Z3500,Z7703,Z3500,Z3500⟩⟩,⟨⟨Z1078,Z5247,Z1078,Z1078⟩,⟨(R Z1895 u5 5),Z6052,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2642,Z6983,Z2642,Z2642⟩,⟨Z3719,Z7794,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z4777 u12 12) u76 76),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1393,Z5515,Z1393,Z1393⟩,⟨Z2147,Z6512,Z2147,Z2147⟩,⟨(R u57 Z2936 57),(R Z7354 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z623 u5 5),(R (R (R (R Z4886 u12 12) u56 56) u76 76) u120 120),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u1 Z1663 1),Z5656,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2354 62),Z6786,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3319,Z7585,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z856 65),Z5013,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R (R Z5820 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2505,Z6875,Z2505,Z2505⟩,⟨Z3572,(R Z7734 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z1124 u94 94),Z5272,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,⟨Z2663,(R Z7059 u74 74),Z2663,Z2663⟩,⟨Z3776,Z7825,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4811 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1472 u61 61),Z5560,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u43 Z2202 43),Z6604,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7435,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z657,Z4927,Z657,Z657⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R u126 Z2391 126),Z6809,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3373,Z7607,Z3373,Z3373⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z5039 u56 56) u120 120),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1846,(R (R Z5860 u56 56) u120 120),Z1846,Z1846⟩,⟨(R u121 Z2551 121),(R Z6892 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3619,(R Z7754 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u20 Z1193 20),(R (R Z5304 u56 56) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1962,Z6268,Z1962,Z1962⟩,⟨Z2700,(R Z7124 u74 74),Z2700,Z2700⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5437,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u7 Z1996 7),Z6392,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,Z7241,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4839 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u63 Z1572 63),Z5598,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2285,Z6708,Z2285,Z2285⟩,⟨(R Z3119 u122 122),Z7494,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),Z4972,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,(R (R Z5735 u56 56) u120 120),Z1752,Z1752⟩,⟨Z2458,(R Z6840 u28 28),Z2458,Z2458⟩,⟨Z3428,Z7683,Z3428,Z3428⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5230,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1866,Z6004,Z1866,Z1866⟩,⟨(R Z2612 u122 122),Z6939,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3677,Z7779,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4745 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1375,Z5494,Z1375,Z1375⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨(R u126 Z2807 126),Z7276,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u43 Z512 43),(R (R Z4863 u12 12) u76 76),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1640,Z5630,Z1640,Z1640⟩,⟨Z2325,(R Z6746 u74 74),Z2325,Z2325⟩,⟨(R u126 Z3207 126),Z7538,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z811,Z4992,Z811,Z811⟩,⟨Z1794,Z5770,Z1794,Z1794⟩,⟨Z2490,Z6857,Z2490,Z2490⟩,⟨Z3512,Z7708,Z3512,Z3512⟩⟩,⟨⟨Z1098,Z5254,Z1098,Z1098⟩,⟨Z1905,Z6076,Z1905,Z1905⟩,⟨Z2646,(R Z6997 u28 28),Z2646,Z2646⟩,⟨Z3733,Z7801,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4781 u12 12) u56 56) u76 76) u120 120),Z247,Z247⟩,⟨(R u90 Z1433 90),Z5519,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2164,Z6528,Z2164,Z2164⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7368,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨Z635,(R (R (R (R Z4891 u12 12) u56 56) u76 76) u120 120),Z635,Z635⟩,⟨(R u1 Z1677 1),Z5667,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2362 62),Z6791,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,(R Z7590 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z895 90),Z5017,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1828,Z5828,Z1828,Z1828⟩,⟨(R u57 Z2512 57),Z6879,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3579,(R Z7739 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z5285,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z1949,Z6192,Z1949,Z1949⟩,⟨Z2668,(R Z7068 u74 74),Z2668,Z2668⟩,⟨Z3786,Z7830,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4819 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1495 u94 94),Z5566,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R u43 Z2215 43) u59 59),Z6632,(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨(R u121 Z3048 121),(R Z7448 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z667,Z4932,Z667,Z667⟩,⟨Z1726,(R (R Z5705 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,⟨Z3380,Z7616,Z3380,Z3380⟩⟩,⟨⟨(R u20 Z971 20),Z5047,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1850,Z5874,Z1850,Z1850⟩,⟨Z2581,(R Z6896 u74 74),Z2581,Z2581⟩,⟨Z3635,(R Z7761 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u87 Z1210 87),Z5418,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1968,Z6296,Z1968,Z1968⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7135 u28 28) u74 74),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,(R (R Z5451 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2041,(R Z6409 u28 28),Z2041,Z2041⟩,⟨Z2769,(R Z7248 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4844 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1584 87),Z5603,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6716,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7503,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z758,(R (R Z4976 u56 56) u120 120),Z758,Z758⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨Z2472,(R Z6844 u28 28),Z2472,Z2472⟩,⟨Z3445,(R Z7692 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z1054,Z5235,Z1054,Z1054⟩,⟨Z1870,Z6020,Z1870,Z1870⟩,⟨Z2623,Z6955,Z2623,Z2623⟩,⟨Z3694,Z7785,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4749 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,(R (R Z5500 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6484,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R Z2821 u120 120),Z7293,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4876 u12 12) u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1651,(R (R Z5635 u56 56) u120 120),Z1651,Z1651⟩,⟨Z2336,Z6760,Z2336,Z2336⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7566,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z830 1),Z5002,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5777,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2497,Z6862,Z2497,Z2497⟩,⟨Z3521,Z7716,Z3521,Z3521⟩⟩,⟨⟨Z1105,Z5261,Z1105,Z1105⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6108 u74 74),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨Z2651,Z7012,Z2651,Z2651⟩,⟨Z3739,Z7812,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4802 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1450,Z5535,Z1450,Z1450⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z6564 u28 28),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2957 121),Z7400,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R (R Z4898 u12 12) u56 56) u76 76) u120 120),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),Z6797,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z908 90),Z5030,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1832,(R (R Z5835 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u121 Z2535 121),(R Z6884 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z7744 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),Z5290,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z1953,Z6232,Z1953,Z1953⟩,⟨(R u20 Z2675 20),(R Z7075 u74 74),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3803,Z7837,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R (R Z4823 u12 12) u56 56) u76 76) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1499,(R (R Z5574 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u43 Z2245 43),Z6652,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z3092 u59 59) u64 64),Z7459,(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨Z693,Z4952,Z693,Z693⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u43 Z2408 43),Z6821,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3386,Z7627,Z3386,Z3386⟩⟩,⟨⟨(R u20 Z977 20),Z5209,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1854,Z5956,Z1854,Z1854⟩,⟨Z2586,(R Z6900 u74 74),Z2586,Z2586⟩,⟨Z3644,(R Z7765 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u57 Z1253 57),Z5423,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1973,Z6316,Z1973,Z1973⟩,⟨Z2719,(R Z7158 u74 74),Z2719,Z2719⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4736 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1364 u28 28) u59 59),(R (R Z5461 u56 56) u120 120),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R Z2055 u56 56),Z6424,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z2777 62),(R Z7255 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4852 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1609,Z5610,Z1609,Z1609⟩,⟨Z2304,Z6727,Z2304,Z2304⟩,⟨(R u62 Z3192 62),Z7516,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z782,Z4981,Z782,Z782⟩,⟨Z1760,(R (R Z5750 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2481,Z6848,Z2481,Z2481⟩,⟨Z3470,(R Z7696 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z1067,Z5241,Z1067,Z1067⟩,⟨Z1885,(R Z6032 u74 74),Z1885,Z1885⟩,⟨(R Z2635 u59 59),Z6967,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3710,Z7790,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4772 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1389,Z5510,Z1389,Z1389⟩,⟨(R u121 Z2126 121),Z6500,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z2842 63),Z7300,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z609,(R (R Z4881 u12 12) u76 76),Z609,Z609⟩,⟨(R Z1655 u94 94),Z5648,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2345,Z6780,Z2345,Z2345⟩,⟨(R u126 Z3306 126),(R Z7578 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z847 65),Z5007,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R (R Z5786 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2501,Z6867,Z2501,Z2501⟩,⟨Z3528,Z7728,Z3528,Z3528⟩⟩,⟨⟨Z1115,Z5266,Z1115,Z1115⟩,⟨Z1925,(R Z6128 u74 74),Z1925,Z1925⟩,⟨Z2659,(R Z7037 u74 74),Z2659,Z2659⟩,⟨Z3760,Z7820,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4807 u12 12) u76 76),Z293,Z293⟩,⟨Z1464,Z5545,Z1464,Z1464⟩,⟨(R u43 Z2194 43),Z6584,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4923,Z653,Z653⟩,⟨(R u65 Z1701 65),(R (R Z5690 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),Z6804,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩,⟨⟨Z917,Z5034,Z917,Z917⟩,⟨Z1836,Z5848,Z1836,Z1836⟩,⟨(R u121 Z2544 121),(R Z6888 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3611,(R Z7750 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5295 u56 56) u120 120),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z1957,Z6248,Z1957,Z1957⟩,⟨(R u20 Z2682 20),(R (R Z7097 u28 28) u74 74),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3823,Z7846,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z4828 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1515 62),(R (R Z5581 u56 56) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2253,Z6668,Z2253,Z2253⟩,⟨Z3105,Z7472,Z3105,Z3105⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4959,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1740,Z5725,Z1740,Z1740⟩,⟨(R u63 Z2417 63),Z6831,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3413,Z7632,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z5219 u56 56) u120 120),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1858,Z5972,Z1858,Z1858⟩,⟨Z2598,Z6923,Z2598,Z2598⟩,⟨Z3661,Z7769,Z3661,Z3661⟩⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z5427,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u7 Z1981 7),Z6348,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2731,Z7179,Z2731,Z2731⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1279 121),Z5433,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u7 Z1992 7),Z6368,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2741 u61 61),(R Z7217 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4834 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1557 63),Z5591,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2279,Z6696,Z2279,Z2279⟩,⟨Z3116,Z7486,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z714 7),Z4968,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,Z5732,Z1749,Z1749⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6836,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3424,(R Z7649 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z1032,Z5227,Z1032,Z1032⟩,⟨Z1863,(R Z5992 u28 28),Z1863,Z1863⟩,⟨(R Z2608 u122 122),Z6933,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3671,Z7775,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4741 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6448,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u62 Z2792 62),Z7264,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z4860 u12 12) u76 76),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1637,Z5626,Z1637,Z1637⟩,⟨(R Z2319 u61 61),(R Z6737 u74 74),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3198 126),Z7535,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z4987,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨Z2487,Z6854,Z2487,Z2487⟩,⟨Z3501,Z7704,Z3501,Z3501⟩⟩,⟨⟨Z1079,Z5248,Z1079,Z1079⟩,⟨(R Z1897 u5 5),Z6056,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2643,Z6988,Z2643,Z2643⟩,⟨Z3722,Z7796,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4778 u12 12) u76 76),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u90 Z1421 90),Z5516,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2151,Z6516,Z2151,Z2151⟩,⟨(R u57 Z2945 57),(R Z7357 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4887 u12 12) u76 76),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u1 Z1666 1),(R (R Z5660 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2356 62),Z6788,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3320,Z7586,Z3320,Z3320⟩⟩,⟨⟨Z859,Z5014,Z859,Z859⟩,⟨Z1825,Z5821,Z1825,Z1825⟩,⟨Z2506,Z6876,Z2506,Z2506⟩,⟨Z3574,(R Z7736 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z1126 u94 94),Z5273,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1937,Z6176,Z1937,Z1937⟩,⟨Z2664,(R Z7060 u74 74),Z2664,Z2664⟩,⟨Z3778,Z7826,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4813 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1473 u61 61),Z5561,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u43 Z2207 43),Z6608,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7442,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z663,Z4929,Z663,Z663⟩,⟨Z1713,(R (R Z5699 u56 56) u120 120),Z1713,Z1713⟩,⟨(R u126 Z2393 126),Z6810,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,Z7608,Z3375,Z3375⟩⟩,⟨⟨Z958,Z5040,Z958,Z958⟩,⟨Z1847,(R (R Z5863 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2556,(R Z6893 u74 74),Z2556,Z2556⟩,⟨Z3620,(R Z7756 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u20 Z1194 20),(R (R Z5307 u56 56) u120 120),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z1963,Z6272,Z1963,Z1963⟩,⟨Z2706,(R Z7126 u74 74),Z2706,Z2706⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3881,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5438,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u7 Z1997 7),Z6400,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2764,Z7244,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4841 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1574 u23 23),Z5600,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2289 u107 107),Z6712,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3120 u122 122),Z7497,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),Z4973,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,Z5736,Z1753,Z1753⟩,⟨Z2459,(R Z6841 u28 28),Z2459,Z2459⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5231,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1867,Z6008,Z1867,Z1867⟩,⟨Z2613,Z6942,Z2613,Z2613⟩,⟨Z3689,Z7780,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1376,(R (R Z5496 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6472,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z2815 126),Z7283,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z4864 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1642,Z5632,Z1642,Z1642⟩,⟨Z2330,Z6750,Z2330,Z2330⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7557,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4994,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5771 u56 56) u120 120),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2491,Z6858,Z2491,Z2491⟩,⟨Z3515,Z7713,Z3515,Z3515⟩⟩,⟨⟨Z1101,(R (R Z5255 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1914,Z6080,Z1914,Z1914⟩,⟨Z2647,(R Z6999 u28 28),Z2647,Z2647⟩,⟨Z3735,Z7804,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4782 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5529 u56 56) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2167,Z6532,Z2167,Z2167⟩,⟨(R u121 Z2954 121),Z7392,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z644,(R (R Z4892 u12 12) u76 76),Z644,Z644⟩,⟨(R u1 Z1678 1),Z5668,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2364 62),Z6793,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3328,(R Z7591 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z897,(R (R Z5018 u56 56) u120 120),Z897,Z897⟩,⟨Z1829,(R (R Z5829 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u57 Z2515 57),Z6880,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3589,(R Z7741 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z5287,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z1950,Z6200,Z1950,Z1950⟩,⟨Z2669,(R Z7069 u74 74),Z2669,Z2669⟩,⟨Z3787,Z7831,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R Z4820 u12 12) u76 76),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨(R Z1496 u94 94),Z5568,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2242,Z6636,Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z7456,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z669,Z4933,Z669,Z669⟩,⟨Z1729,Z5709,Z1729,Z1729⟩,⟨(R u43 Z2402 43),Z6815,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3382,Z7623,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5048 u56 56) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1851,Z5890,Z1851,Z1851⟩,⟨Z2582,(R Z6897 u74 74),Z2582,Z2582⟩,⟨Z3637,(R Z7762 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5419,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z1969,Z6300,Z1969,Z1969⟩,⟨(R Z2716 u84 84),(R Z7143 u74 74),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1353,Z5456,Z1353,Z1353⟩,⟨Z2052,(R Z6412 u28 28),Z2052,Z2052⟩,⟨Z2770,(R Z7249 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4846 u12 12) u56 56) u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1590 87),(R (R Z5605 u56 56) u120 120),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6718,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7508,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z774,Z4977,Z774,Z774⟩,⟨Z1757,(R (R Z5744 u56 56) u120 120),Z1757,Z1757⟩,⟨(R Z2475 u64 64),(R Z6845 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3446,(R Z7693 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z1056,Z5236,Z1056,Z1056⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨Z2625,Z6960,Z2625,Z2625⟩,⟨Z3696,Z7787,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4769 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,(R (R Z5503 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u121 Z2115 121),Z6489,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2825,Z7294,Z2825,Z2825⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R Z4877 u12 12) u76 76),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1652,(R (R Z5640 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2339,Z6762,Z2339,Z2339⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7568 u28 28),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z5004,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z5780 u56 56) u120 120),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2498,Z6864,Z2498,Z2498⟩,⟨Z3522,Z7723,Z3522,Z3522⟩⟩,⟨⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R Z1922 u69 69),(R Z6112 u74 74),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2655,Z7017,Z2655,Z2655⟩,⟨Z3756,Z7813,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z290,(R (R Z4803 u12 12) u76 76),Z290,Z290⟩,⟨Z1455,Z5536,Z1455,Z1455⟩,⟨(R (R Z2186 u74 74) u122 122),Z6572,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2958 121),Z7408,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4899 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u65 Z1695 65),Z5683,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),Z6799,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R Z7595 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z909,Z5031,Z909,Z909⟩,⟨Z1833,(R (R Z5840 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u121 Z2538 121),(R Z6885 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3596,(R Z7745 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z5292,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z1954,Z6236,Z1954,Z1954⟩,⟨(R u20 Z2676 20),(R Z7078 u74 74),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3806,Z7838,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4824 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1504 62),Z5575,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u43 Z2247 43),Z6656,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),Z7464,(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4953,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1736,Z5713,Z1736,Z1736⟩,⟨(R u63 Z2409 63),Z6825,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3388,Z7628,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z980 20),Z5211,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1855,(R Z5960 u74 74),Z1855,Z1855⟩,⟨Z2590,(R Z6907 u28 28),Z2590,Z2590⟩,⟨Z3645,(R Z7766 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u57 Z1254 57),Z5424,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1974,Z6324,Z1974,Z1974⟩,⟨Z2722,(R Z7163 u74 74),Z2722,Z2722⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4737 u12 12) u76 76),Z35,Z35⟩,⟨(R (R Z1366 u28 28) u59 59),Z5469,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R Z2056 u56 56),Z6428,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 Z2780 62),Z7258,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4853 u12 12) u76 76),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1614,Z5611,Z1614,Z1614⟩,⟨Z2310,Z6729,Z2310,Z2310⟩,⟨(R u62 Z3193 62),Z7518,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z783 u12 12),Z4983,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1761,Z5761,Z1761,Z1761⟩,⟨Z2482,Z6849,Z2482,Z2482⟩,⟨Z3471,Z7699,Z3471,Z3471⟩⟩,⟨⟨(R Z1074 u69 69),Z5242,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1888,Z6040,Z1888,Z1888⟩,⟨(R Z2637 u59 59),Z6969,(R Z2637 u59 59),(R Z2637 u59 59)⟩,⟨Z3712,Z7791,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4773 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1390,Z5511,Z1390,Z1390⟩,⟨(R u121 Z2128 121),Z6504,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2848 u23 23) u56 56),Z7303,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨Z615,(R (R Z4883 u12 12) u76 76),Z615,Z615⟩,⟨(R Z1656 u94 94),(R (R Z5650 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2346,Z6782,Z2346,Z2346⟩,⟨(R (R Z3315 u120 120) u127 127),Z7579,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z851 65),Z5008,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,Z5817,Z1821,Z1821⟩,⟨Z2502,Z6868,Z2502,Z2502⟩,⟨Z3531,Z7730,Z3531,Z3531⟩⟩,⟨⟨Z1118,Z5269,Z1118,Z1118⟩,⟨Z1927,(R Z6136 u74 74),Z1927,Z1927⟩,⟨Z2660,(R Z7038 u74 74),Z2660,Z2660⟩,⟨Z3762,Z7822,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4808 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1469 u61 61),(R (R Z5548 u56 56) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u43 Z2196 43),Z6592,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u121 Z2962 121),Z7414,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4924,Z654,Z654⟩,⟨(R u65 Z1703 65),Z5691,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z6805,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,Z7602,Z3355,Z3355⟩⟩,⟨⟨(R u20 Z919 20),Z5036,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1837,(R (R Z5850 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u121 Z2547 121),(R Z6889 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7751 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),Z5299,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z1959,Z6252,Z1959,Z1959⟩,⟨(R u20 Z2686 20),(R Z7103 u74 74),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3824,Z7848,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4830 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1516 62),(R (R Z5584 u56 56) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2254,Z6672,Z2254,Z2254⟩,⟨Z3106,Z7479,Z3106,Z3106⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4960,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1741,Z5726,Z1741,Z1741⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6832,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z3415,Z7634,Z3415,Z3415⟩⟩,⟨⟨(R u20 Z989 20),Z5222,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1859,Z5976,Z1859,Z1859⟩,⟨Z2599,Z6924,Z2599,Z2599⟩,⟨Z3663,Z7771,Z3663,Z3663⟩⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5428 u56 56) u120 120),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u7 Z1984 7),Z6352,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2732,Z7185,Z2732,Z2732⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1280 121),Z5435,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u7 Z1993 7),Z6372,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2744 u61 61),Z7225,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4835 u12 12) u56 56) u76 76) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1560 63),Z5594,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2280,Z6704,Z2280,Z2280⟩,⟨Z3117,Z7490,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z716 7),Z4969,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,Z5733,Z1750,Z1750⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6837,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3425,Z7656,Z3425,Z3425⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5228,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z1864,Z5996,Z1864,Z1864⟩,⟨(R Z2610 u122 122),Z6937,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3672,Z7777,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4743 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1373,Z5488,Z1373,Z1373⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6452,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 Z2803 126),Z7268,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z493,(R (R Z4861 u12 12) u76 76),Z493,Z493⟩,⟨Z1638,Z5628,Z1638,Z1638⟩,⟨(R Z2320 u61 61),(R Z6739 u74 74),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3201 126),Z7536,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R (R Z4988 u56 56) u120 120),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨(R u43 Z1773 43),Z5768,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2488,Z6855,Z2488,Z2488⟩,⟨Z3505,Z7705,Z3505,Z3505⟩⟩,⟨⟨Z1082,Z5250,Z1082,Z1082⟩,⟨Z1902,Z6060,Z1902,Z1902⟩,⟨Z2644,Z6990,Z2644,Z2644⟩,⟨Z3727,Z7798,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z4779 u12 12) u76 76),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u90 Z1424 90),Z5517,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2157,Z6520,Z2157,Z2157⟩,⟨(R u57 Z2946 57),(R Z7358 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,(R (R Z4889 u12 12) u76 76),Z631,Z631⟩,⟨(R u1 Z1672 1),Z5665,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2358 62),Z6789,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3321,(R Z7588 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z864,Z5015,Z864,Z864⟩,⟨Z1826,(R (R Z5825 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2507,Z6877,Z2507,Z2507⟩,⟨Z3575,(R Z7737 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z1127 u94 94),(R (R Z5274 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1942,Z6184,Z1942,Z1942⟩,⟨Z2665,(R Z7061 u74 74),Z2665,Z2665⟩,⟨Z3782,Z7827,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4814 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1485,Z5562,Z1485,Z1485⟩,⟨(R (R u43 Z2210 43) u59 59),Z6616,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7445 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z664,Z4930,Z664,Z664⟩,⟨Z1723,(R (R Z5702 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u126 Z2394 126),Z6811,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3376,Z7609,Z3376,Z3376⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5044 u56 56) u120 120),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1848,(R (R Z5866 u56 56) u120 120),Z1848,Z1848⟩,⟨Z2560,(R Z6894 u74 74),Z2560,Z2560⟩,⟨Z3632,(R Z7759 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z1199 20),Z5308,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1965,Z6284,Z1965,Z1965⟩,⟨(R Z2713 u120 120),(R (R Z7132 u28 28) u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5440 u56 56) u120 120),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2030,Z6404,Z2030,Z2030⟩,⟨Z2766,Z7245,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4842 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1580,Z5601,Z1580,Z1580⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6713 u74 74),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3121 u122 122),Z7499,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),Z4974,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,Z5739,Z1754,Z1754⟩,⟨Z2461,(R Z6842 u28 28),Z2461,Z2461⟩,⟨Z3441,(R Z7689 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u87 Z1051 87),(R (R Z5232 u56 56) u120 120),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1868,Z6012,Z1868,Z1868⟩,⟨Z2619,Z6944,Z2619,Z2619⟩,⟨Z3690,Z7781,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4747 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1377,Z5497,Z1377,Z1377⟩,⟨(R u57 Z2089 57),Z6476,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),Z7288,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R (R Z4865 u12 12) u56 56) u76 76) u120 120),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1649,Z5633,Z1649,Z1649⟩,⟨Z2332,Z6751,Z2332,Z2332⟩,⟨(R u63 Z3231 63),Z7559,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z823 1),Z4995,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5772,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2493,Z6859,Z2493,Z2493⟩,⟨Z3517,Z7714,Z3517,Z3517⟩⟩,⟨⟨Z1102,Z5258,Z1102,Z1102⟩,⟨(R (R Z1919 u69 69) u103 103),Z6092,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2648,Z7006,Z2648,Z2648⟩,⟨Z3737,Z7808,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4800 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1447,Z5532,Z1447,Z1447⟩,⟨Z2173,(R Z6536 u28 28),Z2173,Z2173⟩,⟨(R u121 Z2955 121),Z7393,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4894 u12 12) u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),(R (R Z5669 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2365 62),Z6795,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3333,(R Z7592 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u90 Z899 90),Z5019,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1830,(R (R Z5832 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u57 Z2516 57),Z6881,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3591,(R Z7742 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z5288,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z1951,Z6212,Z1951,Z1951⟩,⟨(R u20 Z2670 20),(R Z7073 u74 74),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3789,Z7832,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4821 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1497 u94 94),(R (R Z5569 u56 56) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u43 Z2243 43),Z6640,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7457,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z680,(R (R Z4934 u56 56) u120 120),Z680,Z680⟩,⟨Z1732,Z5710,Z1732,Z1732⟩,⟨(R u63 Z2404 63),Z6816,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3384,Z7624,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z5051 u56 56) u120 120),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1852,Z5918,Z1852,Z1852⟩,⟨Z2584,(R Z6898 u74 74),Z2584,Z2584⟩,⟨Z3641,(R Z7763 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z1235,Z5420,Z1235,Z1235⟩,⟨Z1971,Z6304,Z1971,Z1971⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7144 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,Z5457,Z1358,Z1358⟩,⟨(R Z2053 u56 56),Z6416,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2771,(R Z7252 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4847 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5606,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2294 u76 76),Z6720,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7513,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4979,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1758,(R (R Z5747 u56 56) u120 120),Z1758,Z1758⟩,⟨(R Z2477 u64 64),(R Z6846 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3447,(R Z7694 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z1058,Z5237,Z1058,Z1058⟩,⟨Z1874,Z6028,Z1874,Z1874⟩,⟨Z2632,(R Z6961 u28 28),Z2632,Z2632⟩,⟨Z3707,Z7788,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4770 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1387,(R (R Z5506 u56 56) u120 120),Z1387,Z1387⟩,⟨(R u121 Z2117 121),Z6492,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2836 63),Z7298,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z4879 u12 12) u76 76),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R Z1653 u94 94),(R (R Z5644 u56 56) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2342,Z6764,Z2342,Z2342⟩,⟨(R u126 Z3302 126),Z7569,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z843 65),Z5005,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R Z5783 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2499,Z6865,Z2499,Z2499⟩,⟨Z3524,Z7725,Z3524,Z3524⟩⟩,⟨⟨Z1109,Z5264,Z1109,Z1109⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6120 u74 74),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2656,Z7031,Z2656,Z2656⟩,⟨Z3758,Z7815,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z291,(R (R Z4805 u12 12) u76 76),Z291,Z291⟩,⟨Z1459,(R (R Z5539 u56 56) u120 120),Z1459,Z1459⟩,⟨(R (R Z2187 u74 74) u122 122),Z6576,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2959 121),Z7409,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R (R Z4901 u12 12) u56 56) u76 76) u120 120),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5684 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),Z6800,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u90 Z910 90),Z5032,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1834,(R (R Z5844 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u121 Z2541 121),(R Z6886 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,(R Z7746 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z5293,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z1955,Z6240,Z1955,Z1955⟩,⟨Z2680,(R Z7080 u74 74),Z2680,Z2680⟩,⟨Z3818,Z7843,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4826 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1509 62),Z5577,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u43 Z2248 43),Z6661,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),Z7469,(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4955,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1738,(R (R Z5714 u56 56) u120 120),Z1738,Z1738⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6829 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z3390,Z7630,Z3390,Z3390⟩⟩,⟨⟨(R u20 Z982 20),Z5212,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1856,Z5964,Z1856,Z1856⟩,⟨Z2593,Z6918,Z2593,Z2593⟩,⟨Z3649,(R Z7767 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5425,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z1975,Z6328,Z1975,Z1975⟩,⟨Z2723,(R Z7165 u74 74),Z2723,Z2723⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4738 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,(R (R Z5470 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2067,Z6432,Z2067,Z2067⟩,⟨(R u62 Z2781 62),Z7261,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4855 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5613,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2313,(R Z6732 u74 74),Z2313,Z2313⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7520,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z800,Z4984,Z800,Z800⟩,⟨Z1762,Z5762,Z1762,Z1762⟩,⟨Z2484,Z6851,Z2484,Z2484⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩,⟨⟨Z1076,Z5243,Z1076,Z1076⟩,⟨(R Z1893 u5 5),Z6044,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R Z2638 u59 59),Z6973,(R Z2638 u59 59),(R Z2638 u59 59)⟩,⟨Z3713,Z7792,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4774 u12 12) u76 76),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1391,Z5513,Z1391,Z1391⟩,⟨(R Z2131 u107 107),Z6508,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u87 Z2864 87),(R Z7322 u28 28),(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4884 u12 12) u76 76),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1658 u94 94),Z5653,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2348,(R Z6783 u28 28),Z2348,Z2348⟩,⟨Z3317,Z7581,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5009 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,Z5818,Z1822,Z1822⟩,⟨Z2503,Z6870,Z2503,Z2503⟩,⟨Z3534,Z7732,Z3534,Z3534⟩⟩,⟨⟨Z1121,Z5270,Z1121,Z1121⟩,⟨Z1928,(R Z6148 u74 74),Z1928,Z1928⟩,⟨Z2661,(R Z7054 u74 74),Z2661,Z2661⟩,⟨Z3763,Z7823,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4809 u12 12) u76 76),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1470 u61 61),Z5549,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u43 Z2198 43),Z6596,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u121 Z2963 121),Z7420,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z655,Z4925,Z655,Z655⟩,⟨(R u65 Z1704 65),Z5693,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),Z6807,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3359,Z7603,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z926 20),Z5037,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1838,(R (R Z5854 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u121 Z2548 121),(R Z6890 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7752 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u87 Z1177 87),(R (R Z5300 u56 56) u120 120),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1960,(R Z6256 u28 28),Z1960,Z1960⟩,⟨Z2694,(R Z7105 u74 74),Z2694,Z2694⟩,⟨Z3825,Z7849,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4831 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1520 62),Z5587,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2256,Z6680,Z2256,Z2256⟩,⟨Z3107,Z7481,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4963 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z5728,Z1743,Z1743⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6833,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3417,Z7639,Z3417,Z3417⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),Z5223,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1860,Z5980,Z1860,Z1860⟩,⟨Z2602,Z6925,Z2602,Z2602⟩,⟨Z3665,Z7772,Z3665,Z3665⟩⟩,⟨⟨(R u121 Z1274 121),Z5429,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1986 7),Z6356,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2735,Z7202,Z2735,Z2735⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35508 ok35508)
