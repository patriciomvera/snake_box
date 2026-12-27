import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36366 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 130853024284710) (lf 90117)) (node (lf 15235063971) (lf 6862963500321660567580) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 9371864823832450269238) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681093) (lf 137998641905684) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 106507) (lf 864790093561856052) (lf 1071984269159366744) (lf 106507)) (node (lf 3288670245) (lf 85769960898588) (lf 3288670245) (lf 3288670245)) (node (lf 58829979639883) (lf 8412724206189379584058) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1130514568553513002) (lf 1974385) (lf 1974385))) (node (node (lf 14026940553) (lf 105564391079976) (lf 14026940553) (lf 14026940553)) (node (lf 4228243499) (lf 9371765739143089799212) (lf 4228243499) (lf 4228243499)) (node (lf 1080978823360118928) (lf 963882476483821644) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1148555360443678942) (lf 1071946880394756104) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6862900449933387776138) (lf 12885737536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1499191) (lf 8265060178308352278580) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 8053932122) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178801) (lf 8560172032700990390284) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138823) (lf 11543863340) (lf 8560262121186212380714) (lf 1138823)) (node (lf 95119098552483) (lf 819740900933943324) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 100062672404534) (lf 117111747289283) (lf 117111747289283)) (node (lf 1908841) (lf 1130525562327777302) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 864793387331960839) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447385737) (lf 819747497198403624) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 918839884214009920) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919390896) (lf 138002265882686) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491191848) (lf 918828888023990316) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1098997070630109332) (lf 1080976068271980620) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3227913) (lf 8560172030501967134728) (lf 3227913) (lf 3227913))) (node (node (lf 87971467575444) (lf 125358553464916) (lf 87971467575444) (lf 87971467575444)) (node (lf 8120623157) (lf 9371909858729212428340) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701911) (lf 131948912394342) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162431) (lf 1071975468502810644) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409392645) (lf 1138778) (lf 130855037599806) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 9371810766343270563868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 1080963973644107830) (lf 56630687948871) (lf 56630687948871)) (node (lf 8121098345) (lf 1130493677161185312) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187975) (lf 116557561413716) (lf 1187975) (lf 1187975)) (node (lf 102816082649251) (lf 8855355982071061905448) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 963875881427320896) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 1130517869235929162) (lf 2056403) (lf 2056403))) (node (node (lf 810733704834072708) (lf 12080431156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106114751733905) (lf 1144008871808548908) (lf 106114751733905) (lf 106114751733905)) (node (lf 135804250415303) (lf 1008922871609426004) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 10805829783) (lf 835674) (lf 10805829783) (lf 10805829783)) (node (lf 1414164371814629402) (lf 98964100399156) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144036915261587614) (lf 137997836599304) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3277151) (lf 7674737329858134196246) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1008892087766876188) (lf 7969930296323065118788) (lf 188423)) (node (lf 6715398561535624495238) (lf 9371900838335818137628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973270537) (lf 918836586618650682) (lf 5973270537) (lf 5973270537)) (node (lf 1630361895557480490) (lf 1130517866685792292) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 100066027552796) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577771) (lf 1144006672785539112) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965263) (lf 1080969471202213952) (lf 7583965263) (lf 7583965263)) (node (lf 8523800631) (lf 7305541231908302716936) (lf 8523800631) (lf 8523800631))) (node (node (lf 963857191810515078) (lf 12214796342) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12550840499) (lf 8855256909476329340980) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 1026938370838528086) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195173) (lf 6272613637970259607564) (lf 3195173) (lf 3195173))) (node (node (lf 106113677893777) (lf 868454) (lf 106113677893777) (lf 106113677893777)) (node (lf 96114251522628260181950494) (lf 7822284278442500816950) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709555343520) (lf 1130496974353940492) (lf 123709555343520) (lf 123709555343520)) (node (lf 3457387) (lf 972865486348337184) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 7674737338654227218470) (lf 155659)) (node (lf 12013887651) (lf 774704905868115996) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 8412670160794827784246) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 138004682407956) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155211) (lf 1008905281906409524) (lf 1155211) (lf 1155211)) (node (lf 7046766629) (lf 774711501729923112) (lf 7046766629) (lf 7046766629)) (node (lf 113813212455107) (lf 9371972912422530613306) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317723467824) (lf 1130531061228175402) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7674638256168252833928) (lf 11275026472) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 837764095804915756) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 112157300310092) (lf 5839167571) (lf 5839167571)) (node (lf 3187075) (lf 7674593206973476683784) (lf 3187075) (lf 3187075))) (node (node (lf 837756402512576650) (lf 139650862661696) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3691307031) (lf 7896161325630509187124) (lf 3691307031) (lf 3691307031)) (node (lf 745549) (lf 1026943867457142880) (lf 745549) (lf 745549)) (node (lf 3309873) (lf 8560262104693537964044) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 12214919222) (lf 7969876242132420296752) (lf 1204363)) (node (lf 125905692565667) (lf 7527109337371195686940) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 8412724203990356328502) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498665) (lf 1130494776270176282) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7526974222789667537028) (lf 1008908577555300359) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1044928033423917192) (lf 7527136365566029725736) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 954868680159297600) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 138004279394366) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 11543593004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 954857685043019820) (lf 97318524526761) (lf 97318524526761)) (node (lf 1761367) (lf 963886874530332756) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 8560181037701221892104) (lf 3195149) (lf 3195149))) (node (node (lf 1302559) (lf 14228062292) (lf 1302559) (lf 1302559)) (node (lf 4362510377) (lf 98963160776756) (lf 4362510377) (lf 4362510377)) (node (lf 123710025162959) (lf 131949449314410) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 7453232285785140805654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 130855171833918) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8265060165114212745244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113263053914246) (lf 7527136375461634375738) (lf 113263053914246) (lf 113263053914246)) (node (lf 132506789388457) (lf 137999447212064) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1302667) (lf 123154631229530) (lf 1302667) (lf 1302667)) (node (lf 837764100167843978) (lf 954855488033030184) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 105559962107968) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 1130522267685158992) (lf 1728691) (lf 1728691))) (node (node (lf 954862087519248516) (lf 139650057355316) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7084346957107568115856) (lf 1026915281094344748) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 135804653068487) (lf 1026937270387376212) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277079) (lf 7305577262904345001996) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 17046683738) (lf 14966579351) (lf 14966579351)) (node (lf 137451504287898) (lf 1144013269855305780) (lf 137451504287898) (lf 137451504287898)) (node (lf 53332690018385) (lf 1130517864806744072) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375461) (lf 8560262110191096102934) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1237127) (lf 85771236081692) (lf 7969930297422576746566) (lf 1237127)) (node (lf 819750800901554310) (lf 1026906483659063324) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436383241) (lf 954865383637680186) (lf 5436383241) (lf 5436383241)) (node (lf 15906676941) (lf 1130496976098770982) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 7896017206044386557996) (lf 130304007577741) (lf 130304007577741)) (node (lf 7584096337) (lf 105561170198592) (lf 7584096337) (lf 7584096337)) (node (lf 16577650871) (lf 7305586267904576503816) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (node (lf 12282388643) (lf 7527136372163099492404) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 1144031961552978006) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 7969732107153134878732) (lf 3211559) (lf 3211559))) (node (node (lf 864779649745649808) (lf 983146) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 8412580088802280210486) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 1130514566540247052) (lf 7181492323) (lf 7181492323)) (node (lf 3408241) (lf 6494001601647080685604) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 7969786166841337839658) (lf 548883)) (node (lf 29140078338083) (lf 8264952078723155656732) (lf 29140078338083) (lf 29140078338083)) (node (lf 8338874188302428700867) (lf 9371900852629469298742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1130494776001740822) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 864791188308672519) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 7822230227550390878248) (lf 97318121824421) (lf 97318121824421)) (node (lf 112163810721930) (lf 102262635315258) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192074417) (lf 1130512369932877872) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812127763) (lf 11275157544) (lf 1812127763) (lf 1812127763)) (node (lf 1071953480082866342) (lf 7896071249239915102252) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14295916691) (lf 1008918473562914892) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 8560081958509419560968) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 123158993305676) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617260679318) (lf 954862083894837300) (lf 100617260679318) (lf 100617260679318)) (node (lf 794653) (lf 123153356243040) (lf 794653) (lf 794653)) (node (lf 3522869) (lf 7453205263087864905748) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 12886007872) (lf 8191327243009885143088) (lf 1597587)) (node (lf 125905692598437) (lf 837755300651417628) (lf 125905692598437) (lf 125905692598437)) (node (lf 954875284410613892) (lf 9371954895824997842998) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500754985) (lf 1130511268944838682) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253969) (lf 105562176700480) (lf 253969) (lf 253969)) (node (lf 32438747504683) (lf 864783494277496872) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062963875027697860) (lf 954868681233039424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007267) (lf 1130522266879852612) (lf 2007267) (lf 2007267))) (node (node (lf 10182981059645083369476) (lf 102266661453876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030849705) (lf 954857687056285740) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106488855) (lf 1008922871206723668) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 8191327221019652587528) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (node (lf 1405158271735988264) (lf 8412724202890844700724) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 140202833862815) (lf 1130484879457419272) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293511) (lf 909809593067487254) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 1138794) (lf 999917870841004094) (lf 13221568645)) (node (lf 56628540153895) (lf 918820093944234012) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436399685) (lf 8412580091001303466042) (lf 5436399685) (lf 5436399685)) (node (lf 15638233256) (lf 1130525562998865952) (lf 15638233256) (lf 15638233256))) (node (node (lf 1433735) (lf 9329115226) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 8855446054063609479208) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1144019866924826688) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 1130525566756962392) (lf 2007221) (lf 2007221))) (node (node (lf 10256777044238822162438) (lf 116560447045686) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8855301943827497287824) (lf 1080958476085968940) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9076798002144061571222) (lf 116556286443604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 8191020978444014092300) (lf 3277083) (lf 3277083))) (node (node (lf 10625612834976808796176) (lf 131956428636256) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956091) (lf 7896044233139708969014) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025179345) (lf 138004682309640) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539301) (lf 999883785980330010) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2751602697) (lf 1080956278874701864) (lf 1071975471858253894) (lf 2751602697)) (node (lf 22542605918217) (lf 85769960767516) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159889) (lf 9371909862027747311674) (lf 7047159889) (lf 7047159889)) (node (lf 140203907735759) (lf 1130514568285077542) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436219409) (lf 10469818396) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907596) (lf 6863008545114027376684) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178595533) (lf 1144019866925072448) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056379) (lf 8559982879317617229832) (lf 2056379) (lf 2056379))) (node (node (lf 50031738724379) (lf 12483231802) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 123159866687700) (lf 123153356161114) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162411) (lf 7231889365801174908940) (lf 3162411) (lf 3162411))) (node (node (lf 1008911880453062800) (lf 17046683768) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1581216) (lf 864791192066850870) (lf 1581216) (lf 1581216)) (node (lf 1876069) (lf 138004682342412) (lf 1876069) (lf 1876069)) (node (lf 3539313) (lf 7969786163542802956324) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138821) (lf 10470088732) (lf 8560181056392919564330) (lf 1138821)) (node (lf 29140078338053) (lf 7822239228152575868956) (lf 29140078338053) (lf 29140078338053)) (node (lf 6778626117) (lf 8855401025763917086774) (lf 6778626117) (lf 6778626117)) (node (lf 13208400238713586335814) (lf 1130512368188047382) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 81000833945388945089052676) (lf 918834388870463542) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289447) (lf 9371756729744811786280) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436448843) (lf 7822338327135587500096) (lf 5436448843) (lf 5436448843)) (node (lf 132507057660081) (lf 1130525564072607792) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094675) (lf 98967589650476) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 8855301941074556616748) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704818709) (lf 9371954907919625748556) (lf 5704818709) (lf 5704818709)) (node (lf 3482023) (lf 7305793433487435923464) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 139651667968076) (lf 88521223397517) (lf 88521223397517)) (node (lf 135252212498582) (lf 9371900851529957670964) (lf 135252212498582) (lf 135252212498582)) (node (lf 12839366270349736509468) (lf 1144039658134224996) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3359035) (lf 7969876226739257507860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 14228217940) (lf 909834881834975294) (lf 872488965)) (node (lf 99517413499013) (lf 864776896402423836) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839556) (lf 9371972910223507357750) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454227497) (lf 1130522264061280282) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647199) (lf 1144019866924613643) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 7822338313941447966760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 8265105220901695832128) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023651) (lf 1130517868967493702) (lf 2023651) (lf 2023651))) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833321) (lf 1008900880974168108) (lf 132503030833321) (lf 132503030833321)) (node (lf 119311441748167) (lf 1080980466318393428) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 14362280022) (lf 4228112407) (lf 4228112407)) (node (lf 1531963) (lf 1008905280631341108) (lf 1531963) (lf 1531963)) (node (lf 1008928926440472734) (lf 1130493675550572552) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359063) (lf 7305793441184017317910) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074183301) (lf 1138808) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 8265096193911231774748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973352519) (lf 864793391090106426) (lf 5973352519) (lf 5973352519)) (node (lf 199018786078794) (lf 1130496975964553252) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 1695919) (lf 139647305891960) (lf 1695919) (lf 1695919)) (node (lf 1351104630041640972) (lf 1026913082071089192) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1026926275271098432) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 138004683014238) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171532435) (lf 125356540198966) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 7822239241346715402292) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 117655797973078) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7453160222693544607756) (lf 3244321) (lf 3244321))) (node (node (lf 10625756967207516225552) (lf 15301689444) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216705567) (lf 837769593363054646) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958062288) (lf 1130488178260787212) (lf 123709958062288) (lf 123709958062288)) (node (lf 3457383) (lf 8191327230915257237530) (lf 3457383) (lf 3457383)))) (node (node (node (lf 756683911430455428) (lf 918828891312324652) (lf 8560262142076933308496) (lf 756683911430455428)) (node (lf 57727649128487) (lf 1008892086491807772) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593296452) (lf 102261695660090) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 131957436039342) (lf 1130500274902138922) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879456909) (lf 94569274638376) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 819749696221659180) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 954875278034370636) (lf 132505178579089) (lf 132505178579089)) (node (lf 210015244697694) (lf 7231862342004387381256) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 85232590957989897410068490) (lf 117660629778496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134152566751396) (lf 864790092555223092) (lf 134152566751396) (lf 134152566751396)) (node (lf 6376087635) (lf 7114375258) (lf 6376087635) (lf 6376087635)) (node (lf 3309867) (lf 7969786150348663422988) (lf 3309867) (lf 3309867))) (node (node (lf 3422904355) (lf 8264898035527627112476) (lf 3422904355) (lf 3422904355)) (node (lf 5033730115) (lf 918834385582129206) (lf 5033730115) (lf 5033730115)) (node (lf 13134550210374361710628) (lf 1130493676355878932) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3252619) (lf 8560081975002093977638) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 7305793449980110340134) (lf 155653)) (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 7896161326730020814902) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1130512368053829652) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 918833289358835764) (lf 1071984269562019934) (lf 221195)) (node (lf 26940786647049) (lf 1080949680529866780) (lf 26940786647049) (lf 26940786647049)) (node (lf 58829979607107) (lf 1008908578226700346) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454063665) (lf 1130517867088445482) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879587985) (lf 112161460944936) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 7084387488397454164012) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 1008918473160212556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140204511772910) (lf 6494001586253917896712) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 711654513434574986) (lf 12885770304) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3691405351) (lf 918833286875807796) (lf 3691405351) (lf 3691405351)) (node (lf 52232909840411) (lf 139646433312858) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 7674737324360576057356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 12080021511) (lf 1071984266072358954) (lf 1204359)) (node (lf 99517145063587) (lf 8855256896282189807644) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 1080963973643976758) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 138004682424342) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835717) (lf 864793387331960843) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104984289417) (lf 8412535045109425029160) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082885) (lf 918839885153534016) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367650955440) (lf 138002668585022) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 8265060173910305767468) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9002984002601856041108) (lf 112158239932492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 1071964472581062664) (lf 3260681) (lf 3260681))) (node (node (lf 87971467575436) (lf 14227914836) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362526761) (lf 1008905279020679220) (lf 4362526761) (lf 4362526761)) (node (lf 69825364451415) (lf 8053932134) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 6272586621870053474326) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 15033171975) (lf 936857579513495614) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 7822338307344378200092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 1144014369366818870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642281) (lf 1130494776672829472) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1302673) (lf 1026937272601968724) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 918826691014000680) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 9371909865326282195008) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1130522267282505802) (lf 2056371) (lf 2056371))) (node (node (lf 954848892909928580) (lf 12080463924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132504104607913) (lf 8412724198492798189612) (lf 132504104607913) (lf 132504104607913)) (node (lf 119311441649815) (lf 1008922871877861460) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 868442) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814563866) (lf 1144013269855158324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 1130511267736879112) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 7674755344256643710998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 1026906486276390940) (lf 8560226106682844512324) (lf 319495)) (node (lf 783718705347707014) (lf 963856088204754972) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047012361) (lf 954865381624414266) (lf 7047012361) (lf 7047012361)) (node (lf 16175177957) (lf 1130525563267301412) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 105563585773596) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 6715425585324827770924) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 105561170165824) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798679) (lf 7453115184498247565320) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 139650191573046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12148170915) (lf 7527109350565335220276) (lf 12148170915) (lf 12148170915)) (node (lf 8120901719) (lf 117655798071382) (lf 8120901719) (lf 8120901719)) (node (lf 3260709) (lf 7453205258689818394636) (lf 3260709) (lf 3260709))) (node (node (lf 123705863938193) (lf 16107044966) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1130500272888872972) (lf 1859683) (lf 1859683)) (node (lf 3539307) (lf 8560172043696106668064) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 8560226090190170095654) (lf 286731)) (node (lf 15235113123) (lf 7527082315773431414812) (lf 15235113123) (lf 15235113123)) (node (lf 15235342531) (lf 954863183406465078) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 1130488178931875862) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269899) (lf 98965107179572) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 774711502937882664) (lf 3288670217) (lf 3288670217)) (node (lf 927853687049044106) (lf 1080966172667330618) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657386792259289136) (lf 138004682588202) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1204243) (lf 123156577386536) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 837764096744439852) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1080976068271882316) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 8560036922513145774088) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 116561923440716) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 954862083089530932) (lf 34638307581975) (lf 34638307581975)) (node (lf 745501) (lf 1026943868396666976) (lf 745501) (lf 745501)) (node (lf 3391797) (lf 6272586620770541846548) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 12214951990) (lf 8560172052492199690288) (lf 1335435)) (node (lf 125906229436579) (lf 837755298638151708) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1008906378935009334) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 1130496975293464602) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 102263641948218) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044931881915957384) (lf 7822284270745919422504) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323589) (lf 8265096213702441074752) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666396739890462770) (lf 16846274622) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1220629) (lf 11543707692) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 8265096202707324796972) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721043) (lf 8265105231896812109908) (lf 52232775721043) (lf 52232775721043)) (node (lf 3244301) (lf 7674755336560062316552) (lf 3244301) (lf 3244301))) (node (node (lf 2214846491) (lf 139652204838996) (lf 2214846491) (lf 2214846491)) (node (lf 8120705077) (lf 1080962874132348980) (lf 8120705077) (lf 8120705077)) (node (lf 140202833862871) (lf 139646433427562) (lf 140202833862871) (lf 140202833862871)) (node (lf 3547567) (lf 7969741119849947774998) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 15301959780) (lf 972891874627551294) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 918820092736274460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117661100425350) (lf 7822284280641524072506) (lf 117661100425350) (lf 117661100425350)) (node (lf 16108036324) (lf 1130512368859136032) (lf 16108036324) (lf 16108036324))) (node (node (lf 1433739) (lf 125353654517850) (lf 1433739) (lf 1433739)) (node (lf 837765199679471754) (lf 1008898681950912552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448519) (lf 105560230543424) (lf 14027448519) (lf 14027448519)) (node (lf 9224480056518695862450) (lf 1130525566220091472) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 102266795671606) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320616) (lf 94565114363948) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976533143) (lf 8855464092651374805076) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 7453151215494289850380) (lf 3293463) (lf 3293463))) (node (node (lf 999887088878043286) (lf 125359358771296) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 137451504222362) (lf 7084387493895012302902) (lf 137451504222362) (lf 137451504222362)) (node (lf 53332689952801) (lf 1130522262853320712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391845) (lf 1071984264730181654) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1368199) (lf 819747500218302504) (lf 8560226107782356140102) (lf 1368199)) (node (lf 1384489) (lf 85768752807964) (lf 1384489) (lf 1384489)) (node (lf 7047159877) (lf 9371900854828492554298) (lf 7047159877) (lf 7047159877)) (node (lf 15906676909) (lf 1130500274633703462) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957257) (lf 10469720092) (lf 5435957257) (lf 5435957257)) (node (lf 130303739076749) (lf 810742496966901804) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 1144019866924957760) (lf 6510223377) (lf 6510223377)) (node (lf 8121032793) (lf 7674521149379438624776) (lf 8121032793) (lf 8121032793))) (node (node (lf 32437673631771) (lf 12482986042) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388627) (lf 7822284277342989189172) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 1026943867054456922) (lf 8120967257) (lf 8120967257)) (node (lf 3227943) (lf 8560027917512914272268) (lf 3227943) (lf 3227943))) (node (node (lf 1008894837821505680) (lf 17046683754) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4362477601) (lf 864791190858891318) (lf 4362477601) (lf 4362477601)) (node (lf 15369789635) (lf 1130517865075179532) (lf 15369789635) (lf 15369789635)) (node (lf 3441009) (lf 8560036937906308562980) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 882798990016888874) (lf 548899)) (node (lf 55528357404707) (lf 6863008536317934354460) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 963870381855916086) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1130496975025029142) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740152582149) (lf 864791193073483830) (lf 24740152582149) (lf 24740152582149)) (node (lf 92919941079177) (lf 810740297943646248) (lf 92919941079177) (lf 92919941079177)) (node (lf 113263322349706) (lf 1144016568390074426) (lf 113263322349706) (lf 113263322349706)) (node (lf 132507191877809) (lf 1130514568956166192) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3422773267) (lf 131952670539816) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 864785692495446060) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1008918473831350348) (lf 14430134467) (lf 14430134467)) (node (lf 3293443) (lf 972852292208803848) (lf 3293443) (lf 3293443))) (node (node (lf 1946378253) (lf 125358016593996) (lf 1946378253) (lf 1946378253)) (node (lf 135252212596902) (lf 954862084163272756) (lf 135252212596902) (lf 135252212596902)) (node (lf 696397) (lf 1144037459111116896) (lf 696397) (lf 696397)) (node (lf 3178809) (lf 7969714097152671875092) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597603) (lf 12885426187) (lf 8560262124484747264048) (lf 1597603)) (node (lf 99517145063557) (lf 9371783744745506291740) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026932878448541828) (lf 1026920777444524086) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274537) (lf 1130512368456482842) (lf 7047274537) (lf 7047274537))) (node (node (lf 647185) (lf 105562445135936) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 8855301938875533361192) (lf 58827026571307) (lf 58827026571307)) (node (lf 936861435992506508) (lf 8855392024062220468288) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007251) (lf 1130525565414785092) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 9371900847131911159852) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641372183) (lf 1026937269984641108) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 8560262102494514708488) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 14362132566) (lf 2080595991) (lf 2080595991)) (node (lf 11511308769138041061416) (lf 1008905279423381556) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 140202699579599) (lf 1130485978969063432) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457353) (lf 972859988790198294) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 16107233392) (lf 1044953867785797694) (lf 10000375941)) (node (lf 56628540203047) (lf 9371864809538799108124) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973270597) (lf 864793389882146874) (lf 5973270597) (lf 5973270597)) (node (lf 16108036264) (lf 1130531060557086752) (lf 16108036264) (lf 16108036264))) (node (node (lf 1695879) (lf 123154631426144) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 1008898683561574440) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1008911876493148224) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 1130531064315183192) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965446) (lf 117659958689846) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8855301943827363070096) (lf 1144008871808679980) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9076770979996205891734) (lf 116556286476372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 8559955859918876213260) (lf 3293467) (lf 3293467))) (node (node (lf 10625756950164884652048) (lf 15033368672) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956087) (lf 837769592289312822) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179297) (lf 1103463281961631756) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359079) (lf 8560172040397571784730) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740061023700435124228) (lf 92368037412904) (lf 1071984267951407174) (lf 9740061023700435124228)) (node (lf 57727112241189) (lf 1144000075715526684) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973352457) (lf 1008908577555562554) (lf 5973352457) (lf 5973352457)) (node (lf 140203907735727) (lf 1130517866820010022) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849055752) (lf 10469851164) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1062944631225090188) (lf 7084369473998944649260) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353743) (lf 954875277229064268) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056429) (lf 8560009900915381501960) (lf 2056429) (lf 2056429))) (node (node (lf 85231410240267290920763402) (lf 139650460008506) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557072917) (lf 864790091347263540) (lf 3557072917) (lf 3557072917)) (node (lf 14564376788) (lf 1144037459110920282) (lf 14564376788) (lf 14564376788)) (node (lf 3195179) (lf 7674611223571009454092) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 7527028272577902870556) (lf 1335331) (lf 1335331)) (node (lf 12953452704) (lf 9371810780636921724982) (lf 12953452704) (lf 12953452704)) (node (lf 57731139018789) (lf 1130485979774369812) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359091) (lf 7969876235535350530084) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1071965574374408234) (lf 1204357)) (node (lf 55528894341157) (lf 819740900128636956) (lf 55528894341157) (lf 55528894341157)) (node (lf 6778691653) (lf 1008906378532306998) (lf 6778691653) (lf 6778691653)) (node (lf 13208400238713586335782) (lf 1130514567211335702) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 81000834017446539126980612) (lf 100064886997046) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402121) (lf 7084369471799921393704) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921869) (lf 7896125303430559924288) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789224625) (lf 138004682637360) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 100067101294636) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 864785694508711980) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 1026932872072429644) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 7453367386077380771848) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (node (lf 1107986125593821334) (lf 963869282344288308) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 125352379498596) (lf 1826911) (lf 1826911)) (node (lf 3391803) (lf 7674755343157132083220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 14362402902) (lf 936856480001851454) (lf 1409359877)) (node (lf 125906229502117) (lf 8265006121918684200988) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 100062672502838) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 1130525562596212762) (lf 8121032805) (lf 8121032805))) (node (node (lf 647215) (lf 954875280517398604) (lf 647215) (lf 647215)) (node (lf 90068884478223274941366282) (lf 8265060171711282511912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 963875880219361344) (lf 1695823) (lf 1695823)) (node (lf 2023635) (lf 1130522267014070342) (lf 2023635) (lf 2023635))) (node (node (lf 117108525670533) (lf 12080332852) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766673) (lf 1026915279752085548) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748119) (lf 116556286345300) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522833) (lf 5903624713299868942348) (lf 3522833) (lf 3522833))) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (node (lf 34638576115755) (lf 1026919678201331764) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144037465621446814) (lf 1130494775062216712) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3490135) (lf 7453367393773962166294) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 17046790270) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 954848889755303964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094343) (lf 9371810782835944980538) (lf 7047094343) (lf 7047094343)) (node (lf 199018786078762) (lf 1130500274499485732) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 7600842271574581133446) (lf 92369446043676) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510409228) (lf 1080956277062680616) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 1026926276210622528) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 138004683096168) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 12214648886) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 819754094268170292) (lf 3959873587) (lf 3959873587)) (node (lf 5973401685) (lf 1144031961552732246) (lf 5973401685) (lf 5973401685)) (node (lf 3277089) (lf 7674521151578461880332) (lf 3277089) (lf 3277089))) (node (node (lf 106113677910173) (lf 131956697071716) (lf 106113677910173) (lf 106113677910173)) (node (lf 96111964126363120197550110) (lf 8855274924974350483510) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958062240) (lf 1130491476795719692) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359083) (lf 8560262112390119358490) (lf 3359083) (lf 3359083)))) (node (node (node (lf 92368171745412) (lf 94567328858156) (lf 1071984268622495824) (lf 92368171745412)) (node (lf 2751782921) (lf 9371954881531346681884) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1080966172667232314) (lf 1663051) (lf 1663051)) (node (lf 1144046262788145326) (lf 138000118300714) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14026940557) (lf 98967321215016) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 8264961094718503436332) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 954875278302806092) (lf 132506252353681) (lf 132506252353681)) (node (lf 210015244697662) (lf 7305649318299359805448) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 87421711769747) (lf 12885639232) (lf 87421711769747) (lf 87421711769747)) (node (lf 134152566751380) (lf 9371810779537410097204) (lf 134152566751380) (lf 134152566751380)) (node (lf 6376087627) (lf 131948912361562) (lf 6376087627) (lf 6376087627)) (node (lf 3375405) (lf 882782497342472204) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 756690506150641692) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 8265060179407863906358) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1130494775867523092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375481) (lf 909818389160509478) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 7674728331454972461094) (lf 286725)) (node (lf 12013854883) (lf 7822194192156302082076) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 954863182601158710) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 1130517865612050452) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 352267) (lf 98965375369268) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 1144000075715772444) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 1008908579166224442) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 202317723664464) (lf 1130522265135022122) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 14027071633) (lf 116559507521576) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 7527109346167288709164) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 1026932871938129996) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 140204511772894) (lf 7231871349203642138632) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 837756402579759242) (lf 131954281152576) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228309031) (lf 918833287144243252) (lf 4228309031) (lf 4228309031)) (node (lf 794715) (lf 131949449314394) (lf 794715) (lf 794715)) (node (lf 3244337) (lf 8560226075896518934540) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 12080021515) (lf 882802288551772208) (lf 1335431)) (node (lf 125905424130211) (lf 9371765730346996776988) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182403) (lf 100063611928630) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130491477735243802) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 102263641817146) (lf 112711552966797) (lf 112711552966797)) (node (lf 792726454291169416) (lf 7084387486198430908456) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323595) (lf 9371864829330008408128) (lf 130306155323595) (lf 130306155323595)) (node (lf 1085497268139327664) (lf 138003205521470) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013756563) (lf 11543461932) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491191824) (lf 918828888829296684) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098995421161226388) (lf 112158239965260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293449) (lf 7674737322161552801800) (lf 3293449) (lf 3293449))) (node (node (lf 86321998758028) (lf 14227947604) (lf 86321998758028) (lf 86321998758028)) (node (lf 8120705079) (lf 1026919677798596660) (lf 8120705079) (lf 8120705079)) (node (lf 69825364418639) (lf 131949449314406) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 693636810148102166) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 972886377069330494) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7896125283639350624284) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393151171) (lf 9372026953419035902006) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584161833) (lf 1130496975696117792) (lf 7584161833) (lf 7584161833))) (node (node (lf 1433745) (lf 1080980468130512980) (lf 1433745) (lf 1433745)) (node (lf 783720904639398026) (lf 8412670153098246389800) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1008911876090445888) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130525565817438282) (lf 1859795) (lf 1859795))) (node (node (lf 954862087519248530) (lf 131953475846196) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 132503030800529) (lf 1008900882584829996) (lf 132503030800529) (lf 132503030800529)) (node (lf 135804250415255) (lf 1008922872817385556) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 666609714825691148) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 16107044954) (lf 10671579287) (lf 10671579287)) (node (lf 1414162721943142426) (lf 98964100431924) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510338137) (lf 1130512367248523272) (lf 6510338137) (lf 6510338137)) (node (lf 3342687) (lf 8560226081394077073430) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 85771235934236) (lf 8560262135479863541828) (lf 581639)) (node (lf 819747502366670982) (lf 963856090218020892) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5973352517) (lf 8265096210403906191418) (lf 5973352517) (lf 5973352517)) (node (lf 16175177933) (lf 1130531060825522212) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 112160655638556) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 7527082324569524437036) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510223437) (lf 1144019866924924992) (lf 6510223437) (lf 6510223437)) (node (lf 17114783959) (lf 7674476113383164837896) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870386419851398) (lf 105565599039546) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12148170899) (lf 837768492777685044) (lf 12148170899) (lf 12148170899)) (node (lf 6510288981) (lf 1144031961552830550) (lf 6510288981) (lf 6510288981)) (node (lf 3326245) (lf 7231862344203410636812) (lf 3326245) (lf 3326245))) (node (node (lf 123708011454621) (lf 983142) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592305) (lf 864791190053584950) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 137998105034764) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 8560181050895361425440) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 8560262118987189125158) (lf 548875)) (node (lf 8338730055520019054755) (lf 7822230220953321111580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 954863183674900534) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 1130491477466808342) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1400971) (lf 837769590141796359) (lf 1400971) (lf 1400971)) (node (lf 7046832169) (lf 6862999535715749363752) (lf 7046832169) (lf 7046832169)) (node (lf 927853687049044106) (lf 102262635282490) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192107185) (lf 138000520953904) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 125355600674856) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 9371783753541599313964) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 112158239834188) (lf 14430150867) (lf 14430150867)) (node (lf 3227907) (lf 1071947979906400264) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236565) (lf 117661435084876) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617327796375) (lf 8265096207105371308084) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 9371972933313251541088) (lf 794709) (lf 794709)) (node (lf 3424565) (lf 7453178241490100633620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 12483387450) (lf 8560181059691454447664) (lf 1597579)) (node (lf 99517413531813) (lf 8264979100320919928860) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377182341) (lf 1008906379203444790) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584161895) (lf 1130500273828397082) (lf 7584161895) (lf 7584161895))) (node (node (lf 7527046286980976582794) (lf 102263910383674) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044931881915941000) (lf 864783493472190504) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724033677) (lf 8412670166292385923136) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 1130512371275055172) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 139649520484396) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 8412670155297269645356) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 963886875335639124) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 7969930263337716285448) (lf 3260685) (lf 3260685))) (node (node (lf 2214846487) (lf 14362034262) (lf 2214846487) (lf 2214846487)) (node (lf 8120606761) (lf 98964100300852) (lf 8120606761) (lf 8120606761)) (node (lf 123710025162911) (lf 1144046255204139120) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342661) (lf 8191102048734865047574) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000343173) (lf 835595) (lf 1044949469739221054) (lf 10000343173)) (node (lf 1368103) (lf 918820093004709916) (lf 1368103) (lf 1368103)) (node (lf 117661570228358) (lf 864793389076840506) (lf 117661570228358) (lf 117661570228358)) (node (lf 131957033566376) (lf 1130514567882424352) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1695883) (lf 9328967770) (lf 1695883) (lf 1695883)) (node (lf 1417261) (lf 92365822574632) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1080969471202115648) (lf 14966989007) (lf 14966989007)) (node (lf 2007269) (lf 1130531063778312272) (lf 2007269) (lf 2007269))) (node (node (lf 10256632915856606773254) (lf 105565330604086) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855234388183685070992) (lf 1080958476085936172) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 1026937271326900308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195163) (lf 7674512144379207122956) (lf 3195163) (lf 3195163))) (node (node (lf 1318945) (lf 15033221216) (lf 1318945) (lf 1318945)) (node (lf 1126002723126591642) (lf 7527109351664846848054) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510223393) (lf 1130525561388253192) (lf 6510223393) (lf 6510223393)) (node (lf 3424613) (lf 6272613645666841002010) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1630343) (lf 864783496492089384) (lf 8191327255104513048646) (lf 1630343)) (node (lf 26940786663461) (lf 85769021243420) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973254153) (lf 963872580879171642) (lf 5973254153) (lf 5973254153)) (node (lf 15906480301) (lf 137999849865254) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (node (lf 792728653582860428) (lf 810742498040643628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965201) (lf 1080969471739166784) (lf 7583965201) (lf 7583965201)) (node (lf 1693419988264484952) (lf 8559964864919107715080) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824099) (lf 7896071253637961613364) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 123152148201562) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260711) (lf 7231871351402665394188) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453079196) (lf 16107110512) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953452704) (lf 864791191127326774) (lf 12953452704) (lf 12953452704)) (node (lf 15369789603) (lf 1130522263121756172) (lf 15369789603) (lf 15369789603)) (node (lf 3457393) (lf 1071947981785448484) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 972870983906476074) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 7084369465202851627036) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778560579) (lf 8412679167994082541622) (lf 6778560579) (lf 6778560579)) (node (lf 9003074085041038983332) (lf 1130500273559961622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 864791188308672523) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447402149) (lf 8264952085320225423400) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 1080966173204283450) (lf 1679437) (lf 1679437)) (node (lf 132507057856721) (lf 1130517867491098672) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570256915) (lf 11275272232) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 8265006130714777223212) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134419) (lf 8855446073854818779212) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 1044909887320473608) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 13691043916) (lf 18143888187405) (lf 18143888187405)) (node (lf 135252212596886) (lf 8855392017465150701620) (lf 135252212596886) (lf 135252212596886)) (node (lf 696349) (lf 1080989262411513956) (lf 696349) (lf 696349)) (node (lf 3277113) (lf 7453367392674450538516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7158066364012550996100) (lf 12886040640) (lf 1071984266475012144) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 7527136358968959959068) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276495052932) (lf 1026920777712959542) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 1130514567479771162) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385035) (lf 105562176946240) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 864783495485456424) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697804) (lf 954868682172563520) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007219) (lf 138004682801220) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 112162266251316) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766697) (lf 963864884297777196) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215151174) (lf 116555078385748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 1071984263790657544) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 14362165334) (lf 4228112411) (lf 4228112411)) (node (lf 1405189058732671016) (lf 1008905279691817012) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 140202699579551) (lf 1130488177992351752) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162443) (lf 999881586957074454) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074117765) (lf 16107266160) (lf 130856379940926) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 7896161312436369653788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047012421) (lf 864793390150582330) (lf 7047012421) (lf 7047012421)) (node (lf 131957033566376) (lf 138004682506272) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1433759) (lf 131950724382822) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 1026913080863129640) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1008911876761583680) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 138004682965080) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546408279781031942) (lf 12214550582) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 1080958476622889004) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1080980466855444564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178785) (lf 1071938084570038284) (lf 3178785) (lf 3178785))) (node (node (lf 10625756967207516225564) (lf 139653010145376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 69823216705591) (lf 8412553067204515938358) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025113761) (lf 1130484879725854732) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408231) (lf 8560181047596826542106) (lf 3408231) (lf 3408231)))) (node (node (node (lf 756683911430455428) (lf 837764092583575559) (lf 1071975472126689354) (lf 756683911430455428)) (node (lf 3288670247) (lf 1008892085552283676) (lf 3288670247) (lf 3288670247)) (node (lf 7047094281) (lf 1026922976333479994) (lf 7047094281) (lf 7047094281)) (node (lf 139654084813006) (lf 1130525563401519142) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 9731940489) (lf 10469965852) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 7822239236948668891180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 8265096220299510841420) (lf 132506252353741) (lf 132506252353741)) (node (lf 16779215084) (lf 6125057697579801018376) (lf 16779215084) (lf 16779215084))) (node (node (lf 85232590831888008332066826) (lf 112163071557696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1387137825643986964) (lf 864790091615698996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15034163414) (lf 1080989262411497562) (lf 15034163414) (lf 15034163414)) (node (lf 3244331) (lf 7969759128750899150860) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 7822176177757792567324) (lf 2617548835) (lf 2617548835)) (node (lf 12953452704) (lf 7822338321638029361206) (lf 12953452704) (lf 12953452704)) (node (lf 1603338648727339076) (lf 1130488178797658132) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391859) (lf 8560262117887677497380) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 11275395112) (lf 8560226092389193351210) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 8264961085922410414108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6778560517) (lf 1026920777310224438) (lf 6778560517) (lf 6778560517)) (node (lf 108203214755541699262988326) (lf 1130517865746268182) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112710479126669) (lf 100064887128118) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121808009) (lf 7527091329569755938856) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 918839883140268096) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919587536) (lf 138001863180350) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161191059) (lf 105564659515436) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 9371810775139363586092) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307415701) (lf 8855464088253328293964) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 7674728314962298044424) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 14227816532) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362526773) (lf 963869283149594676) (lf 4362526773) (lf 4362526773)) (node (lf 53332690034775) (lf 1144039658134257764) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473723) (lf 8191327227616722354196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 14362435670) (lf 972885277557686334) (lf 2483101701)) (node (lf 125905692565637) (lf 864776897476165660) (lf 125905692565637) (lf 125905692565637)) (node (lf 6912925767) (lf 1080963973644075062) (lf 6912925767) (lf 6912925767)) (node (lf 66527500738601) (lf 1130531060154433562) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590002182) (lf 112159514902604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 8412634124301227360296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 963875880487796800) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1130525565549002822) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 94565114265644) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 1144030862041104468) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))) (node (node (lf 6375858207) (lf 15033172058) (lf 6375858207) (lf 6375858207)) (node (lf 34638576050203) (lf 98963160875060) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621381278) (lf 1130496974085505032) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178845) (lf 7674728322658879438870) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221798021) (lf 918820095219302428) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 100616656707747) (lf 954848890023739420) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436399625) (lf 918836584605384762) (lf 5436399625) (lf 5436399625)) (node (lf 199018785882154) (lf 137999715647524) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 92367030632488) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 9371972915721065496640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800679) (lf 5460866824533992112136) (lf 8523800679) (lf 8523800679))) (node (node (lf 118209782210711) (lf 12214681654) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840787) (lf 8264961099116549947444) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 1008923971389489238) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293473) (lf 6272586616372495335436) (lf 3293473) (lf 3293473))) (node (node (lf 123705863954589) (lf 15301804132) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251527134608856891422) (lf 837769594302578742) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 123709957996704) (lf 1130493675819008012) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391851) (lf 1071984264998617114) (lf 3391851) (lf 3391851)))) (node (node (node (lf 92368641532038) (lf 94567328989228) (lf 8560289168072744091736) (lf 92368641532038)) (node (lf 7046766631) (lf 1026906485001322524) (lf 7046766631) (lf 7046766631)) (node (lf 58829040083011) (lf 102262635184186) (lf 58829040083011) (lf 58829040083011)) (node (lf 1144046262788145326) (lf 1130511270018580522) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10805715081) (lf 100066832859176) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 954875279242330188) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1720444884563509310) (lf 7674584199774221926408) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 102815008792731) (lf 123158187999296) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098977826827436180) (lf 7822338320538517733428) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087579) (lf 8053899354) (lf 6376087579) (lf 6376087579)) (node (lf 3391789) (lf 7674728317161321299980) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 756690507358601244) (lf 11476967587) (lf 11476967587)) (node (lf 5570650179) (lf 8412634131997808754742) (lf 5570650179) (lf 5570650179)) (node (lf 1603338648727093284) (lf 1130496974890811412) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408249) (lf 972868784883220518) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 8560172046994641551398) (lf 548869)) (node (lf 15235080355) (lf 774704903854850076) (lf 15235080355) (lf 15235080355)) (node (lf 13624729795) (lf 8265096208204882935862) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 1130525562193559572) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 614411) (lf 1008905281637974068) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 7822194198753371848744) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233317385855918090) (lf 1026922977675739194) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723664432) (lf 1130525563669954602) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 14027202705) (lf 117659019165736) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 837764094731173932) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 112157031874636) (lf 1728595) (lf 1728595)) (node (lf 140204511707358) (lf 7305658325498614562824) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 837755303000948874) (lf 12885884992) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4228309015) (lf 918833288083767348) (lf 4228309015) (lf 4228309015)) (node (lf 745557) (lf 139646433427546) (lf 745557) (lf 745557)) (node (lf 3260721) (lf 8191327223218675843084) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 12080734260) (lf 972874282441359408) (lf 1597575)) (node (lf 99517413499043) (lf 7084387479601361141788) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 1144014369366687798) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274597) (lf 1130493676758532122) (lf 7047274597) (lf 7047274597))) (node (node (lf 6346382602072256233604) (lf 102263910252602) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1044931881915957412) (lf 837761895707918376) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724082829) (lf 7896161332227578953792) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 138003608223806) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 123156845821996) (lf 14161240211) (lf 14161240211)) (node (lf 91882494649641645491159056) (lf 918828890037256236) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1098997070629994644) (lf 1080976068808933452) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178765) (lf 7969885227341442498568) (lf 3178765) (lf 3178765))) (node (node (lf 87971467526284) (lf 131955623329876) (lf 87971467526284) (lf 87971467526284)) (node (lf 8120623145) (lf 98962892341300) (lf 8120623145) (lf 8120623145)) (node (lf 105784551419033653416149022) (lf 139646433427558) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 8191048005539336503318) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483200005) (lf 15033171979) (lf 1044943972181000254) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 918820091930968092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 963883583311200390) (lf 1144014369366933558) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032745) (lf 1130500274231050272) (lf 8121032745) (lf 8121032745))) (node (node (lf 1695889) (lf 1008923970718318603) (lf 1695889) (lf 1695889)) (node (lf 837765199746654346) (lf 8855392010868080934952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989319) (lf 1026926274868363328) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 138004682850378) (lf 1859763) (lf 1859763))) (node (node (lf 954862087049461892) (lf 12080578612) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132504104607889) (lf 1026915280154820652) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 9371954912317672259668) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 7231790286609372577804) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 983130) (lf 14966579355) (lf 14966579355)) (node (lf 137451504287914) (lf 1144013269855191092) (lf 137451504287914) (lf 137451504287914)) (node (lf 6510338129) (lf 1130514566271811592) (lf 6510338129) (lf 6510338129)) (node (lf 3514795) (lf 8191327228716233981974) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122439) (lf 1080949681804935196) (lf 1071984267817189444) (lf 1122439)) (node (lf 819750800968704134) (lf 1008892084881145884) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7047094341) (lf 8412670162993851039802) (lf 7047094341) (lf 7047094341)) (node (lf 16175177901) (lf 138004682539044) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577765) (lf 7822230229749414133804) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965261) (lf 1080969471202246720) (lf 7583965261) (lf 7583965261)) (node (lf 17114783927) (lf 7231799291609604079624) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551422750854) (lf 116560715481146) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 837768493851426868) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 1080981566367072342) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162407) (lf 7305649320498383061004) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454609) (lf 17046683750) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592289) (lf 8265006136212335362102) (lf 4362592289) (lf 4362592289)) (node (lf 7181475939) (lf 1130512367516958732) (lf 7181475939) (lf 7181475939)) (node (lf 3375473) (lf 8560262115688654241824) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 1071984265803923494) (lf 286739)) (node (lf 1351717) (lf 810733700873879580) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 954863184614424630) (lf 15235375299) (lf 15235375299)) (node (lf 9003074085041039229092) (lf 1130493676490096662) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 837769595577647158) (lf 1663115) (lf 1663115)) (node (lf 7046766601) (lf 7527082322370501181480) (lf 7046766601) (lf 7046766601)) (node (lf 113263389532298) (lf 1144016568390041658) (lf 113263389532298) (lf 113263389532298)) (node (lf 132507192074449) (lf 1130511270421233712) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812111379) (lf 11275124776) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 7822284272944942678060) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1144026463994593356) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 8560054936911655288840) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 13690945612) (lf 18143888236557) (lf 18143888236557)) (node (lf 135801968320663) (lf 8412670159695316156468) (lf 135801968320663) (lf 135801968320663)) (node (lf 794701) (lf 123153356210272) (lf 794701) (lf 794701)) (node (lf 3473717) (lf 6272613642368306118676) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 12885426183) (lf 8560226095687728234544) (lf 1335443)) (node (lf 95119098552453) (lf 837755299711893532) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839618) (lf 8855446061760190873654) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121032807) (lf 137999044558874) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046286980775231620) (lf 102263910498362) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 8265006128515753967656) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 954868680964603968) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056437) (lf 1130517868833275972) (lf 2056437) (lf 2056437))) (node (node (lf 10182836931262867980292) (lf 100067638165556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751783081) (lf 8855392013067104190508) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232775720983) (lf 963886875604074580) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 8560226073697495678984) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 123159664394326) (lf 4228128799) (lf 4228128799)) (node (lf 8120705065) (lf 1144013269855060020) (lf 8120705065) (lf 8120705065)) (node (lf 140202833862863) (lf 1130480481410842632) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227975) (lf 1071947980845924374) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 1138790) (lf 130855843004478) (lf 11074084997)) (node (lf 30239321546787) (lf 8855355975473992138780) (lf 30239321546787) (lf 30239321546787)) (node (lf 963883583311200390) (lf 8265006138411358617658) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131957033566376) (lf 1130517866417356832) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1302663) (lf 131950724382810) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 92367030534184) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 105561170067520) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 138004682899536) (lf 2007253) (lf 2007253))) (node (node (lf 10256777031044682629126) (lf 112162400469046) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8855301943827497320592) (lf 94566053888044) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8191327264458147414166) (lf 116555346919508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244315) (lf 7969660049559096819724) (lf 3244315) (lf 3244315))) (node (node (lf 53330676293661) (lf 15033253984) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244535) (lf 7822257256844736544822) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 1130531058946473992) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457381) (lf 7453205266386399789082) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122313) (lf 92368305700904) (lf 8560262136579375169606) (lf 1122313)) (node (lf 2751782949) (lf 1080949679992815644) (lf 2751782949) (lf 2751782949)) (node (lf 7046995977) (lf 963872582892437562) (lf 7046995977) (lf 7046995977)) (node (lf 1080994217999302828) (lf 1130512369261789222) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5436088337) (lf 125354795368476) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907620) (lf 9371756731943835041836) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085573325) (lf 9372026958916594040896) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089211) (lf 1071939183813246984) (lf 2089211) (lf 2089211))) (node (node (lf 50029725442067) (lf 12483117114) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550824083) (lf 864790090541957172) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687700) (lf 123152416637018) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309863) (lf 7674593209172499939340) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453079184) (lf 139654083887216) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581232) (lf 8855301946572114755638) (lf 1581232) (lf 1581232)) (node (lf 125359560868002) (lf 1130525561656688652) (lf 125359560868002) (lf 125359560868002)) (node (lf 3482023) (lf 7969759141945038684196) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 130853292720170) (lf 1106053)) (node (lf 55528894308389) (lf 7527091322972686172188) (lf 55528894308389) (lf 55528894308389)) (node (lf 5704884293) (lf 963870382661222454) (lf 5704884293) (lf 5704884293)) (node (lf 57731273252903) (lf 137998776123414) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 864791193341919286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 810740298748952616) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 1144016568390189114) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057856689) (lf 1130522265537675312) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 864785693569187884) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1008918474770874444) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 130851011018760) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 13691191372) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107986125593821334) (lf 954862085102796852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 630813) (lf 125352379465828) (lf 630813) (lf 630813)) (node (lf 3309881) (lf 7674728321559367811092) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 13691347020) (lf 891820483057057854) (lf 1089541)) (node (lf 125905424130181) (lf 7822284264148849655836) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670172895966150788) (lf 8855464076158700388406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161893) (lf 1130517866014703642) (lf 7584161893) (lf 7584161893))) (node (node (lf 385055) (lf 105562445381696) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 9371810772940340330536) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062962225558880396) (lf 9371900858127027437632) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 1130514570432561222) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390276241) (lf 963864886311043116) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151126) (lf 116555346821204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 131955757547606) (lf 6375596059) (lf 6375596059)) (node (lf 1405189058732654632) (lf 8855446060660679245876) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1144037465621446862) (lf 1130491476527284232) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3195211) (lf 130851950542870) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 1106040) (lf 130857453813822) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 954848888949997596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 8855301948771138011194) (lf 4765294601) (lf 4765294601)) (node (lf 58830516477995) (lf 1130494776941264932) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695903) (lf 139647305891946) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458404) (lf 8855464068462118993960) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 1008911877701107776) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 1130531064717836382) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 123157516910646) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421747) (lf 1144008871808794668) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 117654590013526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211553) (lf 7231799293808627335180) (lf 3211553) (lf 3211553))) (node (node (lf 87046201075363972919820304) (lf 15301656676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 69823216705583) (lf 837769593094619190) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1130485979237498892) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424615) (lf 8560226083593100328986) (lf 3424615) (lf 3424615)))) (node (node (node (lf 79174032212100) (lf 864785690750451719) (lf 8191327260602071187536) (lf 79174032212100)) (node (lf 26940786663433) (lf 8855446047466539712540) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047159817) (lf 102261427224634) (lf 7047159817) (lf 7047159817)) (node (lf 139654084812974) (lf 138004682555430) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 10805715085) (lf 139648446742556) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 7896026213243641315372) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 8412670172889455689804) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089087) (lf 6493992579054663139336) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897477251082) (lf 116561118134336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 99517816152213) (lf 8855301945472603127860) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034163412) (lf 125352379449434) (lf 15034163412) (lf 15034163412)) (node (lf 3260715) (lf 7674638245168773726220) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 756690505345335324) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 7896125297933001785398) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339044) (lf 1130491477332590612) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3424627) (lf 1071984265669705764) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 11275427880) (lf 8191327239711350259754) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 8412535038512355262492) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 100062403969078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13208400238713586106406) (lf 1130522263792844822) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 112711552868493) (lf 100064618807350) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289445) (lf 7822239234749645635624) (lf 128104984289445) (lf 128104984289445)) (node (lf 5167996941) (lf 8265060184905422045248) (lf 5167996941) (lf 5167996941)) (node (lf 1085498367919587504) (lf 138001997414462) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403111059) (lf 112161729380396) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 7822338316140471222316) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109380) (lf 1026932873280389196) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3211529) (lf 7969876220142187741192) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 123159530176596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 3691421737) (lf 8855401024664405458996) (lf 3691421737) (lf 3691421737)) (node (lf 69825498701915) (lf 1080989262948466788) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522875) (lf 8560262109091584475156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 1106010) (lf 1044942872669356094) (lf 4630585349)) (node (lf 125906229436549) (lf 864776898415689756) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687883331) (lf 1144014369366786102) (lf 56630687883331) (lf 56630687883331)) (node (lf 7047258153) (lf 138004682457114) (lf 7047258153) (lf 7047258153))) (node (node (lf 1187979) (lf 1008918476045942860) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 918826689806041128) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 8855401031261475225664) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 138004682817606) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283269) (lf 125356405981236) (lf 117110136283269) (lf 117110136283269)) (node (lf 132503030833297) (lf 94566053789740) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881943) (lf 8412724220483030745172) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195157) (lf 6124985642184786214924) (lf 3195157) (lf 3195157))) (node (node (lf 10805829787) (lf 15301640282) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814629418) (lf 1080962874132447284) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9371954918370892693662) (lf 1130500272620437512) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3211615) (lf 8560172038198548529174) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 85771235835932) (lf 7674755369545411149892) (lf 73735)) (node (lf 100617059377319) (lf 954848890963263516) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159879) (lf 8265060181606887161914) (lf 7047159879) (lf 7047159879)) (node (lf 1630361895557480490) (lf 1130514568150859812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1140957193) (lf 98966515908636) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 1080956277599633448) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 105560230641728) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 7231754255613330292744) (lf 8523800663) (lf 8523800663))) (node (node (lf 819742003734659206) (lf 131953610063926) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282405043) (lf 819754095341912116) (lf 12282405043) (lf 12282405043)) (node (lf 6510288983) (lf 1008923972329013334) (lf 6510288983) (lf 6510288983)) (node (lf 3326241) (lf 7453178237092054122508) (lf 3326241) (lf 3326241))) (node (node (lf 123708011454623) (lf 139653278580836) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251527134608588390430) (lf 7527136373262611120182) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1013431976446263456) (lf 1130494775330652172) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3441003) (lf 7969786161343779700768) (lf 3441003) (lf 3441003)))) (node (node (node (lf 92368641532036) (lf 819754097288069172) (lf 1071978771601145944) (lf 92368641532036)) (node (lf 57727112241161) (lf 85769960865820) (lf 57727112241161) (lf 57727112241161)) (node (lf 58829979623499) (lf 1144016568389943354) (lf 58829979623499) (lf 58829979623499)) (node (lf 139654017433774) (lf 1130512369530224682) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 819749697295401004) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 9371900864724097204300) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 210015244501054) (lf 8560027915313891016712) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 102814874558611) (lf 125357211287616) (lf 102814874558611) (lf 102814874558611)) (node (lf 134152566636692) (lf 918833286070501428) (lf 134152566636692) (lf 134152566636692)) (node (lf 6107521051) (lf 139646433280090) (lf 6107521051) (lf 6107521051)) (node (lf 3522861) (lf 7969876222341210996748) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 6715389547731715719196) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 918834386387435574) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 1130500273425743892) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424633) (lf 999890383050096678) (lf 3424633) (lf 3424633)))))))
set_option maxRecDepth 524288 in
private def p36366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47fc6f282d305a239741488e8ca3ff022c37891fb1c0204bc0c58185030e030c00d80a6a3f7022c37891faa3fb022c37880390076379470091fb8232066c0c3516581ee45928fcc04f0fd947de13a8e70a3eb09d471450a9a15236d28f9c2751ce947c637786f30baa136c352867aa3df013c03b51ed8dde19fa8f5c4cf01b547a617c82fb1cd109668c9826b1cd239fc12c82550c2e07d474482a11cb1479e02687eca393131c26291c8a3cb03d48d051138186032488951e3a3c647946ea818d1bb147960ca818f1be9478e6fb8e250322376a8f0c6ef0cee19fc34084bb0649474605e91470ee51dc64028770a37b47448de8de09a47013c69151df9d02348473f51dd891e129c24a91db807202628ecc7f90ed5475e0a68e12a3ab03a40718daea3a709b413b8db8a3a30b541688e58a39f1d648e6c7f90e41472e6e38d211b8946ee0318277237547267388d211cdd471e03080bd22d605528e2c6ef0a5214cc2e08e74a38703c405e4799901a1e628e0c4010971129e0478d21091e379c2538eb8a37f03b40748db6a2ef45dc19151bd859e37728ddc03b00e546e64038728a237446c19151b7a33e42da8dad08d0f9146ce75c91891d9546c66f391891bdd46be07d91ad80aa029a8d5c04b220d46a60f283f4a34f018c8c6518989ae46228d2c1ab031e02f404c91a38e62201439351a18112012c053519f80d2467603b919b809601340d2512d899244b28ccc7350179465e3fc87aea32b16f42a6519380c60194737519189a617028c7c1f3059546360fb8256a25b02248964c8b856a322a8c5c3fb0a66110a8c4c6ef2305461e01782caa30b455c72351838a9617028c0ce931a423a4288fc08b223d45fe02690b4a2fb348475e470f9c66348471a470980c203a414580bd0e621cd4384870f0e3a1d1c8bdc07300060532856c04f21590c9619280bca2f3013c03c5177900e1e0a8bac08f0992036a8b9d16b01791e263c480bca2e31fe43a3516f81da0fac88e516d80d601e28b5c7470ff21cd23c4c73721920532192c739064a1c5638a8788a2d30a2c6da516781060214715516581120674889479380c20dcc1d8814d0f26458e40287429bf302240c5818d014e014c6fc516180c200f4073911980e602f488c871c8ea31f943a8515f8de2080c165515d87c60742869d0d3063d456e19a807884971bbc88b911d1d9e44441255159836605328abc199227d45561498078a2a7019c03a5151900e1d328a7c2f5229b07f4165514b81ee0fd28a4c0bd0e9a451e4038732a28b021417c83eb01da450e0e880bd228344643aa513f8de244f60458184a22b44540c780891be144ee08b815ea273095489bc7490fca1db289ac14d00e644ce3a188050e3944c6403873ea25f012c03b512d894e123a861c08f218544ae3a581f704aa44a638a876ea24f07942ee5125901e1f7640487dca2471dbc05e87150e71447e378911e8497175476c424384860074125512183ee095288fc11f0311447618f911b817a1e0488cc8050e61445e078831f0f021c2439880bd097a12fc8875115831606340c78e091be2444e02980a6a223131c262910f9d7e3484763510ba21601e2886c1fb04c11fb6033807a8e331c643f6510b8de61afc357804f00a2184a884c05100f1441e07a8076a11f1b5437d8811a11e1bb2405c05121411c6e07a80788e2f202c408871b0e2e1f9c3eb868704ea186a882c0fd00e9440e26f84b0a20308d468e50ff8de243f60458188a1f71b0435b84490896135c2a850f987fe428c22490f789ae176287ac205040e1b2a879c6cf0de943c636b862f0dd943be36a86fc8f1720243c550ed8da243b229ac6e3087a14d2876c35f06f543ae0ff80348fef1fdc35550e983ca17823dcc80d0f71439e37883c907960db4162478d90021e32872c3f321c70d1c19980daa1c300bc01885eea1bf082c18682c4a1bb1afc35886f4a1b70c2c16250d98cd2109c25850d78df21a14282c80b101a1f9a27ec4fd018e1412814c6cd0a3d3dfe00d80310861349e7bf82d52051348e03382a100f5348604784d1080e124a68ec6d106f1346e68d8d1d0c4618d46914d1d9a4e18946904d1b9a3e34743158d1aa1ab4354796845b1e4d43568668f2f08be3c92869c767100a1e021e6c6f107991e8640287a0a1a31bbc37a50cf818e035c0f550cd88e2116479450cb80da1122864c7e50e91431e1b0837884030334069803483ff07fc10086ca8a9f153c03684d10891431603684d1088d430e2698492a183019c0828076a17f03f40e081e8a17b1a74352830909b6036a85dc6b90d8a154285cc1c30b7142de07e81c103d542d607e90b380ce01da0f8c117028507b60f880c303d942c6266850299271bbc3788c92a15f019c07f829d00f142b603382a100f142ae184867c8aab155435d854ea153371c2c18dcca14f1b4411a8614a14b428c2a7448b811e100424550a3899616ee03683ff089116de2dd80d70b6d4286033810100f117560e185d5099a16f284fc0670996112284ec0672137040403b448b8946132424546b38a26145436486b306f2426611f822b0069425e18682c6a12b080c16150938ffa1f2e40487caa12319b437a508f8ff64236406880aa117143c2888034a1130c6c345508784060c2c1344cb98ac615ac65c508586360b5a23cc43d08f1) (ReplayFast.packedGroup 6 0x2d9c08b815f0382072471d859f1c7e320c37783f30bba0c242678bbb8d2619ea456cb5f0de222b43ff879f12521bbc88f8bbb145e06140c380d50186035c0df801b02320fcc7068df3032a388c6eb867b067a029a5ddd11f16be1bc463c8c930ffe1e7c49486ef16ce04640cb90ff07e6035406b81c71c42167c7118c830cf61a4c2ee4b678de21abc3618bbb06f62d9a5ddc6f117b20e7c15d4b5f8de22f641c387fe96970c1c8864b1781aa030c0df8b4b06911ffe4ae87ff13061abc36186f11c5e0fc404581bf162e062408c837a96970b940d34b1785760e7c4a148158b0a2ed23ffc2bb074625723e3c8010ffd1eee39c80bc8e7f38bc88f8e168dfb1eec3e38814857724440a8c1510e7e1bf45a582bb15db035406b887d8dde1e0e33f8eaa8577447c5a587831c9221f43788189005e2bb415d8eab1c92385c35b86c123da133c26d84d91d463a9c2ee8e9f0aae172c2998d5c85773a3473d82f9010a03b437780d91d560c3c73681f7057619d43b9868122ed2bb63788afe8f0721f45a58783223e1bc40df818922ae00bc08c8aed15ff0b2c1868eaa95db1abc36186b70de60bc458b839506f62bfc1ce8aec8f073a3437883e307e606fc0c4818522ae00bc08c818b1bca380404080e30082025c39488070f060c7c17b82f916a30b2c73d4b4ba23e2d445a58b538d861adc1ca4b518d861adc1ca879f87c61bc43cf46fd8de238bc37e8b5107c61e7e46b879f19252d4671786fd0e7e2d2e1f789298de224a237ec6fd0d861adc5a3c25f072525be37786f116122d4c1e88b168dfb1cfc0a8896f0dfa38a24b7ce2f10fa1bbc378915f12de2c245a983d107de2c5a4b7ce2d1c5e1bcc177829504620fbc71e83e519b22ef466f492991ae315237ec73f049a0fbc37e487d8de6023404482f110f91bf639f8e2d1c5e1bc437e8e2f0d861adc1c988d6902f018c378912104aa463c715473f82a2205c39f832906721bbc33b8e3e8e7f205c717873f0d5e1b0c35f86b70dde1bcc5a983d107aa2c5c57f834316a20e4c14882991c7a183c5a58623168d235e37788d7079e0f5467548d78dde310c1e88bec902f447c40b83351251205e36186b7072a1cfc37788d706722d4c57f8b1707a2205c70b48d78d861adc1ca873f0d5e1afc37786f311ae2fb46738ceb07aa385c1c48e6d05220a643078ea919d218d466c48d78d861adc1ca873f0dde235c1e883cf1885235e36186b7072a385c4ae88178d5e1b0c1c4839d074a39b4148837917891cfe35786c30d6e1bc46498b09066a315439f911f072a2f641e98e1707120e747368b6705220de239fc73f1c5d05460a8873c8f3f0f4c5ec473f99261abc36186b70de20f4c5ec839305220de45b383ab19211cf6378896e8dfb0f9462a43c1864e0ac6340867482a31cfc46b8e2f223e385c03082cd16ea39ec1588b5f1cda44843b787c30e961b0c35b839b18421cf40a890ff0352071c75385a302a5054646b873f1c5e447c70b8061059a2dd473d82b116be39b4890876f0f861d2c39e83c10f3e1eac40b810b029a05440dd86df0df92d7e1668b751cf6447c36186b7072a2d7c74683ef05a22fb46f283eb241239225afc6af0d861afc3798291053239741bc860f16be086c61a473f91ae2eec88f8e171b3a2f1c39f4d9da23e0e2470b4b7581161bc4905473fa23e385c030808b059a1bc47368b751cba0a4c0fd82911b820b2474691fd1cf603a416880731bca1c7c8fd88071c021cfc08691ff073a0e846744b7581160b3435786c30de2083c1bc8b7521fe03541638e7b05a637948fd8e0106e6250a5bac6c30d5e083c1bc81191c020dcc5ba83a517892f1e04582cd0de20e241f883ef1cda06fc197829122ae0b1c72e8de505a639ea5ddce2f11af0b3437786f117762f1c1ea83cf11ae33ac6ce8e2b058e0c141f74d9d8dde235c16686f1223e3674905c2c9058e00bc06a90fe9b3b0e1c7094bc797761b0c35b8bc7223e0e544ae43c187822eec1e2835b06b22f1c88f873d07a2447c04586af0d861adc378839517da2d7c1f8837b037e04640c44bc7859a1bc4715808d058e0c3471f4bbba41648345e383d117761b0c35b8d9d05220e4c4ae4d9d97761b0c35b83ef17da0e4c14a8cdf1c7a18bc6744bbd8c4a33a25ddc2cd0d5e1b0c35f86b70de6389c16782d31c5a37641bc8d9d07260a6471e860f24222eec5de862517894846166821b06e633646fa916507e136765f68b5f07e20dcc8b28df4978f1bbc62192111c4e0b3c71686af0d861afc35b86ef0de60e4c1bc8299178e183c10d8d9ca4231b0c35b86ef07260a4471683ef07ca33aa906d20b0dde0f541e78ceb241a0fbc148920f870a38a2906c6c30dde34745e383a11b55482e90583d50dde27aa905d11f0e7a0f4488f808b0d861adc378839518422fb41f881bf030a07942c28c2ca41306fc8ab473d8d861adc377839518850f061e083c306ba0d6c1ac82b10e7948068b283f48e7b480439e5207859e389a902c04b01ea42ca39ec2cd1c5e37049018de5223e385c07a91a1033239240d691fb1c0201840a687430e9220143f2873d0eda47fc89080471cda0a4c72e520385a60b4472e829d1d19480671792031c9206fc8ab8de501be4802901c0e72401447e0e2911ea40347f402f82cd00e61c7438f8805100e1d9c39f91211cda)) (q (ReplayFast.packedGroup 6 0xc042268e9ea477071c91c5161a31e071c8b083871d4d48e606b80d50dde19fc76c5161a2c202d605a923781ae0354377867f1ced458606b80d50dde45048b0522f97763952913c3e9064d48761c38ea0a2c30e048c79161070e035c06a80cf0192487475051618702489c8b0922ea4630e1c755522f81ae035406786ef04d219fc0fd8e66a2c3021c904918f037e06a406b80d50dde19fc7558e551d160c048b0522781aa033c1358266a43b124c0198268a31f447c45cce231147035c06a91ec816b447c06b80d50dde02d433f8e22816b06fc03788a3016a093e07391bf1c8d02d645180b5223e1b0c35b824d073606fc0e381a901ae035402f88b904ee09c47468e991c8e487491387e50e921d6c9199235049d22e605a81a911720c0c550513581aa0324378912104aa463c7224aa180be45ec3e1876f04aa003c0029134914702d40e381a901aa032402f86f1114622e4181922f154245ec3e1876f224209548c78e86a2f7017c392874b22f548be45188b9060602d40df81a901aa017c07380df1bb647ec16f8df71c8a0434890922da26e0532550c8a311720c0c05a81a901ae035402f86ef15421f9439b876d04aa002c05e91418cfe4442550c0b5154248cc0df80d701aa1bbc72a867b0d2648dc23a8e4e95431d6c3a488a3117202d488f86c30d6e09341cd81bf01ae03543778aa1246a2f9412783430cf6395245cc0b5223e1b0c35b824d073606fc0e381a90192017c37786f123fa392475380e700e61c743908723100a1fe43f287430eb248cc0a68153184e042c2d0922e914709ac13f9231114622e475448a391460354061826b24620d440df827104fe450405a911f0d861adc126839b038e06a406b805f245a489c3f29235037e071c91b92331db21a4476b52379ca61a4472a52358dde1bc461383d117a548ce3ad87490352032402f86f1029a054c085859d245f061c0c581d2a45b48cc8ff922f1d11228e06a80c304d648c41a881bf04e209fc8a088a3245a48ce73286911ccd48c60df826b04e209fc8a080d701aa1bbc1f188a3245a39645ba833d0cf6399a916d1ff1d1248b4917c6911d1548b68ff80d701aa1bbc33d8e8aa4531f943d252159c8a47fc72051418186035407380df01d639047298ddb1c9e0b945b3c69b0699228e05a81bf038e06a406b80d500be1bbc91387e50e921d6c1278e53242a3952127c1a90192017c378814d03a2042c91640b581ae0354377824f071602d413b827f1d1a3aa4451867b1d552c5e05e914103b122e606180d506a2228e3488eaa849f06fc88f805f0dde1bc47068e1701ce0c0c12783f322ba09dc1f4847d11460f5445c447da23e06fc7068e1707d2071c71092290352035405e8731100a1e04193868116cd093e88f8b171bae00e40e38e212452385c18181bf1c1a039c0d4805f01aa48bc05e8733100e1c2c39888050eaa1c74393816916a6030c06486f100e609ac127847d030e062c0e8809707c60b341a4447da23e06fc70680d7019200c40858119092600546f98e1b08fa065404c4b17a23e071c71092291c2e0c0c0df8e0d01ce06a402f80d5245e02f439888050eaa1c748fd8df3007601cc13582711c1e2c5c641522f810a020470982df1bad48a626284c71c36348470c40b5837e0354064805f0de20e2c8fe8e4901ce01cc38e871f100a201c39887430e5248a405a82fb05fe3a3473d8b7505be0b2c1668de5005e025c916c18b030d48a60df8e4901ce071c75381a900be48a4700810d029e14cc74f8d211d42021c915c4c5017948a60df8e4901ce071c75381a901ae032402f86f123f604646f281870102062c05e84c50982131c8ee8ea0a2bb3a341c58e14962f062c0df911f0352383c706915d162d489e17f80850dde1cdc05e867f244548960d6913f0de2022c0c48119039a069c07c810b03160bfc042814d0e861d2440287e50eaa1cdc0e980bd0b861bc4045818900461bbc25d80db0b7a0c24911d1111db1451e00a80bd228e1c2a910c73905721de63e18778a43f1a4433b521d8de2396c73c808d2299486e184867ea42f485c71f51ff83fa47fa90cc069039214fc0b05217877a3a2a909c1b50106484a16fc0890de20b7c16352158d2219ea909c3db02e61e9c3e18752a347468c05e52118e6602f2906c3090d39482e73c83bd1d1948260468beca3ff1bc404682dd0591473e8e781d0a35b07ec120517781860d228b4d1cd0e55457e088814ca21b0ef415c4df580d62d2a6cec085057122ae45580bc830b022c37883070692030c07c818521fe04640d34d5d8de61bc417a82f319cf0c141654bed8de22fb23cdc8090f35324e02f80e7035a07440a68bc5a2e21d625a9c2bb223e2d4c3ff42bb8576324c7169169178a37d415d826b23cd324e5e28df5057609ac6498067009a03fc03c4c939b6a1ffc36186b7072a1ffc36186b7192601a415d826b19ce0a1c5e38e2699cf1ffc66fc6c319b31adc1c94c93860e0e4a648c7790e5f1f0c3974c83811203e417291ac97db080c18582ca978b04ac5e282bb12860eb44f44bc783f6098a5e2c6af0d860dea5dec7c30e252d9e88f86ef01ae19ec7114b5f860e0982456c01b0096069c0c348ab8fca1cda3ffc8ab115a1ffa494c0fd07e522b6377895d07aa27aa455c7ff0f3e24a43788c9318f222ac5af88ad1c16) (q (ReplayFast.packedGroup 6 0x2f2125c1c9039722e40d480d500be1b0c35b814b04fe31c491a923b06060e2c1cd827b0ece092c91e80df0396070c90a91351bb61dac16f87f91c8a1e8c92141cb87160c0c0a580b50352035402f81cb22c23a646f782df22be44ac743516182220e2c18180d701aa032402f86ef0de245841de924904aa07cc33f82cb1d1549260d4876f0ed61f0c3fc874b0f4605541ef85a10b4648cc0ef8c1aa47b0e2c13d830303522a82125c27f18e248d491d814b0d861adc1cd824aa42b0e2c13d876703860fcc90a424b80be0c0c1c5827b01d2228c3b38083016a06a406a80c9247a4584378824b242e0b341634767860602d406b80d501921bbc40b8767100a1e0471f867b0d02492471680e9064d492606b86ef01aa19ec05a86930d2238dc23a8e3ca47731c413d80b51c5e31c40a5923aa48f0b2c7225235816a48d47178c7104f6052c91a8c7124771b0c35b839b071248ea922c8090feb1fd4355523b96a206a402f924524760952922c0d701aa032437786f30de20bec17f8e8d1cf63aac16582c705be19ec0198de50d260ce42498ea3096a3a8424d8a9ca47b017c0d4913524771dbc3e1923aa46b31c40a586c30d6e0e6c91a523b8e96457a397c0970e5e1dba90ac08307160c0c0d480c301aa017c0e1915f0e921f943b68777226a09ac13b82711c8e48541a4923783ee0ef416682b8a46b0e2c377916107a2258a8b0c6f1129531c613f814b016a035c06a80c90d861adc37786f10d8238a472181c3073639b473a91612392160c7388d21092639bc2ab80330a660b2c73483bd17a20f4c63851c98dde1bc491a83cf07a631fa8b0c27f1c86070c73a91c901aa052c73686c30d6e0e6c05a8e29010606a406b80c900be1bbc3788e770cf61a048b08e6905960b1c01982cd092639c42c19233067a39ac07482fd064948ce37786f117ca33441ea8c4ca2c302d4714814b1cda0ef436186b707361bc41c3894aa227017c13882e3807a01ca13fd233016a48dc13f8e2f0222324c0c591da84ff06a491b82e3231e48cc07381cd01aa032402f86f106062a84135827104fe444c163923b0222457c64987470316063c3fc91610f460fcc1ed83bd1bc2320c72c523b816a03540618e2d1c7a48ec1a6511385c606a491b918f246602d406b80d50dde444c7169161067a19ec71f51138352039c1818aa104e2073406b80d500be1bbc8af87470ff245843d183f3067a0f6c33d83bd22e50b8e91b81cd029602d40e5923301ce06a406a805f1c5239b4088915f247a324c3a38ddf031606343fc8dfb0f46444c1718e690602490e1de83daa46f0e2491b42e3859a017c16f82e31cd6395c17e8283007a0c7c0399241a39a1e1291ec0b51c52020c91980e703520354064805f0de2063c0e887570eb60ef43f28e690e5a0b1c1668039012d1d5e08880830eae05ca919d233247a0e2c92091da96a3035406486f103e607dc5a851db839a052c05a81cb0dde490c75191db1d3a115c2368e9f1d4a14f42e885b6a487117423992471d3e14f475251db816a38bc0888083039a052c0e580e70352035c061805f2486053c3a188050e4e1d5492281d30b8613fc24a84ad23b63792922c0c3019206340c78e011bca014c25680a8a487035c06786ef0a5216dc2e88ea50a62490c74f5241816a1bbc1c58e2f022207340a581cb01ce06a406b80cf00be062c92081d30eb21fe43a3814f0a5216dc9238ea30ba23a94298846d2489491e06b80cf08ba11a4922ce9f1d3a490e1ff8446a483073405a81a30dde0e2c0a581cb01ae030c2e185b724823a9429e8e9f08ae117474e8ea3095a13fa920c5c301ae030c2e78ea308da13fc2568e9c8eaf1bbc3a7874d0ff2201c3a38757029e074c29485c30b6d48f69199237870e39b2919c3e3246e45868b09232a4771a4471f5233816a48be06b80d50dde19fc71f51618352463c8b0824ea31f039c13b82fb1541458602f81a922be1d0c402871d01ce035c06a86ef22c248bc039803d231d48be13880d701aa1bbc8c7c67f22e73a2c8ff8e66a2c3017c0d4915f0e921f943bb808301ce035c06180d50dde07dc17f8aa104d60d2433f82cd0572231e1de8eaa849f035c06a86ef0cfe3a6a05ac0b5231e06fc0e3911f01ae035437792092476231c8a0824e918f1adc36080850102021c7228de11d02477c690912d0a66155c2ee8e830b96231a127c24f07c3482406b80d505671bbc33f8e8a849f0acc8b0918f0352017c127800323fa05341809172849f0acc8b0918f0352035406780c900be1bc41278187005e042c0a68743100a1c74039826b04c50ace0df806f01ce46fc9178e46849f06fc03782b3049e0acc3c1818b247645848c7816916a606fc0d4805f017a1cc439a8737246620143fc87e5247a1d543a387a505a20ad40a98e471d1a074c2d083e08f070c0417c8e8c8567062c91d81a901ae035402f86ef056648bc91980bd06021e0a919d161231e06fc88f81a900be1b0c35b86ef0e621cd439b88050ff21f943aa8747029a054c086923f2466074c2d08395184d48fe6ed91fb1bed48be0df80d701aa1bbc07380eb245e393a159c18b02d22d4c0df81a900be037c91e82cd056602f439888050e3a01cc13583f1030948f606f923b22c2463c0d480d7019e017c04b872b0e521fe440387470e66054c05e85290a66) (ReplayFast.packedGroup 6 0x93c939918907c239a473c8e1324ef09dc93ac38b154149ce9388eb71cfe12f42978eb8a4e3130c25f8e810a5e3b02936c2fd060639aa127c0b509b61bbc936926f049e39fa937c6ef09b6170429481b5010646241f08e6924ce384a936c6ef016a136c2de846108ba19fc186926b9d06174474241cb9d0214bc0e552698dde136c90d526782220e2c8e34eb39d6615f476c42df860a0b7a931c08f24c549562649254a4cb03e425c52638992041c929d2530925448e8918ebea4c30e147384eb38afa49840478d2109aa124c75e840108ae3aca930c57d0afe3b1292fc0e901be378a92ec4cf23d948e6378808d0596009491c525b9bd20bc492cc2d1247548e637986f1011a0b1c16580db03fa48e292bc681064d4956047848f092613e4929c02701b5493e27c80daa47303ec17a51458de2023418682cb006613542494aed89b219fa297c4cf07c31bbc127c30d0cfd072e22e8ec0816b1bbc06a80d7016a093c07480eb039638b471b8bbb2289072e06b80d515da070c8f68ed90dde48e4378924f18fe035406b824f01d647b457681c11c463b3c0e58c6d0a5e168476a85d718e5072e0d480b5039648248b3923915da07041f080d501ae47b488b874f0ff21d1c711811100be4946294814ea49f0f8406a80d723da231a926ced90a66388a91cc8a3049e03ac06f924d24723b1a926cdf1225a3b3a91ccaed0386228c918c5831db145f67438de11d06160c8968e8095db093c0738e55049e039c06b80d50dde45f433d424f81ae035412791ed2289093e05a81cb2412459c0d480d701aa017c1278aed0382070c43e9239017a1ccc403874d23da3a2c88bce231d5604441de817895db228c57681c9049e02d40e5920922ce06a402f83e11c463aac08883bd02f21d3c3fc87472462457a88ad2091d152bb60e580d701aa21f445181cb2472093c05a920922ce06a402f80bd0e66201c3b9874d22ce06a45768177118e3a2a576c1a901863a2c3abce551d5644541de82cd02f2003c15c424f849e02d40e5920922ce06a406b80d500be1d5c0e081c3222e21f45769239077a02f439988070e9a228c75f8d212496162c0888172a49738842c18e1aa48f035c8f64757839606a406b80d5248e07242c582b323da3aac1de8e231caa017c3ab42b3a4120aca43ed24b060221f2925d2091cf647b48a0470d8ff21c32924d1411d5548e606b80d523da444491c5247849e228c8edced90b06443a88bce9f1d4e34842c18ea095db477c2c18e86849f093c5764e659c8a06346fe42e380be053a127c1cb2412228c74588a3228a02d40e5920922ce445c0d4805f228202f439988070ee60ef412782b9059a3992127c8a3016a072c9049167222e06a402f9141017a1cc4402871d049e035406781f304c6118c1714e65914645141de80b5039648248b391170352017c8a080bd0e6e1f943d28731100a1c7412780c301aa033c23191db05c7017c135829105320b8c73251db84ce0d241c083e307b5451605a8e3e87c30f840e5514186023a2a88bc8a30876072c90480b50352017c26384bf1bba38fc7458ed91d9e44b475581c3039237c41de8e551c46063c3ab4df98a522f1e088814e8e430c041de8011002605e424182bc849f093c06b80d50dde19fc7558bc70396482491a8721016a072c90491670352017c72a92170382070c7118ed9222202f439b87e50f4a48c41ed4bc787ca3aaa552c533238d1c861f587210396035c37780d50cf607341f98bc7154a482491a80b522ce06a402f86f30de23aac71f8e8b242e48ec6268c5505e20a2c88e911709023b3c8968ec6954b035c37780d50cf63aac18d80d70dde035433d81cb241202d43788aa5242e3152552c31906360b3406b86ef01aa19ec0e59209016a06a4061805f0de237e46268aa51c7e3a2c88a82cf05a2399c6f882951db61a0c7679145225a12047634df981ae1bbc06a867b016a072c9049216978f072c90480d70dde0354390867b039a0fcc05a83eb0de2315c90b8eaa8e4307340e5920901aa033c379914111461a7c1f992350e422f1c1774ddd9d7e130c76347218d02073405a81cb24121c849238ddd039202440d18df905a249248ed8e16a4931bc491d8e3e9bf3073405a8091034607240e592090352017c3778e2b1cf6384c0c783e902221d5c64983d514811c8602f803d050601cc39087f90f0a0c8c91382cf1cf537760e59209016a06a4061805f248e07249248e0f1cba389c6ee8df91cb20ef43ab52498396035406786c30d6e07ec14a839504c1491e06a80cf1cc62f1e14a8bc6a47b1cc405e523b87d20ef4581514181ae035437791410d0202d40e5920922ce06a402f92350516485291ac78305fa39ea90ac0bd0e6220143c083eb064d072e06b80d50dde19fc0e5470f898a131c387517d81d203ac72386931c9d44ae06a80c90de207cc0fb9246a2270ef463948b9898a131c7508d211d3d072e0e5824b9cee0c0c75541cb9172072c0e0824b016a06a406a80c900be1bc473b8e3f1caa3aac76c9111010602f439888050e3a44ac74582cb03fa444c733516186860fca895c0b51c7e020c0d4805f222202f439988070ee61d3406b80c301920ef40fb82b9059a44540bb85831d8e34842498ebf0802448e22b8eb498e345f476248b9839607040738e548ecf448c12b427f897a)))) (q (q (ReplayFast.packedGroup 6 0x1bbc1848bba9d9b001c0c98ea3099e3aaa0c9c00702de02d436186b70dde06d40c984bb1d9a16f494485c324463afc8c4839b23921bbc7678bc70baa1d0c72a880523d1488e25d86ef016a16f421d8ddd1d9e3abe2458eae9d9b488c25d9288832706d4003808300be064c9409289049602f439a87f90e8e1bbc05a85bd1d9e4a1c5e341939d9a4a2473b81b50106017c7669289049602f412580070e66201c3b9874d036a05bc0418ecf24f6041c1de81f702ee05e415c8757021e0b34704819322ca37c2766c0071d9a092c95052a39d7e132c76752a1836a020c02f80bd0e66201c3db87730e9a05bc767927b09923b1c94fc3bd253b1c84949c177251f165c2424ecd81b2034c0da8007010602d402f86c30d6e135426784d91d823b2c7398eb907f60c0c05e87350ff21ebc758918b08863874732c5291cc93ac637786170cee1a447664007a526001c758928ea533201c3db5293a52612ec25f84bd2512443a94ac08d060a036a247c08f091d001e22e800718e24a4c9474c71898212f46385293800e1174944824b1d7e020c0da805f017a11cc93d81b5010605bc39988070e9a0ef40bc810b00da02d488b8ed50a86058291bc6f1011a0b1c19fc33f01b5001e22e80071d3e13647554007897611740b7808300be06d4003824b0e4e02f28eec52908951c9e39988070ee61d340da8083221e49ec3908733100e1edc3a681b50976031c066816f0106443c93d8485077a125424b849b02ee3ad46f8818b00ae02a2003c1b50976036406680830de2135426c8eb71cde0c0c05e87310e66201440387270e9a1dcc3db91dd090a001c3908e7f05be0b1c6f382cd0135477618180c7019a020c24a849709363ab46f382df00ae39fc91b80aaa227137c2ee816f0de23b6472a927b0b96444a188c3111bc93ace36186b71ccb0e4c0b2416781a61b0c35b8e650726059a732c1b501b2033404186f1005e042c08b82cb02f205d41de8e64857b06d40b7808300220fec0bc83bd039505be759816f057a039c075928c857b0af48ee816f252547a63aa81d8857b05bc7558eb302de477437780b50b8216f494c9289252a170c29480831cda3a7c746928d1a4246241f091e903563a8470b8e7b253a120408881f705c61d0c3a488050fca1d543bb81d302e20af294ed2951d661bbc05a91dd0b8214a40b7808300be3a7c8c48e17022206cc94dc0bd22d6053a94cd2951d661bbc05a91dd0b8205bc74f853d08e63a9294ac45d1d661bbc05a91dd0b7a05bc94a52978dde0bdc33f529588c23a8c2e88ea4a5274a0c755529183563922947d2891d554a36724928b8dde1754751527f811e124a8eec16f1d663ac626d8eaa86230b7c73d416f9d6605bc07380eb01d23ac418891dca4cb01ac18380daa3bb1bbc9448ecf0baa3952758c6ef1c8e175474a479f9bd60b7c74144a79d160b7c6f8431182de03ac9408eb282df1e7c1de831102de129a500c6ef24f2443a253c08f1d66134c24984011a423ab437782af02d21bcc3788eb125123a4423484a71d72024416885d505e2392c0d1818f14013ac623d910e82df05bc7598311097e1cf604784d30926100437780b50e7a16f2757c5d108c2115c758416f9d661bbc05a831109a616f404784930802123c24a8d210f3e0c040da808300be02f43988735100a1fe439387471d5e3ab401f816f24fe3aec7488469094e0b4404d4ebb811e124c2008027091e1bcc183926324ca036a0b7c311011e3acc26984930802348437780b50b7a0fdc2e085290f3e0c0404181b500be02f439888051d5e3ab401f8733100e1c2c39381f724ce005470c816f0a7e47742398eba9d5f117439ec46108ae3ac42e88eae86231e7c0da8eb3016a0c4425d8df90e7a3adc8c4928b25063b1a945ce1b09760c04738838b154209dc76392891d251cf63cf8311077a120439e52898dde486a6fcc6ef016a12ec2de84c31d850c463cf8301036a3acc04180b500be1bbc05e87350ff21d1c188857f1d6e462426b8df91c354a0e3779278978f1bbc05a8ec90b8214a402f8bc725054a168d98e1ca5073afc8c48e22a4cf06d404192669d93135c26d8ebe9d87118422e8ec30ba23b02188c3111d6602d4377928b01b20c3c2de846108ba4a0a188d2890f3e0c0404181b500be02f439888050f020abc75980b50dde117494092850b7a0c4423184610cea1a0476485d10d1e3b4a764ce731d2a3b2413b85d3244e393a945ceb308ba4a12944ceb3016a1bbc22e9281250a16f41848ecf250f17442308ed4a50b02d437792810b7a118433f92839d9e174476a5281899a136c767479f9d661e7c269808f09261004690926b228a448a935c4d308f6477c05a86ef0b7a118422e926aa4ff02d402f86ef1cde462426b8e111bf337e42e0527d8dde135c2e085bd01b614f408381030bc11e7e759824f016a1b0c35b86ef0de23a2c763808d17da39dc93e8ddd097a12048c48ecf0736388c2ea879f02220e2c72a8bd902e2324a93ece8b011a2fb473b824b036a020c05a86ef24fa3afc8c484d71c461704088838b0a52471a93ec0b50dde118422e8ed51d9e13342e885bca4f71cd43fc876b1d1602345f68e77049602d402f86f122e60c1413881f505960954012802f07020e2c0af8e22849f1bbc26d824f24f30c3c33f424f816a136c0da926924da) (ReplayFast.packedGroup 6 0x231c0b780830de2229c0bc8177001e043c0c582b91c12448c16682d100b637c4390c0fb014d111e0e58eab039639dc0b780070022072c76791130106017c12580bd0e6a1fe43b58731100a1e0415980b50de209dc2238e8b011a48e406287210d02446c19382cd23920b241c081f304a91c860b780111d9e10ec041805f017a1ccc40387b72246122c76383fb0e4d111e00881cb2226092c15986f1019a036474582bd8596111c16341cb8022444c00386ef039649ec15e87830e421fd474f867521461a3c74e846f1d511fd6041805f017a1ccc40387730e9a004493d82b302de1bbc37883bd18fe229c0bc8177001e062c15c82cd05a20b3c3fa83c180be02f439a87f90ed61cc440287810dde09dc89083d307811c8600891130106017c00382bd0f0602f439a87f90ed61cc44028781039649ec159816f0dde39cc751827722420e0433a91c924ad0af60089113039649ec15e83e11cf50af60089113039649ec159816f0106017c36186b705fa02f439888050f020f847348277057a1a04193839323910af6008927b0cad072e0e582bd000e1e0c159816f0106017c37880bd0e66201c3a687730e4239b41de88a702f205dc007818b05720b3416882cf0feb377c8d78e568e431cd43fc876b0e6220143c084cf00be1bbc13b9121231a0e0430b86750d021a3c19391c91d510af6003801102de1b0c35b86f11d460ef41c983ef239231320e5c16f0106017c3778721099e14bc94b8e7b036a02f4399846308ae201c7448e7d0e9a1edc347848b057a19ec0e580c50e4f121424a85008e430acc00886f11ce63a0c7518303011a0c3416582c7036a111e0f982cd0e410ace0038e9b000e004474a84cf250600440038e95099e3a340da816f0106017c93680bd0e66201c3a687730f6e0acc8c083e11cf2482c94e42b3800e3a340da80111d2a05bc041852f241605e40bb846108ae042c087818b1d2e3a3c6ff805b0a3a050a008c16f016a1b0c35b86f1002212ec25f84bd18e2443c50084471a4246247508e710566093a223c4bf097a12ec75b808f092610042348eac85670e6c70d8113877a0e2c5e9401180220acc0088eab0022092c22e8ebf00da044c73b847308d23b5475a83ff088e121e294854324ce388a089c01102260ace90492491d5606d4041805f017a1ccc40387b70ee61d3490482b28227004422e8ebf09ae488c008811304963aac00880d9019a1bc424382cb058e07cc1668e770e43020c02f80bd0e6a1fe43b5816f04ee447412a83812391121e041805f017a1ccc40387b70ee61d34159c4df000e1bcc00886a108ba05bc0b486f1221e3a2c90b872118f6139c2424113800e3a6c008c45d09be001c0b7808300be00440899209250648d426d84d509b2488c75b8e9f1cfe02f439988070e9a1dcc3db8721022b1264242411389be117400880b50dde0acc08981b50366488c74f91831c2d044e22e84df00220acc0b7808300be1bbc0898e9f1cda34841f0827705f63a8473d80bd0e66201c33f86750e9a1edc06580c50d02446c16682d1059e379472e80550156029c24a818b090e0ad40bb411389be1174008800702de020c02f86ef0de61bc417e80bd0e66201c3a687270d4a18843fa83bd18f231fc0bc8115022631dc2f486dd0c323aee92287d48feb137c22e801105660f8473f806d08d211241ff8e7c8e4f137c22e80110566195e3778674856705bc041805f0dde1bc406680d909b613649118e6f1d3e0c0c13b80bd0e621cd440287f90f021dac33b868122360c9c16691c9058e0e048908e7e8023001c0b7808300be1bbc37986f11d1a3a440da8d2109b20f8474992831cf2482c9368c7918fe02f432b867518ee1ccc35286dd100e188430c874d0faa05e4404811502261fd2003c0b5000e01ac183801109761c9c15991ed1d5644440b780b50de23b641de8ebf114e49f2393c72709760c1c21d84c31d76498c5dd8ddc9d773aec7604727897612fc25e8a0080231c9c0089113836a4a449459222802300443938007060e4824035816f016a4a3c8f68eab1d161bc488952939d46132c74f528fa54649ee26784d91d7100460038307002247b4755808300be001c90483070e4e00448f69249017a01ac0b780b50de249ec889c3bd114e036c0838ece90fb136c2678eca80231c9c003920902de017c43e92491d56020c02f80bd0e66201c3db874d0e4e05bc93d83bd08ae05e40bb8eb500223b3c245928f1d8d21f604184d5099e3b047518e8307f60c041de80bd0e66201c3a687b725251c9e05a86ef0e4e21f40da81b32446385c2e0854b178f117474f487d8e4e001c183808300be117443e80bd0e6a1fe43a3911325062f1c76c5113800e4824041805f254a492405e8eab0e4e001c183920900d605bc0b480b50de2444c08180db242e229a889c59b22254a9e24d88bca54b001c183872723d92f165e281d8a50f1bbc3788c7f18e61684636472788ba1c9c0da922309ae3a7a393d2871d56001c90492872492020c02f80bd08ba1c9a950c1b51d554a1e003920902de020c02f84db09aa1364911845d1d3e39fc75b83bd060202f439988070e9a1dcc3db929ca44706d40db8ea69d9b137c0e685cb0bba3b328f4ce4906023912766c6ef0de231cc6b98d6f056e0f5c73d419385fe4482003c00703263a8c7668eab1777)) (q (ReplayFast.packedGroup 6 0x43fc71f4c6d82de10ec12588c7016a37741eb873d060a3a2c04287218de2022c05a81890216447c00380711c46493473b838b0e42471a39ec6f10e79231e63680d901a605bc1eb911f0de2033405a88c698e302148e34c6d98da4a040b78c6d01b202d463892631d9d31c6003807102de092c06c80cd016a1bc41eb911f031200bc08582cb0f3e1c8607380df0e411e7e25d805f0f3e072e25d80d9019a017c0e58e691c26021c1c580bd22d6475a636c16f07ae447c55280d30de2033405a8189005e036445c4bc7872a2d7a552c6f101b2033405a8189005e0b2c085911f154a2eee0dc8e22954b450407584bb00be3a2c3cfc085017a1cd43fc87471cee017c711838b02991c8672a91571be10f5e0038e3e82df001c05a86f106120b8c39086ef061205bc33f424f8de6022c044808f1bb212d49538e3482df093c17182b3000e02d435b86ef0de21b0406684bb09aa136c26c807102de117471b887d1d82447c0c480871c3a155c08585331ab631b41eb8aa482df001c26d807109b212ec06980cd05c60acc18480b500be1bc40b78e33010a0c0488f8189017a386408587310e6a20143fc871d0e8e05343cf838b1cdd2a961ea91c6918f062401788b98d861adc1ca8268914b0c0c73447af8d2238f2127c2e30612001c05a86f1049e1c867178ea3011644fc0c4802302321c8426c8bc68e7b022c89f818900460464390c72101b5093e377830905c60acc127867e8567001c05a80e701be03ac7278deb22ae38da127c00709b601c426c84bb01a603341278301010a0b8c05a805f0de202f43988735100a1fe438e874705661e7c22e8e3710fa447c0c4873d1c391e7e00380b500be1bc4719911f03123864017810b0232380c01d8073029a09ac1c08b5e8e7b042c299814e8567093c0428301000e136c03884bb00be02f439988070e16136426a80cd05c61cf422e8e7305663b0239ec085000e2d4c05a805f0de238cc7378eb7031207dc241810b0232005401d8e02890f0e2c552424f85c60c2400380b50de2093c9048e831c56022c89f81890232121c932872181f2040c0d34487800e38ac04584d908ba05ba171c4cf1775093e94482e30612001c06684d509b61364127816f039601c418182b285c7037c075879e8567021c25d8309000e017c05e87350ff21ebc22e8e3710fa3ac488f918b1c3905be00380b50de238cc0b78e7e849f001c05a86f11c5205bc73441cb800e02d43788e351d0205be8c3818880e306e40de8e21223e38ea003c00701d2093c74d824f1d560acc1de816f049e072c37886af0d7e1bcc0388aa705220a643078edb18ea31dc3128c7c8397093c755816f05660ef412786f10d861adc0e58e768567001c074824f1d36001c06f84a7049f093c2678bbb000e03a40b78e8d0e7a02d412784cf1776001c07580e905663a341de86f102de037492f8089114a036c1878cde849f001c07580df01d205bc3788e951d461e7c1de896a80e301c400341cb87260e145e940119d26131474c40078396001c0b786ef0de2093c00891111d36121c17183bd1db217541f98e55088f0fa462642e39d5600464638011061e4972008c8c70e42072c05c84bb016a017c377801118e222e47368ea71d3e09dc2e0854b0a52385c08882e30e86201438e8073007e111a638c16f000e280666f873d87de1fd2008c8c70e42093c0e584bb016a1bbc26184c700223a9c7508eaf0b7900460e584c709860044003816f077a280439e8df894030abc37986f11d8a44b41788def05a22c1a463c24f039612ec008816f016a1b0c35b86f11d464a0c1de8e73118e3ae46908ec1098a4a148d9838b07362f4a463c1cb0022130c2638ec10e7a3b2a390c1cb09764a0c0038e8d00223a540e5816f016a1b0c35b86ef0e423a448c084c51d3217548c483f307361fd68e492328e43072c00880070986131c749873d1d31093e0e5800702de093c8888e9b0e42121a393c3e924651c8636186b70dde3aac7458ed9011a2fb42ea83f31caa0fa41c99232890f0044767424f83960fe473d848723be11ec262824f1d0d121e263927124d63a1a1fcc4bb07c10ace74a8e79061a48e20e5c3f91d56121c1fc80112226020c02f82b3000e072c9049235017a1ccc40387730e9a05bc37883bd114e05e40bb800f021e062c15c82cd05a20b3c7678e091be2399c02c8720890f0fe488a81ca87f30044889808300be0acc00381cb241248d405e8733100e1dcc3a686ef061e0fe424382bd1d45121e187801102de020c37786f1077a229c0bc8177001e043c0c582b9059a0b4416782bd1c0a37ac730928300b2031c05343f9861e48243778e83057b133c33f41cb8022444c159808300be072c12580bd0e661cd440387f90e9a1dac15e83f91d55111e8518e9c87f3092c73b80112226020c0b783bd02f2042c37888a5016a017c13b91210702057c88b42bd888e0044889808300be072c12580bd0e6e1f943e08733100e1edc003816f016a0af47518e9f252639ec0368d2124723a8406290a31d3a0fe4242846d092a113475284ff0a5214f42e185a71d4d0af60e58e77088e004488981cb04963b3c39382bd01a2036475f90a31d6a11b422684871da91c9e0e58e8a857b023415986f10579111e00891130106017c0e5824b017a1ccc40387730e9a0acc21d8ecf088e) (q (ReplayFast.packedGroup 6 0x1c6de80b522ce1b0c35b86ef019a136c26c8e870b06059c05e80e51bc2012c38d83930fea05be1a1867682cf3a0473f83fb1c563a1c2c184bd000e36f407f91670e661cd440387f90f6e1dac2428495092e126c73e8de100a202ac38d833502de096205ac0b506020bfc73640b5914a39ea008c4d92326136c25d82e322ce02f400883f102ce02d49078e2e816b12ec26c9193017a1cd43fc876b09b6001c05a826b02de37047368e9f0546463430b8ea882df0e043fa92610b060e1473a40b5897613648c980bd0e66201c3b9874d09b6031c171830906a20d2434882cd016a0ef47518e9f08b63aa20b3c4bb09b2464c05e87350ff21dac06380cd0612059c7148e33102e07dc12d826b0c2e1ebc1a84167897613648c980bd0e6a1fe43b58733100e1dcc3a684db0d861adc1c9816704d644847368e711cea160c3fa416789b2464c26d80c706120d441a48691059a02d41de8e6d1d3e3aa40fb861704b502d615c800f03ee05e473885831ce9004639b87e50f821ccc403874d097639ec7408e2b1d063a1c72285830b96169c2948166800f001c05a86f1002238bc0458189006205bc750849309aa3aaa0b7c00700221cfc71786f1011602d40c4810b004600bc0b7873d23fa021c0e58e6d24121e0c755830f07820acc0dd8ea707af136c94142b380be0acc05e43c189764a0a159c05f0e621cd440287f90e3a1d1c0398c6d0299072e043800700221cfc71786f1011602d40c481191c0244fc0c5816f0e7a47f474691bb0e3e201c39481cb037606b47538e49251a455c6f2849b0131072e0b780111d1a001c39f8e2f0de2022c05a81890232380439e91bb0e3a20143a1873105f6021c085805f0dde02f40a784bb098a14a42e08ea6802300440e582b308f6443c04780b50de20f5c0c48031092613241e042b389aa4a0a0e5c0110396023c05a86f1056606240188493154a132476742b387ae072e6908007016a135493f8031080243fc71884571c65004600883d7223e2eec00882b3221e00440e5920907ae1bc404580b50312042c018816f0e7a447c0038b531d364504159805f0dde021c1f080bd098a120425e8ed91d9e17541f98e5507d225ea1f0ce230e6a1fe43a3806b00be3afc8ee814e839700441eb911f17760044125816f05660f5c045911f0e7a1bc405a8189005e042c0e586f1011602d463c42b3802205bc159920907ae447c39e8bbb07ae02d48a0843b1bba1bbc1f0870b08ba3b0c94085bc8e171bc404580b50312042c88f914100be1bbc0438e23017a1cd43fc87470e1649442e0470b88ba4a021f0c3d70de2022c05a81890216447c21d8ddd00be0f8404380bd0e6a1fe43a38e23249a053a1f0c05f1d02386c76280850a664a6a159c43b0022001c1eb911f056601c466f8aa525010ace0b7801104960f5c378808b016a0624085802f0d6e447c39e843b0dde1b040e582b30b8216f42a985d10783117476742b38022092c1eb82b30876377439042b3810e3b1a0e5c6f101b20b2c3cf401183964a0c15981cb02de001c05a86ef0782447c00881b9037a06bc0388cdf1c1a170429e85d51c3e11cc942401182de072c15983c10116447c05a873d0de2062408c91ed061a042c936805f0dde00442e0852907c239a47088e71010a053c3a18749100a1f9438e87370e1602f21f0c1cb016a05bc15983c10116447c39e86f10312008c018926d07c21124748470b8d861adc1cd816f000e2d4c37784bd0902231c3fa85d507e500460b781cb05660f0404580b50de20624011803100221124737401182de072c15983c10116447c05a873d0de20624011810b006249b400883e184ee112493a8e18802305bc7498e9122ba38540088087238e14a422743c1a4da001c05a86ef1c5a38d47198e2901d209dc1e085c10a96382c0dc92748783001c1f08e2b16a6021c716827701d2017c37786f100e238ec38783c10cea1a0488d82b50af631fa159c1cb2506072c21d82b3223e337c0b7873d24da47b4186870b1d2639c493b8e1a99bf001c05a86b70dde1b040dc81af00e238342e085bd18f7174c2a9473d816a039c074918524bd1c2e1fd84c3010e49b4378808b016a0624085911f00be02f439887330e6a201440387f90e3a1c2c3a3876b0e7a31ec70891c5029d31ee378808b016a062408c810b223e017c0fb8015007637fc6f982770716448239ec6f1011602d40c481191cf237f48dd8e688567072c00386ef08c638f433a868f08ba38da0e5c16f000e02d402f86f1019a034c06c84bb099e136c26c82b300e21cf488f8189005e042c08c82cb0f06072c7488eb71c32380c043803b017a1cc439a88050ff21c743a391bb00e605347378c6d84d60e0413041cb8de2036406680b50e7a0624017911f01a622e40e547838f0648d473c41cb8de2036406680b502de1cf40c4802f05960464085911f000e136c03884cf056612ec02f926d0396021405e8731100a1c7422e88c7856639cc70291bb1d291cf600384cf09b238dc22e8e3282df05bc755816f016a231c63683070e7a0f5a636cc6d02de231c05a86f107ae022c63cc189004600c42248ebe98db231c37780b518da17042de843b02de1adc36083d7223e1cf42a983050ba2174c15980b5223e017c7118e8b1cee39541c5922498db05bc4638007016a31b404784930062) (ReplayFast.packedGroup 6 0x3b3c25391731caa024e24d80e500864692008c0931c7e024c75580930de2004404683050596009416f82af0d861adc386843b24fa1cf40b3839b1d8e1c7e37984b50e3e39dc1c58ecf094e476c24d8bf88e7b041c26580da8e1b024c3788011011a0c14165802502ce1c341888ec7011a0c1437882c7059a0b2c8c981f3055e026e0418e231d9e129c8b98ebf0222026a386c0931d8e1bc4008808d060a0b2c01282c7012605bc07f86b702ce1b0c1cd870b803a1c34385873c8e1b1b0435b85570afe304c9268ebe8623041c127c4cd01b5059e3788011011a0c1412782ca81271bc4008808d060a0b2c16f86c30d6e1bcc36082e3096a059c26d84d9012638ec7198e2f1c6a38a471b8dd9049e126c1cd8e0b0aae0e2c2998bf6812700440b384d909b61bcc16f82e3096a1bc4046830505960abc35b86c101263a8475183111d4e3a7c127849b0b06385c2ab85331a01059e378808d060a0b2c01286ef246e19ea049c08301260b8c008808d060a1bc416382cd05960b7c8ff82af232649a49398167049e1c347388e1b1d6e3b046f48ec506060e2c088853301ca471a386d2690d6e1b0c1cd9289018e464c04182df05c61bc40468305059607cc012801d058e0b348ff871f02221c342c1873da2b61fd2386cecb1d7a398c6f7809b87f6010c24d80e501360054386872a8e3f1bcc25a86ef0de2492c70e8dd70936317468783d517f1059e00381671b8d093e01780250d861adc1c9815e82cf001c6dd8dc91b7236bc181804309360394089d1a3013500460088093254238fa049c0931c5e49a40384093a4d2488a008d1670022044c71f8167049e3aac76386c30d6e0e6c05a843b02de03fc04984dd870a1372385c58324960e2c73a4093877a1bbc378888d111e2f4c5ec84810b06388c24181111cee3b6476481f70b8214a493381550e921d1c3f287f90e221ddc3a78015057205cc01b8093059a062c0538df0849f044c75581131d8e059c0898e3f077a1b0c35b8011073605dc0b7870b099a093a385c0ff00ce1adc37786f10d8216f42e085530ba601dc026804b23360fc48f18a33090f284c1e98a26849f0ef40b786f1090e093c5e94487890e13761c38e10890f0e2c711424f818e034c37986f117b22f5c23f8e771d7e2f3430b84b51db6012c0e5c2a300f105de1de923109b9059e74581138d861adc008839b000e1bcc18482e302260aec7178e351b6a38a47058e3700ce03fc1c5816709b2036c0448177049d059e7148e0b07161adc36092691c66155c71d85330af6304a089c30900221bbc0b38aed0d861adc1cd80b522ce1b0493485570226072c7508e6d1d3e3a9c70b85330b060e2460941cb8d821adc934855725120b8c37883bd0396137492584871ce23adc762838b0a662f4226ec6f112d5121e37986f12496160c73a838b17b211fc5e687210969072e36086b70aae12ec8c985dd09ba492c0e581111ce23adc762871f090d13763788bd3250e39d41c58e20839712ec2c1924b1cea394443e8111071603bc3c441138d861adc1cd80070de236ec6d98dc12152044a0b3c2e306121b0c35b839b000e1bcc6de8e7b1d0239a4709806701fe0e2c0b384d901b6022444e889b02ef12d423f889882cf384c35b86c124d239fc2ab8e870a66160c6094011802238fc0b7817701fe1c2c0b380111c7e05dc26e816f1d5638fc1de9189087603fc03486f11caa476c45380db233e072c515818f1be113760b780ff09ba1c2e27580ff00d21b0c35b839302be00a400d80db065e441226ec16f1d563b1c07f80690dde0f842de85c10a7e178412c8ebf1daa117c76d43e181fe3afc76c858307c209642ee873d1d9d05de063801102ce05bc0bb870b09ba135c26585430bb246da26ec16f0e16031c03480b50d861adc26e85a9216e07bc0c583e30726057c0858eab077a484c3abc3851ced05de0088ec70022459c034816702de1e7c8c484cd016a3aac8c984bb018e0ef4767857f1caa03bc05e8733100e1d343b9875702ed1e7e26e843b09963b1c2ee8ed90b064a3c755873d8de20ef463985cb1ca9137606384dd09be09647638ed90b064a3c75583e18de20ef463b8e770c2e3b6a12cc2a30d36442c327416f800e3742008d2890022040c1848069000e1b0c35b86ef04b236d4275839302be006c0b7910484b3136426d801102ce02d436186b70de20f8412c8ea71cea0ef41c9838512950f868c9810300d2001c36186b71b8e3a8473884eb07c20e4c93087a302be1fe400d876b220a09ac89044eba33e42fa1f0c3e324c2490a12cc4d9232612ec008810302ce02d48b3858307c2201c39987bf017a13ac385852904b2169a385c0691d6513ae2c184bb05c601a400386c30d6e37242758e650b4d0f862c184d909760b8c3db870b07c23a8c74f83fb090a126c6f28721809642d21f0c4bb07c11c2e3db87730e9a160c003929f1b81004617180b50e1638dc71280ef00224a22385d28905c6059c05a84db0022124c38f870b1ca203bc43e471f9d8203bc726470b877a1bc42c1896a89273a8c0778e4887c31edc3b9874d0b064a7a159c0071b6e03bc6e4416782ce3a2a12cc5c3236d072e02580ff00d2467c03c8329234101fe02882a300fd059e0038dbd01fe01a4184816701b6006403b41679d020b8c74184bd061239a40318e2b1cf6))))) (q (q (q (ReplayFast.packedGroup 6 0xbd401282cd24da06d4041800707f2096426d80db01ea22346df425987e649b40da808310ea223407a80db099e13642ee9193087639cc72182591ce910ee04181b524da10ec39888050f021bbc33b86810e1a394473180ed04da489a446c0071b7636dc8df91d300c60fa488e4875800e1bbc3788dbf1c8e3a6407a858301b6133c2ee8e950b96331463983d11ae5024e377809301aa1d2606b867e8127004436186b70de2024c7498e81077a0e4c1f7926107ca2f2a38fc0f1098202f2385c62d21ad129e00390b31b8d0ae67408e930de61bc492d409380221bbc04982b90baa129c385871f0e921ebe02590c08e931bbc2ea8011000e42a4500471f877a004493681b501061bcc37882f10e3e0b440718b0710ea2c242c184811cea02f40fb92208e171bbc2ea879e894f1bbc2ea870a8573024c267801124da06d404180070dde1bc41f982b91b7639a47358e4300ce04041de83e901da228462a8c4d0902160c05e8e750e6216f440285c30eaa075c0c6818f1bf6377c0298076857300441f98093099e49b43778063094e16f42e182b90e920ef44468a0107ca1eba446c0110126018c253926d07e6133c37785bd0b860ae43a483bd1c8e28041f387af899e1bbc3788c5508fe312427a86748e93133c37785bd0ba2170c1f9926d0de239e47228e8507d203b4500874918aa11fc2408c4924de12b473f84531cf91d260da80830d861adc0b881d70eb61f9439b80bd090249cc46b918907350ae603181b501061bcc37882f103461ebc1de81f7111a1d244478ddb05a2038c58482b909024742447c88f0de248ec8de8899809e4272447c0070de236dc92c8dae911b0ef43788e471bc6063c1f38a268f5f06d40418e791bc239140c780e307d2075c51e8a390eb6120445547578e6e02f2253c06300220fcc93681b501061bc422384a7077a1e7c50085831ca20fa40768c55090202f439b87e50f4a1d5a3cfc70d1d31129e04884df22fa2802223c6f30de20bc40d18447077a129c3a485831ca249646f747498de2313458383e905a2376a253c6f11c8e378c74c818f0b0628aa223ce791bc23914743818f07d2160c51c424b800e1bc46de8dbf1b6e42a41de84468127004404984a71cd20ef412587211cd639a473986f30de20bc425a8ddf09360b4458244a78022024c12584a70e421d223abc38524851d3e25e91c28e93136c37785c10a5216f42e9859b24da1bcc37882f1096a1d241de874f1d2a37ac1688b09160e11fc582474f897a1d3c6f18ded01e2499c6eb845923611d3e1de80fd00ce1bc424d8b0505a20b4c8f78e5a8e9349b473c8de11d063a1407184bd24de116473f44a780c649b40da84a70e160ef40fb870d1d9612f407e80831d3203c405e8733100e1d343b982b9059a46848b2818b1c0e043c0b9470b8e1a3a1a253c6f30de20bc425a84a7077a1c7c3858e951d960b442c18b068e3f37bc386c58314011c2e378849b160a317416885831d31129e36186b70dde1bc46f08e871d06160c24d8c5d1a1e0f541c98bf88497004404980672356092a21dc3e11d2a393c76580ed24550f8625e80bd01e203bc723425987d2160c2e58cc4849700441f986c30d6e1bbc37984b50346096426d85bd0b82178429f839b0495096637982f10de217741f083bd04b2160c5158c5d18e631345838095039e376a1f0c5dd1cf237847228e871d06126c1f485cb193d024e93681b50106001c6dd8dc91b7a36fc03180f1097a0ef40fb80bd0e661cdc40387e50e9a1dcc3d282b9059a0b441678daf1b72022402a809322ca03dc6d880a7021e062c0b94093877a06d400386ef1b6e05dc1f484db0b7a170492185e1071614fc6d94011802248bc04983e11d55033e00e80788137442474e409387c23b1c378801101aa032404d82cb0066024c06b80cf08910b7e379869d1d9e37c476d849b1a35026e00882df0386026c1f080c3019e05bc89786c30d6e0e6c0d1843b077a1bc473b8e551be2388c1c5818f142510ee7348de11c2639141c5818f0afe286a16fc6c30d6e026c1cd83e1012610ec00880d501921bc425382af05be0b2c019870b213e05ba385c43b0e3d129e74583bd0eae1bc48ed8bd287c3228c008424b8de61bc425a81a307c20ef40b384a7071639cc721824b1bbd129e3788e0d1c3a092c6eb43e19d0639147348de11c26126c0c7838b142d09663788def1ca23b2c125c18f093628a20bbc5dd000e1bc48548dcd1b9236dc2e58c7282cf1bc45ec8bd308fe2f32049c01101ae4a24755801101ae4a2476380930022035c94486b70186033c361809b0736059c0e180070de2374473b8e231d7e09641c58edb0c2e2f5c60f921702e20b7c0d18a2082cf1b0c35b809b0736004406b92890186035406780c90de205dc0b78e8b058e1c2c165409b8d6e004436181c107260fc42bf87f48127004406b92891d8e004406b928904961adc0d486c301260e6c04d81c302ce0b7c6ee80830de239dc7118ecf1d7e395490b838b022203bc5eb843d238d059e6ee91930de612d43788e771c463b3c6f881670716126c1de8bcc8137024c00880d72512464c06a80c90de205dc74582c705960b340f9809a8127004406b9289049637748c98083019e1b0c35b81c1039205bc1f08e8b23fe0e4c1f887f50b06398c7658e5105be024c6f741678106) (ReplayFast.packedGroup 6 0xaf613683bd022a01ec008806b0d861adc15d82bd06460e5416f8e9b0de2388c1f2838717950c8e85f919b22090b7e187806b0d861adc1ca8266857b04541f742bb84da0ef408a8011000e1bc46df816f07de0aec1f28c4c8577001c1eb90a884db004490481150f0606d403d9167000e1bcc6de8e791d0209b4135829307de0bbc1f287211bc246f4071896f162621dc240911c84db00449048e8b022a0044035920900f60fbc0038dbd0d861adc187826d003a466c13090bf072909b600392091b7a03f48b64115802201ec08a809302dd0456008807b04da024e14b830700d6045404942b98382036a158c6f1189a31f41d58b6484db05d40038dc505c637240e9845b1b9d074e18386ef243d05de26d9264822b00741314093852e040c8b6407b802248248b3809300f63a8475586ef061e0af41e08e4903563a3407692090f0605d474f8065017a1ccc40387b707f63a8c94184db1d4e160c08a407b81260fcc0089209000e01ec6e382b91c9901ee008809307e605dc0e9807b222a0ef4136810100d601da125c1fb048901ee0e9801101260fcc0bb920900d63a2c1de826d220e004404983f302ee01ec149829b03a61afc35786f30c1e12d416f407b8022024c1f981772412074c74583bd04da01ac03d41d38022024c1f98177036a48243c1916700d61bbc187817503a6133c080867b0d021a3c12583bd04da426a070c0ed01c2378a136c6f30de20134025919b00a2478c25b8a2b145e11fc514424b9cf239149398e7f1d1203b403280bd0e6220143c0922704d60a148bc8e5883a70044187809307e605dc904806b0dde1bcc94180c709b6111c02586770d4a0a6c03c4177a412092c1eb816e81270044049816f01fe0a5c183809b80d6033c13140938126004418386ef09b619fa049c0112412459c91180931d423a9c2c18eab1d4e13140038dc101fe0a5c724920900d60b8c0ba8ea309263a7c766806507f602f439988070f6e121424b809a8127004490480931d020ef476380071b8e03fc14b8ec51c9a01ac37882e30bba3b042e58075009a012c8cd91e31459024e008920901260fc474583bd04da0f9c72a4093a4460044183920922ce1bc4171809301fe05d40bb81d305620a5c1f8834906a20b343488323057603bc7228e51077a160c63e8c4d075e2a9a191c6f11c9e3b2c7418583077a0f9c62642bb817a1ccc40387730e9a0aec76b845b1d790aee2c182bb1cfe116c74442bb877a4434007817885630c048f48e871d06160c76641d3860e12ec8f641778bba1bc40328e7f1d7a3ae472583bd0b9622a20bac4d92505024e0038dbd077a05da008c011012638d40ba82b11c7e38b437785d51c6e070c7148063010e38bc93684db0b7a174c71c83ef03a61d3c0dc8e0b2312116471941d38e6a1fe43b581d2856305d40498e35010e004471f8e3b000e36d407e8e2d1c5238bc36186b70dde1b0415883ef072628041f2838517e6168c2cf8be317ce175c2758550856338ec71780711c52018c9368e2d1c6e1c7c39a87f90ed60fbc0e9ce2900c638bc36186b7072647d41f28385112e205c890830d1c5505d60498e35002238bc9368e2d07e638940ba8e3f1c5e38a415d86c30d6e074c26184811c661c9c1cd88a32311074e04384a701da06bc03180bd0e6e1f943d28731100a1e041f486f1244e0c9416681d31c560946046909683a70aec37882b507b6094462941758022024c7168e2501da38bc1f481af07e638a40318e35010e49b436186b70dde38ec38780bd0e621cd440287f90f021dac1c991f5070a489c44b88170d02036433a8e3e812700440498ea103a63aac0ba83ef0386001c21d8dc082eb3a3473692231d4e160c1f78175056214bc73d42b19cda001c6e082b10646038c3d78de4864709d42c184c505f6018c04186af0d8602f4191911b0e6a0b3416887f91bca1dac8b2912106f60e741d28bac8563133c158417584ea3a9c91180071b8203f417d806301063a8c38f87330e6a201c3fc874d0ed61c3470b8111071205d412a818b16a207a2386c0fd09d5195e028909c83a7024c0088ea103a63aaa1f0c5c303b1074e7468e4901da06ac1f98e6d05f6018c04183eb04ea0c8c75383e10e1a02f42618e9f000e3704751810109b60bec03188a30cae1a040e9470d81da0bec38643e19d1a392407683e10e1b1cc44028781094e0c9a191c0830de213142c1911d1166313466582cd056a425c73d41d381da06ac0038dc10dde16f42e091890b8614a470b8111029e1d0c40287550f02074c191818b031e0b348d08de48caf136c32b44a789b60ac637782b0887703f4033919d03d1059e377816707a23002136c6f124623132049c09304da3b1a15cc2b9009603d4253426d802215fc5004259811a1bcc378914f058d024e008926d036a020c37986f10126023418682c705960b3401281fd05ea096407b874907f2036c38684cf09b239c47498e5f1d82464c136843a8e93024c18692468e1b1bcc0088093011a0c3437882c7059607f417a825901ee0094166926d036a020c1fc80db09b613648c9879f1402160c43e91f3087703c41f2911c84b3024c378830d011a0b2c0fe82c7059a004493681b5010609647388e931cbe3934031826d07d203b41fc911c84b30044049830d0dde1d24379808d061a1bc416382cb03fa)) (q (ReplayFast.packedGroup 6 0xa4c3c18e7b1cba0b3c75583c122dd01de1f581690e7e06b403080870ffe1bc41c482fb17ca2f2c240916f059a0ad45ba8e7a808f01e4135801100ea01ec04381690d861adc88f83950ffe0fbc37987f5090211fc023920905261e0c1778093017a43fc06a80cf00ee390472283e5070e0b3c5794077837201843c181690d861adc88f83950ffe0fbc07091fb00ed033e3788e471cf20e1c12d40bd83721e0c0b486c30d6e447c1ca87ff07de042c08c80bd00ee39046fb83e5070e1e4a03bc1b900c20e1c03b40bd8372391c72d8dff070e0ac2049c087223e05d415d4047802205a436186b7223e0e543ff807507de1fd4240807904d601ec043808b0de2024c26e926d019e011c0a880d50352071c0e8827f057a02f48a68076817b06a47218df7226a043491640778de203b41f4911d017a2f2c39a82b50ff237f43a38076857b004437991fb056712d432b84b684ff1fd42bd8e9883a3447c7068e1501da11f20a8c2b300ce022c378913f0312046488381a680f3004403a807b00220acc0338151018601e20c2c6f3214212d20a8c0110566019c04586f1227e062408c871b034d01ee36186b7223e0e541f7808b000e37046df8db304fe0bf41f28387030a2a6c5f682751b75011e1f9911f01261b0c35b839b04fe021c135816902a249b43fa8481090611fc15d81b9008e035406181d11c8e390c720838b225644d43b787c30e721c4c05e80e3247e043403d41d1837249b488f809301c247ec15e80ed07d202f488e8731059a20148d0875503160742070c0e104b20b7c1f491bd22390b7e6f18e5b1cf20b4c0218112808f447c049926d0576022c37881890216046416f8e431c8237dc1c581f5008e095400a8bbd0edd0b7e378808b0312046489f818b037249b488f8093057a03b41f49142857b024c7358dff1cb645740fa913900ed0aee88f8e0d1c2a383c0d780ed07d2447416682cf16ea384a13fc08704d605a40a8911f0116001c36186b71b8236fc6d981d305fa01840dc83f3237e36dc0c283e916ea2fb4166839b223a120439341d3810e06fc89f81970316455c88f80070dde36fc6d991d51b5e36c417e8061037201040e980970e52201c399874f017a372426285d51b99074e00382cd05a22dd46de417580ca38640ba8e22830b021c88f80071b7e46fc6d98db700c206e41f481851b6204340e981c71b9a131405e87310e6a20143fc87550e8e07640a6814f070216743fa41d3800e447c6d98061010e1bbc89f818b03a21d643ad87f90fca1d1c39b814f017a14a425d84c50b8237320c2c0071b7a36fc37991fb023236bc17890ff05a22c4c0e3857b1b9901de086814c80eb01d40c2829700ed061603a806b0022447c04586c30d6e1bc40c281bf031200bc5e3418580ea48240358011223e1b0c35b86f307e20e540c28b4b16be0bcc03b801d01f201e203bc0750022001c03b8dd0816b022c0e3831080f7011c00a4077860e01ac88f808b0dde1bc433f88b901ae00bc0c440758022447c0b4808b000e1abc36186b70de20e6c03d81bf22ae44fc0c48197005e074c03a80770e7e37047368de51c0239ec14e920306f639746ae838904fd01de88f81690ffe06fc8ab808b0de2062405a801b0046040c03b427f86e62b8a0e9c6f119cd01d63788011011601ec0df81890036008c081911f0d861adc1cd800703a601d46e041d38de2022c0df81890036008c081915702d21ffc88f80790169059e0e987f4816b001c3798dbb1b8e36cc1c58dd112aa0b8c23f84b5129d01ee008911f012605a403d873f1d4239b472481ad057609ac1c480b516ea0c1419c81671d5502d60438e6d016a39ec890876f1d561f0c17187391d46124c13f42bb800e0aec6e040cf819e1fd203dc01100f603fc15990b285770acc07f91528567013404586f11159096e1f3825a85630f9c3c9425b97960ad457941678dde19da067c47f019e0e1c0b341d388fe059e0b38bde822b013c85740cf9c2238341f3838517bd024e03080631c2101ee88f808b000e36ec6e38db71b660c0c0d7838b1ba2021c03180070de20c241718dc9056612f405e87350ff21dac03d825b03e607dc1658dbc80f70c2400386ef0cee19fc34884d91b9e185c6e24011800e1abc36186f30022482403d8e351b6a38ac71f830f02ea38cc26180931c5a033c08a829b052647c41f78e2705de0de471d82cf0af609b208ace2d000e36d4717806b0d861adc1f7832307ca382c1ca838704c22a6c0fd82811c4d033e71681751c66019471792091c560c040038db522ce38940d780ed07d2033c1358293240e4472067d2091c5e38940d78e2b060238b407683e9000e36d48fc8e2d02ea38cc032830f241238ac8b38e27059e4782049c07b002238fc0ba8e3305c6074c71b845b1c7901ee0089209000e1abc36186f300f604546e08ea11cf6024c74680cf05360a4c1f78e5d05de0de4167826d0b063a9c1928eaa84db2bac59f83ab1625033e08a801100f6024c0038dc100d61b0c35b83ef06460e5475580071b8203f4035830f019e0982049c0070126370208ac07b00224824379811504da0ef415e82bb05360a4c1f782ef05be0ac41928e9b0de20f944b24325861e47c216fc6f11d260c9472f42b18d861abc1bc83bd05be0ac43788e63064b0f941678b0285bf3a64158c5830561) (q (ReplayFast.packedGroup 6 0x228617e83e907b5227636886cd048d226e17e83e90f7602f41ed489786121a4c2678678911f01e47d8488d8cda12da43ec5b910ef1b942974875853e2d9a40bc387029901fe07f807e901b1b2c0ff80350bd60922404c119037e065c0c04807848609141b1837a900b0d3406c850090031ab437a47ff8bde1b2a3fcd165033a014c17482e521e61ed23fbc5ab0bb11fd620584090d951fce07f877e8fdf132c86547e58a1a120a3f0c6710a4d1f6e26c90ca8fb30d7c68e47d78dca16ac29247d38392057a3e7c38902991f3600c91528f8b0c241a447c3870a064a15cc06905711f0634c86f48f7b0b9c37a47b7877a06d40b947b58286052408d8d1c8f6703fc85947af8cca1bd239fc40508691cae26b87ae825f025c097873f0e551ebe2a5844c8f471e8c0c94099894202623d6c4cb09fd1a5634a86f48f5700cc21947a983fe09123d3c3ff02251e960ff82488eeb1e443ba47a38eda1c3c1d844af809e454a202c40508061b2a175c05505d612bc055479f80e644cc381479785d61bd23cac10509fd1e4e02790b28f2347640c9478382c20e66374839287230e4435e83988dd71bac1da47778eee48a41ed407780c601da3b3c0630ecd1dfe02690b28efb0214886477385fa489a3b7c30324cd1dae03690fa8ec301b487c475b8c4243520e5c06d03951cf6036873c8e9f06b48c7474d88e64332039c05f00e505ce041817284ab018c12a4179810605e204bc081012d110e032844284af018c12b415580c205520a7c061029d054e0308152829b01840a64485810e121204cc08101311d2640087f68e8f20043eb474390021f323a0c8090ef91cfe3fc87408e77201491e4739900a1ed2079c7ab01e51cde3d587908e6b1eac3bf47338fde1f82398c7ef0fb11cbe3f787b28e531fbc3e746ab901a1aaa393c80d0fb51c8640687d28e3f1ea43e2471b8f521eb2389c7c30f2d1c463f287c08e1f1f943ca470d8fca1d6a383c8070ec11aae3f986aa8b331ef42cc40f38e7603ca00ac711002909fe073805f04fd1c161de81b506020f6a0c9c06303251c0e088806122b11c0607a804b22a51abe0358b5e8c2b023486f4613811a436a057c089015d02ae04480aa8c1f1b34307437d8da20df2130c06b04c11236047848c8923023c248426980d609a2132c06b04c9098e035826284cf01ac13342cb811a0b2a161c08d05850b1604682c4858f02341634611811a4252164c08d0591183637787068a5f1bbc38143c98de20f22293c6ef0e01149637787048a431b3c290415f80d2057a0b2c06902c901f6033807c8153022405440a78112029a056c0890159058e034816282c301a40b045238d9a183228fc6cd0c2913ae366861089bb1b3430944a78d9e149a249c6cf0a45120e367851e89031b3c292437b8da20dea1bfc6d106fd0f2e37883ca878f1bc41e341838116060a0c0c08b0301061e0458186889701b4225444d80da113223ec47b002101c60da8070800f001c8e5444f8da2431a224c4072189111e08090ac8877014485a43f980d6421a1ecc0071b950f5e0038dc88783001c6e34379800e37121b9c0071b850c960038dbe8647001c6de42e3800e36e216fc0071b610af60038dae8577001c6da42b3800e3702158c0071b9d09fe8e7807284b70704034913a84b319b417741d383a6063c0c68f4a83a73d8c0c88f9083a30bf407683e9063d06261c2807a830b013c85a4175836a018c1c5915e82cf008c018844882a3174c0f6411380da113a070c1c30b81033e0828500817b1f0c3d3407b8606018c0da924300f64482049c389154101ee3b587f90f4501e61c283871f5101d61c580e903722a82023c5a11669004600386c30d6e1bcc378801102d2447c03a83ef072a1ffc0238dc71d423a4c70d921d00ce0f945e5807924123a0415a80bd05e20bbc02580f522a901e636186b70022447c1ca807507de1bc40238e1b243a3a4c75083e51796018417e81690ffe39c48fb80791c9a06fc8ab8de901c601dc7408259061a3b1a03cc04700ea3a4c8fb8e7107de1b0c35b8011223e0e5470d921d1d420f943788bcb112a06e403082fd02d21ffc07680771d022dd4166916f07f23b1a03bd121056a434a023c0110d861adc88f839501161bc402381bf031200bc011807700f23aac187826880f3004402381bf22ae01dc6f2913f032e380402081690e7e018403a8e8d0de2022c0c4802f0316021c736838904ea01e457f8e7a80f30bec071912105a21cba03bc047002206fc89f819722ae05a436186b7223e0e543ff807507de1bcc0e987f5090211fc03b92090f060bc403c807b01260a4c8de8387017b1bbc3788af315e20f4458040938022447c03a83ef008e06fc8ab913f032e05a436186b7072a1ffc3fa848108fe01dc904878300f2074c378808b0312006c0c2838702cd01ee008911f00ea0fbc02381bf22ae44fc0cb81690d861adc1ca87ff0fea120423f807724121e0c03c81d301fa1bc4045818900461bcc74d8387061e059c06d84cf096901e6379920905e2021c37786f11c2a37cc6eb8e1307ca010407182d102ea2c7458183d9022501de00881690d861adc88f83950ffe01d41f7804703a606fc8ab86f309ba0acc0b34047810e00440b486c30d6e447c1ca807507de01ec03c826b008e1cfc7248e8d00c206b403b8e6d2412) (ReplayFast.packedGroup 6 0x3b662ca8593148d3b5e37186d90dbe369a76ac8e71d9f161c2c9898e91cf26742c588e69d9b18dc31686411b2d3a6e22e8eb08eb73a443ad474d9d223cbc3a68f329d233a6c7484dbb807236ea765c5fd1d9321c43434ec783ea0c0c12a4ec583fa0912408c6d510221be2761c96312920e844f846138406184a6ddc0df1b7601ca760c0fd00f93afe07380729d7b134c2de467783f609a233ac67501b219da0a4c5e5029231b275dc1f504aa087c38387689d73015c0534eb780a242ca733c0ff1ccd3ad62e885b89d6706b40768db69d633ac4234846f20d53ac682c847520b93abe2918ead8d8a1202755c5770aea3aa628684809d4f11447754e8d88b63a32752cdc30d093a8e334864a8e9f0e2c3a74ea188be11ac78c4e9f9d3e416c23b905c9d3f11b4237906e9d3b115c231846120c93a6e230845d08c641e217fc2ff234d3a6679484531e413a5e33386f49d2b034c033802724fe0f0623e83c09d273cac24e8ee49d233a44239847520dd3a46834847720d53a3e35587fa9d1b115478e4e8b8d8a1ae42a94e8981a2030434b86550cd60d32743c5e50be93a1618192749d07458c0a64e818a1a2d7a73fc6d50df139f633680a5097139ee1e890ee9cf3086c2fe4e778cc6148a123ce27048d39d642284e910a520ee422855f107539ce03680690a1a154a738c391105139be335823b178f2f1c68e4e6d8cd22bb2735c06b1cd60a2c1438fe89cd701ac0338f0305023bd2734c06b00d20e42733c2a300f922860d788a09ccb0bec3b34e63859639861b383c89923150c0b0477980a21fb23a9c20121951cb647a88e30756237a0b9c0d7018e07ba04bc6e70a5d003e87a8260800b0ef4168800502e6000c0078c90800b1d4c3a887790e5a1df400280969cbf0f9414683268b07160c0bc4c9185f232420aac1b30222055272ec0f70332029a72dc5131cb3103c3654e57823600741b181409cab1b448484e4f83ce393a728c1610735393e27b85dc9c9b11ec32c4e4b927e23bc09689a09c9301a40b0802901b5391e03582630056036a722c7cb0be9390e37886f49c831b5c3764e3f8a1a38f637486ca9c77106c71cc5e70be938de37385249c6b106431d85f49c671b543764e318dd21532626c5e7189a1962717c365026e0df2716c5e70f921c9c32c4e2b8bd21962714c66d014a0bc2713c66b0de923567e58389201d21c63a187ea90df21bc438863311a921be322862d10dd384e044808d0cd608ec17948d3845a0bb2468cfb7070a3eba434c8d31c262344702858b10d1234e70988d30b0a2342712c4e70d09388e34b83ee9c4338847ad84971ead388624d849d1f79387e7da83891ffd3876420859d109138561a683f49c27384c70a8e1b9036162c4204e19a11a1bea70bc3d519cd385670288489c2716444158e131036022404581a5027a0e844134e138b1a20e243ec87d0c1938463638d1c9bf319946fc4e0f8b2e162c45e4e0d8e521e3a6fdc089011a0cf46fd4e058112022c7024e0b8ada2c226fcc08f011213d425a418f8bce17da0c6c2b5011a37e40c6818f03223e3a0c6cdf9011202347a0818d1ec1381e04780109c0b07940d14e03856a196a700c81b104e04b441c4dff807201ca6fec7190d0937ee33382f08f3b0ad41e2865b0e661e726fcc089011a022c7ae8fcd032a3e2a6fbc22d05e537ce08a83f49be3140c25a4def8112022c0d14ded819a02fc2814deb8616080c1314de982060a440fd8307048a0d346f2c6630de9378e18381fb0522098a6f0c05701552b16562841915710826104820b0d95377e0fd829504c5377604384c50e75376e36e86fa9bb3040c0e180da9baf13642264dd18d36132c2804dcf860a0b740fe82c29b9b3734788827b1ff112be07e84ae9b9b0a3413a828b1e1537060348dc09b9715b412bc50d04ad37262f385fa9b8f126c24b8f469b8b1a1c6e1c7191005370603685549b7f041407b8f4c99230b446484dbd80b2051a648c097192236726ddd169012d36e608681111e7136de030929a9b6b0b440fb8d9c9b67017401a4db18a7a36be26b844c9abb196c68dc2af078d0ba6174835381f202aa1a5c353018a0d2a673c2b5202d337e1b383c698ff02940d34c79870e3eaa636c5e50bed052630d87210f9105160a4801b028931563628522989b17d45fbc7430fbd2fb61078d1c8873198c352442f885e007c21c47e38fc61cd48424bd981f602aa5e8c057095210042184bc78d8e13725dec3d107852eee11d837c96eb0d841be4b6786c20dea5afc42709012d4e93c82a696a31ba41ca4b4b846a0dfa59ac6bf0de92c262868520960f0d7c1be4b058e4e1dea57fc42709b92bb636886f495c707941f84aa78bda00d2552c22d0fb12a8609d8480953717b42f58034947b021c042865c867f0cb419f4a2f8ce619c406d8a2709f61772514c67301b5289e0f181dd01b5284e09e837c94030cf41f9496f8d9a1bd24b5c361078d235e19e86a0918f07f416248b9827a0dfa459c7c70fbd223e19a83ee80f3223c03c83891ff51ec626684fb01b5095e09e85208017018c3d89197225246640058256915b022407b80da91573aec30d48a980ae02a2453c48f238249fa452c8a703662292453c8a71f4a06ec7e848a7837206d40de8fa6914b06dc0da8fb4914703ac06f80e91eed093e0e18105049d)))) (q (q (ReplayFast.packedGroup 6 0x85c30690cd21a543563338e4292df198c4b750d389aa123a533c59514cd433633286f121a5085e10b86651d9d34162c385931a0939761d08bf8842f165410b8e5d155a161c5d48d8114da449c89050c78b0a29b284ac5ed2129397610b8b058b0e16346b74a678b0e16345334a73955a449c8f9421792de43345568595042e29cc5d24aad899247d2539c47b1cba17742ec8aad0ab2135434e8a730b0e431c59f8b051aed431e3108e330ffa1f2c1d590d503ca431a86ad1f31471431e71d8cc694e7161c6c3921b14e539762c385931db2177468681e52425343e2c385931a1d2e962c3893a955b49fc453801f1c8639748634217a19a165423d921d174a435427a85d9042e135445380a50b0e29a453885e70cb21f7c3a18e3a842f156446b86a10d3a0ce43108587241638cc3fe87cb0756331c55685e7042e17da877c40121dd435624784c909aa235c2c385932426480a5d2d21d219a16542c38593174a2eb45078b7f014a13d486a84b90bb2135420985590d3a18848cf8e38a43b43342ca91fb0b0e164c6c38a731a1e13d42ee921b83ca4562909c3ab1939433686691ff2426483290bc5871aed484e2c3921295f70e8457d52138b1a390c35691c9241f0e8460d520787422be2866c595240e0cf485b848f0b0e163453382bf9c520afc8665207a3fe481c906c58d0b0e35c2905cccf07522b3a903c58d0b0e0eac66252038b2634328ffc5870b1a2e8a8fec5870b2616346814d738b0e16346b951fb8b0e2eba54cc3af153147de06c8033058947d627a848ea3e7023c8f98e4301b2035c35a90e7078e060c01782c4a3e749fc00f90d51c9e029a8f8d1d5232547be2998f50963f165c58f51ed8b2629428f4c5931499478e2ca8a0297ef1aec2924b058bce086c32c8bf7160947864598658a3bf200c3988618a3bb17a484d4aa78a3e183c2158aa6a3b70e8460351d786860fba8ead20d0d49474e32486a4a3a3486c35251cf84be0e428e5c58d14f147267c58cde960b179c6e485f70826188425c86a501220c4c32c8b0505b5471627a85dca38713d42ec51c189ea1a728dfc3450662036a7c5c6131f1538ee31d8e3aa37b073c49e51bb8b2e2df28dbc5931469303666f8c0ca36701540574e59881a39628d8c033003e103c20084dd0a46192412051af88621372521d1af2362290c2c78a58a36316442cb8cf4a35f164c2c685951491457652f859719f928de64c8597146d2d668ae8b58a35b38341ba51ab8c4a39028d3c3ad155d2b4e1d58ad2a34b0ce48d1c23105dd46862fa919fa12638ca661c6d9198546767e88b92a3370ea45614aa9875a2aa285bc4c9216d465e1d58ca0a327135433f4ad387522b4a8c7c6ef0dca1b2a8c6c4c90a05462e323862f15a9462636790d0a30f1b3c7215185811e422c24185210802460e09a8034a30338ac459911ea2fb332c1d28c20a2f349fc26484b89f23023c01a81411f2145ce0e788f2954310a455050a18fbe1d0c71c487f90fe428445a83a1112545b606b815ea2d700bc01882cb01b249fa895c0d501ae44aa548c3af15212ade1d583ad156d45a67208bc2a2cf36f487e81a4a2bf0eac4bb515d87560e845f0515b875626128acc3ab19a1455e1d08be4a27f0eac4c14027804e44fa8aac33505e9450e2898034a19b450c19e90cd2182009c93f514f8e4e1f9a8a6cb9716b32dac1d28b5896bb2d745b84b5b874a2d6a8a1c6f1011e135493f8027080239f427c80db0dea05f4863513f81a649fa4b7c6f112dd4336047833d11ae430427c90cd02fa036a89dc3ab195144e63738526a26b0e84610512f84de186a896c30d0c1944ae165803324fd448e87d8b8aa2430eac665511f8c563902670c3ab19c1445e36286b90a99445632086eca2270e540e2811f03054446082850296bb0e945ae4b61874a2d82887c6350d0d443626a867aa21716145d651098fd21a12883c4e90d09441619a823105e943fe36e86f8a1f716145c65087841e421a87cc5150d951d6e2bb854c8e9b1d6c3a650ef80ba10d286fc3ab1961436e34a8522a1ab13d445350d390021492862c33d218249fc01890c5219b1bc437a90c78d6a0f22862c183037e0fca860c4f1216f135435050afa52a0fba854c3ad122142861d5909f873a227a84dc43d0c3119862f48660a12f18d4408509583fa13725d0ce330dda1b645d0414b829614da399c73310261bea7e8cfd11961421e18982f499ab0eac66a4fff9b223fee1d08c2c9ff3185c4084fe992f210f44c04fd18756354a7e6c8b31c813ede19e83ee9f6b080c18582ca9f6304b40e78f92981b0e846064e9f928e220649983a5125d21fe440888b074a21fa002c2fd0009052631181489d3b1b7430c409384f6024a72fc2fd1cbd1dfe080877e9d37137c74d4e8d88c63a322c1ce9d1d3d06de0db85829c7f1b3c71f409981ca02626e8c1071ba121d60838874902f06e440b477d86021df23b9c0ed0ee5013e149804e9d7b071c75e4faf838e060a7d5c1c102c13ea63118c6c839703fc0e54fa781ae3e9693f80108c230c2c3084f918802120216cc21b05b13e3e35e83c89f170d9c1c94f7786260fba7b1c6d90dd93d860fd8264809f013c8d64f5d86c20f226fac2911be93d6e07d80ac83a30b3c0e84f2b89aa0c3433c4f1183ea09bc12a4ed98b0e3b62498c3ab1261) (q (ReplayFast.packedGroup 6 0x48ba91cc1a7034237840be80c70b7148de1b6836f006948d60458089034948862f6820ca2731b6c36c8be297ef2fdc5c78027227248842409237244f48b4873c3cb0792023435e90e697ef48d45fb4f8f999e16246514bf7804e2fdc7c7439d873a489a8b6cd21091e45b42ab5237873a484a7c7cf8f0a492fde5fb8481032e2e3c910923707e2484a91bc02722720e761f1921f073a2582913d21f130d48960d081a501ee07ba8bcd179096d44e636686f106ce1b9c73083c702fa44e41629227041144e61b383c7073603641869139244a16e429f8482a46b48940135221a442274a912c50d246d439e87383cb061a14ba910c027246a14342418481026a489491a850d004e1b349105235804e48d491c8483090204d4912d219193e0e6e1b386e7244a0e6a91cd235004e48de36486bb0792071c2dc84db0a5d489e36486bb244d48d601386cd17ee488664f91f78de20d9c89c86e70c2b0f1c30a86ca97ef2fdc013478f8f1e26f26f2c6cd1bc942561d08ebd8b1e253a72ec3a112b937f64e98c9f8742255a612c6cd0de20db42f686ca97f717a46ae4027804e2e3c2c2858f131d29660f083f2804f009c4de46e18bda1d4a013c027171e48ba2bcc4cf0a05009e01384270f1d009e01385790dc21e3e2c489908e931ff43fd87dd211a19742bd8e7e8dc319a425b83a112ae398466f8199212a0c141f64579971e327a206c62b0d090d5e26c8112804f023c01384d31d7a16f410bc0d521cd009e1b882170af2009c1ab85851b0e0e8461343578b1e16143a483571cba48ba1abc669084e103426e8523041e18843708ea9025625541ab83751bfa1e3a370c40d0cd2109c291862114b21b841d08d590b4213a486b4a59984a304c2d0856110211d2661183a11b09183660d858917f515e610b80270af2364c1d08c308af3085c013860d19aa11ec2bc89568c1b483c6b8457986ae1b842bc83a11b1d15e671585e90c1a1f7c2bc8748804f337c013848f23ee1242206c6c514b1009e2138669004e398466f817f212a031406c82c124fe10342819220964716245914f8b99be1ba47c5523386ce1b9c9134ffba3e63fea5c7c6cd171d47ce2c685851a6d3fee5828d429bfb13a46fe4d13a466344c6b74f9188021242689c5891a2533564e7858513852e3e3348e4294b3109c2408669004e1b1c2f6840f079249fc08c80d7099248840c1481580a6029a10bc08f042e1b3c0138815155a46c486a85dd091e124406c80330062007c20684011f2212040cb90e6902b2e3c52c8815175129668f98b8f246a47cc24784d509923fec52c8b8f19aa2e3c9194ffba3e62e3c7fd9235a46636427fdd1f3171e1244019848f01b20b1466f8ffb2467163c2c28d08a18f1644863523186620a928fac6f123e94876183869e971f085c36786f1011e009c5c78aad0bba46c4247849101b200cc018801f081a100490e8f90971f2e3c8f9922fa45e16242c28d16a45f35c42c78d0c8d531aa41ba522d832e0fc2915cc25199e0f4c6c352279f160f1a911cd770b0a362a90dc0531f9b03e40534d198b46167c6af4a79976635c42c58a78976716142c88a7097032e042c48ba2971f47cc248840d003e00c4019848f0992486c013821708f62e3c87d9223142246142ac8fcd127d2e3e8f984910802103424784c901b2085c36786f1011e2e3c10b921b23e61244206840108f6120c5d98e2b116634627e6cfcd1765489630983c697672ecc2c28ba6a443023c5508035080212e40cd848094234884508858b174548862c28591141d486e0138217243646c42478491099200cc018801f081a4884911d1271f2148868d884910066123c06c84c909aa29641628cdf074225542c28956a43f0eac1d0894ca43747cc2488401081a123c26480d9042e1b3c378808f24362e3e2ee8b8f243b12040cb86f50cce439a90dd1f3193f0eac9098c9f0b123312909c5850b1e3272905c63b0ad617dc51dd0930dd928e651c8585147547d61b38e3e971f035c5c751f3842e46c6367919d8cca390a3c6c47108d6117c82c45fb8f1a1d0c1ba8a730bf5437e324851e9fa317b4112860e9a3315648784b8f818e132453dc1e90bb929ce209812b090128d651a8a510b1e29e251ac5970b22345a46bc8d7193e165c51d48d78b1e164451a42bf857e34642cb8a7a857f163c2c88a52842f085c5c788d70cca34dc15f8fd114e616146a14fd1842e2e3c8ce42bf842e2e3c6a98217171e2e4c46b82bf21bd303633191b091af085c5c78d53171e085c46b8b93092200cc24780d9058a303246bc217171e123c26a84c91726199c46b8fd0a37734d42c48cf8a247162467f5095a12a0b1287dc663091e124426484d511ae46c25c7d123042e43ec3328b8f057e29cc8668665057e29cc10b8e430d5a47241d090c5980a161460342bf8cca431419e8665057d43ee8918217091e124406c84c909aa00cc52c82c523e6132466f90fb07422fd42c48c04a1f72e2c8dd8a0d224e43ea52cc66711ad295e52b85850b16296252bcd310b22295a891c217224625da64cc5891931448e10b9123135147ce69d919f8b1233f2891c3ab171d433669d85851a892e4619c82f4971f085c5c8896f171d2e4610b8b97219a2ab423d85d90ab22e447e6ce2b0c4a3f325bec58916f9433610b91228c1b38ac89290fe842f) (ReplayFast.packedGroup 6 0x274a458c17f078e0f24309817d1ca121f6023893d1bfa011c4e7887d008e2e8a43ec8b1008e21f468e820f0c76063c3e4872717f615a46a0487d916221f436a8d1d041e308631d8ec8982718d436d90cc90fb011c43e8dfd12792ebe210848090fb011c43e82da9163011c4588bb8967b0174219891b80660912458cdfd1761011e2c280468c2b24741d2891a87370abc3ee9292808f21dc2b589c3008e3e2c458804707361b3c286861510ee304c5a08c270db62eba458d2a112750e6e9508877008e476c458839b07423e2c610439b808e3e2c43b91db0daa4a84458839b240d2b3617e80f122390e6e2f3839a91632e2c2b38ba90ac318ec71987fd04171f2c71d4047841621dc950893b116215840238b3d1af2086c2f286252356424c2fb40478daa0eb45668ec90436011c4084acd8c4a18d456691d71af5304e36a9207175f086c1d08ec90c6a308c8d88ebc916321dc2b092a110ee24ec4588b411b06356c10d86d91d9218946bf48b1a54221dc49d9233182644d4903821b07423b243128c1e841721dc95092a3175e309449d820b04da1b543788e3f0bc60e6e10d920a84172ebc61292a3254221dc49d83ab116233443788e3f0a1a1b3c374924919be0e6c92591f7041614fc09d8483080a490a612c877254244ec9434bafa54209b45d7821b184a21dc36a83ab1996179c905513b8b1a44ea612cbaf254621dc9199158975f21dc9508baf0dee484c61292a50ff6423487f8ba6a54b18ec5d04bafa5464a849198baea54721dc9509156873b0e744a348778b0a271a30ac6e50c2a21da950cdfd2539304e36c86db182515862b089aca4970e6c91e850d161214fc8fb520f844608cc01a520d8792065c1bd51ffa1ce2f828edc87d1ab943365f68ec89b170eac5d74b9987562e625d8d20d21992e3633284b890fb009c5c68d8b23b621f45d883a1246630a28edc027171a4a326c5cb8d004e34d66c5858d1a992e3669a924b25422e3443e8f8b0b0e483c8ff4b8da54234d4925887d171a3e2c8ed52918c6a4a4484252a1a49648346a2524b8b1a492a8abd15707562d6a8abd15716dd4a7e611919d17f1492e69a924b10fa3e2c943929787424a5a850d0a12525499e4a890e7874a25da69ad2331a6a439c90692670742306e2c38c1aa4cf34d443e893ca1cf34d49198d45180e21f41d08b8c9a6b1634919887d24964a1c93391f30db21584873821b1d9216143128d34a1cf1614594487da1ce05f443e4ae787562b9a764c6ed2126063a602c3a5180938662c3897a9ad70e944d44b398b0e35aa3f3ce190fcd2c8e5918b389ae71d5c38885a69a8f26f42c3899e8d1318e418e8ec9031d0b6e6b98d468123179c40788130f961d043ee87191b920b6c32c80910d112cae59c85871655494e0479252a53b16142c6899ca24b1be48da818e8dff4a4c89286fea20f18dc8835289804e16144df4ecb8c6e3b2a048c091082611ec944529b8b0a249294bc58d2189167e2c2858d1651011e2cf8046a52b167c2d089ac8e671ccc949c5e70cb54a460c787350fa14a362c6928ca51f085447d52379542108491b52878b1a4a1a946c5851a654a2e2c28d34a513137c25952878b0a2e2a942c20f089d4a0e2028432a5031fd4089527d8cde1bd293dc5510aa6135c2de46158de2185293cc0d709fd49de289909890fb25ac43e82c503fa113a43ec0d9061a21f2939c3a71299440e23d9102a4e3134c247526f8a261b2a936c4c9091d49ae23d8413096149a609c823f06f92e8e5c68587174534e669c831b165135762c2858d1a792e3e18d8686804f009c5c78cf28d4f1fa43f387dd211a1be43538d5c8cbb1fa43ee8d1b0cb9345e68b858d0b1e33f268bcd450b26345a246c4d30919499e1d08c029b8710346e1911ea3fb200c398861a96c32d845bb4d318cc6147a679d1fd19e533d60d081a501ee02aa679ccf50b1e16146794cf599ea162469852658c9208dc28f4e8f8dae17a4747911ea4c717b411284dca4c334842a6525f84b64292655c56b1955497692d8bb90aca2e5a92dc56b0ad22e3292cc3ab075a240292bc9d30aca26a2928c3a912293a7e1ce8e9e842f032410b524d87560eb45554df18112023c05f80cd1be1357e32089129a5734ac2b2856b135134ae69585691abd492e2c28d3a96f72dec9214d2b9a56158c6a2524981160f2203ac30300e9357e2ad8d5ea4771b5436d86d7187d48e6730817d245b05841c848879112221c9215213975a15845cd518f8bd2196a013c02722d30d846fec13d06f5009e5c78027107530962d0859f17352fde2738ea496f703441624a99927a158449c483b81a62e02300ca9916f50f2e719916881a7163c2c28b7e804f2fdc2168425004e180428686e5184a034c921808b0795034e3788de501a6492443b46018c0248ec5fb8425084e1bc40138de5085a1b342ba921324721bd43028dfd107648b41e5c3c90796023491b4dfd8aea13f4917858f0b0a491c685864120f118065fb8425085a1bc40138de50d9a1bd43008dfd0a1a1b948c788770a4a136c9249237011602341e5524981a219e26fed23d1bf948e629086bb0a4a14bc91c84db2171491e2c7858509d2342a6f7c0bf019207bc6f75243a46e00d40bfc17f079148f6730817f247948fe2b189aea47b39841cd817d02c148ee5fb84270756))) (q (ReplayFast.packedGroup 6 0x34ba458c5870ac6266a440c563194d1f4e2b485618ac634a21cec39d22d21f8a1e5c36124190e6e7de8ee708ba3ee2160c39f122905f6353817c842f154c3e9854c82fb085c1b3817d15de487c1b38880842f15845bd821707360b040be88b116c20f2a458cb85042d15860be82172466487a1e5c6cf233a18ec1e591210b12465a1e5c3cb0ffa1f743e585e7031e086c5fd8b24842f0e6c36782c1233a05f45778561116222045b082170c762e843fe87cb0792065c25384131c722cca5b0c6cf004e46743788e0b0a1a1ba409d9283090522c6013856d166618ec5d087fd0fba1f2c2f38e3517f62e0a2b0d23311010f2e71986ed0756330a160c39b116205f45bd82c1079615841e5913f02f915861d5891d0ac22622458c63b02f90f2e5bd817d15de0e6c5b082c11286179c31d88b10a1a120c20985f521260f2a458c63b17421ff43e58e39082622c424142c18d9e1bc4160927c970b487c0be4b259c6a2c925c0d21f11012dee013839b0ada309c5b0caef1d3d05f61cd86cf16f605f2599cb850b122ea210bc0270bb6178410b84f30b8105f60be839b0d9e1bc45b08367166614343748e3f090610145bec5ef04120f1a599cb33073619bc8c34b3393d22ccc5b083670122261c4f689f11a1e24aa458c6bb116105f61cd86cf02fa2dee8ce860d938e16244cb436d8dba358a0bec39b0d9e1bc493e8b7b07362bbc0be83670c1a0db20bec027073615b40bf817d07912dee5778b7b004e0e6c1e4856d026a05f60be8161078e184c577839107392dee1b3839c96df2d3c10d8bc096c32bbc1ce4b5996f2086c58d42c1804e492457d83c70e920b04186852f0d76120c550842116f51d263a480470bb217842d78a269667009c3eb8aef247a0e72597c3ff089519662f3865886db1b2491a836c965313549294b1385561e4c1534aefa2d20e6a573c6271b4902460488d868e930094162456184361b54764439b8d4e15841cd836706c22c4c3f145618fc60e6c1b0836716b10e6e1cd89a50b0e270a1cdcae70b0e2ca43f1839b0e922b9c57785611b152ca65738c310fc60e6c3a48ae715de161c5b78b2f19a12bbe368919d1d9d2b9e3a4839b0fc62bbc5948b330fc62b9c5b083ab16f92d868ce86ad23912cce5778cb716d62c3c597c6d504363082594cb5915df2674368919d17011d261cd87e315de48cc3a48b138b0e455a577d2330fc60e6c3a48b5895cf0eac5c547499a821d2457385870da21a042c983a5253d2b9e6a086d1233a30142c48d6b17e91d266a091ff0da2161c8ce859319390e6e3f1839b15ce1d245778b130756161c5d54b13965e2bbe659858716651d2657387e307361d245898b2907562bba5adcd1b25252bbe31a8aef211e0f946c14b29875618d418d8d8323f52c4e5c98b2917311d26599858719621d245874ae787361f8c5738b13075648cc5b04b1396ee0e849198bee95cf0e6c3f18b1315ce161c136831b0756161c31a8027171216ac71b8b5a97132e545cd4ae795ce18d418d83ab004e2e242d58e3722992e265c48b958db237143764b138fc618d41cd8c130b0e2dbc6658b1304360e847648b9517c9304e31a8b6b19622c3c10d83a11d922f845cac6d323912e4e1d58b92965f0eac5ca439b87361f8a594c6351c66200c38c87fd0fba179c84b86870cb215ec69c439b96522cbc2c38b33073627125a0d20f1a390e6e2c389c30c6a161c609839b1681304e31a85870636360c4e44b3399a2332c6668635073738cc3fe839b078d2cbe5948d41165e161c8be4b2f9a822ca42c38b2f16660e946114b338b0e0e9459986d7183d2cce31a90cc965f161c6668c1317c92ca64d285e71af637245948b2f166618d484b8e330af647826e4c749134e18d418d89ab1b0737147194749995232cc65b865d0c6a1b547198ec90d0e0b3c3a44d7ba4ce350601387d7247934f62c389c69a770c6c20d8eca9a4f161c6674d0f8c6e0c6c32e86869863161c5894c2f9a4e3fca607c65d0d091836306888a97db2fb42c3912297db343c69e421782fa085a3f1c9c70b0e26a2048cccf167e36140488bad04360f1c15787e3252502466ac86df167e333c0bf809124560f241e3817d0c2648b2048c31b0df62fb404846a795c6009a32ec6a70af61972603c0c70b812ed65da8587233d2ed69018d3a970316244c54b5d9ad6303a57dc17d079128be5178526910f44b41e3460da13e22d2023c4f709de036a013c047004e272c02392888bf725641d0893e86db48dc2404047808e0d841b385fb06da3ffc5da436d8bf6011c1aa86c9180e0db42ac8521090604ac20988871afe249a1b6c88706da350460385fb008e0d9c57d821b074230c430686d523623b2431a8c2e910f17ec023836112790db61b68d410bf6011c1b38c9e86db011c1b085fb1a82301c1b3836d0d922d749138b8109022a8421088869a8317ec4e94c07976217ec02383671a820e8460d8c069a8317ec0238361174517ee02385fb1a8221dc1b38e5c8bf7011c1b386b506aa1b2443b8d410bf635ea6bfc21b235a37222fdc5e70bf6161490345fb843617ec1d085850b1e1fac883929e9af7350443b804706ce4a5a6add27122d935060238361184b161449d487d8d06446a023cd411f1630940238c9f10f93506612887d008e327c613ccdf0c2605fc91c4c25808e) (q (ReplayFast.packedGroup 6 0x1532254c1c5023e057a171c19b0cc61b340ce8e430dea1afc26e84a903c215dc03e83d9057a0b8c5cb82d505a60c941918333058d12a674a81a3034e022c254811900b600445afc40100692a365e8894892df12442f5840109b9153e00e8033235d0aee086814e833b0cf417a419b8cc61b34044819b033a2a344b781e50dea153c74a805504760aec89385e10ae616b42d490e4951b198c366813d0dea1b04361848124d20df43048427047602ac5ec8a8c92df25bc0ce870116be08ac11d86630d9a1bd416483230aee0f6492b8b97164a0ad44b6856712cd2d7e0ce854f8cc61b3437a86c31a3906760cd854f0d9a198c37a86c107e200440ce8b5f21f52f461d689168a9f198c2a786cd0dea1afc26e8bd10021153e02a819b0e02198c36686f50a9e07945008241057600cc89390c30781153e0cd86cd0cc61bd42a78c13a1f600422a7c19b0d9a198c37a80550e020294120802f006607ec2bb83d91a561b0c35b86c107e20e4c00881db02be430c2a7476b8ed6154a254c033005e3e9c87e419b8952066c6098ccd827a330e2408cc18d920dea609c96f033612a433186cd07521bd436084830ab2330254fc4810d761b2484581fb0725078e3668a9f0d9a2e7c93b419b92de12a438086630d9a304c0cd8cc30dea1b0c93482bb07ae0dcc0f1846507b1078e1eb8373199a078c05584b108f633462288006999b0f5c2ee8db1199711441bc4cc39986301e54a8569152115960618c0686db3b5c1b642bb89ea2f620cdc4a90112198c0cd8ccb166615945e38ba10575332e0cd84a90112198c3668cc3178e01545c28e950de92e868768e691741330e1d48cc1952a21b465ed259126532ce2c68b5a891b3484246854c9957135c8654ba997522d5a623cc97079e311a3adc6b90d8a1d6a557caab0b1a2aba653c35f0f052a7e1af8e3c833700cc609801f0cc612a42f584dd04821b341648ca71a56144c599819b057722d41d783a50ad22a7a0cdcd2b0e020d7c87686e924ae066c36583af06460acc15d88ff877a23fa653c033003e0904380857718b70f645764c31875e245a3c1c7830721304e33186cd014a304c37a84910021309e06a80d921964652610c4551e4d304e05284a90cc61b342f584dd05ca1bd4607cc0500212fc633186cd17e1301685b848e97e31b0c37a4ba1826642625c2d099172a2e82406c80d17092a3607c86a490db21b454683d1211d2f96393865a97bb0ffc5ca4bc198b60ad46754bb98ad648fa5b5c58d152349345488b6a85b7357416d412382461b2a5d4cdab056a325a5d0c13306f52e7e37490f8971338443074b83826600d2254cb89170610042548de1018e49fa5cac36306ca00d22b0c4250ac10da61b48b9497370314063867e973316b42ee4b978fee495a5cac36b00692e4e1878262971302947c88b828ac304f42b04b8598b20f545f84b838cc61b343004b7d8b4235625bdc3c10de92a361d583af15191586717837d06c600d22adc5610ab52cd659a860e956f1354300c0110de90ea63008ab715c20ea46784b718dd214541b586ca96c3142c2d18534952f422c01a81350a4121b61d783ab0c5e2a5a2b2cb3324ba0eac92e8b3310da15942b04b5b90da32d25acc0a509692cde364839293e326244f883ab12912cce5998cb50aca335a599c56919552c4691d86ec95f724ec2d1893895df38644bb447989ce11e2574c3e507ce3f7a4b9c3cf12e526be94a89bd0b4626ba569c9c90b3a26ea54ac94724a2261a490c3af11f522d64c383a392c20e8c48a4893874a0ebc47e488198960f545f0486d95920ea45cb480d87a60f445ee428d9b9a0a3c146827d1e05046e08d811d0d951d265648593158518063008bc88d4f07bc0cf465d916a21b41d388928ac32b4c8d38cd68ab72ee454a83af16e10e761e88dda83331b5c6b2417f92ee156c4bc40918d4e05f42ac8027073a0d9c048866509ea17840cc85d8812305f42ac839d0ac22034048817f1102250c1d58563197905fe4f4809182fa15641ce8561101a1d2404888810cba05fc2b183ab15d105fe2b18b108123179c0be8559073a1584406874906ce05fc59b809116ae2d5436f86370b46303c37c84651c8a203a406c6cf06ce1bc428686e91c7e120c2108b7c8cbb0d9c406865d0756158c5cf465d8756252432e85631735203631d880d0436063c3e4872716b520362b18b6c82ff0e747c589ed02fe05f42ac839d0e920d9c0488d0f13e105fe676817d073a158449080270ab21b3c3a4836702fe49243788aef1c161434374813b1ce62d6440686370cea192c7fb4aef82fa0e7457789210ab21d241b3809116b2330431b86df0b464492577c5590e9233c2490c561073a22061b38dfc8ac30e747c5817d073a15643a483670fc6221c4cd85610aba26ec4d689b70cba25e22b0c561110226ac4d3865d86361974887474986ce49240138cdf012e2bec1868748873b05f42ac8027073a199427a919d0bc2176435a81998792066430ac4b5114e1224861439d873a18548b48b808c2b18545c0839c8fef15a449046158fee18541ce47f7873a05f43fb8aef164b15a44d24aef8ad20d844d58977134e343c4ce47f78fee2e02458c5631245221e490855d12451fde1b08dfd004e15641b0924915f61f4c2d587f7110e370402347d391621f4a4cdc5690ac6) (ReplayFast.packedGroup 6 0x16042d387bf2532126424241f9877607e43bb8d9c993b17a436a8d830dda09d48fe4c99a186498262fc05d05a931760df81808e8b43d413241318e8a44c40984c4781be00e43cf425384a6186a613c45720c530861c383851f59303663690931c81301e3e587dd18da4a4c10782af05dd3016333833d0d3d2f663358ead09b9052636e8148973f02944464a678dde379252bca6714ad2bfe3348afe9137045c7d5478980c21e2215bc1af113501de15b807697330e147634ab785fa1eec38a8e5e945319ac7214a2780b63dfc0a1487f845a34723f7c05b08611f161b2837a820b04148f5475b8cc6192430746718ce228a2353c22d089d19ee297852507e20fbc301c3091bb1128e8e8869c885724dc1d68904800f0314063867a800b198c0038649000a077611a8b88800b001c33187c5000a02941188b90800b1f140038649000a128c215887f084e0772215c66309ea475434e91930961077633180070c921f1400284f51bf21a941a281dd0d9a10ac2b941dd8bb217840ee90bc885713d4352834523aa1a746fc8ab7144e2e6406d4005800e1f1421586630c923f442518005084e2e1c29186c5090204d40ac887f00690566044808f096d001600387c5094621fc33187c5000a001c32485230bd6013c2bb842b22f2027490281591a5605ee2c18f1f18423cca0accfd10a4617ac8bc8089006a013c35c86c50a3e15dc613875b02f63a2c86186771626056418884b0809f34843f784b0800b001c3e284a30856198c3248fd108460014301804e82f7056c745404f8d721b14353857702f634ac2db844b13e226bc83e906d009e116c32b9076966b42cc156417b984e05ec3b5c15b0aa6156e655855082f709a42ad8345054d001633180070c923f443e2842b0946108c35380290aee1b3474f83690ed634ac59a8663000e19247e887c502f6128c21584230d4e3a7c0c58005022e055c912400588461b342bb8e9f005210ac1b4876b0896198c3248fd105920014307404fa0fa41b42318f30800b16dc74f89f10c92198c1c88aad114a013c3a684ad135e00123b5c5150dd2056c3b58b9e90e70da45cf417b8cc6001c3248fd10f8a10ac25184230d4e047c0bd860f005215dc5ec8e9f08960e44027825f10e61d325ecc127023e05ec2bb927b0dd23a7a353c0351242022c04480bf01921a9a5d0c6bb0d7a04a2215c66308564992251c6490cc61b341a190dd0dea1a9429184a300212cd63e286cd23391f1633180070c921b343e2823116691f1636686630f892e5e1d5882681eb03d4055487f9cd221fa5c3c5eb084a148a5c2d0b5034d2df60f2916095d32ba481383eb1fc11f163e2860096d7303464e859319512d6e2c38593117900167c3901f20623f6482880e300092cce331842d24c92abe2b58848955b0e44148860f12971b1c35c83948ab742cc154436d8daa0db20cdc1e5034d01c61e8894a800f066c33180070ab608ec2278d1d06c601c22b0c42d0ac12a560df90fc9523069c0d181191b79248602d814690e713c4927486b9a322df46b8465d988e33c22a7c5ed0a9d0d262898410865b1ba493741999dae0662138cff51e6609c4806407185e60bd419682ca800f01c4003855b027a0dfc1bd90ed172e1b247b0806706921204304865d051a21cc1d2886a8ab7001c1d4ca95197a49644904071800e066c1d480710ab6495c5568577116a2a448764aad8ab6066c00383a900e2345a554c23f1709156e0cd8007075201c42ad8b33075e15a4482455b8ab6001c0cd83a900e20ebc485858d1209156e0cd80070752156c038c6630d9a1bd43618e9524d20dec68e813304560044556807105aa12e22adc0070752066c679855b21da15dc548d1e707b22a442f5842318092a4673487d904560d7c9348ba10f3a02fc06481ee8ab7001c2ad486da4e624022add273155d0ea60038c07000e066c2ad83a90cc613d425a84b908462f6493f43a98d9a198c721800707522d6c5c38b6a87530ea4548886d0b262aa25c3c59323362e1a5b5c59319452aa65548b688ab7001c2ad8cb3000e2dac2ad479d834e068c099879c977b0ad45de42d7856a0b5a606c5871931301633186cd21b612e2038c48f00e230125ecc071216d2e5e331813d246a2f645af8b9697b312043628b5f090213742889098972f10b45c2856096bf1094287848096532ca4639858918bd2ca62c2858f18b91f1660684908f3b022c01a454f8cc6153a330cb9b0d450b560478b5e85a70b548088f7905a63fc216ac661059e0b547ba46619ed20b447f7454d87a60f445784349818203441a44325856a1982182c305058d01c606c807085c70c14161423d8bd21e720cec0c324f103960e28160813303548bb408197361f12038c0c70691001e571819b0cc61b3417186f5000e0cf40ce82f1047a00448a287ed02dd001e36686630dea1b04721818b07e207840ed807d057a0c940038011180a42dc213927f090204f460640078102198c1998dcf00220acc23d8b2924a649548a080070976134c1eb869d00ca01c4072860924220dcc8dc804501310c9635f8aff064725bc00842e38336198c36682e31c861bd4191823b067a0bc4008912b22d6459a191c3f103b615dc2a684af07b20c9415e8b9705a20c8c5e8c1fd0591153635b86c1022a0d1c199801107b234849298d2b09a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ee7338f4298d7174c85c4c5381fa019c15c80db1e6e070c8f74c5185fa3d1261ccf3f18432e647a24bd788ba114476e843b1e8d2f567958fb521aa184a5cbc4cf1ea92d6e6908f4a966b49d479b4b0d9e7206d47a24b03864e0fac79d497398f6155a4b1c3450d4a040415648cf919e3c7c22e9060919f114422b8f2c9197495c464c5690ad6267a462cd1d21da230e02c81429183199c19c8dc8917f314c64783cf187d22f661c8cdd079e3222444c88917d20f54628488987a60f445ea454d98a60f4c1e88bd68a73150429c86ca8a9315245798b0307aa2c722a4c54d16020f3c58645478a8e152487a480d80e225cc4c442679112099a038c07112c51976406865c911319dc156455182ba1ba42a84885932e24d41d589749107371c7cb449d91063e6c24e8f4c9107128424b8f4a90df05745a8486789b22e4c019811290c3007c86547e18b5e1f82356c6ad0d6a0e5a42fc05122a52176200843485130a247f5828f1de90a2614382891e1521566108e1e80e301c44a64851982231ac1e78cb6905b11742288f209043119c834479d8b2a165c67c463d86860ab2124c13d24690636124818d10b219044674249831a0924044808b0b1618f40d188668c7b190442c41d38cd222f20c6c249031a00820cac089011a37da010c021011200b400c802b032a18f43ce885f0b1216140e9463d910a220c2c28df91111074e42e8df910c106562c8858b1c1e37e4464418d90aa0dc41248859005200640c6863d031605040ca81d30cca22f431d884a83a7210441b847f10a1065604780890116074c45f8fcf032a3d7a31ec2490112022c0d1881a831b0dc412480190052051c42a88590112022c0cf83710c7a21bc5008e6110362144410818d105922fe04780890116074c7c648bd884e0562124c24910ab21643208854917719ac88246258c4a22fc2c288bc8c4b16242c788c88c03199430042498c4a21641248634910722142c4888290df0eac41a463d904e0e844154249917621bc00c802b0c4a37ec12488590c4218f405f8019166922ee4378859068618f640f863d109521be066802d0d9a198c45d4635972e20d2312c625019202fc0f781e9246a04f431a8df910dd18d642c88c1109618d442a48c1819202fc31281e9246a04f4368886f019a00b433488bb9f4a1bd2437cb5b1182162445d462590d243b406480bf0c4a07ac09e8e3d10de1994679486f90d243b406480bf0c4a07ac09e886f10b2230c31a88cf0b0e2312461c8cb0b0e230a437c869011e0eec437866317c918964348e3d0c4a0eec331886e8c4b079472286651c1e1892722c8591c8a18d4431c8cb0b16218a722c8cf0b16219a312c85910ca18944314e3d811e2f960088aec8ef70b5c15a8be50ef505b631084631d6105ae0b5816d228d38463348df08be73cf42f98f468f9b02fc3e64aa78cd22a9a6fec6690a4537362138ead15fd346651d8e3894bf18ec68c4a2da396297a515ca2d18e616445154a2d8b1616145164d6f882611ec6264a39947233162c8858b198908a62f6822915fd29d68638a750b1635ba514c6cd1451372611682ee9b8b172c0d881d89b8348140d34d458b2235126ded0930bf11c06380811505e136761d6890a9b170eb44864d7b83ca176a454c4ad115116ce2d987e09ae3159c4e64d6b8662097c1554ad38c061a724d7c9af15a627521e2c359056a0f1219bc33705e9359629e84489ac71bbc57649bd91da162c4de4d5d846634723d5c01d0f5535061d5897c993f327c49e4d39846219ac3074d2f884e120a439c8730069346e71b809707e20fbc301c4db0c0516d637285b50a492d4e316909a81eb2b341418b528097012c07a4d199c7615a451d4d0f9c1615b4675c05b09050efe1ea835b077d335e334851e997b13d42584cb3811a0c340824ca991c623d41d288e0966f1aec59b42c3859a0ee41614c5399ca314c1ea8bea994719d433c84db0a492b6e18682ca95af132c2264ad5883217d2321cca30c862b6c56b862b15a92b6e312863515b5190e318863d0c863652651cca315b218dc56f4ca38c8a18fc6cf4acd807a2b3264ec02d08652f1610482c296a7490418f4acd850601ca455c70d03b1221e06180d70a01204e00d881285bf0b7c37a4813806210ca3f8c1ad178a05323dfc08505f20b3c88e476784060c2c13041a1a44a07040d040e5823e0392121c2430496004e1af805906f5003600680130ecd073e4bc81cf11d10ff633183fc8eef4814152475f8cce0bba38fc11702c51c5e857896a8e2304f487646f98dae1be237dc6c90d7a154232dc8871255172634288710be9171637485a786be0e4a2c0cfa910e2443a296c4c1037a2b32295c24d072513b63988812893f3ddc6c143fd8686192434f43bb846a1f6218ac3430c921a9434f84cf16a507e66ed91b51f5107561fc82a681e71a0437b86750bd209ac36a83a7075e1c5c64e86fb1cfe06f418a86870fd21fac3f887dd0e8e28f4715865b0c32186c262830100ca09ec07982b507b648a43ab845309da194c83d906710163cd2079c301037a07e492285810a5a0fec03284c50b8a169c3df87110e3e4a643ab875f090a13b42cb849f03aa03ca18ac6d50bd21c5c37d8e7f037a32741d783a706320c5413a861b0faa1d1c3ee87eb1c56196c20684c50b9207e4455852b07fa) (ReplayFast.packedGroup 6 0x5ae263819f1e9103a607a8f3f07160c0c0d480e902d63cec073809281d303d479f874b225209ec07a8f3f071604447a981a901aa3a14763819301d23cf47a08f4305ba21d22d0c4631e9111061818f44876b11bc76541d184120b2a0cfc4c516b504462378463039903d60e881a9033e458c07a8f4305320a5c7a98edd11fe04447a28f510e461c341da8f3b01ce0f9c0ec8dc50b863d3421f86931ea910fe06b80c30a050ed60e08cb302d503d607a821981da03a4108cf3b01363b7207ac0f507ca3d1207ac19f22c607440d482110f0a1e1c8e6870d02223b7404d829b1e763d4c0ec821901ea3d2210cc5c301363cec18981a901ae030c7a283ed071e3d442e582191e9a1a04281438f8392071c79b8db9102d086603284c710662ada07ac0f501ae035466e8268842303d475b80d51e8a0bf418f8677059a03543158f3c833f07440d4871d0eaa1e040888edd01360a5c79d8f4307d603b40ec85c31d6e074414d8f53052e3d0c04d8f3b033e06fe3b98f44833f035c06186810d063ab2088c1d102223d4c14c82951e863cf40748acc8223074475b81111e860a4479e803d0421044607a80d501d22b3433b8f3c81eb07440888edd01ea0a547a9846f1e8e11d423181bf1e9903d60888edd03a23adc79e803d01ea3d0c14c8f530422067c38e421180e603ac23784631e9a07367a381bfa1463d220cfcf450222074479e80f51e860a647a98edd007a0e0475b81a922c605ac79d80e707ce073475f8f370e460574386870f03b21bac2e1819e82d707040df8ec11e6d03d60888edd007a0e0475b81a901d201cc38e87a11e8a03a41f282fd01ea0f6c16682cf042104460e883811d6e026c14d829702d63cdc1f6811084233d041dc86108223026c79d8f4307d63d4c0d481110a52054c3a58713076a18bc4c0411181363cec7a183eb01ae044479c81c707da3d444bc82058a6611347a4411181363cec1f580ed02221c0c3f8874b0b861c4c375819f8aea3d3a0b5c1d105262c1c1c0809b1e760a5c7a183eb01da3cf475b81a901ae37546e981c507da0e341c7815d1e8a3ce40cf882f126625e447192811066260417e8f49088210fc8b782b7042208640b541d183a207ce7958edc83a33d7c10281c11e76039c02f81c91ea2071479c8f451d6e06a406180d500e61c743918725239a1dc4386870f0e2a1684130876703e607ec7a08f3d03a20c043be8f4309820b341a68f550d263d322d0c20503823cec0e48f511e8a3adc0d4838102ba241c1f383b5076207641b885a11c6e2a327afc0d5007a3cf4767c1fb04c508167958f371d9e08121e6cf531bbe3cf2102c0d504c63cec7a281bf1e723adc1028203079a3d02767cedd1d6e039c7aa8f0303f6080c79e8f41007a01cc39287151e8a07340e88ece9d6f3adc1358f2b818601f275bc0d51dba3cac7a98ddf1d6d3cae1478edc9e07035413148ff8392070c79b81cd1e750f361e688fe9d9f3d4c7678f429acb3d446b28f4a9deb1c748b188169dcf0e1c7a24ecf81ae03543488678839b3b741478f45070e3d5476e80e70352073479e803d0f3e01cc79c871d038e458c7a881530a5214cc6eb8f48839b07347aa4ec18e063ce272fcedd1e8a0fa417e80e71d823cf407a82cd0c570b3c7a082030589073676083811dba039c0e681fb1e8a06a45c98de304d63d0c1f6917b07d2260438a8713076a18ac72f4ecba1463d1a760c1cd1e8a37d47a183ed07d20e1c4a64ebd9bc63ade1438f3c9b8b03ac6e2475988ba3d222e6c30f0cf1095626c867882ef019404d8f3b035a12fc07782551e7e0e1c1f38eb702ee45c43ac85cc82ef026c79d81ad00ca054c0a68533001236e47a887570116071c17e8f431eaa03fc0bb4eb781363cec07781ad0e1a17362e681d884ab0e1c0fa826f060609543b691d921924664004814c99670e1c79b40fd861e3d5204dcf55013603f47a4409b88763d1c04d84551ea503f607e8eb6813732cc7a4809b1e893ade3ed801f216502c643090b28137026c79f80b11d813ac67888f3c9b93432c1ff8f46996703f4629d0b3003e0c863ed8f5482ab007c1ab40b181fa42b479e826b173247643c2876d245243241518f4307ca0e141818f5501623d04046830d0642035c0df81c118a6055479c4321861a023407e806719663d346e480da81633d5407e90ad1e7a0b3c190831f0d0202c41ef86f70ce93ab62818f4c824704840914e7386023d122a3cdd51ba612f425f84c11e963d247a88547089105560aa8f369cd3024c79f4e678eda43241c481529cbb019c07f80da87bb1bdc1c083b91e8a0f9c1ee4e5183160602722c1af05fa1cea180c085060246626d9c4051b6530e60358dd51ba62b340398f3d006e07ec01f8035080a3d1a03fc065097a021c077845108b237dc7a38f4f1ea201fc7a18dfb035646648ec8c38835706a40d681ab1e6e3ce429f811f02c138f60e481609c3f06bc7a24c399b623d246918f3d1872383e3bc84511e8d30e6135829b187137de043845b1ea611447a3807f1e8637ec5eb8f3b01de12fc03281b10f7644a46fb4dfb85ee0be417d8f411e7e080c14d82629bef11447a3845b1ea601443f68d2304d60a6c61c8f3c9b93031c6e3c4511d6e3d1a67cc3eb03b1337601990ca991f07ec1498262991306e47a2409b9eaa03f4187829b0135)) (q (ReplayFast.packedGroup 6 0xe0413441b382a23d440bc81b71e92041479b8023005202c47a6824f099a3cec06d81ad02023b740d985290a623ad47a741b3836e3d240828f3702a6042c6db808708ae3d2c2458f4682f3008c01480b101ba03bc06d84cd1e990546011802901620adc7a281b71e92042c0828f3702f206ec2998153238e3d54006c031010e0c0a005c00b001a110a090c1211eaa0a5c79f81051e6e06cc0a9802901620c2416181511cba024c76e41519eaa06dc7a484d509b6133c7a58f5104e63d32090c1051e6e0a5c79f83891e863d1416e82191eaa0a5c79f81051e6e06cc04181b71e9201840a98023005202c41ab92110f761dbc0a89151017a14a429985311e823d447a7812101b615942dc86f70ba60f7c1f48f3a86af06dc7a481051e6e008c01480b1097612fc06d8f4d020236fc76e874f1e750b7610c8f55052e3cfc0828f37036e3d2401880d9061a3d147a0838b036a054215bc0dd01de08647a68f4303923d5214bcf55020a05a45d0802f061e09a41b5839482a306dc7a481051e6e020c0d9810b02a6471c2988f4f0a663d4403087bb017a48448a887b7077a1c140c582b707c6054479d41b7836e05e47a2427f84f63cfa0dbc16709ae3d440828f37097606ec2658f4d01de042c0a984d11e96021c3c44179996604160a9810b0062047c79c8083020a05e47aa8309061a0c3c7a18f451e823cfc10c83bd00c609fc7a482dd1ea201bc7a581b7098a452213fc1051eaa0c247a1830f1e7e09d47a2830d1e821f0c0828f55061e3cfc031811f1e720c247a1821902f203640418153006247640da9198842322647a64179823e2c32082c1051e890486085802f09b613547a8827f1e95041608f8f390242042c0178f55020a1d440bc84db09aa0a5c7a841b5898649fc7a5417980620d5c0bc90c31e9505e608f8f39036a04840828751021600bc1088f41077a15fc0bc4357823e3ce40188121020a1d44085802f1ea249fc14bcf4b036e0ef414b430380de3d2a16ec54b06ad04167aa82c3023e3ce40da81051e7e018c041815300621d5c16e8f51060612fc25e8f491e96152c224430380623d5408f8f39036a020c0a981051e7e018c16187570052008c05884bb01b60b747a887871e9a36fc18881011e763d0c76e83e904ee0c9c340867885bb131c3ed8f488587008c01480b101ba03bc06d84cf1e990a5e7a0821187920b2a082c023005202c408280dd01de036c5cb8f4c820b0a5c7a48065023e3ce41088f45036a0e0404181531eaa04147a684bf0f7602f416183e717ae3cea161c1b502a600bc38283db1e820ee456d410584223d1414b8f491eaa056c0118029016204142678f3b01b60f9c08383ed1fd10a5e108815b00620d5c7aa427f836e0ee416541539eaa054c26784d909b613547a68f491ea23d2c139c45d1bee3b7210ec36b023e0f220a9c02905ee008c05880db02a600bc33c8263068a04466288f4280df135493f40039e7603747a1806f021206b41c0830f01620a2c1f5917b017a0f74001814d21921c8c56681110799000e0d6810b000636e4728827e842300bc13442058372473403080ef06023d0438e80090e760c0c17e8f3f1e86081476e8deb053211d47a94205852e37aa0f9c03d1bc63cf20e5c4d901620c2472e8019031a072c7a941c9861247aa0d5c1bd1e8903b6184867881cf133408080ed1e9e1744281862b1ea63d5403384cd020202c40c680db01da3d3c2e8850301363cec0d580e91e920c3c18686711e7e3d042df80e70c2e0bfc294853f1cce3cda076c0e91e9203b422f8f5281db04042668067016203b47a182a30f9a036c0e2c3091ea903b62238f3d0202133404d8f3b01da0714405826b05363cfc1f58f550d1e3d1428181af1732170c455876c838b03a47a484531e8d03a6655801f213a0ffc7a38f4d1b6211947a740e784e609e479e81151e8502c605880e71e9a03a47a480d7033f11a46e440ef81d603bc10840b181623b720bac1fd05ba0b12058c0e91e92035c06180b082a7110479f40e981ce3d3407480f588ba3b72074c0e71e9a030c6e340e781ea3cfc0748f5304fa054c0ba8f4301ce3b7407a8f3f022a308479e415381ea3cfc0d480d70eda43240e28f37033e0e247a881530a5208120e2c0f51e7e3d1418181c51e72039c76e81751e86045479e81f50eda48a43b4870701d23d4c04d8f3b0352030c06a865721660e141f381890be6007401b83db1e820b0c10e417581ea039c76e80e9039205d418982a68393030c3c9419f871e3d120bac0e703e503a60738edd01363cec07a8f3f1baa374c0ba8f4305f603b4074417581860354151869b069a424444340e981ea3cfc0ba8f5102d6067c04180091e72071479b8f4501d20e2c308417582ea072479b4175838e3ce47a280f51e7e0e2c0ba8611a26e03d479f80e71dba111c758419f81ce3b742238f3d01ea3cfc03181a90f7644a407a8f3f1e8a0e1478840e981ea3cfc0d487ce81cf3d140888f5301ea3cfc0d480d701860c0c0748f37038a07240e08f391ea23cec04180e70c223d0c34d83e7033e1d540ec85c30a05067e07a8f3f00c606a40cf461181d23cdc0e08f3b01ce04447a981a901ae030c1f4861103b2170c281862b8d1e3d52308c0e91e6e070479d80e7038a3ce404181c91ea203d479f830300c606a43aa819f8e76) (q (ReplayFast.packedGroup 6 0x2e01180dd00c23b7400580ef08ba3d32031cf4302f2008c06e80bf00c23b7400680b102be1ba41c6828b00c61c7461c406380c63d240308edd1e8601fc2318f5280ff018476e800d05163d141f282fd00460374062805f1ba6377c79e807f1e9e48647a884c703561efc6ee8f411e962f547aa407f80c2118476e4063816200340af838d02f21ba401180c71baa374c3fa90ca8047008c7a680611dba02e403f8f4907fe01fc1908f48804701fc7a480fd0046018c79f82fb043203d47a5808700c23b7402f809300fe3d2413b90a31e8e00fc88c40fd9e8a06e40de8f370e563d4207ac07f016b34847a440938046018c79f82fb0432018476e8277012602d47a2409380fe3d240308edd001a02c40b0854b1ea213047a68f55076a024a03fc07f1e9a018476e8463036503be30b81b280c703f403140e982a23d42031c0631e9a01ac0d980b1031a2e5c06d406380c601fc7a4402380463d0a04dd0910a01008e011809b1e91008e0118f5301d23d3434d8dd12146348475184b681d3054c030819f1db902e62348f468137008c0d98f4d00ff018407a40638162054c03680db005a432a011c02300c23b7403685a080473d540c680611dba02c401183091e9a036c26c875880c301fc7a480611ea602e479f861700c6026c79d80e91e8609e47a283e907da2ac2074c07f1e923d540308f53031a019c058802308b63d3205ccf5500c6026c79d830f1bd62e4c6478e1f1e82007479e9153010a01fc7a4806500c23d4c06e80ff02023d0c7a682f9059e0a1425f887c80ff01847a98f5518a604047a684d921960ffc2338f4680c701847a9818d0162018c7a180671eaa008c0e5807f1e99018e7aa80611ea6063403380631e9a040405880b90996036c189830f01d20a9a073c121030102e60318f4d0202086413580611ea6063404d8f3b00ce00340588f4901ce02e47aa84cf01b60c3c1868f3f1e823d1404281f705fe0fa40d78e650eda131c3868f5103ae062c7d781891e7103a603182108173018c7a68f4901ce170c05c40e7820201847a9818d00ce02c430b8f3f1eaa0c3c8f540b99e92018c7a6826b01ce213405c40e7898e039a05cc09b1e763d1417e806502020864722878101de1a042bc8f5480c709ac04d8f3b07d602e479b81ad01d2018c7a440e980c23d4c341821901363cec07481d90eba1c540df40e981363cec2e580e880c7018c79f80b91e6e0a4c79e81771e8902e604d8f3b07d601847a980b91c3e3d1417e816b00fd018e0308f53001a02c40318f3708b63d2464884711e9d03be10c809b1605018e0308f5300c601fe22d8f4880c7026c79d81ad05f6018c0308f530d060864135807f01de3d3c90a84bd09823592077c06108e23d4a074c0e91ea101fe0438b5a80c3026c79d807f1e6e01840d681b51e9a03bc0db826b05460a6c1508f431e7e3cf46fd83eb07123c443b691d9225243243868785029a064c193800909c61eea0dbcf55036e3d243ed801f0fd906de0da8e0f1e9906d631081b280ff188403f8f4d0367024c7aa4193843233e2073c0e71ea101fe04d8f3b1c3e01fc63d4179801a02c40b0407f817237ec04d8f3b00fe3d241f5816b9e7603bc26f800d016205842a1854b1ea2177c260884710862c5a03fc09b1e7601fc7a5800d08a23d1c033805105aa12fc03280ef016237546e983eb08b23d3c691877902c23cf413585450a761efc1048f408173026c79d800d0b96173c05c415389b23d520a8cdb108e63d3a090c3b9114104166f18f3d007a040c79d81071e9a017c06e80c51c3e04141438f5300e60a648e682631bd6151c7398f40820b041c23a8f4c81733d3c90c8f50816b3cdc0dc8b348167118423681cc8127225c7a98093099e1a3c062867881273d0c34784cf01263d3c33c821905ee0c341878f451e823cfc1c283e504ea064c8ec8785063e0b3c79e84471dba11b42308f471e920ffc3ed40938d1e133c2818f43043217442eb8f511e7605ac0d885cd1e7e018c13a8679061a3d147a083850f220c02011c1070391000e76e80b3017202ec01180930162000c1848310812700340158019005a023c7a584c30ea63d22011c06b1cd1000e79d8edd1e86008c25d80b101b6024c79f80b5000604143d8867c820b12ec05885bc816b3b740118e5e812702cc05c80bb0125008e1878f3f0e9e3d12006c031036e3d2400684bb036900360908f39020a3cdc0a9810b004600a405881511ea206ec0d98f55001a136c06d81791e9a36fc05a8f3b1d663d0a0bcc1b302a23d447aa800d02f206ec0828f3702a6042c0e28f3b035a36da0e2c1b717ae3d220d9c1c503663d520e2c219038a3d0a0d9c1bb03663cfc0828f3702a6042c1868f451e8206e41c58c70837705447a881b71e92041479b80b10a5214c47a781bb01de05e47a680d91d6906ee0828f3719123d140828f3703663cfc0a9810b07163d540068788836705447a881b306163d040428153060e3d0c10c81051e6e01847a281b90e761d5406c810b016206ec79d83e91b6e06e429483e10b7106ee0d981051e6e03640a88f51036e3d240dd85290a6231ac7a741bb83660c1c7a18219020a3cdc7a281b906163d040428153021636da0d9c1511ea205e40828f3702a6042c01781b31dba026c79d81ad1eaa00340dd41b3836606dc3ac41bb8f12) (ReplayFast.packedGroup 6 0x152e27d86a08a8f359c21e8da48a8b08b41bf44878aba269a22fc45f149e164468a43cf890e0f3c51944bfa23e22cc8c74191897e42ea097d15d0b2a47b2087cb4916aa2d5c0fc8b4e81c740747c282d1205d010602080e305a2043a04cc1c107e20262087c10f032204ba29fc52f0c061492281c1070a0514ee27a86a5096a03e428345318d92143c288920f1425141e25a8eb90961138e31385e515a9134e69786c515fd134600c8c9c878b08c419c8d3107d20f1417a44c78b5a1542262c93112e1130e51f858b199d13062c5897a897f32ac7454487879e121a1eac221045e00d21e7c3cf14820f5450a44bb81be37fa230c5d50a1a4294241412d935223d4096894688bf163c2cb8a76879f0f441e78a24888f13d435242ed85323ed41764327864e273a221c23121bd11064ee8409881224fa214c889117910261d5897e83a31af435a86c30d920742092c125030d0fae4358d8686d713a42738d02850b1b7414242798c4609e208fc36b023d0bee17d8db487d3198c8e943e788b620b218ac663062902462f8809082fb17c40be43578d620d5a1f0c5c302090f7e3328cbc87bb0cf43af436d8dee0db21edc6e50b650f362868d0e878b03ec45443bf8c6a21620ccc6d503310ee63e987e28747224c1d142c187420b021dac5eb0dc10e3e33591a4871b18ec8c5438b8cca43021bac3ff081212021adc05921d502e605c88cf08c211642298f1c817302e41ad846d08ca3c921add05908e63c6205cc0b920b50d5e35c86c70d7e06d2193d17313050c863778110863f199c87943118cd2109c5c38e770d8a17b42408aa123050c361318de30bda183a0a5c50702960372185ce6106ce444a181c66d21e50c0622882ce85ff03d421942fd8cda390a17ccea5222909ce139848285bb1b3c3d742d98a1e03d45d742cf8bca189c30c42c3813e185205cc0b920d10ade335833523450a5e1fc83c6851317dc7068218850b17a430d42838dce0e4a13fc6491a7109e62f290ff09da3a7213bcad30d4909ce2ec925f0bb5093e2a98117042d08661ac83748423198c30741e386be078a101c2030a4908261ad92448363086c3e5878b0d5217da0d6c1b10359081634686f4803b03d42f790e1003a0502101c3f107de180c297410989a60422036c06d17b907de78e849b1e3507ce7108fba808b07cc0fb8abc808700e402180451df107f600e802f028507de20b8ac483e7106c56241d991e2268c096894083af03dc05641cd80ae1cfa0e5c2b5231d072608e9142838b158c21e91df21e106fe54d823b010506ee08c8182836f014c05441b58fea112a0d9c86b1b2506c613e8288835f3b340d7863b0c5e36520d7cecd0356367a0d6c28904f609bc77f41ab8be23b34573419f80e218ec51d419380660b220c0c02f003609120bcca9b09d505de333822f1721047e730811f072905ae27586c706f9054e21484808027004c3ec415186be34745a8823902b600d2082c1050daa2722090c66d05e90446368835f0fb243b41f783f1072601646f44109880249fa082c6d90dae1b6c60f8d6d1aae03fe2d58e3681fb16c429240f58062007c0a040ef9ae2268a074c1c721f9039e1d6894481bb1aec3648394817b1b3471340bb887a187a05cc8cf08d23c9a05bc6230bca172205ac107216102ce2098d1881630d6410d83c5056a0b640c8837481271434697408786ca04cc5dd40858c5a1a12041c66b09b901fe15a83be80e318ec2fe4063847204fc1be4061945a16546a2405f806a422c5d7403d81f6029a011c66d16b1003636386b90725002e2f4877a800701c440683d307aa2592000c00b1e6e3b9c00081111e8a008c0838f4d001a3cfc001800b1e6e018476e8001017602dc06e81f300e61c741028e82801b1104000400380c23b7413f800100c23b747a282fd1d7a3d0a000c0230002000c01e8dbe80070004030805f004604240018f4b001a02d2001c00b1e6e0184262800280bf000401181071e9a00f60068f4900c23b7426080e8801b002c79b802300c212fc2638f4d1b7e000e7aa80031ea1000601180c700c23b740008f43020e024c7a64001801a018476e8001050609dc0418f3d03f63cfa000c02301ba018476e800b1e6e3d140dc80011d0a3cfa000c00d00c23b74000803d1e7a07ec0118009818a09a2000c00b1e6e3d140dc80611dba017c01180dd223200347a2800b1e6e021400080091e82018c79e81fd01063bd403f4083804603140308edd04d609dc1308f3e80ff008c06e806100e63b72031cf4500c23b74004800b1e6e06e401180dd070e02c2006cf4500fe3cfc05980831e8e00340428f410406021c7a580230182317c79e80090702002c79b81b901ba018476e80631e8602c60a691331599020e01180611dba020c7a1810708d23d32041c0b301063ce4004838100163cdc0dc802300c23b7400680b1017236fc79d83e9029a324c3a5818b017a039a05cc06108d23b72059c00b1e6e06e40308edd0702018c3848f4280c7018c011409388d23d1c22e85bb1e9101fe005824d0721018e03081051db9002e011800b020e3d340bc80611dba11cc7a785430eb1002e0bc800b1e92150c7a780611dba11cc0598f4c8017018476e8f4300c63cfc0bc852900163d4429f84611e9d002e17d80611dba09dc01184c7001606c479d8bd71b7d)))) (q (q (ReplayFast.packedGroup 6 0x13cc45986630c422e1c599818d1fa200d4859893101aa055c33f8aad0d3d24c60c68621117923fe2c585971a0d233e12f80da9167067427a8889000a23fa406c621170e1b340c685230d8a1afc35c880c8c03222400286630c4218041e288b28f3b18bc3ce48bd9ad6036a459c889033a001445e88b28c032224002819d0c42233c33186cd105a13d48f8860091ff191c31789fb0b2e2afa467c6470c5e1e744fd48bd8c42215a459ced90c5e46ea456c9af113f3e1c7988fc7188e3f623b5c15b0729098e1318b9324391cae2f682630019133e1d788da83b3029c6418660833b222433181d9115a06743108fd1031a0d7c11a90a70c1e0df42f587cf0fdd067644481d9115a067444f43fd8dd21daa0cec663031a18841a183fd0d4a067426787950e5522860c686210a3e183c216875483b3222445691d703b208d444fc62f108725041d5898083b3222431086631712222433186211142001444f88ab177205142db88430c5e07623bcd1f90ef2147a456c6470c5e243a455c42718aa34ba454c7050bd6078a450c89f11120014444809314ad227e44486630c4215dc21385230d7e227633190f29133378c1f741918bd6064227cc4f909e2036a44bd0e1023503f637380fc91171994726853a911318ec31789d68f9b1f344d848878b26265243ac875134521f6378868c90eb15744d948738b26292a42bc82d0cca13d48f8853a90a743845b8484d87562e72423c033003e0912422c0e50721210e4d78f9c907f14342ab48339b1624fa418c563120d1f3e09f87ce8dd70d9c37541cd8962073425a482f8b0e1634639482d8cca4702414c24721d9205e1e68816904333ac290481d8c7625fa40cc3cd0ada205e21987e4901b0d6c240480b937615744d547f1830a45823f6c24b07251f4e71b84db012d1f3e09b80348f9b15744d047c38b2a161c53447bf831a1a0a3ddc25d04460aa23dbc7250fb11ece27a8121004643bc73e47b183ce1e861a083f48f230d8468e823307922d9c08c81428f131c0c1cf47878a621482223c665088d09ce28682728f0b15b43f242739c1615b4139478189ea17822d8c13d0b611df615a87328b6316c4290477b866a1ddc8aa45af80ba1c0a18fc6ef063d0b0e2d782c28ce719cc04b477590d2080a3b9cca30a5d1dc63e487272525048e0918390825304a40a98034892f031c06b81e8816b02d41fa40d181a23a4c24b84a11dc51dbe07e90fc8c2f185c0d2476d8912140a3b4c2a90f660a9a028c2a9054e01443d941a18342155c2ba475f818637820d0c4a9034116c609e8cc0887710ec6e0418383fa0df208fc6e71cc238dc08f85b1030516e607c80ac802f005c2dc432d802e0cb21adc01706b514c600b85308a7f005c29f43d5802e0f5213bc01704ed0c4600b83108ebb005c8df4179802e05e20dfc017037d054600b81508393005c0e44759802e45d23abc0171b65017e00b805e8eab005c54d4717802e1c5a338c0170ce10b5600b82d48ea3005c54f474f802e2aa20f1c01703c51d2e00b8a968e77005c5174737802e2e522b0c0170ac1011e00b804686d3005c1b4472b802e4392392c017241d1c7600b8aa68e2b005c8c24713802e3762386c01711591c2600b87b08e0f005c8714705802e4262359c0170d65036e00b80da806b005c01a4703802e422a37bc7dd0fa91bae73080e507291b8617e80908d6b086c14446a18cda434219fc66521a10b0e00b8df909ea19942d8833f0d420b0c33846b18dde1a322e5c5cb031d0c8637383208d5b19b405282f28b97172c3e8469388fe3132101c01704051a0e00b8d1a8cf7005c33d436f86de0d840a04677802e2d0230bca95034d184633484b8873f108424142fb8eea0bea123c01702722e0a120d1150c822fda0fbc11702c1048e091816081a307dc76f40c188ae4012033c5e916a5005e060801715c6185a012c2e9034d005e422885700ce185c00b83430626214c73a86410ad61a2c3f587c70dda1b6c01240c19032162c41f4017802e2072035c23b0cd62e22034c5e52341019e1f78616804b01ac0348e70802f09ac74a806b00ce005c01280c1051a184444e86f50c0e1a4c32a40c184d63a5406880c100d6019c00b802504822bb4744867703590906123826b1d2a01ac033888b04820e7c0d6889f1d121a0a123c06b00d20e4412346338c660df2354c13d0c66284a2e7c13d0b9e284a349ce95002e00941208603048919de17386770699091e1d388288483005c012824704811a363328aec8d071a0c37a42479d2a005c012889d048d1a0e03580690d591846308827b1cd519de6f282448caf424c7434635827a1202319c6c9090118ae33590f28c3f04f42534121814a048230bc06b00d20e444188857074a20a2308c0671cd609bc13a8ef68c07199c57645f38bca188c2fa40b18f921f443cc87350e6e02c22efc5df0c6618fc6cb45df95b2189c56e45db87ce3cbc613906a8bab0b9c87945cf8d9214820cfc419033d0f9e74d83e71e51173633484271d5d06f60de8d728b971cd416b45c98b1a4a2a2ddc455104112be08a84af07e90c76832906f08a241e2149c29323f10c5e18b831d16a916e68458480865b0cb443941f39c4207cc7ac84a11f8516ce56f8a8b06362ad20e1c5e1038617622d6c58f0b2e23b22d0c9ed0af326142a8c3ab1289) (q (ReplayFast.packedGroup 6 0x17a492283551a3a083c11a8c6d17d108263e58aa90bd225dc4bc850904122594227820f046a31b451d461d8c9234c221dca3f142e162450d43838a6218d21bcd1bd11bd094e2f4825280e3203400d86ed0ffa1f2c1c18b811172333411f8379041e104c0388a3a86f30e0c406801b0dda200c39887fd0f9614c409e823f0902104c597843b0c3a257471c8c15060210f41bc82dd17fa162460e461d986638e461d423f846a08fa1fcc2ef05ea0fe43bb4383959a203400d86ed0ff6200c39883a51552260c4bc85e9087a18741c186ab0a1625ea38ec58b1275177e57f81d3114237320dfca49148d018e71781bf01061b1c0314301986e30cc61a806718290216180808482a71b240a9431186222a7a1e2c64907890e361c685de8ac321d438e423f8ac2092411f49f584922a2a462c4f5171914c61248530888719ac22148758bd627d2317c50f175d071631781c48dc70d7c462430d860e0c32318c87513c903ce31880f28623074c18841bf9c2606fa033c6e300cd1d3e3a7896291a7139c844471f8b162dfa12cc05b0f69058e38f87c502c502a62a2813f0d4e0cd412c88d301523ed451649698ad225da2b0c2490ac1259e4b3855d12d10cde11688b885e719b404f833685db014c02682ed054902a619a8545045a22e409f88d305da452c05440a38cda08b42a2887f06c62c143da80a305ea2ab41794b058d5a0484556c3290595096611682591f6a234e43f822d054a481485988d3018a0742526caad149910de202805b086d262e20d8419131528b61168a2d11a52c0e36880632505146e36584050a361fba288c6c90a22143c392837c95cf14c45d789fa8c8f158c4bc43cf948215241e785970c8d290652085971949008605f80c903de00824e2c9c50b0a27424d3c569134d2b7e47b858b13912976559895c91e729742ca88f294bb29742c58d3694ab158c2b48a550b1634a256ccdef13f521062c2884095ab1b245d7815295a709244fd842119992b364aa858b11c1287e50f858b18392b16604858d18511e1e124813d0f0d2afe3e7872506fd054e1b187cf02a61cda55ed0210f464032020c04120652ace1d28982905f167c5598b05056a20ba559cab3056a318c2c28c64957343142c68c1a956f4a3469f4ab3a3e6350a4ffcaf50b2a27fa558c6c90a22143c33b4a6d955a29b42c48a4c955b162c2cb8d08952f0e94470859112ad2a561e8905692bf189424184a70a1e1f3a3e1c7c313411aa61a78266847f04f43548481047e2a521a9ca9712bd0b961728352952f0e9c4894a898e6e19da3cec79d196d121e24389b6915719a44554a498b0a292245fc8bf23d2297245fc5950b2e33ea0bbc8ef0b2e264a050c0a102ed15362a688be84cf099c1554a6187de0fc40ed870694b7341467b85891a65203636b880c94a70e845e14a3786c22fea0ecc05503b1207640e894c94332f0458e49fb92c608cc1118246932b1b241b2821692c734741bf81390e6d091e39b824706f524c61d2897d0b1a25da463c8c714c2164c52948c78b2a165c67f48c3946e16548db488991120e94459c9510b2a2382444cca90b2a25da439ca150b2a2f823cec79d161d20764c1891d00fe25923cecc4b00fe32c2323cc4900fe3282320c361118e113a31dcd1d06f6060446145cd81aa0b144b5418386c6060a15ec2bd17ea165c50c42bd8b2a164c50b41d592621654459401b803619044ca401b952e075400d862f0c76055c54d838d1866475c40e41d582ae1884057806b071902be460822d0672075200dc5cd0f3a18bc3238a97031a18844448663170e006c05787370579203636c86db182d0af68808aed151227ec55f8779012a0af22e6c79d152e258c3328621084e1734698813710191e763178aad0f3a21cc52d4aad94ae199454b86211ac6215a554c3a513012a9e2c4858f1ad92a7e33184f5084e111c25c8c831a610f1633383c495371b3433190d100092886605859514412a5e31789410c5e055c1d0895a952b08ac3814a8b827a2d7c2e785210a221c1253dce0b01ea205a537c95f074a2612527ca7b149e16245374a7b8b2e162c6854a778aca1772534c42506c61f3a4a2c95f074225120b6c16d1d1a3c642338f2494cf24041d288fc887306343108438947f165c2c58bf891f723f41d088fa94671cdc3e7837a918f231c1e34963946618ec4b14a238b2a288a51dc3a512fd28ce8eb838c8b6b16d46044a2f85ea28b690282ac92c7055c4ac881d874a20723dfc569134118062c38cc68b6b161c60e415792c622242da83bb02ae1efc300459f8b3e2caa21cc43901b527d62118dfc8237046c0a1496382ae16d40c6868312c60ebc6af49638c8227d22dac15714ce22221edc5b507b619cc4b180da88731d7427d84388a2b14541fe46018c821802512c4271bf927d63238ab293e71b3433490d093c7144411249b18a1e40a24d5c3352351055e3208157132b18bc4f146018c5e1802112c237044a00d2498cab90b2e27d2459c59313e522862f585ed0f9d1cae6fe85cd0d721b1c1ca811702c20354395460199c22efa26dc4970bb906768af893682af2224002819d0cc618840ab86a50d3a22848eb83450c02035c26d8a7a914322240ab86210cc61a7436687790c0213545bd46018c42198c251401b803610b440688a082af22240ce860109f6) (ReplayFast.packedGroup 6 0xdfa3b3c6c708211d766458b4c8eb72b0c23f8ace8e73191438fc62d15b91bde2ca858711d51b6e63382b51659196603386f70395180615a8b308bf316542c38a708b6b140c88883f483e334741bd805903e116663048a691a391526867911084b309641bf453b8eba0fa229ac75506d238fa25fc563107903ee25f80fb00aa477424bcd010b1629121efc3df24fe430c24b91c4802f005c6e642c389ea0b0c2ee4229954e341c2c28d1081f716242cb8a6323ba29aa02ac8ff1495005e0e984270cd22d7c8bc8055002e08a405380c701f649fc86c452d926a162449d451f963e2812284d1c309ea0f7c0e19190857b0af42cb871e89ef13dc2cb8589140d13de501858b164112fe36c83e10b16162452244bd897a283c2c38a0c897b16542c58b8a89331f2c3ee8e3924d61962242cc750b0e319a1e7c60119590ed627a861523850e8e2cc873909090e0e4fc858b15950dd636b86d91975071636c81c486df083c2fc435187ca1a1a19bd165014e13dc2f0430f861e14ba178c089017e032c1a882f0864b15a425f430189d23a9216acab7251a2ce215eca0b0b12283a0e2c5e90389077643a87050ac101be0a9837a80c72974031806f03ba15a44a841dd80de018c2ac8acd0b622e02037c3a500de25a4031406f874a0af40ee88e3170201bc11a85df0b2e25d215ec1dd00c615644fa8b8084a7158c4c68589135907761d281dc849f093c2cb858b131d093e475858911c9082e38e88de83bb082c0318559003625fc0ee824f0f0a1f5c1e68e0b0826262471c87c907421e643938933103a16c41b78bfb130107760ee806284170e940318969074a082c5c080630ab220d41278785079a01bc43f86bd00da2652127c64700c5082e03183a503bb15ac4be41bd8ac626320d0c56311d103a656a837a80c7018c0748893129903a603180e8832b194c28f413b8aee085a078cccd049210943a740e9874601ba059c13b026a1d5203fc76712d501c673e82d5004501be1d3890080c7018c4ae806300e2006c03f80b3034201bc0ca8b81046a06f4074880301e21c640ee89fe837b06f42ef887283bb25445c78a2280df01c403f80b3034206540378063170208d43ad86c50d720af42b68e0b079a093c09b83b4837b28542cb8bde80df198c324853b105a21d403741a180c62e040388195016601fc4598e130f0a0f34212873710fd065603180b300fe01c400d80e90ffa1f2c4448785082638e450f40f18ada024c21d40b380c601fc54b80b281d339044ad40b397ce164450a407f80c601c400d8b8101d2372c03f80b30fae2c443fe88030ff61f7438c908d12a206540d081dd037a082c0e5831b01e1082e5808549211d06566e581950416161c5c78c2284172bd42c38af883bb082c5ed41a195e62fbc5f58301179502ce03f8071170203a46e5806304d6006c16687d71622200c3fd8719211a02cc35381a10b26028c0ee420b987a0e7462241dd979a2ffc1ce8c008343302c5e7839d182102ce448889517de02cc5f941959b96222c5f0407f80c601c45c080e9034201fc6e5801b12a2164c2c381950fbe1f1c7208b110d622ffa0cac6d117f21ebc57c8011183e2f4c23d832480ff01c45c080e90342372c031807f03290686368822d1d2e0ce43338121181d03a60318ab900c62e0400d823f0706104c0748337034243c44ad41a18ffa200c3e587191c72285c5f440e98036018c5c081dd004e01c412b8249027a143445c89fb15ce0dec119803106ea33d435e80e9034107761c18413047e0c7c4ac923b1a3106f65c78af0832b05f42da40f19b0630fa059cd83211e39fc296868480c7018c559407f846a1d6c2f586630c92429c43e87ef16e9019644b814280c703c41d2807103ba02cc5c0823500c6177c00d86db0dda1fec84687fd0fba1e6c032807f11ae290433a856d0f0a423c73f8f9120ea0f3c2bd83610a69018e03180f180ca2222031c0b30cd62e040ca823500c610b42128e2f151101fe3eb8a3880cb0e9400d86db03ba1bb43fe87dd0f3602cc0388529170208fc24c85091262170c3ce888b00fe082c2c388030e321cc43fe87dd0db6006c2f49181097e094c34286190c361a1c51e8a1901e212f40328ff9037a423a03fcb1919de01fc62b479d8f3a28dc657488b86c2161c29acbfb199114263eb87dd004e14242c68b1519a6072c6274509961e32bc0e58c4a893308fc11a866b032a2f1c3a7842316d5082e672854d211d077605986630c9207745c040b39476006c36d86ed0ffa082c0594301856a12fa059d0e717020e9436d8071003628ec1808ca9198a02cc3c2430181660e0a104ce2b09321a12038c07112ba2acc038c071003608242b988a11702203437688030e621c6418085090a6a286c537806712b514d600d880d0dda1ff43248777165e41bc54d888b180610f4605450986022e0445080710a12254c4a845098c9202ba180c01b101a1bb43fd87b910061cc43fe87cb114201c42b9830112a238ec60a8c330a12164c29a8bfd0b36470c5624301901a0c0452f895087f3199c19c83f8943730645c78af6942f30dc5c78afc92a729bc43f895312b60d542848e8e91170af43ee8595144216342f4888b143925de183826891430e9410447778cc6429a104d13900e2006c37687fd0f9644e400d8b8104122f845f18beb0a12))) (q (ReplayFast.packedGroup 6 0xac434e8aec80ef087c02082fb02c607d466180a900e60f8c25683b30456184420f816d089211346eb80d9018e0d34146891100ee006c38f89ec80ef419c79a846900ee3f141c4900a883f0b1416480c501aa036438b43b792ba0e9c4f443b38c860ac4576866f097612ca17dc1f50082330c054807307c60e04190821f076608d411586110cea22640b6844d0892036406382c5069a0a34488807701a23cd400d8ac280ef228c4508077003611bc23a875b20bd01de8338469205e402c80e807705f50ece0b68449096619bc57682b106e6119c1eb421f91ca010a0fac64b046a194a039cc832401010e02086d100e61f6468e837f0d860d8c434813f146607d416e80430a3a0ffc5768e230e9a1f041db41f5808201cc68e836306fe04fc05487d910d228cc361804314d21084075404380e6347436480410aea120a01fc0c1007e24d42ed826f03ea010c10f87630eca1c3c38d83b307120e6c77584a1083d0f7644b920087633a9c77440738762475c1d880410aea044c1ec82dd015201cc6f28b3c80e70f74020857500e50f761d8857502261a621dbc3f5219e1e5201fc0c111d200fa1d8c0410aea044c1db823510e606bc32583b11e662cbc74843b78aea010405483e306e2194c039805d165e0f7445583b687bb194c089838d03023b141258f33201a1d3413d843f02c227e2039c07307ba04fc1bb822b106226c431f4831a0521aec38187238726032c767469d8976225a31fc86914650b8611584251465099605f80cb0699060e02e851d100d02a602083e30da20dc405481831c5e1f6468e844f06fe3edc0b186c30d7a0d8c132863f0dea02f432781ad071a124c1f782e113f214741f1832b05c2328c1f88c5d0bae419c82b8f3508d2402c7eb8189203918fe68e836306fe04fc3ec8869146615d4329806b07ba2cbc21083b68abf242c2c2890883073edc020823b01521b44327838d030512ee224816c892720c448a43f389fa05b21eec38d07610ede27e874c8763044c506418385621bd417383ee82ab10846f887ce82272ee42af40739982124a01fc3b70e1e1c8c1d88073097600fc1c48f5680830104089815503064584130d17f06fd060e40e81558082475c089844f07de010408987d9030626d41f983dd04c205543318b8884c30b241dc85730d5e09840f5844703ae0b4c27b43dd87ba2b6c60243f38226113c0208113136a0ee42b983f282ab044c4da8041068e0ee42b982710c7e1d34597874d08921fc4022866509661a740aa80a68fe3419483084751e3d18fe1ec88f284e309c431f801b13b90fce0c18a0105921f641f983e306e225f40d689f90036245234cc3ef07b221521f9c6af07e5016e02d811a851f016c21a41138082044c3f891f8822701048eb89b507e227ac2b980410d320a3c331863b06c6091400f81130e991a66020828f0d320fba4f5cfb70081044e08990f7219d270e0f38670936b0fbc0208697051f15cc147491b89ea1a6437a926d078123ce36887c08f4701640ff86cb06b617ac12243b184f61e8c1d8870f0e4612ec7b884691ee52346800838711a123ae4758389070a3eca475cc791ff9215634b8aec8f6b354c20b8d24818303044754041808223ca3c8c95d10aa26d44e185a313d514fe48d8434895b37d41f740418da217e400d857307720104256897d0a7e34741bf86c30d7a1b1c026811a8a7f09ac1f1837105260a84111822d0f220b244fc44ad903a01062fc83b90ae6006c1f183710a7e1ed4135897d142a2cbc46b8259046a088c116842f086a1e4401882c90e9a050c0c3902113f212b47cf8fdb1bc601047c44a15877215cc50647b5942a09642b983b907b21ed45018a14886310c427e8a0f87fe1d323dac53f0ae60ee41ec87b5141e28562fc83b9003615cc29f8a0c941f10bc26bcaed0956135a3dac5f90772006c2b9853f0f6a283c12c83b90ae63ccc832817b08d241e42a484cb0a060fca507c6d1141a0174217843500661a841224a0d9e6641940bd846915ae41e2505c031003e050a3dac53f0bf20ee42b9801b0cea420229fc5f90772192c329823516960eec88088690f6a1af402d8bc70cd20fbc52183f10a7e006c58880fb90061cc407d495392a60fc20f5c0c501aa07aa503c66908462f1a502c4fd1bda0772501c60b15d927fe79a906708ae41ca4fccfc9201a0e2455e498f830a37ca4bec16306be07c24b5c4cb0a0517e62fc89a892a7040c0f580d5069925463fa820125010a3e1dc8c5a84fb0a3c79a827d1e190a3e147827b201d25362eb83f4926b3bec77e84511df123ae4758f08850f0a1c13d8fec92630b9c57649019c5a063a475cf0508a23c1a474c27b01830304234845d20050306060900880773dbc2348f6c807300ec01c80008bb73b7c77284511dc105b60b685da91cb175c1f840eb8cde2bb2039c3b70e1e1c8c03984bb01d63e0c22b8f7c91bf11a422b8fc091af016c02e837e916712ec450c8a108d211d47c048a19f0a11bc7be47a78b063a6226bc5d90e9a135c3d34805820e201244bc66f1f9a12ca44ac3d719960dca448c793216604fc1bf488ba2ca1e8405348898a3a01be210806e8abf274c2af89b890e713f46f6882d9562120c2908421026e19de0a98676903b479c8fc837e8fdf19a487947df81b2031c8678e148f3b37d43578d1d1cae) (q (ReplayFast.packedGroup 6 0x3e520c3c65107e505e60c1807580ea11b42328f2e80eb3c84239906280bb0124797904d205e3f1403a900a8093012427284e91581012656884e7157500fe0c28260804b00fc012898f06fd00fe012803f027245fc8f387a12165009601f8049004a06ec12488891999009601f8ae3007e01242b7813d199a22e4078916906f6204c3618aed004a07841758616804b04f41bd86c315da333446b802507e901260bc803f0092066c571805d084638443a7405d8092083402e803f033601bc21a83ff15c6044c1ec818703c901be124813d00dd083601f819b030e05e4571837f026608347088560841b012446b803f0b9e061c1dc83d9033610d41ff81e58e9a12ac576419b809200fc0cd89f5030e05e457188d70861066e21784d10f5604f42e785af0a41061e0248179007e2b8c0cd81870c12108c7088962833705e401f804903361814571811318b5066e32a8787085d012601f81790c3e066c1dc8049041a43b40998ae303c908360cd8049007e187c1dc817915c621a43a7803103cb28140c14049807e187c0f290e91a560f640cd8e6d033600fc30f81e521d234ac0bc80b9041a440435e8daf1bae149c024420d82f2194a0fac2c70419079601f8ae3007e187c69583d902f213f4736819b807e2b8c01f861f0772061c0c18187007e187c1dc81790b6a132c0bd418782f2192a0c1c7f10306119c2348f3283073cb4237907882f3060c0bc803f0ae615d40c382491111061e0f28a9b16fa061c5008b3c830f04f40cd805703ca284c3618a0121e6061c6f04179830600fc54d81f5027a173c0bc852083eb00fc54d8183077210bc1ec868c8307060c01f8ccd03772b8c2b7418785d229620c1c03f03062a6c7db818703762b5c0fa83431bae1a8a0fac847089506ee0c1803f199a0ee40bd4187807e060c66683b907b22bb43328a9b0fb234741b1817b15ae1fc431e83b9008a06b40c386af0d45061e4338270830700fc6668ae31a561a620bcc6c10a1e017416e843282d70d841e485cd0375058e0b5813f02f103ee2eb816c81533f142348fbe80832a8c20c8a9c807f010401f8891103a0d04494407791ae023c2008a3280e7433c1f840498b6e01244d790768093491c4e884e71321010e0ef83f4807f010405480730fb234741bf88690d860d8c09f8aed146600fc2108a690cde475c039844f0fb20dfc02080a910d2347401f8a690a3a0d8c164816307c60dc40c18651035a124c1c689f8807f01cc68e86c315da1af43ec886903ea012415482a50d2e0cbc0c3803f09aa19ec886403f808602a403987d910d201041bf813f1a3a0d8c519804903ea0a9403b81870d862bb415486970c42222c36484830ab20fdc22782c90d7a058c28b83710c9617c42ef844907c649c4293803f01f629b20c3c077009207d403982a5065e010c0208d1d0d862bb415486970c4202a41bf813f11161b2424185590fb221a41b18a33089e0b2436386bd02c638bc0c3841104aa36bc29387910966087c07dc19901f61bb210fc4b300f225841c488d080930fbc0fa80731a3a1b0c57687d902c61b440248de5040a1a5c0d6838d11aa23f2024c0730fb2347435e8869040602a4021807300823474364848311ca1b1c361837f07e21fe402484eb0765012603980410caa177c52780a9008601cc3ec844f07e2079c1a680d900823474364848306fe202432a85df091e17c4310830905ee1b0c3fc81f511ca0c4c2ac83630592058c1b88049076e2442024c21f1e023c8c7778f0d009209bc1c48eba843f0a1c47e803b1b06245a0fac04100e634743618aed06fe04fc36387d9015201dc0c183ef06860a64275869c83071e741f740778082010c0398d1d0d922394241407380ee475c039403b80f20e2447a89971256025401d407983e629446308b271a1a0ad40b88fa280e702a40fa886900ee0104021807300ba01e4170805d167a201c19b821e80f314740c18bf106f501ce0fa84ad00ee0104368807309061b042878de500f20e342258a0d02da124c3e0828c80f33794328407380ee010c0548041198607d40b186d100e601e41f740e187120e6c46f83b080f3038403c88471bca0dcc1eb847d19a101e64628491095a23141e090f3040a1a5c13e891111fa01e43ad88d100360e1482b41f580ee010402180a921da04dc03981f50a3a087c12191d71679090e6f28609084a0ac40c68704843f19941da41f586be01dc0fa8de50d6e080644c839283eb02a402081f500ee475c021807701521b444238651089605b4070c91b129901de020807700ba038443482e1015203844348041008601dc02e821f0402088c4168a330cde10045f2420180ba087c59e864f0c860ac426b40e180ee0104876813701c2182430584250e0a2bb40c682b081c3010403b90ed026e02a4190804300ba087c3258243044606bc1588aed0cde12ac21085e10bb208040704243808202a4021807700ba087c32590ed026e0d7c59e82430c860ac457684ab03861e0a10fc51d21da0dec43486c30e6e222457684250cdd01de02080430152330c09b807300ee120c28781f510d22ac438284830a1e1aec3608aed03ea087c2258cc3027e091432183b30cde00ac277867b0cea160c79a421f8c0e19543378869105907d624186bb0d82044203bc0a90082330c09f81f5043e01dc11a81af07de) (ReplayFast.packedGroup 6 0x1ec411a826b00b2320c6fa802507c60fc412d81df01b616a413981430062042c08c84351eba22946e7803701f6155201bc5290e7a06bc09881bb029e44cc459400f87de026405e80391a3a1af41f886c9004a0dfc12d8973089e202404c8e55067606dc3688041001e1b1c32a86430092027c08d805b008a00dc7c08fd31f7e3c8481f9007070a037c3cf409f8ada1e141ff881681330fbc1bf8d1d0da2010435e86c9048621a43638039004a0fc412d897300da1e14430811a80830fbc19a832f06fe486c2278d1d06c60b8c01c87b110d20d9435e86c9004a1f5c1f8825b1012077c4b980db0e7a3484222806d0fb632ac134810d157e1bec3108559008212cc189821f149e360c4634041896622fa01cc041007201e61f786c31a3a1adc6f18392808300e43618d1d07de320c1bd80250082475c70386b70de61b04008826104de34842bb851d097213c404c83ee808300e43618d1d008208b411d8655058d010601c8e070d860dec68e80590d6e1b04012804104460044130826f1a4215dc28e8a3301522252020c95307dd00e604f8fb700820094374835f01a201043ec809f154a089c01c866d004a1ba41af90ed0da2143409b815502b203ac2a48078813f0094020801321da1f6401c809f23ae03a204fc6e906be1b440a980b503e2027c08d41538da2143409b81ff0f46074c12240e98082009436883bb01d2214c37140e980820eec32581af0fb2088c190802506be00e471f85ef0842102c33a89fe816b0d7c31d409986660cf404c8706813f15dc0c840418082295a039c2430a05010601c80250d1a010403988690ca63484074809f06f601b4754409f804a348434686d1027e04dc0ee809f21961d4c11387de813f10844238445016a223404f809a81d321a4012837f1a3a177c09f806d02a611142da80b5896212cc33683dc80e7010401c868d004a14343688869105a22242a08eab026e01cc1ad83770fe901ce2ef864b07de0cbc0864041807221a4074886900721a340398041026e194c012850d024a152421f815f02c6222405a90a482c715241f68c830a06090c264888c824b1d34444816c81d707fc3d187570d960d6c336840f0961010632980250a1a0dfc68e8e2f10d204fc35e86c706c6265401a8889008102a624485b480e700e4346802510d220b44448eab026e01cc11a87250c960fbc197834102da10fc858815f0eb220fc35c834880e721a44168889004a143468e85df0d8e054c325804188220fbc3b6816c8073009401c86e906be004c87687d90da201043fa8073195615dc08d81f1217501ce1af86e90da21fd4286813703fe1d4a020c07309fa00e402090ed0ca603aa03cc3931bc60fb2020c039077601cc0d7864b00e613f401c8aa50642010486781eb0cfa01d6839907b08ba3cd2020c0390fb2010414883f4808300e41af8399004900ee1c488fc8073290c1f78041065e21a41a080a9004a00ec11182331466111406d81a908160ffc0398235035e0a7c28b8d21066a02b418984fd0a521b441b8807502f214e42a0854306ee19ec0b18039132d00ee012850d015234841f78041066a0d04056832f10d20c4c03984fd0da2113c1bf8d1d021a04fc35e806d0e6e188414c8255024a2f1424184450ab2150c33d816312c227a403c803b07123c320b1cb1110061c6422f868b09d20dac2c588ec815302a452140eb82da09243a640a980820fbc19780730152043411a833501d504c67878f0b1de2062478a410d9a3a0aa41b18268815300942868869053e192c1bf8d1d0b3204fc35e86c70e6e09841a440418082290a035c577119604c2024cd1d035a0d8c357404187de01cc012879d0ca601041bf837b10d20d940cd8049040a0cac11c8737088a19e413e855e80930104434837f00e60dec1b2819b02190106039865307de009409f8137008201ac132875500920ddc53481628093194c03582650a1a13f43688d1d0e0a1094814853902d90106039865307de1e7427e80250c8607cc35e836306ee21a43e781ad030e0ffc024817920163cbc831854301520e2402041f380e60fbc09f81370ca613f401286d11a3a07cc10282270ea61fd41ff854102f108161218847219507ce039810d87de1b443de810c83372d7c38241878ca604dc28682170a3a058c0c3410d967a061a068c1f1072901ce01286d107de0d0c19e834700e61f64876801306be1ba419080d10aee07c431d819102350346374835f0da2143471f813703fe1e8c12280cd0cc617fc27f84a280e7290c03983ef068600942868347067a21a419980db040a0dec35e809900da120201cc19b03e6034401c810c80db235c036409981320fc43898556840b0fbc1a1833d06660d1c43480db01321e74012820d0da20fc438982eb05ee09246f28aed040a1a5c13e838d11fa06ec1c3905685ef432c01983ff12bd0bae2aa82491bca19440b642e98b162422106c3ef0da20832170c25b0f8a057a163c6430561095e12b88cb07b10aee507843484e309c42bb8178850f133428041318caa04c2138c50d0c6909be690821700623262130cd5b00621242124c51d144d003e183800e84870364063834c841b1f0427e417982f2060c23b846b08e23c720bdc17b0b063a843d341e594fa162c6bb41bb81523bb2098c4fd085e060a086c10d02620aea0cdc49d1106))))) (q (q (q (ReplayFast.packedGroup 6 0x12e0258b84808b00cc164800f00c633343bb865d008a34d2001c00f021a018c00180ab00de2ec205ac58d1b1d02ae086800f00c602e2022d041202e106c07d4003821a00e4007800700061924368804508020ffc217801111721a541509049209e117478b404580c6333468b40398066001c007810d015602d40c9810110ea0344209806f0072415c80b811b008900e62a684290c4e00e208dc6270c6e1d746d040fb9aa618046344045808a16346338d4919ce2cb2068c10d000e02ac6668003006602d40c9882f202d000e0078002816b08b458240ab821a02d41ff80aa816b003c0868063000e02d411f865d01f502d608680d1002202d4368814e816b04040688007021a003c666811b1a3a08d405a40e18d761ae420840b589fa03842148183016a106c8334101800e0404086414f885e04f42a2927c82371b243b34101801e018c32e864b047e03ee2bb88cb20a90386070814f206e119c82140e1a08e054c82640d188020434055cccd19e5001e086800701a20044070810d001e2b64086800701a20ffc666867500662b6c460800f00c619740198adb07fe007c26c800502c640e48098b9b0cfe1eb4055830920763dec812849b05a22c9a068c08f080e27ea003c00701a20044070c68d0ce90346086808f13f6003c0318401017333345d84007817208b41fc80068173043408d90d30022001c05c85b1000a10bc0bd80d101c102e62d886d10d1e1924465842f01720624012837f1a3a031406180c702661b2435e8bc502be0402003c10d023616c446584fd01f6001c01240fb801e000c07d411b801e04346f789fb023608b445c85768237007c018810d001e15dc2ba813d199a14c41bd811b19ea1af42ab8b9b038e37840f781a68237046c0af875f034d062605c82a101c104060c484fd09fe1a3c080817a8313003c05c80e1240a00fc151829b05422ba447582d315e503860c4878d01c2418c22c905c83130c742dd906108b6416a070c46508a641aa060c0e10181061e18d858082cf192c0d7905682c7058c0b38d4c8307214444083d107a62f3a0bcc2ad12ee0aa20bad03d202a1ed40b186db02cf105c20d8d1e82c7106420d8cfc82ab2d7465a415388a240fa0a7c45b08aa40ea088c7af0221049606a809b024904ee14b82aa8263003c41a882b074a2162092c64b04cd046e0e082e08223018c5da410d801e018c085c8f50207162c4e340fba0963c4c22e904481d703ac47a40f1884219da075c597132d03a6420884881bf162c2c88d0281a3040401240bd8c961da205ac54d0c4e10a2054c9dd0ad6272a04fc94f0b1e255a04dc0d501860d3a04cc4a90791021e0c78fa91b4501fe37b88e680f3159c41c40739a96161c6ba406d9d9231b44f0406b9506162c6c2405d90d606cc1f5859d1ad1016e94d8926809b117c51a8d83057d00963c990b3009a0dfa007c025001e045401f83f4806f1fd42a94025801e0dfc8bf83f5001e1fcc1bf400f801e1f6401286e906be0802007c00f15c6003c01280370d860dec09e80418aee095a01bc00f004a00dc301804101e208ec0438e6f1c261acc68e896307fe1af409d404190d200dc166800f031601048b486a70c96232c2bb806b0c8601fc799900d014a09ec024cdbb1f110106007803700b6223c020804907e9016e4b182270472091a024c00f03b60b840f08037004a1b440198031003e012471480710136036416540498a26190c32a86d109fa01ac09e837b0d7a1d14146805c808300dc447800f0da2424403585d5117100de01b800f1cda03c4679403b857605e201bc3ef001e009401d8041006e0d0c02d837b027214fc02486d10f8209c202dc00f10d200dc01d8343108e298406b86bd0d920604020802502be15dc2ad813a8093215401bc03b0082003c012803706f604e4024853f00e61954138404987c60dc4135832f053e37d4465857702ea06bc80689f9204212a47ed818920a500de01d8869008200da022cc29190236245a18e171b1900de1b280368083003c09e8ccd22d20dec46b806f06ca0b9430b403b90d2003c01288b906fe34744b181330d921af401d813b088a298201dc00f1a3a0dfc0998869117200de01b802480730b5441790a11ff500de35e86c9119615dc09d896b00da192c0c1400f806e01e40074037801e1b0c1bd86b70d8200e401280111a420fc412d8972801f0fbc012800f0dd20d7c3ec8039006e04443c28e5504762c0a01bc6e906be1f640f88de3072d003e1f78039001e00941a1833d10d20fc40ef879d0e0e16a413980371bca0b8436887af167a18ec36486bd12e61364328838d04fa0114833403780720094007886907e2077c38385a904e613cc17086d10f5e0d0c12c8de50ca20e3402481bb008a23f41c3903e801f00e4012800f006e3954116823b095a1954321804107ea0a340ef82e100b610bc022900700763efa02dc56d0fae118404f874c8083003c498803787de21a401b804106f61af4364800f007200947058df507e2040c0ef834d05c20c244b982051cda194c13e81d48083009401c837b0f620cbc00783650e4a1af436483f103be036c170844512e500de01b8243001e01641bb8869007200943eb83f104b6010473688051406194c3c2816d02ce050a020c655108e18ec2b68461102e08140924037801e21a414f832f0072) (ReplayFast.packedGroup 6 0x18a012c02507760402012c101004a0d7c5b383c902320312012c10102ae0d7c03280c1004a010401e802b005900f638886e90cca0d7c36890ed027e04dc029877f007a01cc21084b70fb202bc72d4073806a1c9412e813b0f75014e8768137023a1c44374835f0f6e10845c687d900e60762020c0650202055c060802500a6232402040538dd219941af805321da1ac468e8aed0272034485980af856201ce14a839280a71994007805321da02e450583de808304040128065018219940ab835f00e634742bb8aed00820a847694073804a01940608665020215dc029d0ed141602bc07b917900a6050a022ce5b0399009603280c10cca040400780ef0e2200942ac8bb909ea1ac43c081c301a207a2012c0650182040407787110cca003c01284f50d62034404c8045027e02e405388c4808b0404388806509ea1994358800f00960112012c06501820404077838104d615d408e8025011600640148089017e0324859816100e50096388866506be43b409f8025029e09741c986b9044648c40fa414f827e1e243e7411d8cca4622077c0650182003c08e8d2b09ea1ac4077411d80ca0304332810106be003c2b9811d09ea37e48e18781038609dc35880d1013243b40998d1d052a329a08ec101023a0d7c68e820f02ae0b540cc815e82771a6c152411d81821ac403240f981fa19c205ac0a7016a03461a280d0814f029c07c80d0818304040608711049d03060808105041e030408e87bf02ae2fb409d8c6d0f9242343938b250ad21be4715857b133904760ab814e81ff15a447340ef8ab205fc32d89671336202c3e685d907a20ad42cd86fe8183040406080ff19e5030608086e70dde0414119822306be1b4407780c121da04cc141843712a20a4c2b9817a81df0414080835f052a0a0a060ca55020204140ab820f1486030436c86d707c2161c69640c182a61f0a047c2d310f2162443d4079908a0f22039c5b711590196080835f00ca030403987d9044601e4016c02d011e17bc0088e3e80f343b411181370dd20d7c368807900ee00443ab40798a1a01e2060c073097e0414119822300e6040403285590e0643b43e7839f04a501e62ac848280cb01cc0808157001e019403c86e9239201cc3df8073134e003c080815700e601941af807f1a3a083c060807921da04cc11181390dd219d42ac811d109e03bc4c081c9098e192c3fb8b2521fa0c6c4808fdd0b9615fc63b411d8a560522060c9e7131231b43e5892d13de1fa45c7407981824a1408e4065820248cc080835f1aba01cc080835f001e019468e820f02f205f403c87d7109105f6080807306be347411186e70dde156436889fb065a1fd488b85ab1195019608086e70dde1b4403290ec82f3259c4cd87cd02fe196c0bc848682d31b9c5a3411d8f9a05fc32d8487030e18c207bc11d07f90306405896702fe196c243863101820e72062c35f089e088c062864104be1e0a039c0730202041407b8157041e1c440b1815f0dae1b544f340f7820248cc08086e70dde01cc388815706be003c3688105041e088c11981690e061b2c2f1816302b21f5c53a8a2b147203dc4e28179856a4a420b4c157005a17bc71f886302d217940ac417582e23f520b4c8650b1623320b1c9bf0b1623ba0acc5f70e52200c09886ec820b1f640804073820201fc00781052466055c0be816310061c6403983cf171e05620b1ce331c8236620afc6ed0ffa1f2c036410582020d7c68e820f001e055c0828485079e05640af8e4113ad057e3fe874100e60c6c16b89d882b32cb42c38b3a820b054c36b85c9020a161c4d141538dda3b243fe87cb18da35e42c38d4e829f04ec6068a5a8277221c8dd41318dae1b644d9411b8d0a440c8c041118bca186a086c68509be1262084c00f1952162c4bd83a512a90406007806281f724942c588dc81ef249c2c888dc81a32e6c2a540c78a1a0e7c3e78b08818b035416283c6818314145c740b98a3a02ba025c04b0a0e12d407b8a76816b13d425c885d0a0d01160ac8044815f282c14740ab8ab21f940894099838607a42f0406f9b622b5c26d844c80971004245810909b649fa022c511090100e68c684b6804b47943bf90b3004a12d4063842124fd00968f2877f0971000e368810d000600e402290d50c821b441b0844f10fa0cc406286f11bca0f2c04c9169001e018c217802502761a5414a89610bc217742b9853d0181011608680030da200e403780450f5e37e4361801113f60dec200813d0ae61422022c00f021a011411a822d04662f4403780630cba012c09e837b19ea0d540b4897113d224ac11e89e480df003c08680030da200e4031865d00de19943d78df909ea004415989fb09124814453406f801e000c08680631b962ed2025c42f0ae60ee40ba4045821a00e468e86c31172003c3688110807f1ebc5da40398072007e1b0844f021a003c11a820f10fe45a4031801e8073043401c813113f500e633a810d001e018c32e8167047e08d45038bb48067009401f877f14ed00260bc87690012009200fc9ed13ba26a44958d3b130d001e6aa85871b09000e086800306c221fc0134003821a003c56c8003007202bc007810d00720014003800300c6197400f802d00660b2402283ff0806012c69a9057202e189c05a80fa809704f429088890096415c82484631e2d)) (q (ReplayFast.packedGroup 6 0x3d43aa92210de6183c14c809a80ab43a402a8d7a81eb10b4212853481c303840268559013e041407a825281c303fc026c09f07de013407086ef0dce025c09e8125153618ac09b4125813e0fbc07086e7012e04f41848125067a328a09ec3090686328a092c09f01c20fbc3738125026f099410141258a9e04da070c04d07de00140708107866a19ac0ca833b020d038602681250036009c07787fd0fba344c1148b290bd2380c070412595c60132083c85f0cd61b344b78b7a80ab041c143404d87de027c092804d0dce025c1848772809b04941f7831300360154026413b8de20d9c8e4810f0d7238fa02ac09f020a3b5408e8199024a0152006c691001904960928ed4801b0844186800c826f1b9c04b830919460d0c3488b93001a0842094c5dd0bc215b42b241278b2e266202ac055149d03d62868b09104203d2092c663064643ca08ece0b079a14342b680f581ea0ff40a0410f86ce337c309807882033ed41c940f38d721b1c0b4877281df38cc72089e681cf10ac2b38d9d24b5028e0738912813f03bc04f80ef020a028a078c56b127903be05c80e395c6018a070cb230b1e161459040c7951e16245494083810602cc5ec40c591f60e9c1d6892e8187077c4e140c18b8e1a1205cc105014f10ec1d082bc80ab09045268055038a125a051c3a11075026e32991e70562146a039c3af13062604079898480df00b40018c311311012e37386ea806f24341d7897e805b00b4373835f000600dc66f8deb0725012672c8b9e806f01bc0258049027201cc01b802d06be1bbc0018e5504960a0a039c9f3006f00b40378037000619cc767809a806f0124025813d19e601cc037802d00921b9c1af86ef0da243443378797006e04cc3eb80c0806f1bbc0d2876f0062049c01b407380de00b402486e706be000c02581330e4608ac11d86e706be1bbc00186d111521e8c1418f0303ee0372029c1390fd9009601285b2809301cc01686e706be1bbc00180a300a601bc0fd8ecf0196029c02480b58096282c0a840a786be1dac4544053814601cc01686e706be1bbc71f820700a614ba051c02d01371b9c2d34087906e165c40d4073809600b4373835f000601bc14183951d9e03540fb406f8fb200b2030c0030da21ea2029c003172501460eb8f5b0bc1012e876802c8093000c31d4047916a0116449886c804b0c5c6768317004900f63b8818e806f07fc3ff402d801e00b2019c0491e6500b600188b5005a0ebc939402d8006299a012c319163500260048906803f2b0c2cb89fc801716144fb40098aba2412003c0470969000e001800707762a9405c802500121c4404880728013000c00387d9044643b4552816a800f02e400186d1233a007c001c0b9001e1b44004802d0016012c001835f21da0eec3ec86e90272088c0038665006637bc41481c90aee03dc12b832d0fea011401b911709e205742de403381721f641af80330725001e0078025005a012c00187d9041e2a941dd8006801700b405c8025001e012c0018aa507761f64107800b176219943ec835f15da00cc66c400b801636b46768c9516aa367c6d4836d07a21df2005c00b1636336c6718c5919d23ea415a87708017002c01e805100a6369c6d1836d07a21cca029cfa90f921f448468735073a42145ab4051801600f45d483d1021e07e415a8da2807b3234585803d0c4621c45c7404b805a02e405180b90d6200b4012800f00a20eec3ec820f000d002e6438d971692002c6cd40078096349c00385871afa31f459f8d8100170c6c0054051804a00b40078d3d02a9012e6348d5100a232d2016c0b915a60026025802d0012000c55280250172021c11a823300c2199405a404b805a00240018025001e012c3ec806f04be0a5402980cd031a236445788b70cfe2a52029c00300de097c05c835f154a014c43784f880df1714001404b80de021c11982230012000c552802d01721994007809b09ea029c02584b8813700942ba8859029d00ce1488295088d00b601285f90012000c1af8033004a02e406187d9044600b453c856d018d00ce01285f900de021c05c80c3026e00240128675001e000c552835f035e192c53c84c30066026c148903507ca059a061c2350bbd021e00480ee80df0314004c0090d6202e2004c0090da21a8405c4051966235346aa8d530636188c2e5403d991a321c7d48c9480130094028802500de08d4107800906be1b9c377800f0da200f40d7864b036a030c07180e108260e4c04382930f960f9c88440e3950632546c2854702e903862fe87cb0fd2130c5c780408187321c53e8d971aee35840b8843d1fa901be3ec800980120094028c7d714f10026004802514f1002601285f90012088c05c8101004a003c36881af0c96261c061811d00a204dc3e7814f00d6010407890d1032601bc18d80e102da479414e902d2056114407140e18ba21294070852480a3144456a8050823b02fc06587930d51030e0618793024901463178165227a04a2004c10100a204fc0048d1c820327cc05c40f785260e4a04dc2ab01361e0a077c7d900050316876800281831b9c1ca8e3d0a4902be2c2897a80a30df431986bd06c602bc325805080130d7c1b1864b001102e6012860c815f0c3c1344073a42e3532032c2510a5d0106504858b167d00f689e81c70a4900960078025154a) (q (ReplayFast.packedGroup 6 0x3e420c91a113e1021607f8843026215e488f87fd10061f2c3988719010a17ca050c00702ae02cc083884301da39043fe87cb0bca38d4442857510061c641df83a9018e112c837843d02be15e419c816501420524110812082cb07b40e78fe682bf17942748fa90bea41e4345820f08260c4c156877f094d01de12f83290555004633387d9044e1e1487980770021056e05c859700cd02d67648593134902c61af8d1d044e02d2038c13300e1001e2f88651000e02c40af8fb701330ce4333800302ae210c2f286d702ca13d40ad82f305ea048404c92050ab20a94376824d23f9056e00188430dae17940ab820f02b606742b4841b1b7a1bb20b2c0030672199c442816505de0bd490282a50b264824879819c82cb000c42186d70cce083c0ad819d0ad2067a0adc22f0442000c08e856d21e61c5400840b1911e000c05880b382ca041a058c0b30cda000c0ab86cf020e15ac0af8339067e210c4f880ef0dae200c39880b105ea4814152824d050a03820acc035021b0da40ad8b508163000c0ab809b841e3b2407040698b1e2212003c007016226ac0588069000e17c404d815902bd026e00180ff00d219b40ab918913e238cc3fe809b0672210c60380e08137000c07f815700d219b48c489f11c66200c38c87fd013615e2058c5f101622ee40038069021a15d41ec8003020e0c0c0b2c58d033901a600381651356000c44280690b260672034c003083203fc0ab815f063e210c03489f082cb02cc7db815f8be2192a059c003016622120acc3390f65043615182a10241001e447800681633edc325409b821a0382003c00301fe055c2f8864b0136210c19c85e502b2057c00389f11c6620443fe88030b361f2c39891c3238a186c2b9824d07222cdc85f889b090202c415240078cce0efc0ab86e70ce61f8416180fd0e1a03840038d6f1189057e001815482b3000c42185e501fe055c017820f02b1055651c83ab142104660528c7f0232068a094c00f003604a20a4c0c70e95034e64f909501a504a606f814915c604a20a4d1d7018904a60948ec3128a127c2b58c9e825321a41f7820306261b945dc8945101a049e37688030e32443a092ce3310061c6439887fd0f961b542f28e87081a114430c4123a50e2e8a08cc1191241047e35b880082132b341d084bc81bf042456683a10415037613a81488163104c1b7400b8706164400540878162063a017c087005d019e4ba83af120500be01780671109030e32b8e408173133c471408f91860ebc0ea406780ce021e3ec80b880cf00bc2cb872c80a317943a18747225e31b2017c02f0b5a037a017c15f0fb20494447802f02be01443d887d301fa1f5c03f86cf01e6021c06d405180a2049c47b4051801a05dc0288ed500ce048c017815f09ee023c10d81571c661ff43e58c6d0251023e0ab800d034206f445880950436192c7b5405182be1f6415e403d8ad224da017c15f02ae1f640068fb700a2047c0178833007a0eb44848589120500be0af80510ce603f47db811f005e025c71b87d70fb200341a180dd07da075c2e980c30772023a028c15f0fb20144092c2bd075a240c2cb88da80a3057c7db81570fb20034091805100ce05dc15e812504a638cc09487fd0bca1f2c2fb821b09c6247a092c92d11ee26644f389bb087a086c20c80951eca2cbc7b3405182be1f647db8123068600340a2842f0ae60ee40288e4b1f32264c20b89a080a30034217857307720554028898b185d048e0af87d9001a059476a40f38dce1bbc12f80f3024503761a181651c6e03f43e9867307da079c2e98e4901ba04920b2c56d14f5057e0af800f0189057e0af83a10875057e00182bc82bb000c4a241558a3e164c8f1413fa11a43fa09ecafb21fe2502094c8ff11e10496290882105fe120a082c003103903d60188514818f143c1cf40ad884e1caa04fc05905d9018603087a4807b250c04f803d042a031a01ec03d12020ad45b1847f16c9027e572858915d5019e7ad81d7025202b2013c5b91eb61984056400d801a027c082813d02ba009c54d8885077e210c2bc80830dae019c12040e1a27e250a013c15d027a003404f8105075222141df88430dae05542bc802701fe0902013c15d001a041401388850f0a02ce2c78106804f027c09e815d001a04141d483bf02aa006c0138067824a04fc07f40278826210c36b88850dda200c39787310e32009c03380f502be0382033c3ab0aa202cc0338942804f210c36b86ed0ffa1f741df8885027e009c2c4826d1a26072c594415f88f2456a0aac663000a2ccc30e86491fa21b9c33983db084a1d2c2ba80fd02a905760068105033a164c44241558fc21cec384853a827f1094216850d0dd215b424683fd027d054e10485e9230218641fd857b074504fe21280110a6903860708b6c827b003408281378e5a165c4424125820a15ac083cd41127903fe2b18647075624e207accbf1c4a326a076ccb907562a6206fc0df037d03865bb8b6908f22dca059c9b71246234c4c6409b8db21b5c426837480ab1b140598480809b42a44a1402f9f6a0744165802f0f05003604f804d0fa6025c00680ed07dd003604f804d012e1b9c33183ef027a0032026c3ef01c20014083804d0ab20fbc070800500aa027c00d86cd004e0c144648aaf177202ac3748b09085a109409a83690e96) (ReplayFast.packedGroup 6 0x3b6c0308853017a3fdc126825d16de017c36e812b022202443ea85850fba364464281cb168902762ba886b022616dc76882dd0cea41fa04dc007245d02660b085c11c9e473c06d4091975a35f463e8b3f0bca1ad2046cae3023900ee94e8d46804716144e0401d800e1f8c0388003000e17c4367803b0dd2382c3c289e9138e023401180870de20d9c8fa8405003a1b8440c40238006001c4f287850826047431386932142313444282b508f613d4011892a811b001c001803b00e2271c4f487d713e21e1420989ed13ca06ac2f98c4d0f9215ec09f403b8076001c00186cf138e162c2c4872d0dc2221201dc007000626e4038808d0dce03f404886730fc2036c4e3858b0b121cb4442803b1c6d02464f489e50dde021c36789ed138e162444290910cb224aa046c007000626e403889f113ca27a404689c70b46162487f8885101e13d4332862709310236003800313ca27c44dc89ed138e168c21e8278810f131462c4071800e01b643b89d280b7086c043402b8f921f2c84687e9005501363f38b8e80570d446ed40218cca13e406d838b0a0d00566c985851b0d001e003801500b617c400c802b048a1f64010804d0029016e0108015000601361df80499c0a386a010c0e9002b0054007804900fe0054571802080930054010804915c604740d0858b0ac626b2024c00702ae016c038806d00922a3436a8ec9009901b610d928e80b7016c00a8021000e01b457180fa80db055c71987fd0f961b54571820b043601b202dc01500421b3c02d87d7012e1f4c07e87b101f203cc06d405b804200545718ade8043005400780150d06008446480210246008400381570b3e0b6c71987fd0f9606c473c8519133a16144cf4021802a1a0c010805b000e15ac493405b804203c4003821b0ab2055c2b58bb9161204ac4e7813b0bce0a244b640218042016c042c93b0b0a24f202dc3ad0abd0086003802100b500ce5d38dc317550086042802102ae00548eb8033093e2eda019c157002a161424f8baa8043055c71987fb0f721ff43e586d5043600cc0108c6d135e052c4d94085939216144ea407192320eb447c400b80160eb450840498d06005603880150092000c26080b880e300540248003075e0ba405c4049802a000c3888aef075e24142c38908807713ec332809d0c2900be3968595023a067200ac02f002a1304396402f8756005438e872c802b00bc0ce80151c3100be01d8015005e382c3c2812b082625ec024858911090126003891d01c20244499896506b235fa01dc0ff002a24cc003891d02ae00ec4bc87fd1ec500ee3e58157043631b442140218f9606c45398e78802b00540ce83ab1749005600383ab123200bc0ab80150fae1e144f8841301c238e449d852d0f9202448468799098a2ef42be8e7a802b03fc1d589390db2001c48c8823104a055c1c086ed0ffa1fec3cd87dd211a1ee449d850b007627c402584c501c200842f38ec9056a107420a86ab0426197c1ae857b0afe005429b83c3219206e40a6403b875604f2019c7cb036239e409584131d562c22017c107015e041c1d58c2480431bb43fe87cb1a3239e44a14007805e003c019808d004200bc0018049005e00b401987d9000600a40ab800721da016405f91530562216c36a80cd0112022c10786d10be2019c0428143016a3a5c0d18559019e00ea024c66d1bf20bc2019c02f0fb2000c00381570be20264055866d009200cc57684af056101263ec822721da01641af86e901621b4412380710efe0ac439f80488067001c017810502ae02641dc85731e661b443ec80210156026c10782cd0166062c0528033075e0a2c4c28581130102ce04c807e815700bc0078099005e1f64113820f21da01641af80030da2001c0ab806f00ce1b5408282b101560cb42f185f70e52200c7198969075e164c48240ab8772067a04dc7af088e04541584099805e1b440038157020a0ac48488085805e003c3888084804300bc007802f00060084336806701561c4404d4021813200bc001808d05e20dc40104099805e01bc36a87d9041e0d7c00186d1000e055c04c8711015602cc3748aed05fa0ac40808700816734ac7648ffa815700bc03786d50fb2083c00181570156019a04cc02f00de1b543ec8227041e43b40038157013202cc505815103da34ac2b88ec9064e3f9a059c1ed0fb2089c10790ed00b20d7c36881571466053c21085591d920c9c7298fe3020a15d477986e90fea115c7f240ab919202d2050c0030137165c05c4099805e0216001815a805f021404d8ae300fe001c04280990136055c050802f07dd028636786f505620fc40f3807c805f19b4173802e813702147db815701420c4c19a80a301361b5c05580e7024d02ae04280a1066a026c2f28fb701460cac18981570166443c3f487eb0f961f1c2fa80ef082602aa059c6e71946025a050c3ef010901de1178221030a01dc050810d07a9028631781971cc5026e48783ad128102664478085813602141d48157108602642bc80a1033a15a420d80c281431b5c3eb878513e2104c0928e87016e1f2422c8721059d026e42181070ad643c43fe87cb09c6221433688030e321b5c1d4815702aa029405085790672026c09040a189d23ea4843868a810b028442185e501fe02141df83a9000e055c3338339088e1a9434f888509f6)))) (q (q (ReplayFast.packedGroup 6 0x274c09680531f260de45bc400b8d9a08c415b877b24121bd2000c0010022002c44285890065002e0008011000e10244f98001000e00442048015000a000400885790022000400b8043110a27c436a81570016139c12090d70ad2166c026819c80870004008800b000e102400b80410061005e00a80010022001c20480050002004400b888513e2055c07f8e3310061c642bc81571c49005e00a8001000e00442048005000200442bc8017006306742c38032802f00040038011081219a407f89f10daa055c21388430056038200ac01100021cb42c580328023002c571824f00162b8c008807f0cd2109c16c9179002e486c900401180162b8c00381628003004400083a88023002c57186830022010c1f8800b011a051409680010062079c33186cd0029010e0058011011a04b40008031025e02340a286cd0cd2194c3bc82de802b01f416f40118bf20fc400580310022005433186cd18261bd200ac1e709ea109c3088815002d00460058031000201840f389ed00fa194c056864507de090c855844d100a01d2000c01100161f5c01880430c9200440058015000a047442b80008087002c0188015002227b44f289f10dba010c442804f89ce1c2c2cd8051009b15b43c2850d0ec238c2021c7e3008315b404940278dfa43fa000c88512561cb40a2812d0001004600887e2803b112456b8b2f096100460188015001601043248663062200444dc892b13ca221421e801d000a1cb401380951bce379200ec92b0c921b9c07e87e10ce6007403289e90872021c15a90188083010401889f30c19010600a89b913e227b449589e51dae18b40208b8f009a1fac1e88747010e02ec1b3824d00f1010600a800b13ca00c44f689f113723b5c0208f8f031618b428b85c3092a109c02a8aff046e1d4409a822507ee33a48ee80590faa16942d187dd074638aa020c1030e5900c600389dc802b002c00a80310fae01041a186490cc60c5402183e901a21e4c27988bc80832b8c08e8bb515c604740a2812d0fae1b3433486751c121bd2018c00b002a2b8c0038a7d006201aa00ac00b002a0d0c021805d0c920fa427984fb00bd00560058ae300ba17e4075810f0d0619a421382d924c6013c33a82c900822a0453f8a3114ca005450440418b1635642c5867505b2013c6c080411afa005463e405d80162b8c02e406b8b2a353202ec00703c9000604a800123ca16e48d982ac802b10f400a404b881a171c87f402b8dda200c38c811a801701b400580231b3a24f2011c00b00da01ac083400b80da002c2c2803280171a0c03680230056012c002800b00d9008e0368023014600ae015805d000a01ac0aa806c80d7475c02ec0231389016636f90ff09da4772029c8cb0aee26a40f6872d028a3ec44c3402380a601b41d680231279014e011890b0046014c08386830046351c011878f0046014c02c89d5139a26f40c586d50a2e055c01f855901de370c40887fd1006138466a87dd0e621c640a94059800e272a029c02313a5012e00388328047008c2c28877006725ec1d5893a80471a0c01584e90b0a008c885856b0d0200ca011c04b0ad613a46e18022809716146c38585009635f4274862d0d0a1fa43c5858f0b0a2ec45d98d0d1d02109c02a8669025613748fa820f043231f2025c58509d20db402e870b1af900fe06384d313c634ba015c585000e26fa00fc0072445005615a901a80230d5c5978522800f001c42c807706be00b400a80070be2007c374800f00221c443ec90ed0272083c01f8651044e014c04c802b0cce098c1c9403f8dd201dc1af80150be21fb2008c01500ee007c1af85f1002202c431d4011802a01dc038801f001e00b400385f1007e00443ec8643041e00aa01fc071003e0f3400a80770dd20d7c2f887ed0fb1007e03b802d0da2005400385f100d6007c38887d90096083c35b803f0c8602643d78748807f00fc01540518b2626a200fc06b002a17c403d838d000e01dc016835f002a007c3ec820f044e00e435b8603005727b401589e90d120144678401f800e01dc016835f0da200542f8809b0fb201648f3824b07261adc3d7801f0ca20a34040827c81371934012834b012100ae55a8ae100562b7204cc62913c9024633a903480a30144671407ba1da01de00a83a900d7001c0388ae3021501864fe858b159d014e5648587159d012e1af804b21da00e411387d880a318e436e80510fd61a1c14080dc805700ac636404b86be014c025837d0302016e1c98ecf072a03540b0405386be1f6402990ec809707f401cc39507263c0c0fb4021807213f200ac00710b2005200ec7d70095005600e8015000e2ec4571807e802b007400a80070062223c010403180060232010cae301d61a0c02d834309ea199406880430042141c06c927f0062026202dc0030d0617c4571813b035e016c1b6806b0c9619d41f1826b0702059c03b80d70086113403090731fba03940e38fcb210614cc4dc40778be22b8c341867502ce000c09d81af00b60db4035864b07c609ac1c0913d1fba0fbc030c313060a1a1c81187eb077a01ec3a38c8d017631ba02fc8cf1625016e5ab8dab150a2f2402d8c96802b0074341801d000e026c00a8a790be2027402f83351c5204847db83ed0c9601da02fd1d7027629e400a809d0a1a2a8437486cf000617c433a81af0c96) (q (ReplayFast.packedGroup 5 0x5400287d9002608ac00881e2800b00041af8003002e1f64876813300b61b9c004800b000a0032004c0210002000c00b8711001600343a7801d02fe0ebc004401d8fb2003400f806f00060d7c876813300b6055c36987110dda200c38c801d00ce01cc2c98ac7150e2e3c55540218002000c00b87d906be43b4099805b0dce002c00680050002000c00b87d906be43b4099805b00161b9c006801f00450076001865310e9005e00080210006003c00b808f002e008409740178002003c00a801d0042005c001802500ce003c0504025800608ac1af80390d6e003c016801f113a008e329834b004a27b439c80908043000400a8017003a08ac334835f0006047c01c401f84761f6200ec7d90001005e8768000802b0004005800d8006001c01b89dc8017003c000c001001a19ac366800b002a1de41d486831f6e1bd433a816e802b000400583a91f6e194a006c00b000e0032008c5eb02b1003641989dc8017001c0058023001a2df454d8440801b00040058007078a005a005c00b0002004400a89ab003a00cc118800d0af2210c02086ad033a03841578324803b00040088015135616840008011002a26ac005801d110a00cc02686cd0cd643444f886dd009d00760088001006600544d5804d0462048435689e906260abc3168687229e463a00ac01100160054017801d002a04da00ec033002a002c00880410e5a16544d44011800200440ab801d0462003400f80a51176008200fc0110002002c00e801f02ae00860838579108615ac18090f0803b004400389db000e110434189df0daa055c4e580a909d20be2008c00100660084008806913a50046000800b0066008411882f30062232c2bb801101ea048400e856106520a640b982b9072100c657f86bf0fdd008611882b70cd61dec12e825f14520b2a00fc66b04621dec12f825d056e1ba418582ca803b02943368119152239f41798020801700040058667067200741188649145d007600e80070812002c7db8000803b002c000801d15360f1200ec01d0016000400384410672001c8d481e4803b007c005800104fe17b42218667067208c417a80570bd600d432482a7071e3ed410e894a8017000401986cd046219ac00e800d21a2002c4f8804d0b4222144dc836d09ce18b486b85a3138d007601980010cd608c4366800b009a16843168031003a434409089f10626010c1dc85730cea41c421e8d831371010e2138082806300cc000800b008600c42fc4043800208c42138dcd15fe335c36386b90dd6010a026c84313c9010e1c983950532045c04f8140801719ac0054033800e005e2208015911e0002008c14503da) (ReplayFast.packedGroup 4 0x1a00cc063004a0064571802080330064373802d014d00664f9801880431b9c00c802d13e6034a00cc02d0031005600a8021004f004c036402580021dd2011c00101c500861d080070006002200fc1d3007d00760008044801b00040ae8352800f007c49f852d13e600344a38007127e0214296801d0082250449c894912762bec0138b60803f251c003c5f10032001a00ec5590ac600f404989388013001c00780088033000400bc1290bf50056009800112ae20ac00a800712c204a44ac858f0b22253c4708a25084e015200ac03b0027004c00b801511e9005e08180158026000406f401395c6001a004c001018a251c1608960800f0024003401180022512006cba5126d002e61580c11cfd00260018001008d001e0008e9e800b018c000c00506be000c00080cd0196032405f80291c8e1e0a002c005077e0002002c00f0002001440f8859075a209a002c0010012001c002808d1c0a01fa002c001000a00a400c800d0016051a006c009000a000406680cb0cfe002c4658577246a38047d0400b83a61892004c001019a032c04b91d70cf1001e000826b0702012400c80bf2166032c06680c91c92022404585750b7e044c44f8e1d1079001600080071095000600a800100060014004835f0dd21f6407b822b07262e4c0b740098002))) (q (ReplayFast.packedGroup 2 0x109c0018007002e006c334800d16221fec84688030e3248ec015800b0025001e00b8005001e19a400c801b00060074213923b000e00441d0895d0056256a00ec06300062b8c0844017800a003c00480030ab2007c01d80230211004e5298c3e801f004c0698003801e000c00e4005800a003c00b40218742) (q (ReplayFast.packedGroup 1 0x2400280030c920052001c0070076000c00380170036006458888030ff61c64846800b12860e846168c431882012c61d400b8006008400c800f000a) (ReplayFast.packedGroup 0 0x270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36366 : (runProg 6 (evenMask 217) (s36366,get4 s36366 0) p36366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h55 h64 h76 h94 h95 h100 h109 h115 h117 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s36366 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R (R Z7604 u55 55) u95 95),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z4923,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z5463,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2592,(R Z6136 u95 95),Z2592,Z2592⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4262,(R Z7851 u55 55),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z981 28),(R (R Z5052 u117 117) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1885,Z5566,Z1885,Z1885⟩,⟨Z2878,Z6472,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4755 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1143 7),Z5221,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u100 100),(R Z5717 u109 109),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z3258 u128 128),(R Z6805 u55 55),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z646,(R (R (R Z4833 u12 12) u76 76) u115 115),Z646,Z646⟩,⟨Z1341,Z5366,Z1341,Z1341⟩,⟨Z2306,(R (R (R Z5833 u109 109) u117 117) u124 124),Z2306,Z2306⟩,⟨Z3545,Z7014,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3984 u12 12) u76 76),Z7683,(R u65 Z24 65)⟩,⟨Z891,(R Z4961 u115 115),Z891,Z891⟩,⟨Z1743,(R (R Z5484 u109 109) u117 117),Z1743,Z1743⟩,⟨Z2666,Z6224,Z2666,Z2666⟩⟩,⟨⟨Z290,Z4369,Z290,Z290⟩,⟨Z1012,(R Z5094 u109 109),Z1012,Z1012⟩,⟨Z1937,(R Z5604 u117 117),Z1937,Z1937⟩,⟨(R Z2928 u128 128),(R Z6580 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4774 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1204,(R Z5260 u109 109),Z1204,Z1204⟩,⟨(R Z2185 u110 110),(R Z5744 u115 115),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3353,Z6861,Z3353,Z3353⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4862 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 Z1398 28),Z5389,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2407,(R (R Z5863 u115 115) u117 117),Z2407,Z2407⟩,⟨Z3606,(R Z7169 u55 55),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R Z7775 u55 55) u95 95),(R u1 Z40 1)⟩,⟨Z911,Z4990,Z911,Z911⟩,⟨Z1782,(R Z5503 u117 117),Z1782,Z1782⟩,⟨(R u36 Z2683 36),Z6296,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4560 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1060,Z5145,Z1060,Z1060⟩,⟨(R u7 Z1986 7),(R Z5623 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6656,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4794 u12 12) u76 76) u115 115),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1225,(R Z5291 u109 109),Z1225,Z1225⟩,⟨Z2223,(R Z5769 u115 115),Z2223,Z2223⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5410 u115 115) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2453 u109 109),(R Z5996 u95 95),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3754,Z7273,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,Z7808,(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,Z5020,Z964,Z964⟩,⟨(R u36 Z1827 36),(R Z5540 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2745 u55 55) u61 61),Z6384,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4736 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1106,(R Z5192 u124 124),Z1106,Z1106⟩,⟨(R u36 Z2036 36),(R Z5644 u115 115),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3031 57),Z6724,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4811 u12 12) u76 76) u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1268 121),Z5324,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R Z5805 u124 124),Z2248,Z2248⟩,⟨Z3489,Z6934,Z3489,Z3489⟩⟩,⟨⟨Z798,(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117),Z798,Z798⟩,⟨Z1579,Z5433,Z1579,Z1579⟩,⟨(R (R Z2506 u110 110) u128 128),Z6056,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3806,(R Z7457 u95 95),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7613,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4935 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),Z5467,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z6168 u55 55),Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4288,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z985 28),(R Z5068 u115 115),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1898,Z5576,Z1898,Z1898⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6488,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z386,(R (R (R Z4760 u12 12) u76 76) u109 109),Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z5231 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R (R Z5728 u109 109) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3318,Z6813,Z3318,Z3318⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4837 u12 12) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1349 28),Z5373,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5839 u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3550,Z7032,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3990 u12 12) u76 76),Z7708,(R u65 Z28 65)⟩,⟨Z897,Z4968,Z897,Z897⟩,⟨Z1756,Z5488,Z1756,Z1756⟩,⟨Z2670,Z6244,Z2670,Z2670⟩⟩,⟨⟨Z295,Z4393,Z295,Z295⟩,⟨(R Z1020 u92 92),Z5116,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1957,(R Z5609 u109 109),Z1957,Z1957⟩,⟨(R u57 Z2946 57),(R Z6596 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R (R (R Z4780 u12 12) u76 76) u117 117),Z436,Z436⟩,⟨Z1209,(R Z5269 u109 109),Z1209,Z1209⟩,⟨Z2189,(R Z5753 u109 109),Z2189,Z2189⟩,⟨Z3373,Z6867,Z3373,Z3373⟩⟩,⟨⟨Z705,(R (R (R Z4866 u12 12) u76 76) u124 124),Z705,Z705⟩,⟨(R u28 Z1405 28),(R (R Z5393 u109 109) u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2432,(R (R Z5869 u117 117) u124 124),Z2432,Z2432⟩,⟨Z3613,Z7221,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4024 u12 12) u76 76),(R (R Z7781 u55 55) u95 95),(R u1 Z45 1)⟩,⟨Z915,Z5005,Z915,Z915⟩,⟨(R (R Z1814 u100 100) u115 115),Z5510,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2705,(R Z6316 u95 95),Z2705,Z2705⟩⟩,⟨⟨(R u71 Z324 71),(R Z4624 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1074 u117 117),(R Z5155 u124 124),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),(R (R Z5627 u109 109) u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z6676,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4798 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1229,(R Z5301 u124 124),Z1229,Z1229⟩,⟨Z2232,(R Z5775 u117 117),Z2232,Z2232⟩,⟨Z3427,Z6894,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5417 u124 124),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2459,Z6012,Z2459,Z2459⟩,⟨Z3775,Z7288,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4116 u124 124),Z7823,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z969 u115 115),(R Z5030 u109 109),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u36 Z1831 36),(R Z5549 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2815 126),Z6404,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4742 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,Z5199,Z1118,Z1118⟩,⟨(R u36 Z2047 36),(R (R Z5648 u117 117) u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3060 121),Z6757,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R (R Z4817 u12 12) u76 76),Z599,Z599⟩,⟨(R u121 Z1276 121),Z5341,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2256 36),(R Z5816 u124 124),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3500,Z6955,Z3500,Z3500⟩⟩,⟨⟨(R Z805 u76 76),(R (R (R (R Z4899 u12 12) u76 76) u117 117) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1614,Z5437,Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6080,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3827,Z7490,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z7639,(R u1 Z16 1)⟩,⟨Z869,Z4945,Z869,Z869⟩,⟨Z1706,Z5472,Z1706,Z1706⟩,⟨Z2610,Z6184,Z2610,Z2610⟩⟩,⟨⟨Z247,Z4317,Z247,Z247⟩,⟨Z997,Z5078,Z997,Z997⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5582 u117 117) u124 124),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2911,Z6508,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4764 u12 12) u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1177 u95 95),Z5238,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 Z2119 121),(R Z5733 u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,Z6837,Z3323,Z3323⟩⟩,⟨⟨Z657,(R (R Z4852 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5377 u115 115),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5848 u117 117) u124 124),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3570,Z7076,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3998 u12 12) u76 76),Z7727,(R u65 Z32 65)⟩,⟨Z903,(R Z4977 u124 124),Z903,Z903⟩,⟨(R Z1760 u100 100),Z5493,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2675,Z6264,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z304 7),(R Z4438 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1025,(R Z5122 u115 115),Z1025,Z1025⟩,⟨(R Z1971 u110 110),(R Z5613 u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2951 121),Z6616,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4785 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1215,(R Z5275 u124 124),Z1215,Z1215⟩,⟨Z2198,(R Z5761 u109 109),Z2198,Z2198⟩,⟨Z3382,Z6878,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4870 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5397,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2437,Z5960,Z2437,Z2437⟩,⟨Z3649,(R Z7259 u95 95),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7791 u95 95),(R u65 Z65 65)⟩,⟨Z926,(R Z5010 u124 124),Z926,Z926⟩,⟨(R u36 Z1819 36),Z5515,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2716 u100 100) u115 115) u124 124),Z6340,(R (R (R Z2716 u100 100) u115 115) u124 124),(R (R (R Z2716 u100 100) u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4644 u109 109) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5175,Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z5631 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6692,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4803 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1233,(R Z5307 u117 117),Z1233,Z1233⟩,⟨Z2238,(R (R Z5781 u115 115) u124 124),Z2238,Z2238⟩,⟨Z3446,Z6898,Z3446,Z3446⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4886 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1557,Z5422,Z1557,Z1557⟩,⟨Z2485,(R Z6028 u55 55),Z2485,Z2485⟩,⟨Z3783,(R Z7367 u95 95),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4180,(R Z7829 u55 55),(R u36 Z160 36)⟩,⟨Z973,(R (R Z5034 u109 109) u124 124),Z973,Z973⟩,⟨(R u36 Z1835 36),Z5558,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2859,Z6428,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),Z5208,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2059,(R Z5652 u124 124),Z2059,Z2059⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6777,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z609,(R (R (R Z4824 u12 12) u76 76) u124 124),Z609,Z609⟩,⟨Z1288,Z5345,Z1288,Z1288⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5821 u109 109) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3517,Z6974,Z3517,Z3517⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4903 u12 12) u76 76) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5441 u124 124),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2560,(R Z6100 u55 55),Z2560,Z2560⟩,⟨Z3832,Z7518,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3974 u12 12) u76 76),Z7671,(R u65 Z20 65)⟩,⟨Z881,Z4956,Z881,Z881⟩,⟨(R u36 Z1724 36),Z5478,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2634 u55 55),Z6208,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z269,Z4328,Z269,Z269⟩,⟨Z1003,Z5087,Z1003,Z1003⟩,⟨(R u46 Z1926 46),Z5598,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2920,Z6524,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4768 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1195,Z5244,Z1195,Z1195⟩,⟨(R u46 Z2154 46),Z5737,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3335,Z6856,Z3335,Z3335⟩⟩,⟨⟨Z680,(R (R Z4858 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1392 u92 92) u95 95),Z5381,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u46 Z2370 46),(R Z5856 u115 115),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3589,Z7148,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4012 u12 12) u76 76),(R Z7770 u95 95),(R u1 Z36 1)⟩,⟨Z907,(R Z4983 u109 109),Z907,Z907⟩,⟨(R Z1764 u100 100),Z5498,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2679,Z6280,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z315 7),Z4467,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5138,Z1044,Z1044⟩,⟨(R Z1976 u110 110),Z5618,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2955 121),Z6636,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z483,(R (R Z4790 u12 12) u76 76),Z483,Z483⟩,⟨Z1221,(R Z5285 u109 109),Z1221,Z1221⟩,⟨Z2217,(R Z5765 u109 109),Z2217,Z2217⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4874 u12 12) u76 76) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1447,(R Z5401 u124 124),Z1447,Z1447⟩,⟨(R Z2449 u109 109),Z5976,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3716,Z7265,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4044 u12 12) u76 76) u124 124),Z7798,(R u65 Z69 65)⟩,⟨Z942,Z5014,Z942,Z942⟩,⟨(R u36 Z1823 36),(R Z5519 u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6356,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4732 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5181 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5639 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z6708 u55 55),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z532,(R (R Z4807 u12 12) u76 76),Z532,Z532⟩,⟨(R u57 Z1242 57),Z5317,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R (R Z5794 u109 109) u124 124),Z2242,Z2242⟩,⟨Z3471,Z6911,Z3471,Z3471⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1569,(R Z5427 u117 117),Z1569,Z1569⟩,⟨(R (R Z2501 u110 110) u128 128),Z6040,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3789,Z7392,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4212,Z7844,(R Z190 u100 100)⟩,⟨Z977,(R Z5040 u124 124),Z977,Z977⟩,⟨(R u36 Z1839 36),(R (R Z5562 u109 109) u117 117),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2874 u115 115) u117 117),Z6452,(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4751 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5214 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,(R Z5712 u115 115),Z2072,Z2072⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6798,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4829 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5350 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u46 Z2296 46),(R (R (R Z5828 u109 109) u115 115) u117 117),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3524,Z6988,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z828 1),Z4914,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1666 1),(R Z5456 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u58 58),Z6116,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3854,Z7586,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7605,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z5464,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6144,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4272,(R Z7852 u55 55),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R Z5054 u124 124),Z982,Z982⟩,⟨Z1888,(R Z5568 u117 117),Z1888,Z1888⟩,⟨Z2897,Z6476,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4757 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5222,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),(R Z5725 u109 109),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6807,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4834 u12 12) u76 76) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1343 28),(R Z5368 u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2310,(R (R Z5834 u109 109) u117 117),Z2310,Z2310⟩,⟨Z3546,Z7017,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3985 u12 12) u76 76),(R Z7687 u55 55),(R u65 Z25 65)⟩,⟨Z892,Z4963,Z892,Z892⟩,⟨Z1744,(R Z5485 u109 109),Z1744,Z1744⟩,⟨Z2667,(R Z6232 u55 55),Z2667,Z2667⟩⟩,⟨⟨Z292,Z4371,Z292,Z292⟩,⟨Z1015,Z5096,Z1015,Z1015⟩,⟨Z1951,(R Z5606 u124 124),Z1951,Z1951⟩,⟨(R Z2929 u128 128),(R Z6584 u95 95),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4775 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,Z5261,Z1205,Z1205⟩,⟨Z2186,(R (R Z5745 u115 115) u124 124),Z2186,Z2186⟩,⟨Z3355,(R Z6862 u55 55),Z3355,Z3355⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4863 u12 12) u76 76) u115 115),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1399 28),(R Z5390 u109 109),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2413,(R (R (R Z5864 u115 115) u117 117) u124 124),Z2413,Z2413⟩,⟨Z3609,Z7176,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4021 u12 12) u76 76),(R Z7777 u95 95),(R u1 Z41 1)⟩,⟨Z912,Z5002,Z912,Z912⟩,⟨Z1791,(R Z5505 u117 117),Z1791,Z1791⟩,⟨Z2684,Z6300,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z320 71),Z4568,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,(R Z5146 u124 124),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z5624,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6660,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4795 u12 12) u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1226,Z5292,Z1226,Z1226⟩,⟨Z2224,(R Z5770 u117 117),Z2224,Z2224⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5411 u115 115),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z6000,Z2454,Z2454⟩,⟨Z3756,Z7278,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,Z7810,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u115 115),(R Z5021 u109 109),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1828 36),(R Z5543 u109 109),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u126 Z2809 126),Z6392,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4738 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨Z2038,(R (R Z5645 u115 115) u124 124),Z2038,Z2038⟩,⟨(R u57 Z3032 57),Z6725,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4812 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1270 121),Z5329,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2250 36),(R (R Z5809 u115 115) u124 124),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3493,Z6940,Z3493,Z3493⟩⟩,⟨⟨Z799,(R (R (R Z4895 u12 12) u76 76) u115 115),Z799,Z799⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨Z2507,Z6060,Z2507,Z2507⟩,⟨Z3809,Z7466,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,Z7625,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4941,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1701 65),(R Z5468 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z6172,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4306 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),(R Z5071 u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1919 u109 109),(R Z5578 u115 115),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6492 u55 55),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4761 u12 12) u76 76),Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5233 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5729 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z6816,Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R Z4849 u12 12) u76 76),Z652,Z652⟩,⟨Z1358,(R Z5374 u109 109),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5841 u124 124),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3564,Z7056,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3992 u12 12) u76 76),Z7710,(R u65 Z29 65)⟩,⟨Z899,(R Z4971 u109 109),Z899,Z899⟩,⟨Z1757,(R Z5489 u115 115),Z1757,Z1757⟩,⟨Z2671,Z6248,Z2671,Z2671⟩⟩,⟨⟨Z296,(R Z4406 u117 117),Z296,Z296⟩,⟨(R Z1021 u92 92),Z5117,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1962,Z5610,Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6600 u55 55) u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z440,(R (R (R Z4782 u12 12) u76 76) u124 124),Z440,Z440⟩,⟨Z1210,Z5270,Z1210,Z1210⟩,⟨Z2190,Z5754,Z2190,Z2190⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4867 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 Z1407 28),(R Z5394 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2433,(R (R Z5871 u117 117) u124 124),Z2433,Z2433⟩,⟨Z3620,Z7223,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4028 u12 12) u76 76),(R Z7787 u95 95),(R u65 Z62 65)⟩,⟨Z916,(R Z5007 u115 115),Z916,Z916⟩,⟨(R (R Z1815 u100 100) u115 115),Z5511,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R (R Z2713 u100 100) u115 115) u124 124),Z6324,(R (R (R Z2713 u100 100) u115 115) u124 124),(R (R (R Z2713 u100 100) u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4628 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1075 u117 117),(R Z5165 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2010 71),(R (R Z5628 u109 109) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2964 121),Z6680,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z493,(R (R Z4799 u12 12) u76 76),Z493,Z493⟩,⟨Z1230,(R (R Z5303 u115 115) u117 117),Z1230,Z1230⟩,⟨Z2233,Z5776,Z2233,Z2233⟩,⟨Z3428,Z6895,Z3428,Z3428⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4883 u12 12) u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5418,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2463,Z6016,Z2463,Z2463⟩,⟨Z3776,(R Z7292 u55 55),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4130,Z7825,(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,(R (R Z5031 u109 109) u115 115),Z970,Z970⟩,⟨(R u36 Z1832 36),Z5550,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2816 126),Z6408,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1121,(R Z5200 u109 109),Z1121,Z1121⟩,⟨(R u36 Z2048 36),(R Z5649 u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u28 Z3091 28),Z6759,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z602,(R (R (R Z4818 u12 12) u76 76) u109 109),Z602,Z602⟩,⟨(R u121 Z1277 121),Z5342,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2259 36),(R Z5817 u109 109),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3501,Z6957,Z3501,Z3501⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4900 u12 12) u76 76) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u28 Z1623 28),(R Z5438 u115 115),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u121 Z2541 121),Z6084,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3828,Z7499,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,(R Z7652 u95 95),(R u1 Z17 1)⟩,⟨Z871,Z4952,Z871,Z871⟩,⟨Z1712,(R Z5473 u109 109),Z1712,Z1712⟩,⟨Z2611,Z6188,Z2611,Z2611⟩⟩,⟨⟨Z259,Z4318,Z259,Z259⟩,⟨Z999,(R Z5080 u109 109),Z999,Z999⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5583 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2914,Z6512,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4765 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1182,(R Z5239 u109 109),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z5734 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3325,(R Z6852 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4853 u12 12) u76 76),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5378 u117 117),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5852 u124 124),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3581,Z7078,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3999 u12 12) u76 76),Z7728,(R u65 Z33 65)⟩,⟨Z904,Z4978,Z904,Z904⟩,⟨(R Z1761 u100 100),(R Z5494 u115 115),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2676 36),Z6268,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4440 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,Z5124,Z1027,Z1027⟩,⟨(R Z1972 u110 110),Z5614,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2952 121),Z6620,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,(R (R Z4786 u12 12) u76 76),Z472,Z472⟩,⟨Z1217,Z5276,Z1217,Z1217⟩,⟨Z2207,(R Z5762 u109 109),Z2207,Z2207⟩,⟨Z3384,Z6879,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1416 28),(R Z5398 u115 115),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2444,Z5964,Z2444,Z2444⟩,⟨Z3656,(R Z7261 u95 95),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4038 u12 12) u76 76),(R Z7792 u95 95),(R u65 Z66 65)⟩,⟨Z935,Z5011,Z935,Z935⟩,⟨(R u36 Z1820 36),(R Z5516 u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2717 u100 100) u115 115) u124 124),Z6344,(R (R (R Z2717 u100 100) u115 115) u124 124),(R (R (R Z2717 u100 100) u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4668 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,(R Z5176 u124 124),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z5633 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4804 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1234,(R Z5309 u117 117),Z1234,Z1234⟩,⟨Z2239,(R (R Z5784 u117 117) u124 124),Z2239,Z2239⟩,⟨Z3447,Z6899,Z3447,Z3447⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4887 u12 12) u76 76) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1560,(R Z5423 u109 109),Z1560,Z1560⟩,⟨Z2487,Z6030,Z2487,Z2487⟩,⟨Z3784,Z7375,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4182 u124 124),(R Z7832 u55 55),(R Z162 u12 12)⟩,⟨Z974,(R Z5035 u109 109),Z974,Z974⟩,⟨(R u36 Z1836 36),(R Z5559 u109 109),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2860,Z6432,Z2860,Z2860⟩⟩,⟨⟨Z360,(R (R (R Z4747 u12 12) u76 76) u117 117),Z360,Z360⟩,⟨(R Z1127 u94 94),Z5209,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2064,(R Z5709 u109 109),Z2064,Z2064⟩,⟨(R u126 Z3197 126),Z6791,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z620,(R (R Z4825 u12 12) u76 76),Z620,Z620⟩,⟨(R u28 Z1302 28),(R Z5347 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z5822 u109 109),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3519,Z6977,Z3519,Z3519⟩⟩,⟨⟨Z811,Z4910,Z811,Z811⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5442,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2576,Z6104,Z2576,Z2576⟩,⟨Z3833,Z7542,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3976 u12 12) u76 76),(R Z7672 u55 55),(R u65 Z21 65)⟩,⟨Z882,(R Z4958 u109 109),Z882,Z882⟩,⟨(R u36 Z1726 36),(R Z5481 u109 109),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2635 u55 55),Z6212,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z270,(R Z4340 u109 109),Z270,Z270⟩,⟨Z1006,Z5089,Z1006,Z1006⟩,⟨Z1928,Z5599,Z1928,Z1928⟩,⟨Z2923,(R Z6532 u55 55),Z2923,Z2923⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4769 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R Z5245 u124 124),Z1197,Z1197⟩,⟨Z2171,(R Z5738 u115 115),Z2171,Z2171⟩,⟨Z3341,Z6857,Z3341,Z3341⟩⟩,⟨⟨Z683,(R (R Z4859 u12 12) u76 76),Z683,Z683⟩,⟨(R Z1393 u95 95),(R Z5382 u109 109),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,(R (R Z5858 u117 117) u124 124),Z2401,Z2401⟩,⟨Z3591,Z7158,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4014 u12 12) u76 76),(R Z7771 u95 95),(R u1 Z37 1)⟩,⟨Z908,Z4984,Z908,Z908⟩,⟨Z1765,(R (R Z5499 u115 115) u117 117),Z1765,Z1765⟩,⟨(R u36 Z2680 36),Z6284,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z316 7),Z4516,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1046,Z5141,Z1046,Z1046⟩,⟨Z1977,(R Z5620 u115 115),Z1977,Z1977⟩,⟨(R u121 Z2956 121),Z6640,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z484,(R (R (R Z4791 u12 12) u76 76) u109 109),Z484,Z484⟩,⟨Z1222,(R Z5286 u109 109),Z1222,Z1222⟩,⟨Z2219,(R (R Z5766 u109 109) u124 124),Z2219,Z2219⟩,⟨Z3399,Z6886,Z3399,Z3399⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4875 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1458,(R Z5404 u117 117),Z1458,Z1458⟩,⟨(R Z2450 u109 109),Z5980,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3722,Z7266,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4048 u12 12) u76 76),Z7799,(R u65 Z70 65)⟩,⟨Z943,(R Z5016 u115 115),Z943,Z943⟩,⟨(R u36 Z1824 36),Z5520,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6360,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4733 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5184 u115 115),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),(R Z5641 u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z6712 u55 55),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,(R (R (R Z4808 u12 12) u76 76) u115 115),Z535,Z535⟩,⟨(R u57 Z1248 57),(R Z5319 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2244 36),(R Z5795 u109 109),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3472,Z6912,Z3472,Z3472⟩⟩,⟨⟨Z787,(R (R Z4891 u12 12) u76 76),Z787,Z787⟩,⟨Z1574,Z5428,Z1574,Z1574⟩,⟨(R (R Z2503 u110 110) u128 128),Z6044,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3801,Z7393,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4224 u109 109),(R Z7848 u55 55),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z978 28),Z5041,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1871,(R Z5563 u109 109),Z1871,Z1871⟩,⟨(R Z2875 u117 117),(R Z6460 u95 95),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4752 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),Z5215,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R Z5713 u117 117),Z2076,Z2076⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6799,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z626,(R (R (R Z4830 u12 12) u76 76) u109 109),Z626,Z626⟩,⟨(R (R Z1337 u92 92) u94 94),Z5351,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u46 Z2297 46),(R (R Z5829 u109 109) u115 115),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3527,(R Z7001 u95 95),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4916 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),Z5457,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6120,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3858,(R Z7599 u95 95),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,Z7607,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4927,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),(R Z5465 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,Z6152,Z2598,Z2598⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4284 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,(R Z5056 u124 124),Z983,Z983⟩,⟨Z1893,(R Z5570 u124 124),Z1893,Z1893⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z6480,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4758 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),Z5224,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),(R Z5726 u109 109),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3260 u95 95) u128 128),Z6810,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4835 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1346 28),(R Z5369 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5835 u109 109) u124 124),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3547,Z7029,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3987 u12 12) u76 76),(R Z7697 u95 95),(R u65 Z26 65)⟩,⟨Z894,Z4965,Z894,Z894⟩,⟨Z1746,(R (R Z5486 u109 109) u124 124),Z1746,Z1746⟩,⟨Z2668,Z6236,Z2668,Z2668⟩⟩,⟨⟨Z293,(R Z4390 u109 109),Z293,Z293⟩,⟨(R Z1017 u92 92),Z5102,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1953,Z5607,Z1953,Z1953⟩,⟨(R Z2930 u128 128),(R Z6588 u95 95),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1206,(R Z5263 u115 115),Z1206,Z1206⟩,⟨(R Z2187 u110 110),(R (R Z5748 u117 117) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3357,Z6864,Z3357,Z3357⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4864 u12 12) u76 76) u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 Z1401 28),(R Z5391 u109 109),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2418,(R (R Z5866 u115 115) u124 124),Z2418,Z2418⟩,⟨Z3610,(R Z7179 u95 95),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4022 u12 12) u76 76),(R Z7778 u95 95),(R u1 Z42 1)⟩,⟨Z913,Z5003,Z913,Z913⟩,⟨Z1802,Z5507,Z1802,Z1802⟩,⟨(R u36 Z2685 36),Z6304,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u71 Z321 71),Z4580,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1072 u117 117),Z5151,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5625 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6664,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4796 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1227,(R Z5296 u124 124),Z1227,Z1227⟩,⟨Z2225,(R Z5772 u124 124),Z2225,Z2225⟩,⟨Z3424,(R Z6892 u95 95),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5413 u117 117) u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2455 46),Z6004,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3757,Z7285,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4104 u115 115),Z7813,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u115 115),(R Z5027 u124 124),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z1829 36),Z5544,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2812 126),Z6396,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4740 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,Z5197,Z1114,Z1114⟩,⟨(R u36 Z2041 36),(R Z5646 u115 115),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3056 121),Z6726,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4813 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5332 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2253 36),(R Z5810 u115 115),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3496,Z6951,Z3496,Z3496⟩⟩,⟨⟨Z800,(R (R (R (R Z4896 u12 12) u76 76) u115 115) u124 124),Z800,Z800⟩,⟨(R u28 Z1611 28),(R Z5435 u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u57 Z2509 57),(R Z6068 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,Z7472,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,Z7628,(R u1 Z14 1)⟩,⟨Z859,Z4942,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5469 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,Z6176,Z2607,Z2607⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4313,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z988 28),Z5074,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1920 u117 117),(R (R Z5579 u115 115) u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2908,(R Z6500 u95 95),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4762 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z5234,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R (R Z5730 u109 109) u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3321,(R Z6817 u55 55),Z3321,Z3321⟩⟩,⟨⟨Z653,(R (R Z4850 u12 12) u76 76),Z653,Z653⟩,⟨Z1381,Z5375,Z1381,Z1381⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5842,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3566,Z7062,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3996 u12 12) u76 76),Z7716,(R u65 Z30 65)⟩,⟨Z901,Z4972,Z901,Z901⟩,⟨Z1758,(R Z5490 u117 117),Z1758,Z1758⟩,⟨(R u36 Z2672 36),Z6252,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z297,(R Z4408 u117 117),Z297,Z297⟩,⟨(R Z1022 u92 92),(R Z5119 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1963,Z5611,Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z6604,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,(R (R Z4783 u12 12) u76 76),Z459,Z459⟩,⟨Z1212,Z5271,Z1212,Z1212⟩,⟨Z2194,(R Z5756 u115 115),Z2194,Z2194⟩,⟨Z3376,Z6874,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1409 28),(R (R Z5395 u109 109) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2434,(R Z5872 u124 124),Z2434,Z2434⟩,⟨Z3641,Z7224,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4031 u12 12) u76 76) u115 115),(R Z7789 u95 95),(R u65 Z63 65)⟩,⟨Z917,(R Z5008 u117 117),Z917,Z917⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5513 u109 109),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2714 u115 115) u124 124),Z6328,(R (R Z2714 u115 115) u124 124),(R (R Z2714 u115 115) u124 124)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4632 u109 109) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1076,(R (R Z5167 u109 109) u115 115),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5629 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6684,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4800 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1231,(R Z5304 u115 115),Z1231,Z1231⟩,⟨Z2236,(R Z5777 u124 124),Z2236,Z2236⟩,⟨Z3443,Z6896,Z3443,Z3443⟩⟩,⟨⟨Z758,(R (R (R Z4884 u12 12) u76 76) u115 115),Z758,Z758⟩,⟨(R Z1498 u94 94),Z5420,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2469 46),Z6020,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3778,Z7295,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4138,Z7827,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R Z5032 u109 109) u117 117),Z971,Z971⟩,⟨(R u36 Z1833 36),(R Z5551 u109 109),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2818 126),(R Z6416 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4744 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),(R Z5204 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2049 36),(R Z5650 u124 124),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6762,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z605,(R (R Z4819 u12 12) u76 76),Z605,Z605⟩,⟨(R u121 Z1279 121),Z5343,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,(R (R Z5818 u109 109) u115 115),Z2269,Z2269⟩,⟨Z3503,Z6963,Z3503,Z3503⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4901 u12 12) u76 76) u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5439 u117 117),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u121 Z2542 121),Z6088,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3829,(R Z7500 u55 55),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R Z7656 u95 95),(R u1 Z18 1)⟩,⟨Z877,Z4953,Z877,Z877⟩,⟨(R u36 Z1715 36),Z5475,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2612,Z6192,Z2612,Z2612⟩⟩,⟨⟨Z267,Z4319,Z267,Z267⟩,⟨Z1000,Z5081,Z1000,Z1000⟩,⟨Z1924,(R Z5584 u124 124),Z1924,Z1924⟩,⟨Z2916,Z6516,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4766 u12 12) u76 76) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1189,Z5240,Z1189,Z1189⟩,⟨(R u121 Z2125 121),Z5735,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,(R Z6854 u95 95),Z3326,Z3326⟩⟩,⟨⟨Z663,(R (R (R Z4854 u12 12) u76 76) u115 115),Z663,Z663⟩,⟨(R (R Z1390 u92 92) u95 95),Z5379,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5854 u115 115),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3585,Z7146,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4000 u12 12) u76 76),(R Z7732 u55 55),(R u65 Z34 65)⟩,⟨Z905,Z4980,Z905,Z905⟩,⟨(R Z1762 u100 100),(R Z5495 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2677,Z6272,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z309 7),(R Z4462 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,(R Z5125 u124 124),Z1032,Z1032⟩,⟨(R Z1974 u110 110),(R Z5615 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2953 121),(R Z6628 u55 55),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,(R (R Z4788 u12 12) u76 76),Z473,Z473⟩,⟨Z1219,(R Z5277 u109 109),Z1219,Z1219⟩,⟨Z2210,(R (R Z5763 u109 109) u115 115),Z2210,Z2210⟩,⟨Z3385,(R Z6883 u55 55),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5399 u117 117),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2446,Z5968,Z2446,Z2446⟩,⟨Z3661,(R Z7262 u95 95),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4040 u12 12) u76 76),(R (R Z7793 u55 55) u95 95),(R u65 Z67 65)⟩,⟨Z938,Z5012,Z938,Z938⟩,⟨(R u36 Z1821 36),(R Z5517 u117 117),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2718 u100 100) u124 124),(R Z6348 u55 55),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4700 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,(R Z5178 u115 115),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5634 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),(R Z6700 u55 55),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z519,(R (R (R Z4805 u12 12) u76 76) u109 109),Z519,Z519⟩,⟨Z1235,(R Z5310 u124 124),Z1235,Z1235⟩,⟨Z2240,(R Z5786 u124 124),Z2240,Z2240⟩,⟨Z3469,(R Z6900 u55 55),Z3469,Z3469⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4888 u12 12) u76 76),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1566,Z5425,Z1566,Z1566⟩,⟨Z2489,Z6032,Z2489,Z2489⟩,⟨Z3786,Z7381,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4197,(R Z7839 u55 55),(R Z188 u76 76)⟩,⟨(R u28 Z975 28),(R Z5038 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1837 36),(R Z5560 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2872 u115 115) u117 117),Z6440,(R (R Z2872 u115 115) u117 117),(R (R Z2872 u115 115) u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4749 u12 12) u76 76) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),Z5212,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2070,Z5710,Z2070,Z2070⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6793,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z621,(R (R Z4827 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5348 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z5825 u109 109),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3521,Z6978,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),Z4911,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5454,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6108,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3835,Z7562,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3978 u12 12) u76 76),Z7680,(R u65 Z22 65)⟩,⟨Z887,Z4959,Z887,Z887⟩,⟨(R u36 Z1728 36),(R Z5482 u109 109),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2637,Z6216,Z2637,Z2637⟩⟩,⟨⟨Z288,(R Z4356 u117 117),Z288,Z288⟩,⟨Z1008,Z5091,Z1008,Z1008⟩,⟨Z1931,(R Z5600 u109 109),Z1931,Z1931⟩,⟨(R Z2925 u128 128),(R Z6572 u95 95),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4771 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1200,Z5246,Z1200,Z1200⟩,⟨Z2177,Z5740,Z2177,Z2177⟩,⟨Z3351,Z6858,Z3351,Z3351⟩⟩,⟨⟨Z689,(R (R (R Z4860 u12 12) u76 76) u109 109),Z689,Z689⟩,⟨(R u28 Z1395 28),(R Z5385 u115 115),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2402,(R Z5859 u117 117),Z2402,Z2402⟩,⟨Z3594,Z7167,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4016 u12 12) u76 76),(R Z7772 u95 95),(R u1 Z38 1)⟩,⟨Z909,(R Z4987 u117 117),Z909,Z909⟩,⟨(R u36 Z1773 36),(R Z5500 u115 115),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2681,Z6288,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z317 7),(R Z4524 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,Z5142,Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5621 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6644,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z485,(R (R Z4792 u12 12) u76 76),Z485,Z485⟩,⟨Z1223,(R (R Z5288 u109 109) u117 117),Z1223,Z1223⟩,⟨Z2220,(R Z5767 u109 109),Z2220,Z2220⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1461,(R (R Z5408 u115 115) u117 117),Z1461,Z1461⟩,⟨(R Z2451 u109 109),Z5984,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3742,Z7267,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,Z7801,(R u65 Z71 65)⟩,⟨Z945,(R Z5017 u117 117),Z945,Z945⟩,⟨(R u36 Z1825 36),(R Z5534 u109 109),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6368 u95 95),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z334,(R (R Z4734 u12 12) u76 76),Z334,Z334⟩,⟨Z1103,(R (R Z5185 u115 115) u124 124),Z1103,Z1103⟩,⟨Z2024,Z5642,Z2024,Z2024⟩,⟨(R u57 Z3029 57),Z6713,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z538,(R (R (R Z4809 u12 12) u76 76) u117 117),Z538,Z538⟩,⟨(R u57 Z1254 57),Z5320,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R Z5798 u117 117),Z2245,Z2245⟩,⟨Z3473,Z6920,Z3473,Z3473⟩⟩,⟨⟨Z788,(R (R (R Z4892 u12 12) u76 76) u124 124),Z788,Z788⟩,⟨Z1576,(R Z5429 u124 124),Z1576,Z1576⟩,⟨(R (R Z2504 u110 110) u128 128),Z6048,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3803,(R Z7397 u55 55),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4240 u117 117),Z7849,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z979 28),(R Z5045 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1877,(R (R Z5564 u109 109) u124 124),Z1877,Z1877⟩,⟨(R Z2876 u115 115),Z6464,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4753 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),(R Z5715 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6801,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z628,(R (R Z4831 u12 12) u76 76),Z628,Z628⟩,⟨(R Z1339 u94 94),Z5363,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u46 Z2299 46),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3528,Z7011,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R Z4919 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1677 1),Z5458,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6124,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3859,(R Z7601 u95 95),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,Z7610,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4929 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1698 65),Z5466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,Z6160,Z2599,Z2599⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4286,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),Z5063,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1895,(R Z5575 u124 124),Z1895,Z1895⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z6484,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4759 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z5227 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R (R Z5727 u109 109) u115 115),Z2083,Z2083⟩,⟨(R (R Z3261 u95 95) u128 128),Z6811,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4836 u12 12) u76 76) u124 124),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1347 28),(R Z5371 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z5837 u109 109) u124 124),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3548,Z7031,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3988 u12 12) u76 76),(R Z7701 u95 95),(R u65 Z27 65)⟩,⟨Z895,Z4966,Z895,Z895⟩,⟨Z1755,(R Z5487 u109 109),Z1755,Z1755⟩,⟨(R u36 Z2669 36),Z6240,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z294,(R Z4392 u109 109),Z294,Z294⟩,⟨(R Z1018 u92 92),(R Z5107 u109 109),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1954,Z5608,Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z6592 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4777 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1207,(R Z5266 u124 124),Z1207,Z1207⟩,⟨(R Z2188 u110 110),(R Z5750 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4865 u12 12) u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1403 28),(R (R Z5392 u109 109) u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2423,(R (R Z5868 u115 115) u124 124),Z2423,Z2423⟩,⟨Z3611,Z7185,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4023 u12 12) u76 76),(R Z7780 u95 95),(R u1 Z43 1)⟩,⟨Z914,(R Z5004 u109 109),Z914,Z914⟩,⟨(R Z1813 u100 100),(R Z5508 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2686 36),Z6308,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4595,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1073 u117 117),Z5154,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5626 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z6672 u55 55),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4797 u12 12) u76 76) u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1228,(R Z5299 u117 117),Z1228,Z1228⟩,⟨Z2226,Z5773,Z2226,Z2226⟩,⟨Z3425,Z6893,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4881 u12 12) u76 76) u109 109) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5414 u117 117),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u46 Z2456 46),Z6008,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3763,Z7287,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4112,(R Z7817 u55 55),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u115 115),(R Z5029 u109 109),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u36 Z1830 36),Z5545,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2813 126),(R Z6400 u55 55),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4741 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1115,Z5198,Z1115,Z1115⟩,⟨(R u36 Z2042 36),(R Z5647 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3057 121),Z6756,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z545,(R (R Z4816 u12 12) u76 76),Z545,Z545⟩,⟨(R u121 Z1274 121),(R Z5336 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R Z5814 u124 124),Z2254,Z2254⟩,⟨Z3498,Z6952,Z3498,Z3498⟩⟩,⟨⟨Z804,(R (R (R Z4897 u12 12) u76 76) u115 115),Z804,Z804⟩,⟨(R u28 Z1612 28),Z5436,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u57 Z2512 57),Z6076,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3826,Z7484,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R Z7632 u55 55),(R u1 Z15 1)⟩,⟨Z864,(R Z4944 u109 109),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z5471 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2608,Z6180,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4316,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z990 28),Z5077,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5580 u115 115),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2910,Z6504,Z2910,Z2910⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5237,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5731 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,Z6827,Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R (R Z4851 u12 12) u76 76) u109 109),Z654,Z654⟩,⟨Z1387,Z5376,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5845 u115 115) u124 124),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3568,Z7070,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3997 u12 12) u76 76),Z7725,(R u65 Z31 65)⟩,⟨Z902,(R Z4975 u117 117),Z902,Z902⟩,⟨(R Z1759 u100 100),Z5491,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u36 Z2674 36),(R Z6260 u95 95),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z298,(R Z4416 u124 124),Z298,Z298⟩,⟨Z1023,Z5120,Z1023,Z1023⟩,⟨Z1969,(R Z5612 u115 115),Z1969,Z1969⟩,⟨(R u121 Z2950 121),Z6612,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4784 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1213,Z5274,Z1213,Z1213⟩,⟨Z2196,(R Z5757 u117 117),Z2196,Z2196⟩,⟨Z3378,Z6876,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4869 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1412 28),(R Z5396 u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2435,Z5956,Z2435,Z2435⟩,⟨Z3645,(R Z7226 u55 55),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4032 u12 12) u76 76) u115 115),(R (R Z7790 u55 55) u95 95),(R u65 Z64 65)⟩,⟨Z919,Z5009,Z919,Z919⟩,⟨(R Z1817 u115 115),Z5514,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2715 u100 100) u115 115),Z6332,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4640 u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,(R (R Z5170 u109 109) u124 124),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R (R Z5630 u109 109) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6688 u55 55),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4802 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1232,(R (R Z5305 u115 115) u124 124),Z1232,Z1232⟩,⟨Z2237,(R (R Z5779 u115 115) u117 117),Z2237,Z2237⟩,⟨Z3445,Z6897,Z3445,Z3445⟩⟩,⟨⟨Z774,(R (R (R Z4885 u12 12) u76 76) u117 117),Z774,Z774⟩,⟨Z1554,Z5421,Z1554,Z1554⟩,⟨Z2472,Z6024,Z2472,Z2472⟩,⟨Z3780,Z7301,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z141,(R Z4172 u115 115),Z7828,Z141⟩,⟨(R u28 Z972 28),(R Z5033 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1834 36),(R Z5557 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2821 u117 117),Z6424,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4745 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),Z5207,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2058,Z5651,Z2058,Z2058⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6763 u55 55),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z606,(R (R (R Z4822 u12 12) u76 76) u117 117),Z606,Z606⟩,⟨(R u121 Z1280 121),(R Z5344 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5819 u109 109) u117 117),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3505,Z6966,Z3505,Z3505⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4902 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5440,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R (R Z2556 u115 115) u117 117),Z6092,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3830,Z7508,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R (R Z7659 u55 55) u95 95),(R u65 Z19 65)⟩,⟨Z879,Z4955,Z879,Z879⟩,⟨(R u36 Z1723 36),(R Z5476 u115 115),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2623,(R Z6200 u95 95),Z2623,Z2623⟩⟩,⟨⟨Z268,Z4320,Z268,Z268⟩,⟨Z1002,(R Z5083 u115 115),Z1002,Z1002⟩,⟨Z1925,(R Z5586 u124 124),Z1925,Z1925⟩,⟨Z2917,Z6520,Z2917,Z2917⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4767 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1193,(R Z5243 u117 117),Z1193,Z1193⟩,⟨Z2136,(R Z5736 u124 124),Z2136,Z2136⟩,⟨Z3333,(R (R Z6855 u55 55) u95 95),Z3333,Z3333⟩⟩,⟨⟨Z679,(R (R (R Z4857 u12 12) u76 76) u124 124),Z679,Z679⟩,⟨(R Z1391 u92 92),(R Z5380 u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z5855 u115 115) u124 124),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3586,Z7147,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4008 u12 12) u76 76),(R Z7769 u95 95),Z35⟩,⟨Z906,Z4981,Z906,Z906⟩,⟨Z1763,Z5496,Z1763,Z1763⟩,⟨(R u36 Z2678 36),Z6276,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4464 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,Z5126,Z1038,Z1038⟩,⟨(R Z1975 u110 110),Z5616,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2954 121),Z6632,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z476,(R (R Z4789 u12 12) u76 76),Z476,Z476⟩,⟨Z1220,(R Z5283 u124 124),Z1220,Z1220⟩,⟨Z2212,(R (R Z5764 u109 109) u117 117),Z2212,Z2212⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4873 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5400,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R Z2448 u109 109),Z5972,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3663,(R (R Z7264 u55 55) u95 95),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4042 u12 12) u76 76) u124 124),(R (R Z7796 u55 55) u95 95),(R u65 Z68 65)⟩,⟨Z940,(R Z5013 u109 109),Z940,Z940⟩,⟨(R u36 Z1822 36),Z5518,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2738,Z6352,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z331 71),(R Z4720 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5180,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5636 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z6704,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,(R (R Z4806 u12 12) u76 76),Z531,Z531⟩,⟨(R u57 Z1239 57),(R Z5312 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,(R (R Z5791 u109 109) u115 115),Z2241,Z2241⟩,⟨Z3470,Z6909,Z3470,Z3470⟩⟩,⟨⟨Z782,(R (R (R Z4889 u12 12) u76 76) u115 115),Z782,Z782⟩,⟨Z1568,(R Z5426 u115 115),Z1568,Z1568⟩,⟨Z2498,Z6036,Z2498,Z2498⟩,⟨Z3787,Z7390,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4201,Z7843,(R (R Z189 u76 76) u100 100)⟩,⟨Z976,Z5039,Z976,Z976⟩,⟨(R u36 Z1838 36),(R (R Z5561 u109 109) u115 115),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2873 u115 115) u117 117),(R Z6448 u55 55),(R (R Z2873 u115 115) u117 117),(R (R Z2873 u115 115) u117 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4750 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,Z5213,Z1129,Z1129⟩,⟨Z2071,Z5711,Z2071,Z2071⟩,⟨Z3211,Z6795,Z3211,Z3211⟩⟩,⟨⟨Z623,(R (R Z4828 u12 12) u76 76),Z623,Z623⟩,⟨Z1322,Z5349,Z1322,Z1322⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5826 u109 109) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3522,Z6987,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R Z4913 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5455,Z1659,Z1659⟩,⟨(R (R Z2582 u54 54) u58 58),Z6112,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3837,(R Z7566 u55 55),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3980 u12 12) u76 76),Z7682,(R u65 Z23 65)⟩,⟨Z888,Z4960,Z888,Z888⟩,⟨Z1737,(R (R Z5483 u109 109) u115 115),Z1737,Z1737⟩,⟨(R Z2638 u55 55),Z6220,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨Z289,(R Z4362 u124 124),Z289,Z289⟩,⟨Z1009,Z5092,Z1009,Z1009⟩,⟨(R u46 Z1933 46),Z5601,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2926 u128 128),(R Z6576 u95 95),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4773 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1203,Z5258,Z1203,Z1203⟩,⟨(R Z2183 u110 110),(R Z5741 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3352,Z6859,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4861 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1396 28),Z5387,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2404,(R Z5860 u124 124),Z2404,Z2404⟩,⟨Z3596,Z7168,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7774 u95 95),(R u1 Z39 1)⟩,⟨Z910,(R Z4989 u124 124),Z910,Z910⟩,⟨Z1779,(R Z5502 u115 115),Z1779,Z1779⟩,⟨(R u36 Z2682 36),(R Z6292 u55 55),(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u71 Z318 71),Z4528,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,(R Z5143 u115 115),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z5622,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),(R Z6652 u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z486,(R (R Z4793 u12 12) u76 76),Z486,Z486⟩,⟨Z1224,(R (R Z5290 u109 109) u124 124),Z1224,Z1224⟩,⟨Z2222,Z5768,Z2222,Z2222⟩,⟨Z3413,Z6888,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5409 u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2452,Z5988,Z2452,Z2452⟩,⟨Z3752,Z7270,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4092 u109 109),Z7803,(R u7 (R u1 Z89 1) 7)⟩,⟨Z948,(R Z5019 u124 124),Z948,Z948⟩,⟨(R u36 Z1826 36),Z5535,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6380,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4735 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5190 u124 124),Z1105,Z1105⟩,⟨Z2030,(R (R Z5643 u115 115) u117 117),Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z6723,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4810 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1265 121),(R Z5323 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2247 36),(R Z5800 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3475,Z6926,Z3475,Z3475⟩⟩,⟨⟨Z794,(R (R Z4893 u12 12) u76 76),Z794,Z794⟩,⟨Z1578,Z5432,Z1578,Z1578⟩,⟨(R Z2505 u128 128),Z6052,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3805,Z7440,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4254,(R Z7850 u55 55),(R (R Z193 u76 76) u100 100)⟩,⟨Z980,(R (R Z5049 u115 115) u124 124),Z980,Z980⟩,⟨Z1879,(R Z5565 u109 109),Z1879,Z1879⟩,⟨(R (R Z2877 u115 115) u117 117),Z6468,(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4754 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5218 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2078 u100 100),Z5716,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6804,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z631,(R (R Z4832 u12 12) u76 76),Z631,Z631⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5365 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u46 Z2304 46),(R (R Z5831 u109 109) u115 115),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3534,Z7012,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),Z4922,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),(R Z5459 u115 115),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,Z6128,Z2590,Z2590⟩,⟨Z3860,(R Z7602 u95 95),Z3860,Z3860⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36366 ok36366)
