import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s26066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981890280943468608) (lf 57349) (lf 57349)) (node (lf 11068532865973856010252) (lf 9150539923744552026166) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311441748167) (lf 7969885242734605287460) (lf 119311441748167) (lf 119311441748167)) (lf 16712130743)) (node (node (lf 10537246853) (lf 1117019160485757030) (lf 10537246853) (lf 10537246853)) (node (lf 16711622839) (lf 9150666030031676768320) (lf 16711622839) (lf 16711622839)) (lf 14832853205) (lf 3440925)) (node (node (lf 14429642899) (lf 9150638988642703196188) (lf 14429642899) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 8486529212276024311894) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 129757741858980) (lf 3342687)) (node (node (lf 10625612834976808796176) (lf 1117018059967332392) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 129755929673868) (lf 8781388844198808289288) (lf 129755929673868) (lf 129755929673868)) (lf 16175177957) (lf 963856091224653852))) (node (node (node (lf 1204359) (lf 963880280480464968) (lf 1204359) (lf 1204359)) (node (lf 1450159) (lf 8634103147273783115830) (lf 1450159) (lf 1450159)) (node (lf 48934106603593) (lf 999900284157935664) (lf 48934106603593) (lf 48934106603593)) (lf 761917)) (node (node (lf 1695919) (lf 1080949679992406044) (lf 1695919) (lf 1695919)) (node (lf 1441187618913386528) (lf 9150566955237920948296) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 105784551419033653416149022) (lf 3506477)) (node (node (lf 14564139157) (lf 1035927976698888232) (lf 14564139157) (lf 14564139157)) (node (lf 1646665) (lf 9150612001129799385178) (lf 1646665) (lf 1646665)) (lf 1108016365720846534) (lf 3457387)) (node (node (lf 15235063971) (lf 8412580083304722071596) (lf 15235063971) (lf 15235063971)) (node (lf 14966972615) (lf 7969876220142187741192) (lf 14966972615) (lf 14966972615)) (lf 132507192090799) (lf 116553870016523))) (node (node (node (lf 11074084997) (lf 1117009263874179079) (lf 11074084997) (lf 11074084997)) (node (lf 91882494649641645491159056) (lf 8043735284817523802176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136903762043081) (lf 999917876880851032) (lf 136903762043081) (lf 136903762043081)) (lf 3252619)) (node (node (lf 11879456905) (lf 8412580074508629049372) (lf 11879456905) (lf 11879456905)) (node (lf 14161600707) (lf 8265105231896812109908) (lf 14161600707) (lf 14161600707)) (lf 53332689952801) (lf 3260743)) (node (node (lf 1794207) (lf 981894675969933352) (lf 1794207) (lf 1794207)) (node (lf 4899512329) (lf 8855491123045232099428) (lf 4899512329) (lf 4899512329)) (lf 8121098341) (lf 3539321)) (node (node (lf 88858040197222780681601030) (lf 9150548925446248644652) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107619411) (lf 828753600833699860) (lf 6107619411) (lf 6107619411)) (lf 132507124990128) (lf 900814492534374444))) (node (node (node (lf 1630343) (lf 1026943869403299936) (lf 1630343) (lf 1630343)) (node (lf 12349374612) (lf 8634058116775067467840) (lf 12349374612) (lf 12349374612)) (lf 1558297154291458130) (lf 3162383)) (node (node (lf 117108525670547) (lf 9150548916650155622428) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369576645) (lf 8634103163766457532500) (lf 15369576645) (lf 15369576645)) (lf 1859683) (lf 3359063)) (node (node (lf 2214846487) (lf 1026938369496236072) (lf 2214846487) (lf 2214846487)) (node (lf 12175256455500754599946) (lf 7231790284410349322248) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1630362445917470794) (lf 85770966892555)) (node (node (lf 2751766537) (lf 7822284278442500816950) (lf 2751766537) (lf 2751766537)) (node (lf 102762974726248130400518164) (lf 6493992592248802672672) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16510632146) (lf 981884783385329718)))) (node (node (node (node (lf 548869) (lf 1026926277217255488) (lf 548869) (lf 548869)) (node (lf 11611185293) (lf 8855401025763917086774) (lf 11611185293) (lf 11611185293)) (node (lf 119311441649815) (lf 891813892429758502) (lf 119311441649815) (lf 119311441649815)) (lf 1117028512710705334)) (node (node (lf 647199) (lf 1117021358502264843) (lf 647199) (lf 647199)) (node (lf 16711688377) (lf 8486457146985404858440) (lf 16711688377) (lf 16711688377)) (lf 1843421) (lf 3178785)) (node (node (lf 7896026205551422750854) (lf 900814488306286632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 118210990497987) (lf 8634112172065223917654) (lf 118210990497987) (lf 118210990497987)) (lf 1892455) (lf 3490145)) (node (node (lf 15100813471) (lf 1080992560946429992) (lf 15100813471) (lf 15100813471)) (node (lf 5436465227) (lf 747672310303211528) (lf 5436465227) (lf 5436465227)) (lf 15906676909) (lf 1026906483658555403))) (node (node (node (lf 1597587) (lf 1008916274136809483) (lf 1597587) (lf 1597587)) (node (lf 1958063) (lf 9150620988537844842550) (lf 1958063) (lf 1958063)) (node (lf 66526426882121) (lf 7969885249331675054128) (lf 66526426882121) (lf 66526426882121)) (lf 1941725)) (node (node (lf 2214731789) (lf 8412490002516081475612) (lf 2214731789) (lf 2214731789)) (node (lf 140750441873584) (lf 8855446071655795523656) (lf 140750441873584) (lf 140750441873584)) (lf 123710025162959) (lf 3350935)) (node (node (lf 828750302433935496) (lf 900825483422728232) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 40136939708425) (lf 8855491117547673960538) (lf 40136939708425) (lf 40136939708425)) (lf 1108016365720617126) (lf 3244399)) (node (node (lf 55528357437477) (lf 7896107278036934131756) (lf 55528357437477) (lf 55528357437477)) (node (lf 62127843434569) (lf 8191246156226359771144) (lf 62127843434569) (lf 62127843434569)) (lf 1080995317913796782) (lf 123154362794024))) (node (node (node (lf 13221601413) (lf 1035945571099918422) (lf 13221601413) (lf 13221601413)) (node (lf 132503030833297) (lf 8634031095177303195712) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 7969885260326791331908) (lf 136904298930389) (lf 136904298930389)) (lf 3514795)) (node (node (lf 3422740499) (lf 8265042150715703230492) (lf 3422740499) (lf 3422740499)) (node (lf 8338874188302428700867) (lf 8855401042256591503444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 12986944728738600452128) (lf 3244363)) (node (node (lf 18143888187405) (lf 1053952271081603112) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286921) (lf 9150639029324633423974) (lf 5973286921) (lf 5973286921)) (lf 8120999977) (lf 3391869)) (node (node (lf 1035923583015338118) (lf 8855419034664868462636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 891794095449096212) (lf 14295916739) (lf 14295916739)) (lf 974965) (lf 1008900883591462956))) (node (node (node (lf 9740205152083120300038) (lf 1053965467167572064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11437512780695877238806) (lf 8486511185782886891584) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 122610245066955) (lf 3326223)) (node (node (lf 1220741) (lf 8634058096983858167836) (lf 1220741) (lf 1220741)) (node (lf 125907571875973) (lf 9150621005030519259220) (lf 125907571875973) (lf 125907571875973)) (lf 15504023779) (lf 3178841)) (node (node (lf 6375596055) (lf 1117010363385823272) (lf 6375596055) (lf 6375596055)) (node (lf 14698504387) (lf 7305586267904576503816) (lf 14698504387) (lf 14698504387)) (lf 1071986469458690250) (lf 123154362793995)) (node (node (lf 15772000419) (lf 8633941017687197483062) (lf 15772000419) (lf 15772000419)) (node (lf 990910679573217476) (lf 882806692772347936) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023543) (lf 1035927978913873974)))) (node (node (node (node (lf 286739) (lf 1053947874981527616) (lf 286739) (lf 286739)) (node (lf 1062946280693858444) (lf 8486484158687564480566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571270) (lf 999900283486847014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140754200477912)) (node (node (lf 1302673) (lf 864776894657396764) (lf 1302673) (lf 1302673)) (node (lf 4362526767) (lf 8043744296414825070664) (lf 4362526767) (lf 4362526767)) (lf 1810589) (lf 3326241)) (node (node (lf 14563942551) (lf 1035922479140667432) (lf 14563942551) (lf 14563942551)) (node (lf 127008023060679) (lf 9150666042126304673878) (lf 127008023060679) (lf 127008023060679)) (lf 61029808136231) (lf 3391845)) (node (node (lf 15100813469) (lf 8043600165833586163756) (lf 15100813469) (lf 15100813469)) (node (lf 5302214727) (lf 882806691161735176) (lf 5302214727) (lf 5302214727)) (lf 7584211047) (lf 1116978477548142603))) (node (node (node (lf 1409359877) (lf 963886877550231636) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622121) (lf 7896107289032050409536) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769417) (lf 891820490707484740) (lf 66526963769417) (lf 66526963769417)) (lf 17249018097)) (node (node (lf 5435957257) (lf 8043600157037493141532) (lf 5435957257) (lf 5435957257)) (node (lf 4765294659) (lf 8855464086054305038408) (lf 4765294659) (lf 4765294659)) (lf 8265145767599913156766) (lf 3506497)) (node (node (lf 972878685320429704) (lf 1008911876090232872) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5973286983) (lf 8855464099248444571744) (lf 5973286983) (lf 5973286983)) (lf 6913040457) (lf 3359091)) (node (node (lf 11611185285) (lf 8633977040986658373676) (lf 11611185285) (lf 11611185285)) (node (lf 12396716465226540187664) (lf 828744804203675660) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1974385) (lf 126450682626059))) (node (node (node (lf 1105927) (lf 1117010363385823243) (lf 1105927) (lf 1105927)) (node (lf 1080961229026328720) (lf 8412679173491640680512) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885013) (lf 972888576092667978) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 1237139) (lf 9150485866255372320796) (lf 1237139) (lf 1237139)) (node (lf 11953940559313576148996) (lf 8855419056655101018196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 141302345490649) (lf 3260753)) (node (node (lf 10478164998020239958028) (lf 981901273039798312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 119310502109321) (lf 101166881873968) (lf 119310502109321) (lf 119310502109321)) (lf 7583899689) (lf 3506557)) (node (node (lf 26940786663461) (lf 8855464070661142249516) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134419) (lf 891813891356016662) (lf 14430134419) (lf 14430134419)) (lf 974931) (lf 1053936877918584843))) (node (node (node (lf 106507) (lf 1117015860944044043) (lf 106507) (lf 106507)) (node (lf 135252279746710) (lf 8634103152771341254720) (lf 135252279746710) (lf 135252279746710)) (lf 1810525) (lf 3162391)) (node (node (lf 117108525670533) (lf 8486511165991677591580) (lf 117108525670533) (lf 117108525670533)) (node (lf 125908377182341) (lf 8486484176279750525014) (lf 125908377182341) (lf 125908377182341)) (lf 15772475619) (lf 3391835)) (node (node (lf 1302679) (lf 1117012562409111592) (lf 1302679) (lf 1302679)) (node (lf 1053962173398212802) (lf 6493974564656153624584) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7315742765) (lf 774704900767711243)) (node (node (lf 1925283) (lf 8265042165009354391606) (lf 1925283) (lf 1925283)) (node (lf 990910679573102740) (lf 1071957877122252832) (lf 990910679573102740) (lf 990910679573102740)) (lf 8121147447) (lf 1116992772206690358)))) (node (node (node (node (lf 1106053) (lf 1116998269764829248) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 8412724203990356328502) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061472918) (lf 972868784883367974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140754200232120)) (node (node (lf 1433735) (lf 981870486713860124) (lf 1433735) (lf 1433735)) (node (lf 450591) (lf 8634040106774604464200) (lf 450591) (lf 450591)) (lf 53332690001999) (lf 3375405)) (node (node (lf 12416458901) (lf 954863182198259752) (lf 12416458901) (lf 12416458901)) (node (lf 8486430125394151096454) (lf 9150593986731289870426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135805726941383) (lf 3228009)) (node (node (lf 15101075617) (lf 9150404810258172526636) (lf 15101075617) (lf 15101075617)) (node (lf 7449862223) (lf 972878683709308936) (lf 7449862223) (lf 7449862223)) (lf 7449960495) (lf 105562176487464))) (node (node (node (lf 4630618117) (lf 1035944469373550603) (lf 4630618117) (lf 4630618117)) (node (lf 62126769446957) (lf 8486403099391829803072) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564384981) (lf 999907981276201030) (lf 14564384981) (lf 14564384981)) (lf 17248952513)) (node (node (lf 9731940489) (lf 7379562406379015110684) (lf 9731940489) (lf 9731940489)) (node (lf 13624713411) (lf 9150620998433449492552) (lf 13624713411) (lf 13624713411)) (lf 1004422578034032798) (lf 3227973)) (node (node (lf 1286291) (lf 1080969471201902632) (lf 1286291) (lf 1286291)) (node (lf 5436416069) (lf 9150639026026098540640) (lf 5436416069) (lf 5436416069)) (lf 7584145449) (lf 3408249)) (node (node (lf 1026915284114751620) (lf 9150539918246993887276) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839167571) (lf 891789697402585100) (lf 5839167571) (lf 5839167571)) (lf 7583965233) (lf 136347495235595))) (node (node (node (lf 581639) (lf 1053962166686400523) (lf 581639) (lf 581639)) (node (lf 1507492) (lf 9150548936441364922432) (lf 1507492) (lf 1507492)) (lf 16711885001) (lf 3195149)) (node (node (lf 10182981046450943836164) (lf 8486457122796149047324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14295802051) (lf 8634085149367948017748) (lf 14295802051) (lf 14295802051)) (lf 1013431976714764448) (lf 3424597)) (node (node (lf 10805813389) (lf 1080980466318344232) (lf 10805813389) (lf 10805813389)) (node (lf 972888033719779464) (lf 828739306377019400) (lf 972888033719779464) (lf 972888033719779464)) (lf 1925227) (lf 3408255)) (node (node (lf 3288670247) (lf 9150620983040286703660) (lf 3288670247) (lf 3288670247)) (node (lf 1744981) (lf 7969885235038023893014) (lf 1744981) (lf 1744981)) (lf 13651122103079349665842) (lf 900819990092513334))) (node (node (node (lf 9887652990688889487364) (lf 1080989262411497483) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515703) (lf 8855473088855513284672) (lf 1515703) (lf 1515703)) (lf 6510321749) (lf 3293463)) (node (node (lf 10256632915856606773254) (lf 8855464061865049227292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 47834058006599) (lf 8486511197877514797142) (lf 47834058006599) (lf 47834058006599)) (lf 1876069) (lf 3539291)) (node (node (lf 53328528793629) (lf 1117015860944044072) (lf 53328528793629) (lf 53328528793629)) (node (lf 14832672909) (lf 6125057697579801018376) (lf 14832672909) (lf 14832672909)) (lf 16175177963) (lf 864776894657298443)) (node (node (lf 11068316686594672459788) (lf 9150485880549023481910) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 48934106488855) (lf 828753601907441700) (lf 48934106488855) (lf 48934106488855)) (lf 7986798679) (lf 954868683179196480))))) (node (node (node (node (node (lf 90117) (lf 981890277923356683) (lf 90117) (lf 90117)) (node (lf 90673421238059478307602444) (lf 8412679167994082541622) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122610110881991) (lf 828759099599880230) (lf 122610110881991) (lf 122610110881991)) (lf 16577781975)) (node (node (lf 11610988677) (lf 1117019159478976523) (lf 11610988677) (lf 11610988677)) (node (lf 1581241) (lf 7896161336625625464904) (lf 1581241) (lf 1581241)) (lf 1810651) (lf 3473693)) (node (node (lf 14429708439) (lf 9150666010240467468316) (lf 14429708439) (lf 14429708439)) (node (lf 98531217785703672605851654) (lf 8634103164865969160278) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 125909249589412) (lf 3375457)) (node (node (lf 10625756950164884652048) (lf 1053968763756265512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129757137682572) (lf 6494001586253917896712) (lf 129757137682572) (lf 129757137682572)) (lf 1974509) (lf 963856087935844363))) (node (node (node (lf 1335431) (lf 981894678989979720) (lf 1335431) (lf 1335431)) (node (lf 11879702695) (lf 8855464076158700388406) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 1071957878195994672) (lf 66526426882133) (lf 66526426882133)) (lf 1711431637323710524)) (node (node (lf 927837191354318982) (lf 1116978477548240924) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 141300197695649) (lf 8412724213885960978504) (lf 141300197695649) (lf 141300197695649)) (lf 123710025195735) (lf 3522861)) (node (node (lf 12416458889) (lf 1053942375476805672) (lf 12416458889) (lf 12416458889)) (node (lf 44535120453701) (lf 8634112174264247173210) (lf 44535120453701) (lf 44535120453701)) (lf 1108016365720846502) (lf 3506539)) (node (node (lf 1368227) (lf 8633941012189639344172) (lf 1368227) (lf 1368227)) (node (lf 16040714439) (lf 7453376393276635529224) (lf 16040714439) (lf 16040714439)) (lf 132507192058063) (lf 117656804573224))) (node (node (node (lf 13221568645) (lf 1117009264881107028) (lf 13221568645) (lf 13221568645)) (node (lf 132503030849709) (lf 8265096213702441074752) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384969) (lf 1071975470918910040) (lf 14564384969) (lf 14564384969)) (lf 3285391)) (node (node (lf 11879587985) (lf 8855301932278463594524) (lf 11879587985) (lf 11879587985)) (node (lf 15235342531) (lf 8412679184486756958292) (lf 15235342531) (lf 15235342531)) (lf 53332287299617) (lf 3342663)) (node (node (lf 1794195) (lf 1008916274136809512) (lf 1794195) (lf 1794195)) (node (lf 5973352521) (lf 9150639028225121796196) (lf 5973352521) (lf 5973352521)) (lf 7584129097) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 8412697176895033917484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839151123) (lf 8781442893991406600212) (lf 5839151123) (lf 5839151123)) (lf 1153054011731837104) (lf 954857684640038923))) (node (node (node (lf 9740061023700435124228) (lf 1026943867054456843) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499191) (lf 8855419045659984740416) (lf 1499191) (lf 1499191)) (lf 1558297154291458122) (lf 3211535)) (node (node (lf 14295408787) (lf 8265123215508996046876) (lf 14295408787) (lf 14295408787)) (node (lf 13490495621) (lf 8855464092651374805076) (lf 13490495621) (lf 13490495621)) (lf 6913040483) (lf 3408215)) (node (node (lf 270367) (lf 1035945568885194792) (lf 270367) (lf 270367)) (node (lf 12175328513094792527882) (lf 7305577260705321746440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1630363545429098570) (lf 9060024331)) (node (node (lf 3288670217) (lf 7896071254737473241142) (lf 3288670217) (lf 3288670217)) (node (lf 117112149942421) (lf 6494001599448057430048) (lf 117112149942421) (lf 117112149942421)) (lf 991349) (lf 981884780365135883)))) (node (node (node (node (lf 548871) (lf 1026926274868150283) (lf 548871) (lf 548871)) (node (lf 15906218125) (lf 9150548930943806783542) (lf 15906218125) (lf 15906218125)) (node (lf 122609976631495) (lf 909828290939273254) (lf 122609976631495) (lf 122609976631495)) (lf 2039929)) (node (node (lf 647215) (lf 1117024658043895920) (lf 647215) (lf 647215)) (node (lf 4362575917) (lf 8634031099575349706824) (lf 4362575917) (lf 4362575917)) (lf 15101304989) (lf 3211553)) (node (node (lf 10805764245) (lf 963864884028997672) (lf 10805764245) (lf 10805764245)) (node (lf 127007083520195) (lf 8855473100950141190230) (lf 127007083520195) (lf 127007083520195)) (lf 7449927751) (lf 3514795)) (node (node (lf 123708011454623) (lf 1117021358502264872) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436465223) (lf 8781397851398063046664) (lf 5436465223) (lf 5436465223)) (lf 1941677) (lf 1035913683047514123))) (node (node (node (lf 1597603) (lf 1035937874518523976) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 9150639002936354357302) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 8781541988576371720240) (lf 53332287332425) (lf 53332287332425)) (lf 17181802716)) (node (node (lf 5435957261) (lf 8855211860285916020764) (lf 5435957261) (lf 5435957261)) (node (lf 140750441873568) (lf 9150593976835685220424) (lf 140750441873568) (lf 140750441873568)) (lf 123710025162911) (lf 3375425)) (node (node (lf 972865490509791368) (lf 954868679756480552) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 48933703852103) (lf 9150639022727563657306) (lf 48933703852103) (lf 48933703852103)) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 11611185315) (lf 8043681230626878980140) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192777) (lf 909801896888844296) (lf 62128917192777) (lf 62128917192777)) (lf 1080995317913600174) (lf 123151745089547))) (node (node (node (lf 11074183301) (lf 1035945568885194763) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607889) (lf 8855392024062220468288) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272277) (lf 7969903274725300846660) (lf 15101272277) (lf 15101272277)) (lf 3178761)) (node (node (lf 10134659219) (lf 8412616103305648078876) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 9150548947436481200212) (lf 1613893) (lf 1613893)) (lf 12986944728738332016672) (lf 3178833)) (node (node (lf 33537319477269) (lf 1080973869248479272) (lf 33537319477269) (lf 33537319477269)) (node (lf 119310502125765) (lf 9150666050922397696102) (lf 119310502125765) (lf 119310502125765)) (lf 6778593321) (lf 3416479)) (node (node (lf 1035927981061849222) (lf 9150566939844758159404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916691) (lf 828750302432985110) (lf 14295916691) (lf 14295916691)) (lf 958563) (lf 1008900880973791243))) (node (node (node (lf 13490004101) (lf 1053965465221333003) (lf 13490004101) (lf 13490004101)) (node (lf 135801968320663) (lf 8634085138372831739968) (lf 135801968320663) (lf 135801968320663)) (lf 14967070931) (lf 3178773)) (node (node (lf 14295408773) (lf 8855419025868775440412) (lf 14295408773) (lf 14295408773)) (node (lf 15369674949) (lf 9150639019429028773972) (lf 15369674949) (lf 15369674949)) (lf 15772459235) (lf 3277145)) (node (node (lf 778271) (lf 1008926169741606952) (lf 778271) (lf 778271)) (node (lf 15772246211) (lf 675614716265152520) (lf 15772246211) (lf 15772246211)) (lf 1941613) (lf 126452897726475)) (node (node (lf 1925293) (lf 9150449851752004452406) (lf 1925293) (lf 1925293)) (node (lf 990910679573217428) (lf 891813892027105312) (lf 990910679573217428) (lf 990910679573217428)) (lf 991351) (lf 1035927976698888203)))) (node (node (node (node (lf 548883) (lf 1053947873035026443) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 8634058111277509328950) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 1071957877524906022) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140754200477880)) (node (node (lf 1433745) (lf 900805692213231644) (lf 1433745) (lf 1433745)) (node (lf 532535) (lf 8265105225299742343240) (lf 532535) (lf 532535)) (lf 1826911) (lf 3162407)) (node (node (lf 12416376969) (lf 1080958476085461032) (lf 12416376969) (lf 12416376969)) (node (lf 127008023044291) (lf 8412724223781565628506) (lf 127008023044291) (lf 127008023044291)) (lf 131407143526599) (lf 3424613)) (node (node (lf 123708011454621) (lf 8412535047308448284716) (lf 123708011454621) (lf 123708011454621)) (node (lf 6375989323) (lf 891813890416492552) (lf 6375989323) (lf 6375989323)) (lf 7584210991) (lf 94567060045864))) (node (node (node (lf 2483101701) (lf 1008922873824018516) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 8043681241621995257920) (lf 62126769446959) (lf 62126769446959)) (node (lf 12691900407449987498056) (lf 107764488208452) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 17249018081)) (node (node (lf 3288604689) (lf 8264961085922410414108) (lf 3288604689) (lf 3288604689)) (node (lf 5033730115) (lf 9150611991234194735176) (lf 5033730115) (lf 5033730115)) (lf 1008928926708973726) (lf 3522881)) (node (node (lf 972878685320413320) (lf 1026926274868150312) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 48933166964745) (lf 9150612004428334268512) (lf 48933166964745) (lf 48933166964745)) (lf 6913040425) (lf 3424627)) (node (node (lf 15369347237) (lf 9150485875051465343020) (lf 15369347237) (lf 15369347237)) (node (lf 12396716473473078771728) (lf 828753600296828940) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7584211025) (lf 128649974317067))) (node (node (node (lf 73735) (lf 1008926169741606923) (lf 73735) (lf 73735)) (node (lf 1080969475564880016) (lf 8486466149786613104704) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136904298930377) (lf 8191327257303536304202) (lf 136904298930377) (lf 136904298930377)) (lf 3293449)) (node (node (lf 1728659) (lf 8043735265026314502172) (lf 1728659) (lf 1728659)) (node (lf 13490495683) (lf 9150566961834990714964) (lf 13490495683) (lf 13490495683)) (lf 123710025179297) (lf 3342673)) (node (node (lf 10478164998020038557708) (lf 1008922871206674472) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 118760746303684) (lf 999895882152001584) (lf 118760746303684) (lf 118760746303684)) (lf 8120770601) (lf 3539325)) (node (node (lf 22542605918217) (lf 9150611975841031946284) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569923) (lf 972878684648833046) (lf 14698569923) (lf 14698569923)) (lf 974899) (lf 1080958476085461003))) (node (node (node (lf 614411) (lf 1035953265466703883) (lf 614411) (lf 614411)) (node (lf 1107986675685179542) (lf 8855464081656258527296) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 6510321755) (lf 3211543)) (node (node (lf 14295474325) (lf 8855446047466539712540) (lf 14295474325) (lf 14295474325)) (node (lf 8412670170696942895236) (lf 8855419057754612645974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15504007363) (lf 3440987)) (node (node (lf 1826975) (lf 1026943867054456872) (lf 1826975) (lf 1826975)) (node (lf 15906463941) (lf 828750301493461000) (lf 15906463941) (lf 15906463941)) (lf 7584194661) (lf 819740903148535836)) (node (node (lf 128654538801314) (lf 8412616117599299239990) (lf 128654538801314) (lf 128654538801314)) (node (lf 1761367) (lf 891800692518862880) (lf 1761367) (lf 1761367)) (lf 974951) (lf 1116992771199516683)))) (node (node (node (node (lf 1204357) (lf 1116998268757737483) (lf 1204357) (lf 1204357)) (node (lf 385063) (lf 8486511180285328752694) (lf 385063) (lf 385063)) (node (lf 9076798001593970114710) (lf 8191327237512327004198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 958525)) (node (node (lf 1695879) (lf 1008892084880736284) (lf 1695879) (lf 1695879)) (node (lf 1581121) (lf 8855401035659521736776) (lf 1581121) (lf 1581121)) (lf 6510338135) (lf 3391789)) (node (node (lf 14563942549) (lf 981884780365135912) (lf 14563942549) (lf 14563942549)) (node (lf 8486466154191170060422) (lf 8486529214475047567450) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 135805726941351) (lf 3342697)) (node (node (lf 8265006124671624773776) (lf 7379562415175108132908) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13893198023) (lf 999900281473581064) (lf 13893198023) (lf 13893198023)) (lf 110620845065368920025317422) (lf 105557411561483))) (node (node (node (lf 4630683653) (lf 1053958868151468043) (lf 4630683653) (lf 4630683653)) (node (lf 35737416572945) (lf 8633977051981774651456) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709622509769) (lf 1071965575314260038) (lf 123709622509769) (lf 123709622509769)) (lf 17248821441)) (node (node (lf 10805715085) (lf 7822284264148849655836) (lf 10805715085) (lf 10805715085)) (node (lf 14161584323) (lf 8855491107652069310536) (lf 14161584323) (lf 14161584323)) (lf 1843297) (lf 3162439)) (node (node (lf 14698127507) (lf 1116998268757737512) (lf 14698127507) (lf 14698127507)) (node (lf 44535120437257) (lf 9150666047623862812768) (lf 44535120437257) (lf 44535120437257)) (lf 8121016393) (lf 3424633)) (node (node (lf 1368103) (lf 8043744281021662281772) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 7969903243938975268876) (lf 6107603027) (lf 6107603027)) (lf 13577312605488510795824) (lf 819749693805658123))) (node (node (node (lf 1122439) (lf 1080983764853276683) (lf 1122439) (lf 1122439)) (node (lf 1507476) (lf 8265123235300205346880) (lf 1507476) (lf 1507476)) (lf 9150593986187843240136) (lf 3244301)) (node (node (lf 1220755) (lf 8855392004271011168284) (lf 1220755) (lf 1220755)) (node (lf 15369543875) (lf 8855446078252865290324) (lf 15369543875) (lf 15369543875)) (lf 1153045214564941984) (lf 3473749)) (node (node (lf 10537312397) (lf 1117009263874179112) (lf 10537312397) (lf 10537312397)) (node (lf 118760746303624) (lf 7305541231908302716936) (lf 118760746303624) (lf 118760746303624)) (lf 13355938164705535475786) (lf 3441023)) (node (node (lf 2751782921) (lf 8855491092258906521644) (lf 2751782921) (lf 2751782921)) (node (lf 48933972254741) (lf 972859988790345750) (lf 48933972254741) (lf 48933972254741)) (lf 2023651) (lf 954863185621057590))) (node (node (node (lf 9731940485) (lf 1117018059967332363) (lf 9731940485) (lf 9731940485)) (node (lf 16711622839) (lf 9150620994035402981440) (lf 16711622839) (lf 16711622839)) (lf 6510321693) (lf 3326231)) (node (node (lf 10256777031044682629126) (lf 9150611967044938924060) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 56630687899719) (lf 8634085150467459645526) (lf 56630687899719) (lf 56630687899719)) (lf 6778560549) (lf 3162463)) (node (node (lf 53330676293663) (lf 1035953265466703912) (lf 53330676293663) (lf 53330676293663)) (node (lf 15906414733) (lf 6493992579054663139336) (lf 15906414733) (lf 15906414733)) (lf 15906726117) (lf 900805696441352220)) (node (node (lf 11068532865974057410596) (lf 8043735279319965663286) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 52232641372183) (lf 8781397866791225835556) (lf 52232641372183) (lf 52232641372183)) (lf 7986798647) (lf 954868679756480523))))) (node (node (node (node (node (lf 155653) (lf 1008911878707740736) (lf 155653) (lf 155653)) (node (lf 11879686309) (lf 8486466144289054965814) (lf 11879686309) (lf 11879686309)) (node (lf 122610110881943) (lf 8781442903887011250214) (lf 122610110881943) (lf 122610110881943)) (lf 16577781943)) (node (node (lf 11611119757) (lf 1080992560946429963) (lf 11611119757) (lf 11611119757)) (node (lf 16711688377) (lf 8265096218100487585864) (lf 16711688377) (lf 16711688377)) (lf 14832853149) (lf 3490077)) (node (node (lf 14429905047) (lf 819749693805658152) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 8855464093750886432854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1062975421309026468) (lf 3408225)) (node (node (lf 10625756967207516225552) (lf 1080990361923141672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1062970471896088716) (lf 828753600028393480) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16175177901) (lf 981870486713761803))) (node (node (node (lf 1597575) (lf 1008916274136809479) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 9150611981338590085174) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348809) (lf 8781532981377116962864) (lf 53332287348809) (lf 53332287348809)) (lf 2105581)) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 141300197630113) (lf 8486511190180933402696) (lf 141300197630113) (lf 141300197630113)) (lf 123710025195727) (lf 3309873)) (node (node (lf 14564139169) (lf 1080963973643681832) (lf 14564139169) (lf 14564139169)) (node (lf 48933166964805) (lf 8855473103149164445786) (lf 48933166964805) (lf 48933166964805)) (lf 1071983720075411622) (lf 3539307)) (node (node (lf 1859747) (lf 8855301941074556616748) (lf 1859747) (lf 1859747)) (node (lf 16040845519) (lf 891787498379329544) (lf 16040845519) (lf 16040845519)) (lf 132507192058031) (lf 117653515862027))) (node (node (node (lf 10000375941) (lf 1117009263874179083) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607919) (lf 8412670166292385923136) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885015) (lf 1071978769453793374) (lf 16711885015) (lf 16711885015)) (lf 3318163)) (node (node (lf 792721505079361672) (lf 9150449837458353291292) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 14161633475) (lf 8486466160781729382484) (lf 14161633475) (lf 14161633475)) (lf 12986944728738600517712) (lf 3162443)) (node (node (lf 119857371906194) (lf 1026930672914726952) (lf 119857371906194) (lf 119857371906194)) (node (lf 48933703852041) (lf 9150666049822886068324) (lf 48933703852041) (lf 48933703852041)) (lf 7584129065) (lf 3219847)) (node (node (lf 127005875298467) (lf 8486484153190006341676) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430150867) (lf 7305793440084505690132) (lf 14430150867) (lf 14430150867)) (lf 140753663541424) (lf 963864884028997643))) (node (node (node (lf 9740205138888510980100) (lf 1035951068658057312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691405335) (lf 9150566950839874437184) (lf 3691405335) (lf 3691405335)) (lf 1558296054712647754) (lf 3244303)) (node (node (lf 1286293) (lf 8412697168098940895260) (lf 1286293) (lf 1286293)) (node (lf 125908377215173) (lf 9150611997831264501844) (lf 125908377215173) (lf 125908377215173)) (lf 7181475939) (lf 3424599)) (node (node (lf 6375612447) (lf 1053959967663112232) (lf 6375612447) (lf 6375612447)) (node (lf 14698537163) (lf 666607517010395144) (lf 14698537163) (lf 14698537163)) (lf 16040943843) (lf 105562176487435)) (node (node (lf 1433773) (lf 8043645207327418089526) (lf 1433773) (lf 1433773)) (node (lf 119311307415701) (lf 828753601639006240) (lf 119311307415701) (lf 119311307415701)) (lf 958565) (lf 1008906381149601846)))) (node (node (node (node (lf 155659) (lf 1035933476472012864) (lf 155659) (lf 155659)) (node (lf 97318390243469) (lf 8265123229802647207990) (lf 97318390243469) (lf 97318390243469)) (node (lf 118211661586583) (lf 101166210482214) (lf 118211661586583) (lf 118211661586583)) (lf 1693419988264583256)) (node (node (lf 81605370723245044590002182) (lf 1117024657037197323) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362575901) (lf 8855392028460266979400) (lf 4362575901) (lf 4362575901)) (lf 1810645) (lf 3244321)) (node (node (lf 10134659209) (lf 981879282806915112) (lf 10134659209) (lf 10134659209)) (node (lf 118211393167559) (lf 9150621006130030886998) (lf 118211393167559) (lf 118211393167559)) (lf 7449927719) (lf 3539297)) (node (node (lf 10805813393) (lf 1117024657037197352) (lf 10805813393) (lf 10805813393)) (node (lf 6376005711) (lf 828759097586614280) (lf 6376005711) (lf 6376005711)) (lf 1957999) (lf 1053928081825431563))) (node (node (node (lf 873787397950718084) (lf 1035937872303685643) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450033) (lf 9150666024534118629430) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 972874282441506864) (lf 66526963769429) (lf 66526963769429)) (lf 909407)) (node (node (lf 2214731785) (lf 9150359765465805717532) (lf 2214731785) (lf 2214731785)) (node (lf 140750441808032) (lf 8486529204579442917448) (lf 140750441808032) (lf 140750441808032)) (lf 122610245099727) (lf 3408193)) (node (node (lf 972878685320429716) (lf 963875879145439272) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 5436416071) (lf 9150666044325327929434) (lf 5436416071) (lf 5436416071)) (lf 7584145509) (lf 3408241)) (node (node (lf 125905692565667) (lf 8412616112101741101100) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750363153) (lf 972852292208951304) (lf 53331750363153) (lf 53331750363153)) (lf 1080995317645164718) (lf 125353386082344))) (node (node (node (lf 13221666949) (lf 1053959967663112203) (lf 13221666949) (lf 13221666949)) (node (lf 864788446912544912) (lf 9150539929242110165056) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136903762026697) (lf 972885277557784644) (lf 136903762026697) (lf 136903762026697)) (lf 3211529)) (node (node (lf 1220755) (lf 8486403079600620503068) (lf 1220755) (lf 1220755)) (node (lf 55531042054213) (lf 8265123246295321624660) (lf 55531042054213) (lf 55531042054213)) (lf 12986944727638820388896) (lf 3211601)) (node (node (lf 10478164982626875768844) (lf 1117002666804314152) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 110514274869385) (lf 9150666053121420951658) (lf 110514274869385) (lf 110514274869385)) (lf 8121098313) (lf 3441021)) (node (node (lf 1035927981531652230) (lf 9150593961442522431532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698602707) (lf 828753600967917590) (lf 14698602707) (lf 14698602707)) (lf 958547) (lf 1026915279751708683))) (node (node (node (lf 13490069641) (lf 1080987063388209163) (lf 13490069641) (lf 13490069641)) (node (lf 101167352037526) (lf 9150593972437638709312) (lf 101167352037526) (lf 101167352037526)) (lf 14967070923) (lf 3195157)) (node (node (lf 1745045) (lf 9150566931048665137180) (lf 1745045) (lf 1745045)) (node (lf 14295801989) (lf 9150666041026793046100) (lf 14295801989) (lf 14295801989)) (lf 15369789635) (lf 3342681)) (node (node (lf 1319071) (lf 1026940568519524392) (lf 1319071) (lf 1319071)) (node (lf 15772377291) (lf 6051252706886319079432) (lf 15772377291) (lf 15772377291)) (lf 7584194667) (lf 85770966990876)) (node (node (lf 1433763) (lf 7822320307239519846454) (lf 1433763) (lf 1433763)) (node (lf 972894631594852500) (lf 101165807829024) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147495) (lf 1053942375476805643)))) (node (node (node (node (lf 548899) (lf 1080969472745799744) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 8855419040162426601526) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571222) (lf 891803991053746214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410315055288)) (node (node (lf 1695889) (lf 954848888546983964) (lf 1695889) (lf 1695889)) (node (lf 532511) (lf 8412679177889687191624) (lf 532511) (lf 532511)) (lf 53332690034775) (lf 3227943)) (node (node (lf 14563860617) (lf 1116987273641295912) (lf 14563860617) (lf 14563860617)) (node (lf 127008023109831) (lf 8486511200076538052698) (lf 127008023109831) (lf 127008023109831)) (lf 131407143526567) (lf 3457381)) (node (node (lf 12953329809) (lf 8633895976193365557292) (lf 12953329809) (lf 12953329809)) (node (lf 6375989319) (lf 909828288926007304) (lf 6375989319) (lf 6375989319)) (lf 7449960551) (lf 94560953106443))) (node (node (node (lf 4630585349) (lf 1026937269984591883) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 8265042170506912530496) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709622509781) (lf 108863999836230) (lf 123709622509781) (lf 123709622509781)) (lf 17249018049)) (node (node (lf 5436088337) (lf 8412535038512355262492) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 8634112164368642523208) (lf 5033746499) (lf 5033746499)) (lf 1008928926708908190) (lf 3547567)) (node (node (lf 10671595667) (lf 1035933474257109032) (lf 10671595667) (lf 10671595667)) (node (lf 4899528713) (lf 8855473106447699329120) (lf 4899528713) (lf 4899528713)) (lf 8121098343) (lf 3252619)) (node (node (lf 125905692565637) (lf 8043735273822407524396) (lf 125905692565637) (lf 125905692565637)) (node (lf 101553901350691461298454544) (lf 828759097855049740) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7584210993) (lf 131950455947304))) (node (node (node (lf 188423) (lf 1026940568519524363) (lf 188423) (lf 188423)) (node (lf 1080969475564863632) (lf 8634040102376557953088) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272265) (lf 999917870841004112) (lf 15101272265) (lf 15101272265)) (lf 3326217)) (node (node (lf 1220629) (lf 8265096193911231774748) (lf 1220629) (lf 1220629)) (node (lf 117111478853827) (lf 8412724220483030745172) (lf 117111478853827) (lf 117111478853827)) (lf 141302345490593) (lf 3375445)) (node (node (lf 85837127663781805736230924) (lf 1026937269984591912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 972888033719779464) (lf 1071953476190060592) (lf 972888033719779464) (lf 972888033719779464)) (lf 13282196226605658701896) (lf 3359103)) (node (node (lf 2751782949) (lf 8634112148975479734316) (lf 2751782949) (lf 2751782949)) (node (lf 14698569875) (lf 999900282413105174) (lf 14698569875) (lf 14698569875)) (lf 811091) (lf 1116987273641295883))) (node (node (node (lf 1155085) (lf 1053967664244621323) (lf 1155085) (lf 1155085)) (node (lf 135252212498582) (lf 9150611986836148224064) (lf 135252212498582) (lf 135252212498582)) (lf 6241869909) (lf 3227927)) (node (node (lf 14295408773) (lf 9150593952646429409308) (lf 14295408773) (lf 14295408773)) (node (lf 1630279) (lf 9150566962934502342742) (lf 1630279) (lf 1630279)) (lf 15504007331) (lf 3473755)) (node (node (lf 14966579351) (lf 1035951066443415592) (lf 14966579351) (lf 14966579351)) (node (lf 13624713357) (lf 7305631303900850290696) (lf 13624713357) (lf 13624713357)) (lf 7584194605) (lf 819740897712504843)) (node (node (lf 1417261) (lf 8486403093894271664182) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 972865486348484640) (lf 52232775721031) (lf 52232775721031)) (lf 974935) (lf 900825487650652224)))) (node (node (node (node (lf 1335429) (lf 954873081225707592) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 9150593966940080570422) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 909828291610361904) (lf 1777753) (lf 1777753)) (lf 893021)) (node (node (lf 1433759) (lf 1026906483658653724) (lf 1433759) (lf 1433759)) (node (lf 4362575905) (lf 9150548940839411433544) (lf 4362575905) (lf 4362575905)) (lf 53332690001951) (lf 3440941)) (node (node (lf 12416360585) (lf 1008906378532012072) (lf 12416360585) (lf 12416360585)) (node (lf 8486466157489772093574) (lf 8634103167064992415834) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 131407143297191) (lf 3359083)) (node (node (lf 11208532131) (lf 7896071249239915102252) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 7305793433487435923464) (lf 14966972619) (lf 14966972619)) (lf 132507192090855) (lf 109960223064104))) (node (node (node (lf 9463472261) (lf 1080980467862077524) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446953) (lf 8855337980866691924032) (lf 62126769446953) (lf 62126769446953)) (node (lf 136904298930391) (lf 118759604551760) (lf 136904298930391) (lf 136904298930391)) (lf 1157561459784024256)) (node (node (lf 11879456909) (lf 8043645193033766928412) (lf 11879456909) (lf 11879456909)) (node (lf 15235326147) (lf 9150639012831959007304) (lf 15235326147) (lf 15235326147)) (lf 53332690018385) (lf 3211591)) (node (node (lf 1794205) (lf 954873077803057192) (lf 1794205) (lf 1794205)) (node (lf 5973286981) (lf 8855473108646722584676) (lf 5973286981) (lf 5973286981)) (lf 8121016361) (lf 3449251)) (node (node (lf 56628540153895) (lf 8412679162496524402732) (lf 56628540153895) (lf 56628540153895)) (node (lf 5704933443) (lf 972854491232206860) (lf 5704933443) (lf 5704933443)) (lf 140753663541484) (lf 864785695515344940))) (node (node (node (lf 1237127) (lf 1117012563415990362) (lf 1237127) (lf 1237127)) (node (lf 12349374612) (lf 8412697187890150195264) (lf 12349374612) (lf 12349374612)) (lf 1794139) (lf 3260685)) (node (node (lf 14295408787) (lf 9150539909450900865052) (lf 14295408787) (lf 14295408787)) (node (lf 125908377182403) (lf 9150593983432754987092) (lf 125908377182403) (lf 125908377182403)) (lf 1153045214564909216) (lf 3490133)) (node (node (lf 88521223348365) (lf 981902372551442472) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760746287240) (lf 630578719991365640) (lf 118760746287240) (lf 118760746287240)) (lf 1630363545496281186) (lf 3473791)) (node (node (lf 26940786647049) (lf 9150638997438796218412) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400632900) (lf 8191327228716233981974) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023635) (lf 963870384875814966))) (node (node (node (lf 10537279629) (lf 1053968763756265483) (lf 10537279629) (lf 10537279629)) (node (lf 12953526455) (lf 8855491103254022799424) (lf 12953526455) (lf 12953526455)) (lf 6241820701) (lf 3375389)) (node (node (lf 10256777044239291965446) (lf 8855473069064303984668) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 56630687883331) (lf 8855446079352376918102) (lf 56630687883331) (lf 56630687883331)) (lf 107598678076771388835266596) (lf 3244383)) (node (node (lf 53328528777233) (lf 1053967664244621352) (lf 53328528777233) (lf 53328528777233)) (node (lf 129757137682628) (lf 828752500516749320) (lf 129757137682628) (lf 129757137682628)) (lf 1941739) (lf 954848891969896476)) (node (node (lf 11068532859376786243596) (lf 8265096208204882935862) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511432038939215151174) (lf 828759099465662500) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16712130791) (lf 963875882433953856))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232843) (lf 286725) (lf 286725)) (node (lf 11879686285) (lf 8634040096878999814198) (lf 11879686285) (lf 11879686285)) (node (lf 135804250415303) (lf 882806693175001126) (lf 135804250415303) (lf 135804250415303)) (lf 16577650871)) (node (node (lf 774704907479523460) (lf 1117021359509012586) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2039993) (lf 8412670170690432434248) (lf 2039993) (lf 2039993)) (lf 15101305045) (lf 3522845)) (node (node (lf 118209782210711) (lf 864785690750451752) (lf 118209782210711) (lf 118209782210711)) (node (lf 113812943986883) (lf 9150611998930776129622) (lf 113812943986883) (lf 113812943986883)) (lf 129757741613220) (lf 3440993)) (node (node (lf 12953329823) (lf 1117019159478976552) (lf 12953329823) (lf 12953329823)) (node (lf 129757137633420) (lf 7305658325498614562824) (lf 129757137633420) (lf 129757137633420)) (lf 1941733) (lf 1008892084880637963))) (node (node (node (lf 1335443) (lf 1008916276754251848) (lf 1335443) (lf 1335443)) (node (lf 1433767) (lf 8855473083357955145782) (lf 1433767) (lf 1433767)) (node (lf 66526963769431) (lf 891809488611885104) (lf 66526963769431) (lf 66526963769431)) (lf 2105565)) (node (node (lf 1140957193) (lf 8043555121041219354652) (lf 1140957193) (lf 1140957193)) (node (lf 106115221553312) (lf 8634085142770878251080) (lf 106115221553312) (lf 106115221553312)) (lf 123710025195679) (lf 3359031)) (node (node (lf 14564139145) (lf 1116992771199516712) (lf 14564139145) (lf 14564139145)) (node (lf 4899528773) (lf 9150621008329054142554) (lf 4899528773) (lf 4899528773)) (lf 1108012517094375590) (lf 3162479)) (node (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 53331750412361) (lf 7969885227341442498568) (lf 53331750412361) (lf 53331750412361)) (lf 1080995317913796814) (lf 119852807553035))) (node (node (node (lf 11074117765) (lf 1008923973335646294) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 8486457142587358347328) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622493385) (lf 891820483728162884) (lf 123709622493385) (lf 123709622493385)) (lf 3350935)) (node (node (lf 1543675923) (lf 7822320292945868685340) (lf 1543675923) (lf 1543675923)) (node (lf 15235375299) (lf 8634040113371674230868) (lf 15235375299) (lf 15235375299)) (lf 12986944728738600517664) (lf 3195211)) (node (node (lf 1286173) (lf 1035937872303685672) (lf 1286173) (lf 1286173)) (node (lf 5436416009) (lf 8855491124144743727206) (lf 5436416009) (lf 5436416009)) (lf 8121000009) (lf 3375485)) (node (node (lf 819750800901554310) (lf 8634058105779951190060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698586323) (lf 882786896194338836) (lf 14698586323) (lf 14698586323)) (lf 140753663525040) (lf 981879282806915083))) (node (node (node (lf 79791760605864921497911300) (lf 1035951066443415563) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691307031) (lf 8412724209487914467392) (lf 3691307031) (lf 3691307031)) (lf 1558297154224275530) (lf 3260687)) (node (node (lf 14295474325) (lf 8486484144393913319452) (lf 14295474325) (lf 14295474325)) (node (lf 117111478853765) (lf 8855473099850629562452) (lf 117111478853765) (lf 117111478853765)) (lf 7181492323) (lf 3490135)) (node (node (lf 253975) (lf 1080981565829988392) (lf 253975) (lf 253975)) (node (lf 15772278987) (lf 828744803935240200) (lf 15772278987) (lf 15772278987)) (lf 16040943819) (lf 109960223064075)) (node (node (lf 1417379) (lf 8412580088802280210486) (lf 1417379) (lf 1417379)) (node (lf 121510330671253) (lf 828759099197227040) (lf 121510330671253) (lf 121510330671253)) (lf 958549) (lf 1008906378532012043)))) (node (node (node (node (lf 548875) (lf 1035933474257109003) (lf 548875) (lf 548875)) (node (lf 130304007577765) (lf 8412697182392592056374) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 972878685722574886) (lf 122609976533143) (lf 122609976533143)) (lf 136905775325369)) (node (node (lf 1187975) (lf 819740897712603164) (lf 1187975) (lf 1187975)) (node (lf 4094009373) (lf 9150539933640156676168) (lf 4094009373) (lf 4094009373)) (lf 14832803997) (lf 3277089)) (node (node (lf 14563860629) (lf 1026915279751708712) (lf 14563860629) (lf 14563860629)) (node (lf 127007486189767) (lf 9150639020528540401750) (lf 127007486189767) (lf 127007486189767)) (lf 6912794663) (lf 3375461)) (node (node (lf 12953329821) (lf 7896026213243641315372) (lf 12953329821) (lf 12953329821)) (node (lf 7449747535) (lf 7305703361494888349704) (lf 7449747535) (lf 7449747535)) (lf 7584211051) (lf 1080949679992307723))) (node (node (node (lf 872488965) (lf 1117002667811340360) (lf 872488965) (lf 872488965)) (node (lf 26941189365801) (lf 7822320312737077985344) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426865737) (lf 8781623053369664536624) (lf 66526426865737) (lf 66526426865737)) (lf 210014640652382)) (node (node (lf 3288473609) (lf 7822239228152575868956) (lf 3288473609) (lf 3288473609)) (node (lf 1153027619828400288) (lf 8634103157169387765832) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1008928926708973774) (lf 3440961)) (node (node (lf 972878684649324680) (lf 981890277923356712) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 44535120453641) (lf 8486529217773582450784) (lf 44535120453641) (lf 44535120453641)) (lf 8121016421) (lf 3482023)) (node (node (lf 15369281699) (lf 8486403088396713525292) (lf 15369281699) (lf 15369281699)) (node (lf 12396644407632502259728) (lf 999873890375827464) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1076488969238724782) (lf 125351036780555))) (node (node (node (lf 13221798021) (lf 1117010364392734806) (lf 13221798021) (lf 13221798021)) (node (lf 1080969475564880044) (lf 8265105220901695832128) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564368585) (lf 972886377069412422) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 14161191059) (lf 8855337961075482624028) (lf 14161191059) (lf 14161191059)) (node (lf 11953868501719538221060) (lf 8486484175180238897236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 123710025212121) (lf 3244369)) (node (node (lf 10478164998020239958036) (lf 963886874261880872) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 119310502125705) (lf 792723702222815268) (lf 119310502125705) (lf 119310502125705)) (lf 8121098281) (lf 3473789)) (node (node (lf 8486322024707295297670) (lf 8634103141776224976940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 828759098526138390) (lf 14430134467) (lf 14430134467)) (lf 974947) (lf 1035922479140667403))) (node (node (node (lf 900799099506311300) (lf 1117015861950873696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135252279746726) (lf 8486529200181396406336) (lf 135252279746726) (lf 135252279746726)) (lf 999920078253867210) (lf 3227925)) (node (node (lf 10537312389) (lf 8412724189696705167388) (lf 10537312389) (lf 10537312389)) (node (lf 15369543813) (lf 8412697199984778100822) (lf 15369543813) (lf 15369543813)) (lf 15369789603) (lf 3359067)) (node (node (lf 14966595743) (lf 1080983764853276712) (lf 14966595743) (lf 14966595743)) (node (lf 129207314768067) (lf 6125039683181291503624) (lf 129207314768067) (lf 129207314768067)) (lf 7315742821) (lf 85764591550475)) (node (node (lf 1925295) (lf 7896107283534492270646) (lf 1925295) (lf 1925295)) (node (lf 990909030104334484) (lf 972878685319921696) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121147479) (lf 1080963973643681803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080969471201902603) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 401455) (lf 9150566945342316298294) (lf 401455) (lf 401455)) (node (lf 9076770979996205891734) (lf 7969885243834116915238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905708208312)) (node (node (lf 1302663) (lf 963856087935942684) (lf 1302663) (lf 1302663)) (node (lf 450607) (lf 8486466154184659615816) (lf 450607) (lf 450607)) (lf 6510338139) (lf 3309863)) (node (node (lf 10805747849) (lf 900819985864507432) (lf 10805747849) (lf 10805747849)) (node (lf 7896134315035445444742) (lf 8855446081551400173658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 127008828350631) (lf 3178857)) (node (node (lf 15100813457) (lf 8855256905078282829868) (lf 15100813457) (lf 15100813457)) (node (lf 7449731143) (lf 101164197216264) (lf 7449731143) (lf 7449731143)) (lf 7449960527) (lf 100059182333963))) (node (node (node (lf 1409392645) (lf 1035944471588290644) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672361) (lf 8412616123096857378880) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441764553) (lf 972886383511928902) (lf 119311441764553) (lf 119311441764553)) (lf 17248952545)) (node (node (lf 5436219409) (lf 9150404801462079504412) (lf 5436219409) (lf 5436219409)) (node (lf 13356277955) (lf 8855473093253559795784) (lf 13356277955) (lf 13356277955)) (lf 1008928926440472734) (lf 3195205)) (node (node (lf 1302685) (lf 1053947873035026472) (lf 1302685) (lf 1302685)) (node (lf 48933703852101) (lf 9150621011627589025888) (lf 48933703852101) (lf 48933703852101)) (lf 7584145481) (lf 3375481)) (node (node (lf 15369281669) (lf 8265096202707324796972) (lf 15369281669) (lf 15369281669)) (node (lf 1728595) (lf 7969876222341210996748) (lf 1728595) (lf 1728595)) (lf 62129856716849) (lf 136348502523944))) (node (node (node (lf 319495) (lf 1035947767908483083) (lf 319495) (lf 319495)) (node (lf 12416491669) (lf 8855401031261475225664) (lf 12416491669) (lf 12416491669)) (node (lf 16711950553) (lf 1071975465952673872) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 1243008891726479364) (lf 8412670146501176623132) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 125907571876035) (lf 8486511196778003169364) (lf 125907571876035) (lf 125907571876035)) (lf 1153045214564942040) (lf 3391829)) (node (node (lf 10805813397) (lf 1035944469373550632) (lf 10805813397) (lf 10805813397)) (node (lf 110514207752328) (lf 118759604789336) (lf 110514207752328) (lf 110514207752328)) (lf 13282160192310947151912) (lf 3383707)) (node (node (lf 26940786663433) (lf 8855473077860397006892) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 891795194960723990) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 679987) (lf 864791193073483830))) (node (node (node (lf 9887580933094851559428) (lf 1080989262411497479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953526455) (lf 8634112159970596012096) (lf 12953526455) (lf 12953526455)) (lf 6241869853) (lf 3277079)) (node (node (lf 1237015) (lf 8486529180390187106332) (lf 1237015) (lf 1237015)) (node (lf 47833655337027) (lf 8412724221582542372950) (lf 47833655337027) (lf 47833655337027)) (lf 15772442819) (lf 3490139)) (node (node (lf 1318945) (lf 1080987063388209192) (lf 1318945) (lf 1318945)) (node (lf 15906463885) (lf 720650712538939400) (lf 15906463885) (lf 15906463885)) (lf 7315693613) (lf 864776899422322716)) (node (node (lf 26941055082509) (lf 8855337975369133785142) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 6494001601647080685604) (lf 52232775720983) (lf 52232775720983)) (lf 974903) (lf 900825483422728203)))) (node (node (node (node (lf 1597573) (lf 963880277192015879) (lf 1597573) (lf 1597573)) (node (lf 909359) (lf 8486529194683838267446) (lf 909359) (lf 909359)) (node (lf 53332287348821) (lf 101166881570864) (lf 53332287348821) (lf 53332287348821)) (lf 892989)) (node (node (lf 1695903) (lf 1035913683047612444) (lf 1695903) (lf 1695903)) (node (lf 4362477601) (lf 8265123239698251857992) (lf 4362477601) (lf 4362477601)) (lf 6376087639) (lf 3457325)) (node (node (lf 14563844233) (lf 1026920777309929512) (lf 14563844233) (lf 14563844233)) (node (lf 8486466157489704943750) (lf 8855464095949909688410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 135805189808295) (lf 3391851)) (node (node (lf 1351843) (lf 8043645201829859950636) (lf 1351843) (lf 1351843)) (node (lf 16040714443) (lf 882780299124572168) (lf 16040714443) (lf 16040714443)) (lf 132507192090831) (lf 116557292929064))) (node (node (node (lf 10000343173) (lf 1080980466318344203) (lf 10000343173) (lf 10000343173)) (node (lf 91882494582086001678942224) (lf 9150485886046581620800) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272279) (lf 122058139484240) (lf 15101272279) (lf 15101272279)) (lf 3227907)) (node (node (lf 10805715081) (lf 8265006121918684200988) (lf 10805715081) (lf 10805715081)) (node (lf 13624729795) (lf 9150666034429723279432) (lf 13624729795) (lf 13624729795)) (lf 53332690018337) (lf 3227975)) (node (node (lf 1302675) (lf 963880277192015912) (lf 1302675) (lf 1302675)) (node (lf 48933166948361) (lf 9150621013826612281444) (lf 48933166948361) (lf 48933166948361)) (lf 6912811049) (lf 3506553)) (node (node (lf 30239724199971) (lf 8486466138791496826924) (lf 30239724199971) (lf 30239724199971)) (node (lf 5704933395) (lf 8191327223218675843084) (lf 5704933395) (lf 5704933395)) (lf 1153054011731837104) (lf 864785690750451723))) (node (node (node (lf 1368199) (lf 1117012562409111563) (lf 1368199) (lf 1368199)) (node (lf 1343636) (lf 8486484164185122619456) (lf 1343636) (lf 1343636)) (lf 12765570287955625001034) (lf 3326221)) (node (node (lf 10537312403) (lf 8486466129995403804700) (lf 10537312403) (lf 10537312403)) (node (lf 14295834821) (lf 8486529211176512684116) (lf 14295834821) (lf 14295834821)) (lf 1153045214430691488) (lf 3539285)) (node (node (lf 990879889489035404) (lf 1008923970718318632) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 828743704423596040) (lf 1663051) (lf 1663051)) (lf 1630363545496281162) (lf 3506559)) (node (node (lf 3288670245) (lf 9150666019036560490540) (lf 3288670245) (lf 3288670245)) (node (lf 102762974726248130400632852) (lf 6125057710773940551712) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1859795) (lf 963870381587218443))) (node (node (node (lf 11611021453) (lf 1080990361923141643) (lf 11611021453) (lf 11611021453)) (node (lf 136902151184567) (lf 9150639008433912496192) (lf 136902151184567) (lf 136902151184567)) (lf 15101305051) (lf 3391773)) (node (node (lf 12282159251) (lf 9150620974244193681436) (lf 12282159251) (lf 12282159251)) (node (lf 56630687948871) (lf 9150593984532266614870) (lf 56630687948871) (lf 56630687948871)) (lf 129757741859012) (lf 3318163)) (node (node (lf 53330676293661) (lf 1080989262411497512) (lf 53330676293661) (lf 53330676293661)) (node (lf 120959836651660) (lf 7305649318299359805448) (lf 120959836651660) (lf 120959836651660)) (lf 15906726061) (lf 954848888546885643)) (node (node (lf 11068532865974057410572) (lf 8412670160794827784246) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 103367511432038939215151126) (lf 891802891542118436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130775) (lf 963875879145439243))))))
set_option maxRecDepth 524288 in
private def p26066 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70239eca4f18b51cd60b08d44853f058414f47338716351a27ec0711a91019e029806680c7014c031406580a60192034c05300d10d8e2f284fc80f301c403c430380b20c0a182c07306c50c0602c830083870164182405780ae070a07dc05501f503f602a80fc81f3015407c436180e60d8203bc07100ed0f862f383e087bf179c1ef43dd8bce0f72397c8c311551cae1458c588e4f1cf439946e58e7a1b92389c73d0e251c863a587488d371d2c34d467f8e9619fa00bc735002d1c6639a87188cdf1cd4337470b8e86341a362c7430e4d1ad63a186c48d671ad435946a38d6a1a8a343c6b50d0d1c2638587088def1c2c37b46e78e161b9a36ec70b0db91a1638586848e3b1cbc39047158e5e1c522ecc7570bb11c6e3ab871c8d531aa438d47018d521c02376c6a90dd91b4e35486d28dd71cac375468f8e561a3a35bc7450d6d188e3a986228e9b1d4431147498e92188a3a3c7470c451cc63a786228c7f1d3431145d98e62176200bc63f002d071e02f81c68397017c0e541c980be07220e6c05f03990c66030831882130174084406f80b601ba18dc06106350c76030831c862f018418b4d6d8bfa33c2653c2bf194d322e0208c8a839f017c0e741818d1a06026b5c5870c551a7e397869e9a2702bc6894d698c7631da6b3c5ff0c21359631d8c789ac7162c1be431f80c20c7a6b0c10d04b5357e26183ae9abb06740dc4d5b8622105a6acc2290b5d199e02d804100dd0236333808c9a1f115426f41679a1e01e2003c167000d355e35d864a8d7b1af4363c7450d8d092612480a29aab014c6aa4677811a19dc07d4d5580ca00241804d538d960eba6a8c05f0446028a6a7c33b075d1c7e38f874b1a9b1d643174d4b83ae001e13380069a9300bc03c4d4780a60cbc1814661811a19843a186cb0761351602980fa9a8313046a04d0b8c9e1b3a683c66101191bfe07983ee8d2f014c0e9803300c50a7e05681d7042a001a120c27904e1070614f8240802313041da400780a6342c37f8697038200440038d069a17014c32986791a15350e11285ae8d731cd435c46c38d521b0a687cd0f0119198e331808c9913023464483ae9a8302341da8c899912198269fc2250b7934ae69582a09a7b02f41264d3b8c9e196a69cc473078212542304cfd80be33f269bc28b046a0a8269ac27904b534ce02980ad02c2060407c86750d1934c636986a90cbd34be05e820d0499344605e820d1a2134b60cc84de9a571cec35746478c8e1b4a694c1a704bd349e31187390e961d22692c28304b5192632486dc99fb088c67e4cbd997a131a691c28304b134863ac86f18e961bc239dc73d0e75347e06a825a8daf1d2c36b4d1d81ca096a68dc19305593466157815d8176057268bc3a5096919a605c86688d2b1cd434a4d158d1a193e39a864e9a27015c0eb803100c519663a2865898ff17643118c7f0e61344602380869a1f19843a186568cd300f40434647811a191c33446658cca0232686c08d0606199435fc7350d7d342e031800501f11a9633b808c8c87190c04646758e6a19d233bc6750e6a1992321c6430ccd191632286a482bb057467f46718e8619c2321c6430cee03e2349c7430d251aee3a186ba9a0306040468d010d113426048824c9a0f03e403186710e86192a336c7450cd934163ac8d038e961c7a320c65b0c8219bc06b4d018e86198267fc045010d33f60ce81c699f70b941f44cf985be33de24683e88c93192439f4cf580fa0e1a679c5f905f60ff2678c6310c2133be082841699db32a40164ceb898e179c1dc87070db20f7a674c19f008e06e2673c0e519c51a9e3ab86a699cb0354671c28704b5338636b874b0e09337e1e2843919bb123c66dc0e707d533661418cd781da096a306c5e30c193356241862a99a717fc2228635050a1852399c7330bb11b6639e86d899a3012c0dc4ccf8daa1bbe3ab86ee999b030c1264ccb87fa1b54370c7570dc133261258245014506960d2822903e5331e11381f2998b12342c382eb06f9330e22486330c2133062be848306da0df265fc4c5197b1cec39e8706997713fc31483e89973179c21083b907b932de1cd82bf06e132ce6598bad065a2e9a65ac6330c3132ce1a18331174932c60488095096932be3958676995b026c0164cab8c461c4c39e874c995306842f04ca780c20e6c18b4ca5873a0dc2651c5ff095d328606783d6993f12241c14c9d8bb6177c20a4c9b82de12c264cc6350c31325e2fe8616992b125c26446fb8e861bea649c489070d324604780970335114e2298618991f162c3154c8d813a066a645c05b018201ba644c7430d9512ce06d81ab0059106611285ac882710642ee8412895f12cc04f84ae990f0f3c1e88259190b06dc0d7802c9907162c640c4910c5531fe3ab87468e231d2c3884c7d83f631ee311869f0e5e1d3a63cc58b18ef12243154c758bba05c41384c7388e61182638c7370eab1d5c3aa4c6f8bba31b6319828108ae1852635c0d3028931a62ef85dd0a4e148411581c698cf319c56d842315f9319e213842d159126962f185f10c19230e146828f134922ae461828b115531961e483cb005931866308c638ae22622630c1b31225073e0d18227039d317e239849518bb0f0422f4a4f949e109c2148a34949f28c42188a4e98b729645368425147d316611c857503f5) (q (ReplayFast.packedGroup 6 0x1ce437887b110ce36fc6818e078abe18aa6dbc55f1b7e36dc3154dcb878e0fba6dbc61d00e618ec31b880f10fe129c43e8db70c3a18840388dc08abf01cc2b585810af6157c43f47b180e61dac39c86f1094a381c41c8d9b10ae1ec46e587cf1c1306cc12f4dc9810a0e1a3d8ce09059601cc3b587390de2129470388391b36215c23c85e30e4237243e785710f613726039876b0e721bc42528e071072366c42b867f1b9236b440781b31c170a0c1304e0980e61dac39c86f1094a381c41c8d9b10ae11e42c3842d0e6e1d5468186d70cfe0f741db85d5090637e443e85610c5604f42b6878b10fe36b431c880e9bf3120c2f584eb06da11bc6fc85689c0f01cc7038ded1bde215c2408dc69c0f11c42398857078e371e17583ee8ed7371c41685eb0ed6219c218860c9c0b0414303841a9c07181c1384dc78bd6371c3b58867094a17ac306842d084e20e442582e5078a0fb2700c2e507e137f631b84de9bf31634249862e9bbb1cc438e8560993b0f141f5476b894a12246ec841d0ed620b4217883905d60fc23b5cdd9083a161c24484a50ed60b841be83f11072108c425835d06a613fc2838041061a0c2427584ef06e200b42518101193933ee38d86988f63330443e46df8a921ec2252c4a519f620e423e878b0dbe04f442b4cfb8dbe215c1e384a508e217ac0798cfb0c1a10741f48cf905d620b42a3887299f712943c584710c3a1ce46818db319f618aa6ebc2eb0a0933ee252847b10ce1b7c42b83c708e233ea36fc4a508ee11d46ee44a581aa01c436f861f094a054c6fe4da18c0e041413844a58cfa1b7c252885700e61bbc2328d9b10720edc6eb88671b7e15ac3158cfb8c6e33ec43f46df9bae219c36f8da101ca1e2c1468d69101d3686252885701aa178c03980710e8e1d3437786851b36054c6ee46df894a215c6eb88670bc601cc3148da110fe1b7c3e78ddb0e8e1bbc6cd846510720edc67d4ddb851e37f236fc5890dbd368625288570bc601cc6d085850e461c743e786f70e620a3c6cd8ddc894b12946ed858310fd12962528dd710ce11fc06a8df90c5618ec407828d1bfb03943c54df98bc61d343428df89bb712942f180731bfa1d1c38d8dda9bfb150443985891b961f3a6eec78b01e620e26edc4a710fa15ec36fc54110e5157e43e84a78b1e157a252c0d500e2187c25283b7078e0f3441c884b08460f7c36f86871bb912962b58dd710ce11fc06a84a508de129c43f86370c55129e2b68dfc894b124c2f58ddb0eb218bc2c684a5094e15ac3b5846d1c021f3c0f280a300fe327a700c56b0aee15c4439887d1bff13ac2b44dfd86da21f26efc293101d376e30f80711bbd064e31d81930555375e0768839085a03546e980d51bae03b441c842d1bee37a442b8073098a124c6ed87390cfe1b5c68183df0baa37e430f856110fa37ee241836d08dd37e60388ddc9bb703b46ed88389bef37a442b83b7079a0f7c42586d7093637d638284c499770b9465d4df389de00b26ebcdd701da20e26f8c0e70f1537be24b84629bdb01cc1db83c708ca215a6ebc0d500e610b46f488571bae1c1436b8d0307be0f842ea82cb0906330443e85630ac215c42b7858f0b1a15ac3e7887310fe141c2e0820d070d375e06a842d1bd2215c6eb813d0f1605fc4078ded07be0f841dc884b05960ce4416844306a60c343d885490a9e21cc43f85810c7213fc2e385bd09d609142d74ded8bd637ae36e873f0c1937a60398d9b1bcf0eec6f2c6f31bc71b641ef4de18ac221f26ebc42d1bae131a6efc67f1bbb054c6e44ddb885a37662f5860c9baf125c42b842d0bd6375c39c860c9baf0354038867f029a37226eac6390c55374e38287070dae1cec1ef85d10c19374607883ee9b9f13bc276802c9b5b11ec6d64dcd8e361d1a124c42d07ba0b2c1c34243848609226cdc4751b35372e1478dc9827a1e2a6e3c41d0c1937160d38dc381e6097a6d0c56b1b41370611c81fe99f715342a0882d10e6111c67d4dbf80e611c423f848710ae366c41c4dbd8d0e188a6ddc48d107136e61478db783d61f3a6dac19f03e536ce2be858710fa21cc6d8c0731b3d36be10081a90f6136b60388dab851a05fc0a84da99a72369e6d186f29b4b05dc1554da38e7618326d0c0730b0215e4439887d1b3f13942b04d9d8c7618aa6cdc3bb08c9366605d80a29b2f0adc1a583169b2b0dc415c8c929b2700d405781e30682019a6c8c4f10ad1363e245815e9aaf355c03244ad895a0f342374d8d8b160e12235c46b18d5362e27885aa89bb115426cc4dd0c4e13626c4cc99196a066a6c3c3cd08fe128c2374cab856e103c65545138a2614642f04d8585860b042f04d838776117a6c0c38d0e1535fe017833b18b535f627584fe9af708941264c5b98b601926bcc5830c5535de246862a9aeb160c6404d73886e0f1467c4d718b3e028a6b7c0cb0211353e0c180770cb21a2a6a4c74f05e5351e10a850d0b6a166a6a2cd0b075d341e68a818299570e8418b466b81f219ac06b4c5b8c9a196403b4c598986060a335c6710cd5293e327806691870e8c15b83188e9702bc1a2874a915715f4315475799560d8a3a9c58719011d4615b82f28e9f0af415d85e08e9716dc1c783b08e9318c430c47458e9a1c24262416780e2059a259c0e909651d0e0588d4e80230e3400841c1842e) (ReplayFast.packedGroup 6 0x99c6014e218bc610c423d8e069c3f161c1794e1d891218ec4554de1850618d46f04e1b8bfa184a70ccc51098d10f621e8dda9c2f066415746db8c760a0c36d4e158b0218aa709c491070538466e984c69c1f111c1f44e0d890e10d464e4e079b4618fa6fbc3bb07bd37c638e855c9b9b37342ae4d2d8c7634b26f4cc8b055d378e24b84609a7700bc0328d3b09f937860c782aa9bb717fc30a4dc79bc618fa6ddce1107b936e611381a3039136ce3788705098d36c626984b69b5f01cc1c9870a9b4b03a41304d57818605bc0514d2987460c7265cc05d1971336e2458435078a336a685c4e506c533e62f189a50516349a675cd570601339669084608ddb10cc3768654997301842094c6f9a160ec2628c7090e9919de02a86769897013c0164bbd89e62eee30285e09107025404985aa90ff0e5c2858302821305c4068810890fb100c3b5c3a106391a961cd876a84ab058435280fc849f0954049824e90e71244042815e90cf0e9420c48578c421f3c24d86d50eaa18ba3c5c2890f15212e22b8cb49073126c6d2880f8c42107c67547cf8772107c1ef478b833218d415546db83320aaa340c6350c55187e2438d9c894b121c1f443e78c02082e3188612829b01c4252888318961e2c42b820b0e4a1a1c1f3828d101e18d4142825b01aa36940a643e784160f9c391420b8416187c3e7420b84160f9e342884a8417215c1f388390bce082c3e7874c84170f9c41c8c6f094a220c039868104161b6c318887f094e15cc43e8d2910e51b6e25288830db61862425c85718961e2c252888300e220b667281528d0312944418bbb0c3e215c625878b094a220c03886811b5a054440781770c6a3142340c41d10ae129444186810d0e1b64372870d08b21114416884b09360ee465c8bbd09890f9e252888308a20f9a2afc67f0e090f9e433848d0abe0f9c439486790ae1f3c3a68c6f0d4201cc2e58db31bc11f3e625878b094a220c146828f1b5e203c3e7887d050a36c412c81b310e5215e625878b094a220c23e847b08ee20e4433885708920f1c67c820a9b6736bc03885e510e613ac28081a7036608043e74daf989636e43c54d2989d60b8427f4c6f8ad636ca625c0e5094a338c441455f8416157c1728bbf87d2177c27f43e78ae60f9c43f4bbd883a129444185f507fa0c8c22c882c9777115c43347eb878e33e21f3c4a511060f863188d7886e715e4315420b894a220c039882d041603541f386330c62219c43f83ab06e620e423c842b1bee1fac38286d71a060f7c1f084a707720b3443e884b10e613ac2ff85e08fd7129444183e70c66219c1b9883908f2082c416842b0c6221fc1d58635101e01c4266817f0f16056c5de476b857e0c621b9c82d094a220c1f3863310ce18c443f83ab0c4e0dcc1f483c7078a1dac42b884b0de211cc24b84251be90f9e41683e7177e36ea1f3c3e7191e1f3a1f3cd2906e60f9c41c8bbb1ad621ca1f3cd2907ce219c10580d5105a179c62584790fd61cc4166871d18dd34a66ed820a98a30a141554bbb87d21dac37a869f1a511b6e252828711050f9e4168e0d090e2efc41c43738db620e410583e706e61f3c2c5862b0db620e41758873105a12945dd88828db70dcc3e7858b0596082c06a882d094a220c0398bbf1b5e219c23c842b1bd20f8462888570db60db438e887d0c5618c4253887e9b5f2efc7034373905a082c1b988391896376c6d74c4b977e1294441856b0aea312a6d7c2cb105a082c06a8bbf0fd6383443347eb8bce11e42158e1107c10dce252888307ce0bac1b988730bca15dc079878b0fd618cc31a8867101e11ec6de8dac8fd715dc3f58d298aee01c46d747eb8d321c6c6e3472b8b02171a1b9c28f1be1082e1b9858b1c2620b43f58839177e0dcc10582cd10e6161c3958386989721fc5dbc6310c551cae1048506841720b43f588391c1e219c1b9842b177e12944418071176e082c315863110fe0eac6264373905a1fac41c8e0f10ce10ac5df84a5110601cc038872b10e60b341b98c4b176e0ddc3158bbb8c62150c43f4373905a1fac41c8e0f10ce10ac03980711c260dcc1bd8bba8e5720b43f588390f9e2efc2c38d290e56384c27f472b894a220c03984e109d618ac43e86350c6215c42b0880f10fe1c94351872a9c2720b43f588391c1e219c2158bbf094a220c0388c5106ea2ef431583ab0c6221fa628c4a5110601cc315863118a20eac43f4e118dba1d32707c82d0fd620e45df8e0d9c0e160c2c3887f0a8621ca703c4a51106377e319862a9b8f36cc3154c6f9c0e21ca5dfcbbf0912219a629c2870c292efe0398bbf1b36314a5dfcbbf18a7120c42b4bbf8de61b6421584710c4e18a4252888307760f7416582cd10e613fc2ed86108fd712346c3885700e601c41f883eb078a212c24f8c6f0fd612bc6298375177d1fae2ee84a50fd6220a637c5dd094a220c21288670fd718cc63786150fd60a246ef4dbf892e36de23984c69b0f12041e383ea8dbf0db46c344a5894a1b7c43947b18ade36c23b5c073076e0f1c1e288571096119e24f8466894b1294039876b0e721cdc34d86d70de2340c3aa87b110ce36fc2af8db71c1a18dc43f8e0f10ae371c41c84a710fa37e41db83cd1096108c1ee8ded85963302253c56d094d371e6f68dc69c1f01cc6cd846510720edc6e34e0d8ed6))) (q (q (ReplayFast.packedGroup 6 0x180c2934647865a3a2a294c00704aa0a7c090805b16c22d92194c49107dd018e683806284ab191c19d832916b209542944b598c8e0cec00380611d01191e1948007053e0184618812117890ca6197800700c23a0414f800706520cbc0908bc6800f001c14f81210c8e2d6419a805b16c9191e1968b588767191c1d94b5980c22d8c003825582420a7a003c05b17b2001c19a8b96800f001c5ec805b053e0cbc5af811b16e602d402d811b16e601745b383fb16b20e5402d805d16ce017c5c2805104a92f660308c3500b6018473d4bc98bde1832432c17f0999133e1fd81d70f450a7e030805b053e39bc659429f80c2016c19a8cb2800f21942448e79053e2f2443284cf000e0ccc1978e1f18790a7e5e48865099e39e40038061053e0d147308c34853f01847308c36800f18ec31b8007053e018461f8c27068a30a214fc6370c760cbc1998c3f1859001e02f8007065e0ccc60c8c5500ba13545fa8bdb04ce0a7a003ce63042a075c5ec80af000d2f66030805d17b20d145eb4e79899e018402d8cb29cc3122470fc11909bd37de2c2862a980305840c244cf98022f2402d84cf02422e6a61fc099011e094a267cbc910ca30046fb832100b6133c2688e1f064604842258c3f1721387e600805b1d0a2f226fbcc011cf22f226b5c4751bed30065e48c0106760b2c7494c0190ca2f2419080611802133c2688121089630fc7118c329873009400c8e1e980301846008121187130061978c00987f009400c8d6b05e530060908c3e90cb3a446008e6117920cd42fd805b10ca048474ac32717212196437832107ca219422d4e9380c204847404e9180b63a440308cb29d230cd46004e8f8c0e09d273cc06100b604845c948658a76151c4328e7910c130067308bc918023a442fd886f00c2016c419842f1d263a3c7314e9380c2016c0908e7a980339846008bc89d2303b45e44c0180c2017c02d8c35182a2e940908c009d1f2e9c61b8c0184ae3a3c6004e6380c2017c60b8e6318293006600834517fd39be1a38349189d2f26737806116c7016c5b18347179139be19a8e6e9d1f074c3d44e7d9b0e12e2737c05b1cde2d92730c05b09760e9c73e8e6116c93a3636086bf195e199400680fa9cc312ec7304e8b864e2e7a730ce7d1cc13a2627485009d0f177c2ed84169cc30e9c2fd805f00ba016c5c48b6b1d0e2eb4218842b084a210c4278e610c0e099c3f84e8780b60e9c742c121172d39f67428e7d074e0cd4090834900c2313a742c335074e14a60308bc88a4b14a42ed85249d07123464e4e81986a39fe1948c329cfb0e9c19a806118690e9e030805b065a0e9c73dc3471725174e2eb85d307f939e63018e4a974717ac31743ad86da15a21d3c347074d0956133821b04a90e9e19685fb00c2016c1d3841d086210ac2618425109e210c5ba848d023232721d3c32d00b601845d48ba3074e0eb404d8097174e04840928b6316ea39e41f984b69cf3016c030805d16d20584063805f170e086c33b4ba380b6018404d809700e62e8c73bc46d096937262c58dc89ceb0ad41b04b95890218aa5acc05b00e201cc5ac8375172939ce7118b929ce3018402d832d172539be030805b065a2d8a72fc6d70e0a11e42634e5980c2017402d832d16d13956030805b065a2dd2424c7a90a7e21922fdc5fb1caa3964424809b012e111425b4e559caa21241438e531cde397c7394e6f88b2212272dc177025139561428635109217ec30985fd1cb639647378e711ca939ce22c87d89ce3017c2878c109cdf11644154e6d8b0213fa735c03500ca0b4435b864c9ccf026c04b84b696c301845b0832f06762f125b0c06100b62d8c1918b60906f20dc3cf4e23865e0cec618427f8c0209fc7114e5980c2016c19683471751212672c88489cbb0ee41ee484990920a1c620484980c2017402d88490f52396420987a3083e10943cf879d05be0d52424ce6b050a18d430a85fd1bb639a466c8e671092397420f88369cd7017402d8287026204bc0728c909cd3180413d8e4c9ccf017c72c8c109ccb08f41504e6380c2017c02d832b068a2e1a72bc09b012e018402e84b71cae12d2730c06100ba0f1420b4837906e06f43ed4e5d8fca06f44324e5b8136025c2ff84b68bf70a1c2fd8e59187d212642487dd037a1e8a72cc09b012e018402e84b7096a17fc72bc3cd082d33ce02d8b968bf70a1c222845108b210747298e5b0bf633cc3f445fb9cb6025c04d8445096e114422c841d1caa396472e8e5f0bf60bec72b4e5f85261fd272ec2931019396e04d809900c2017c2fe86130a4e14a43188d8a9cb318d4155811b19c5395e4238849106211e426287030eaa142c3174e5580c230e2729c05f00ba09b2728c20504992ff60eb81d317f9393e0d982589c9b017c02e827299e71f643f287dd19e61f6a725c06100be3926274852699e711e41dc8cf3098a1b843814d558ca21b041978d549c8f0ac419283009c8b087402b4e43875e293e52786ce9c831ae43644e3f87460c6271ec095012616ba2e2c08f0572013401645c18b8218942e24e3b89060d942564e39817201ba71bc7310e3a156a71ac71d0de938ce30385e0870b0db41c24e3189d213fa717c607082138b6239849708bd38ae16b82e9005938a62bb828b035208d41014e278896361a712c5fd1c4718d43094bcf979e) (ReplayFast.packedGroup 6 0x164453b4c1f983e2f9c2608c209507109c2188a829c870eec7164e3987ba0ff419184c49c3f00b4707c3d10bc1224646085491121383659c8497165537fe377870296bf2d7c098456389ce16542b14df9809e0e1a6fbc42b083e2a626f7c2e3070d372617781b50a0936c617083569aff0bbc1c3423f82fe08fa6b7c27d04d935562b986229a9f15b45a24d4b885610b45594d33885610b455e4d13845217023bdc0070ef52076003881c98a317946284d0b82fe053a683c425158d331e11485be8abf05fc266855f029d32ce0bf8a80992b10ac216841f153931c60b6819a98ab15b42b788f898a315bc2728ddc987f17ac7034c39969a15cc5a14c31845216aa614c4271c0d309e0588e42983315f46fc46c381621b0a60ac0b11aa92ffe056818290af17d442b438589060e125fac0ab00ed2fce0b78db088cf0f042334bdb88e637ba5ecc6370b8d2f5e2c185c6978f02ac6bf4011816a00420e0c0b303812ee62398c94975f121c7074679871219e22d4c1730b512eae0b9867285ef02f417b46419c1a19025b1c03716c52ea62488dc8974f15bc68547cf88f21f3a27ec0a709f9114e3198452974b15ec6ff443d8c6610f22b2c0e51a6900f601e8e3888d705cc23541a58aca06922eac5d508c92e3e1d2822901452e261d084031b2d2e1e5c387cd0af61f425c3c5890afe21d25bfc44709ad2dde0ce81c696eb31ec0ff4b6b8bea18ba5b4c4430825088e11181cc839706740e54b6589d615ec2804b5f9ade04ca5aec48707d51c062a1870096b7181c302831a911716442c78ab4908f18142748520906720cc29a854f128d20ce4a6853915711d8e3b18cb28ed303041294763866a39ba3b0c7011566153c4a247018aa215344c046c3868a130c1da4697833e06e20b3c0ab071e059a346c5e10e9e19ee27a802c8cf30acc1b046478346331a2d4c39d1ced169e31882870c250f662be84f706d615a21bcc6371bed0be62d380a10b510bde103829f8092021a0e1c1c31066109c41841c3885a108c42340f98a223912045c49102bd001e00383d900ba016c72c8b6a806311d41dd83dc802f18bc638860c800f00c400380f9053e0f6433c808b065a049402f805b00a2070c5c4801716ed08fe62884cc802f00dc03880c702c202a400b8b6283870c8409280c700be016c5d58b8916ee2d741c882b502c208fc07d867b0d86143c0e1423f80b60fcc1fd8baf1cce0de4225864681170a7c33c83d901f2049400380c70062017c02d805106ea1a5c346823f17122ddc0b0814901522d9400bc65b0cb219d417c80fb01160bdc00b423f800e00dc1ec829f01f204940558e5502c208fc5af468d87b200c402d868c8d2f016c038868d865a2d72339c46d02890be6339866305f203ea33cc3d90a51195e22e83608c8f30e4268862a8c83017403084130136025c6c384b48c1f0a4c3ee41bf8e121ac207cc05b07b239c45cb4017806e01c4063816116c602a432d86570cea005c38581bf01f10f6619a8030811b0174097406382d20fec07d403197b200c4031808c843708e414582a081b30d041a38c4680c701840928e6e806302340188061068e2fca018c60f0436058c0468007015a00c4190806100be01743208c1517ae309c0638d1303ae085432580630ce212ec39a8647189e1d8c06c421b8c82086a11fc4bb047d086e10d860f011a001c030805f00ba30545eb80c707b20a6c1338d3287b3035404c808f10e6093210dc60f000e035402e805b025204ac046800706420d1c3b0806100be305410d805d00c22f5c02f8c15015a026404780d90d2e2ffc1028283049903660b080c7015a00c4028864b0c9a1944338870b0cda1a3c39a80d903060fcc1ec84bb093217ec22d460f811a001c056808f00c2017400c8147029219045eb8bb902c2021c103805d00c22f5c02f8c150c1e309a320c3470119183e10d8d4a89ab120c1c143a980ba016c09443a7829219045b1408d80c2016c0038b9309aa183c5d3888b16ea02345d284bb00b6018402e8b6902c2031c07d86750d1a19ec3808097011e008400c80b50306051c0a48b5b010e0514244858b08ba18ac2688ba9071a1282046c05b00c201745b48007172613544458b7502c2031c07d86750d1a2e9405a823f0306051c0a4808d16b508fe26083a6811b02d402d806100ba2da40b080c701f619e43228caf00be2e1c04780510032021c11f820707560ea45c78769042a023211fc08f0032021c0fa805f00c2016c5c38bc5040e2dfc5c781d1042a02cc11f4b6382922d8a5e2c08f00322e76104808696cb00dc5b1c0a900ed222e030805b0c1e04945d3460f80c2016c1a18ba489ab001c02d806100ba2da406a832107e6183c5d2888b174e0fdc19b8ba9173a135424480d50136025c3158e7d1871135602e805b09aa04aa445c60f08ae183c4458b618c6e12246bc4b5f8292353a445c88b0aa615343da488b911615443db484989fe177c1f7460f80b601845c9805d16d2191c5d3812516ea0c840128019174a2d7c2608b610c1e114429482f31c9621225b0c05b00c22e945c9805d16d2191c5d3812516ea2d7c260886f0aa61ea25afc06100b60fcc04d8097096e2ea2323c3f7084a10a42fd886e8a53018402d82558c8e2d7c5ce400784aa001c030805b0a523a545c94b5f86722e925acc06100be)) (q (ReplayFast.packedGroup 6 0x31ca7a2c4410c2d3d0e1af82390516179431186a3040601d43988715174e0b2c1bf42c7858e15b42b8856f13a13d0603a82cb06be0dfa79fc49709362bca346c13901e61a341f746638cc61b1c33c4f3d81ce11441f54f3b89ca15725bac23916e937c639884e51be13ce669c86f71d553cde16f8eea9e5f0e7425849c394ba0a2c4e14f099b0a0c7a757c095096d3aae2b88eaa804b04f40124e9781ca097a6d4c5ef1b5137d611a8c7c9bcf0f3c6424a3386be0df2509c3cf06120b224d5c239046e24ba443c4731be921761418d1c804b00941708d7f0b0e13fc28384ed1e5d06fe0df8d36907b08dc0fe45298c721d4a012c529004a20f442e87530c7215342a9896e90bb208c757483d804a339c42e47c9879e1782012c529004a1f243a98639107a18e4443854d0c72154c4bb48879286153c554483d9e6a21a42a6883d1d5d21a649e854f15191f26673852914261d4c31c80250f9221a4576855112b521a62398587092210ac434835f06fa0b2c4d5486988e6379c417c0d51a491f264178eae8a53009444385290f9221a475747c98a52339c3e48f09153d1f2650985eb1d5e11d42f388050f92209c14585711d2d284e4378eae8a5314a40128887903a3aba294cce70a52221c53082930aca284a443cf35110e3aba4d5c03114661b52294cce70a5226ac2b8899f052615944c849ab8a5211e478489aa90bb21747574f09800e3abe2c381391afe3c2427f850105b63212294c5871e6a3abc2b8852913653cd623c85eb085a368c3798de29d5f161c2948eae9e670b2c1be45298856125c23c8d7f1bc61bcc37886d90e0a00c426282cb067613fc2948f089d5f11e42f38a3f13660a2c3a38a338dde378a4d5c5e7154226ac7578a329e6309ec12d4f2f835e3be2796c6ef08c13cae0db825e9e531bcc36c80309e4f11641448c989c97126c7254f25847a2432791c2810c2d308e17c8c229e43163c2fb862e9a9b1c846a64f1f879a3ba278ec4e91d253c3e3018f0e9e370c441ad4f19833e3bba78bc4e90a053a4e1888e929e2b16047444f1389262e8a788c5810a0d3c3e18885269beb37d47164cbf997e1832786c3bb18e53c2e0828e8e977713a45dd4de38776378a783cf070a7614f449e4f0989de13b477b4f079512154c4ab4d7f8922161c0408d7e9e0b08dc0fd4f038c0612d420583a50a553c0650e842b13f13bf65218431145d381e4fe842f13e1296e23c847514b5325601e8128958312bc6204a83958232545418e0695832b047808efc9df33be477b4ac195822b742148a849e03108c2178a929dff0c5c2924efd9556108457f4e0795961094547402585d6009237fc5e31c0d00962478025078e1bfa77dc62509fd00960128cc49df302640f94ef7827200b277ac09509613bce4e58d39138106360c6815f017204aa778c0a1012a0942777c22103e506960d285e09ddb139c2ca855c93933bb4594857113913bb62b68575138d276e4ed85710ada277a775c48f01ce113c1f84b6b893e2daa774c5270a460e8e1d183169cb3161c72c40258b0e0bac01284fe9dcf127c31740258bbe009273cc3c11cf11abe34e86af054205dc0af807503fd3b9622c8c969dc71c8472fc6ad0541374620f8e5e93b72d342ba89dc939f273c2a0854d155d273e5a0854715750b1e16385750ae6273a163cb410aee276a012c48d05d60fbc2c3802509de0b1c1b880cd013e37440a24d0b88f6342a2afc47b0abd3b86140826e9dbf285c1498a649dbb181427a85e09db7011476cc0bd010d3b5e24f849715fd3b5676a8b1908ee23d276ac47308f623b2769c48d01023b4617683869ba312346e8802d05720e1c0ad83ee9d9f28642398a0e9d9b160c2468dd49d97151c4944c4786860cf41988c469d9332f43064ec785960fba762ca6d08f62312761c5811c613b0630185e09d1715bc7454ebf889e0faa75ec39f0b813aee24083c71d73013c02583ee9d6f1bcc5ed4e9b8b023a6a566c6010bc123564fd847313f9234e469847308ee2352469cacd08f6234a75ac5770e41238e23e88e299eb124467a48e388ea11e44714eb3809e0bca758c3bb1b753abe2168ead8bd60a2c7034eab85161d32754c54912d53a2e2b889a09a7f34fc7454ea7873e16f2752c48909ad3a8e24d862e9d4311e44594e218ae238826f9c5070a020bbc6f94d3f9a7e171a6a1cd430b8d38e638486e70dba17d41dc849b1c71359e2228d669b77179c6dd4e9f817a17020aac38700ea055274ec6030622104274dc6310b793a66211842d15ed31ee63d82009d2f10bc7034e5f8936397c3e74e959666107c5834e938c06148270cc49b1c313a461a9804306b53a2e1cf85ae9d0b108c57d4e3789ca15bc71b4e818bfa14aa73ec5530a7625ea73cc49f08bd39de2a085431579374624682ed1ba139c6003882e9cdf001c3fa4c298bde30a26fac6f11be917562b68ddc804b00942ea4e67879e00b2695cd2b0c19367e2b78d9e9cc704145b44e35898e0f7c0bb80d510e5175604d83708493124439c86d70491172e30184108ac317542e585cd0ac238d423245d58e8e377437785d49b4f17ac2168da71c8539861e8802c9cb30b847184e5584e205c60b880d10289333e62f8ccf0f9d39162748e449bcf10ac6f38e429a43125c7218d211c9717cc2c8862e9c8b17f42904c2194fa) (ReplayFast.packedGroup 6 0x3b7a5fecc8501be096a5c6cb8d16fa2ff45fc4f69846a07e273dc32d1cf53d9e06f802c987f178c61f4f6382ea04c25c6cf6317193d96003879c839308ac0e440178bd6005a09ac02d026a028a7b1c1dd03a22e127a7c6071c1d3d0e48d849712393c062478c65005a03841f54e8f896a12bc0ba8e8e9c2702147094e059c0a116a77ecf01140128d651a8a3f149a10ac5364a359dfa10bc2168a349e83064426c4b8d98062ff45c64f3994ca125c5364acb8bd62b2a77cc16f096d3b1e7638c0303b62e326c6c4911b193b76419894b156e14f455f4ecf92f206f459b4ec783b2078c5c24eb189163672756c22104a13aae2a489129bfb0eec23a87269263009449880e50d2e097a6bac6030a451f0600387c098530adc18d455b89ca156a581c5470a9215044a54203840603cc12f802509162c0c5ae83f10792013c0cf8ef89607112c012420390ba2c0c10149978c0a148a101c2c7040604f4614899708ea15046ba49979bfa150475582930aca265a755cdfd0bca3ab26fec54119c935d62a4896e99cb152449c4c298a8210ee2a4895886c711546fe42038406339c42e8f570bca009409e83631852277453f8b2b051611d43a38eb10dde0b2c1668abd08760eec23a848b08c2366c249835f09b205641bf4c29804a33941b1813d1852277c2a2891498533d5c2f28025091630a41458d7508ea0eec7558dbb0e621b7437b82cb0d3e0f7c06a825f1b36069c1af8f43131a3d3c1bf4d759eda2cb2614ca810a8a24ea1b1c02506c6339457643638a8a256a101cce710ba3d5c2f2820315d627745878a7f05160d8c09e8b2a86c711d41b14203804a33941014b038b0626f601284fb8c6e30a2101cf570bca00942458203027a35d423a89bd09f62a044ef8b03162113ee23a858f15c2270452c8f6b09f535d62b28ede89f73d0427d8dba959717d42fb8a0a840700942458acb1372293457685f5051604f4569849f040606a44ad4ce58c6e35d2614c48b0c5507fe67d81fe963b1b1c3664b0385160d8a570c5f5093e0f04672862e94cf025425c49bd87760f04565493181de0204045c19101150d8e24f8930804b0d8c01289bd10ba15945338293143126f61b18025137a2b8409e8b1d19ce2d0c6d48cdf16052b860128ce706c626f45a18ae1027a3cd458e49bd90ba30a466f89bc98533b1c1b18025027a159461482931db926f62b28363004a04f44de8ecf08e63cce1498a5c937b04f47638363004a26f47998e8b0ae20a4c4c94f33938629441498a029587109c5614edd93fe3cd45074c29948a3cd452e49c38bc630a24dec9c31b52294414589bc9d8f0d8c67380251ec62bfe14985651449281e23a8a0c9367177c1e48ee8933b180c2f0867b89e619ea4c7c58305be0df2101c58f0472080c317493187821c9e3a686f708c11c4e76e802c86c721741b1898f0a921594498829312391c3e32385248d5f127c4ce468d85b20fba2e9c02b03710d8e4c78ce71e6603cc12f848f10de0d8c20e83f107d6013c0cf8c6486c7263c67385d306c629b22e9cf5912f2151459d43639e6603cc12f813d19ce263c0d38b1916723d5c1b189b30c422bfc2fa83c11dae123c27289cd0bca00944bc8f390a8a08d42ee85df16761abc2c187130dca1c9c5d385330ba60b2c59b82f5070e149c0408d5c86c703cc12f81a7091e139443783c507de0b2c02783630e1e1c6c7768b370c061a324d9cf33091e03cc6738b39139a3d5c76b8ec710ba29b24cec7390de211824c7c98f1e663d9442e8f66931f03cc12d8283136603cc12f8f691b52125c23981a7091e03cc2b28cdf140e263c149899c940f3dbc52a8293140d3dbe2bb8ec71edd3da64d9813d1ed13dbe2a4892c9b53109c6d44f698a8e152479b8940936703cc12d828313653ce61f78ef3809e1a5a4d9cef319ce03cc12f89b314fe0a4c2b28a2a9367339c09e81a709ca125c2398f57091e179466f89b31e723b1c2a58a59147e34e477586f305961c4c1b14ec78bca0a2c755863f0dee1c4c2308ba7076e3b1a779c0f304be04f40d38ce71de62cac4e58a651eae123c4b882350d5e1c4c5d382cb1ed13db62a289709ed7296414589c09de7299414589ca9367337c77989150de6152c38989b306c60b2c7754f3992763ce44b44f6992e2152c7758aa09ecf04f479a8f69138e15dc2a48f669ed315bc09e8f350a9224347b3c479085a04f479a85e31d5a24ba7b2c85d1e6615942a48f6192560a4c48c4f339e66339c0128b331ec23d8e42e8a749ec32b942f38b4313a611e475586f7027a378c5904f5f8b1a1492799c85d19ce3ccc53682930aca28727aec583070d3cce42e8f329eb70f3c2798ec09e67339c7ab85651e653d5e2bb856f13b93cce6738f33134e0a4c4cc4f3399ce3d5c09e84790bca3ccc4f58a2b142e3aac37b8de29e673ccc1498a7e9e6704f414984e508f2299424b8de31a0a1bcc37a8a810e261c746cf835f0922160c072825f034e3ccc5d34f5790ba3d5a682c58f1e4234142ae4f598c7235d27abcce7149a0a4c2b28a009eab1bbc7864f538a9224627a8c52f0a9225d27a7c0751c513d3618885249e97191c1374f418ade17947a18e36840713942b787590e221a6c6818ba704063d042ad4f4989220f8214ec29d098d3d1e3188cf18c0209ec30944418bfe11046784c738ba2)))) (q (q (ReplayFast.packedGroup 6 0x7545c14b7983b22de25dbc3c107f9167e31885790c5616f45db86110bfe167c651847f205705cc25c4ca38c6215e43158bb70c22120c65148a585160a344524bb7a052120c5db4043808601ba627c339189d40a622b8445095d409e00e802b05e540962448dde976f15e45db5023891606441b1425d84f20972810c3b908460f7a80fc487088e38025aec44716b9407621c80ed1d05406e2c185bca0330a1c7a2501788fe18aa71bc5e51c6d036619a80d897ef076c0f181e117ed3b8e1e084609a7705fc7714c2b814e34ea11fc47b047d3016602850f185540561f282f2a027120c25a4df38b0e37ca808c6a50705403e2c384fea01b290c23d88ba900b201423d8776a017237423c88f491af11ec23c88d6a0130b7c1c3500781ce21ca802c1e72007050c01650018ada1bfa7ffc25904b6012c1114ffd851e11ec3904ffb89ae18a42de4caf816232ba427c1c3109d352e5518d4b150d33be67785bc844707ac0f881b8839b073411185be9ff313cc2f04ff78806329a7fac2c508d20dc27f9c58903663a227f8c5890a013e0e7a7802c99df0e947c14607878a181c6774fef892e2e8a7f6c44b07e13fae02683e8999739741dc8cca9fd3161c2834fe78b3a36427f2c36905913f8e2ee826e9fc3029c0334c73892e1d543778c730c5d3f7e24683f09fbb179c23e87209fb33f6c7ec8981131a14b44c34fdb967a3f6c4bf853512f53f6e297854113092cf629e85490a9e2cf27eccfd7168a14e459f4fd78a6615145a54fd58a962d127e9c1e300d100ce01980649fa30a0c0984fcf8a9222827e6c45d0289316601780648c8b121c62c41c18c8a070262cc44b09bd089e05a8c588347068c11381c69f972cbc56f842d167d0c7e1cd82bf063d3f266ae8fc784ee3f16025825a9abf0cac6af439987320e3c26241cd845607327e1c47d0dfd36de24a8db69f830e241d84f458bfe3d127dfc02d1f7b036c12d4fbb89e60c4c2934fb981da113c1f64485890a2eda7dbc187054d3ed60c782a69f6709dc12d4fb184ee09627d7c2791b413eb63828759098a16cc3174df18bca37c27c8c4231f2237627d5c15b0289391e1ca8e469f530e2c1fc8e469f4f0e4415a830097ff12fc0b28bfe9f4b099c6074fa3815e019a7d0c7a9103217ec2ff8f9f89361ff2437c47910de39727cec06100ba1f745b487d88787031c1e183fe8c1f183c3fe4f9b86be15a260dc00710412f7602f805d1836099c5ee4d6f80be01746b74f9988f211ec3be4ebf891e039c75f4f97889e361a7cac3b907f93b262c6801690df0b2c1aa4861800e126c410482785ca39b23f2c479085a3b223d4c7a910c221bc73487e510c221bc0038f27104d3e4e1fd8c148fcb201414987e49b63018402d8db090c3018402d8007104e15246d888609f231ce47c7c6d71cb93cf630282749b1717f46c585269e7715cc272855d8b1e1572794c3f30386210c20f886e9b2b160c6ca4d0b851a342a6c6c0851b19156e2b7855a9d1b123c79e498f8ade3cea471c48d131d234e47188d29b93162c6e44dd78b0e375a1c2c57d070933ae2c48f2898db1804636464380aa190a1c0c0551d190dfe1c0862906fd32be19d803500c9305660a832f195e1cd4009800519d53e360208cec9d6b179475a4f8b8622110c1ad4f8989e60c5a7c3c0ed1f0b112c5ae4f83844a355a7c0c17f08f6131a6a1cd430b793dfe04e809f0b553dee27682dd09fd3dde30384169edf176c138451b8a36178277ec6050a4d27c64f88efc826b1a7409a4f2989de06b428047c98c0e1f223a2c49b0e89208e7948e4287973d9c0af4135904610742488581026a03cc64e84fb079639c40038827084e208209ac8231eb2160427d8f6f1046124409a80251eee3de640e8007085a209a7b7ca350aca0a4c77e4f0180de04aa411c58109f6208c7ac8f6f0797160424880f307963de409a8f0102bd0f2e1f785df07953c061788dc3035e2ff40928f0087973de41f78505079632127bcc2dd07920fba707c6031c1d208e7bf88231ce23d6424881350b020e0c2c08f7b1c5e3de27bfc8231ce204d42488f77827216047bb8d7f1efb07c40164e3d9c7a17027bdc5811d7a3de2411c025092204d42c08dd90e721b5c09c838309d613fc165850105720db4642881d000e00c44114f799ef213b416d84fe9ef30dc409d8c851be50936047809904993dde16d83869e3f177478f4f738a4a35d46534e33879a38ca77fcd751dfd38be0508f729c0b38147174f75809e13fa783cf07085a10bc552853d1285342604e8d089af738f46bd4f73812a09325fac03917e93dc615c802c8a53254c0de8ad6801b03ec006870a826b14a409a4f6f8aca381e0038e6f05261f6209ac1351edd27c6703843113e1379e6f38e329edf160427d84ff010a13ac0124f6985163da26f3cf4f1bcd299e0488a669ed703940974e3f87420c623fac36906f91f06248836b06f91a760d98e96826b0bac2c084fb06ea04d47448209004a16745d2413586ea160427d8085004a13ac5d2859f0b4214040d3802503e20dd45d2804905960b6c03e87f5027a1a745418135012e12d465c469d9c7e00f43fa876300ea159409a869d0f811fd603a841d0aca04d409e87c1000e1a767b2869d0fe927c64f689f1085a27e234ec28b046a07e434e873b0db237641498a010062) (q (ReplayFast.packedGroup 6 0x430e4c68915047224ea672ca7319ca2a02860c11304b542fe1c785b70769328626f816f09ad0f8e1f18ca0a17b319c59d8b11083e2bb26d7c389016a36bc6a94c5798ae228c297889e98af14cc2a488fe985b0f3420a45b598ae16d461643a7818e00dc1d3491d85a61fd248cc91d124e10b448c46bd9cea1af47d350bb8c6e12242e38383017a0a7a852c589214a33ac71550b99a1611ec6de429f87060a7c1be4f579eae274c2b88b42a16f0db46c850b5889e3f7a859c44f0fd542c62ce901aa15f0b846be50ad817e199a855c443025542a6466853d112508fe1d5823ea14f228c11e8902a14b429427f4ecb9d9615242a98a369d973b2c49950a59b9e06d4283500d80c20d6c73748bfa01a11f423c88bea1470404743509794e615bc53e4cb3967632cc4814d798782127c1fe40eb891a35e206ec0dd01d600b283ad075212d38e62108e3896db180c5b6400f816a003a850c16101f940b605a902c9d4717d47514b7b88ea2dea2aec56d0ab93f4e0578fd29faf15247eb4f1f8bbe3c7a498c4f91261080e27c82029b5711ec6d54e75872239d25cac639172941a62c58cd49fcf180c8344ce9841233a2346c48d0d1931660538c589fc300bc7f046078872181a7ddc6031f75391e1fa8e4682db055c0b64d7d8af635f27c6c5791fcd3cbe02d8f8c9e070f347814e8f874a3a3a682c56d1a09157e146855e9e3f0f4c78f47f589061fd2687c4891a1d378e23a8de29cfb151c73e4a9f80f637ba548ca9109362a7a697cca7070533b62368f2e842b012c6764057842a015a106c20d1a5d08a611485671b6940be193902e84e717741394e739ce630d2078c5db0635038607880e10cf5427e244909d8b0e0b841be4ea58c6e3a926c4cd8916bd415e0769056a137113c700509988be0d7c81850979906009265eccbd1791422e2fe8e451c923a241158b768cdf11ec8454181877217bc21684790c1a1f9439c87370e7e1b5c3708709204239741ff83c3098a00ec0b080d7016a19bc0c050958b6e0a8271cc4791c7140d62748e490a4208ac81a50938bce371a848c44b19b9423e6538d62a11b0a3c2ba863ea1170a3431f5089851e18fa843c6370912136a82cc63920b13c162ba8f04a10b42145a58595169942162c785911691420e3018416934715bc2bb89a2a10309e47df80e904b541fe275813520fb0b8473645ad8ad208a42d64cef99de171a80ac04d20293b062748ec0a0f71604280507984f6096283bc28504b1052e37b86f10e9a1c140a584c6a0eb15f4640507381ca04ca825c57b209541860d38d22a0ab09f46d0504d82160a9a733c42717911c7e2c7871e86e718e41b94c15871630526ffc16103050e162c3904b070a067c0238209209937c61708fe89b670e748304d5b9b0a0c5a68ac38709060dc41bf4bfb818234945fb4be397fe345482140cf819e399a254c4a909b11c4e5de8712972b16145ca4be19b9e06cc82a4bdf819a05120b6c0cd02da051218dcd8506352dc61ea83d319092dbe31b837296db110c6ad4461898e37fc22f43ad88e6125c6d9846083bb07742968537128907764a3854312f5074e2be83ac83a32db40e88b7103a62f8a0e8c1dd03a22dba5b6cbe116da075c5ef4b8b804e006c0dc4b818ade37c20f0cb81171607845fd505f81de417a6b8c6390b0a091c2e345a18b4235c2838c627070d3f1e7e38fb0a0df09e46d2506d81de097a835cde71e9e3dc42825065820a10fc78581c520ce41941e78313082d419e13c8258a0cb09e48339064a0d313cc1898520a0cf012c020812ea0cb00b406d8d34a0c70c44724506185720dc282fc1b104bd41760cb84dc962f3cfc58b4f2f82e63cba82dc5dd04e1416612382a890ff017c43f50578872327206fc0df1c113f7e16f8fdea0ab162428246af87821aba829c57b03e238ac6be50518a92257a827c1b101ea097a826c087012633040f9500ba01611f423d8adc865300b463282d9065141062be858b0049384e313862506f937f62f38dfc8e17162c709416b871a05ac3854d2f817a34442488d2f1baa09427d5c0cd1f5540f6313815e9b0302d46c04e5186fe162c65b8483070d36462be8d9080cf00d419d8066949f00d419d8a4e9897088481e4bf78442394243fc19d1895003e1c5816106560fe443f800f17ed21fe195816107f2410207cc6930d7603e400a887ea09713ac2824daf82ca36ba637c5b918dd145e28b851f0bc1146e28a851aa093195436987429a8305946a05047871e087c332504587120eba821c0ad00c941061c08300a07f1b4c1d744198b62106281ec20504a140ee1c482b3060935061c68d40801b1b3c3658675001940e602d80c1014540de0b182170e15312e3a78c4aa06b0e942d55033812602542d640678162019a7fac0b70b720ed202bc50f03b2015a34ac39d1fe9144628883970d7e1a54181801501f1101e2368ca48803101c20085e0a06312441be4a4f8162293c7e0502f856221fa816c38b09860cac1da4f93818e190a6f2c42d12e5328e49e842d12852c36586854912c508fe146823e97ef19dc1c08b7d80260c020eacbf703b607545be4bf797f207845c24b83981a2f946088bcd18122e141c68f928313062426c4b8183aa076c5c04b7b8776379422f4b7988f211ec44a41df83be2fdc5bc81df17ee2dea0efc1df03c2) (ReplayFast.packedGroup 6 0x23c107858304a1031e02f805b03a900860468283018e008412c8273012e070c04d84b70f520e040eb8c1f011a18e40478c4a84e7023404c808f0032008c139862a8703017c5f280ad00c2017402d8b8284e70abc10783c304a1031e139802103861ea4046809b012e016c25b828316e62e6c26080c684e709cc08d812504b509ce0e180210252016c0468283173104a6794884e818f05dc046805d00b6031c1418128818f05dc063812119e5031e046805d00b63f42010c06100ba2da4010808d00be017413e8273018d00860e1809b012e12d41e6849307e619043d48321011a01742218b6d0506395c26685e902ee0e043f2883700421f6a1c0c64106421fc444081bd0043016c02f8b8500c2302402e8bcd04b2008414c829717562f146058bb31f4e0e4405383808c83023414180d68c1f160c6ea44cf850602321e1ce150371035e046805d00b6063c06b439988ae023402e805b033204c2129c47f16dd05662408dca811b023413c81591c0d09362138cbc82b309341498159038711540bdc06100b60d6a0acc24d0f52094c1f98159083a116422787f10fb6399c2f784790772070c39c87370e7e1b5c37087091cba00ec1cc87bd07fe3e041e1817b0cd50e6624d87a882b3056402e805b025603540e187db00b60174076812a8387094c3d4808d083e1f3c36e873f1792070a129c159049a1ea4003805d00b61f747ce8443092604ac2fd80d50fe203b43ed8479085a374c7c080e50ee505663d4808d000e018402e8177024a04640ac87dd1f3a3a1c32084930fb617ec3f887e50bda2d643f44159811a046409281770f5205640e1c2870fe10566030805b1cce109c39c873f0dae1c246db87e11b0e21bc3ed40c780c201742218f76811b031c126825302b21ea41cc860f1062070c2f78e670e7e1c2404686490efa05fc2678f808c93017402d80d70236096a046c159012e023c02e805b011a066c098460f82b21e6404b808f08861334046819b81ca066a1ccc799012e023c02e805b089e023409880e70335056602e80c700be05641cc826d0fb505663cc845502b1094e063879904a6210c229c44f02b303b404640c784a60934063805f00ba09b414987f0818f031c3d4879900be017422a808d01aa0394729815908462f245e98c0f0e72099c36b84530ee505663cc8455011a016c02e813100c205645b4860e82b3183c251816c818f09343cc805d00b611e421680c702ee05fc266812902b2035432440c7818e10b425d87990ef6159472685e90fca133e0308c9117d601745e583fb099d031e21684bb0f32031c336877b21c21ef468e84cf849a018402f805d00b632443c08bcb17d62f945b9828d099e34aa3bdc42d08f2018402e844316d2023424980d51c2119b6063824d0f3205dc0bf8159099b017402d84430261056602e805b0f02035e0728128818f10b423c805d00b62f241dc87390dae0f7c06a8e5b077211e42168bc90e721b5c1ef8e5d0076035439f870907e612ec04b808f00ba016c3de84cd0ef632bc326866d0252066c0a38bc701ae031c0ac8bb08f7b43843f2477b80c2017402d8b6707f62e4a21fcfa517a50ea61d480d5000e017402d813101ca107421f877b104211f4324cbc90c9240823ccce531c0d1dde23e8f9088a711f481042539cd2094a1ccc2930499094e7038f45012e023c02e805b08b23dac6c4424d849a0e6404c808f00be016c3cc82531d8d09363cc8777101a017c229839900b63b1c1268ff30a9220223bbc4530a7a1e623b2c48716fd114e73788190c620e642298fa10c2511060e985df1bf50e66737844110021d941cc84430ff90e663b2841d0f52126c2fd88190bc60e6473380170eee201439d858f211a20440f587bc8ecb1ea404d809700be01743b287fd096e126c2fd8819084e005c5ee85910fae3cf4406476580c2017465c8e871cae1d947d048019cde115480647f981da389a3b2cb590a6a2032220c81516c2438c40a8e6f088220641cc90e50ff90e663d481471cde126c0c087f901e60e642398f9710010e66733873f0e12109c24d8017043e051c3b2805121ce32f41cc80b502c63402220c7a908823e7c2fd50e78bd639bc8738cbf0926126c3fe84371971439e2138cdf0ff9438e87187fd1cde4396221900d80b64032871c81516c209e43eb8777000e1d9402887a9100a126c2fd88191cce109c39f8299052e32f400b870902fa0e6433084c4a1c317bc2f887dc977f2efc8708b3f0a962ae2870c53f0a662aca5dfc94d130214c44c3408d80b60232424c58705d61234424444d85ca113430886250c4e2efa86fc48f07e143762ed85dd089a32ea86dc4ef033a14027eac03f00dd39de2d985b9185d273e4e78b431cee2d32581d06f00dd2ac608e825e8e031c0458187611562154c4bf47018e022afc7ea898c8e031c043b085451299313e4f8829314690c9e1938c4e98eb31d48668bde9b5f13046d74a6794ce136286cc4231615435e74387c8a1ab08d411e89de9a6317942f38ae480f30e241d78d3100f1434e2c28bd8a1a3111c24383f09f0731941f747c98f923e0a860d0c121a236e2686c059072e3432868c1a30c0a0902867c0dd07d943362f090cb87aa432a730cb6d079e3982865c3d3005943262168958858b0b145de50c7884610b44af50c585060a9a860c10d2181))) (q (q (ReplayFast.packedGroup 6 0x2c025e9c27d0c7241645e94bdd8a5e15242bb891097a709dc7d88fb305563f245e8c10b04d92c36305852f16191fc629e8b2e82f739f40bd8e7d0fe225125e2c93f0a922a520ebc58303ae42ea5c7c0911d5d2bde1e385e09527257c2a48af690ff3aa4589425d896e12e4051863708aa065c5494021804209e4302824104de21fc860825c90ff071418587a284bb03fc1ab835b10fe043c12e4b839f1e1d625b8c11d06b52bbe5b88aee831318dc22a818896e315244ae41898312168c7fd45218a421f5c2a48ac395862b523ebc94f084e254a290ce99084610b482841898c6e115482e8ffb03122dc228ac04f0823013412f4021804214844ce86050b46356c208851b0a2a071413c85650c0a096c07487d688233bf427a84108a4318145c181c50f4613cc6c285209707181429285231b0a13d43d14799883a2ec2303c5832175147613c825b0873043c138441189e61e8a1f8c48d079e0fac1f482d901b90f3e24683c9077e037417683f081c3123c2ef80e107d501ee24184d508de01ec3de42758a4a148c1d08f88820f2f140838549152a108c5434107927e108c49e4021820e0084303851d1e15008608384390041041e08383cf09263b247f383cf0822181413a8524879f1e643058bd11706071428e8e05079e1e8a5c1c60b1e7a2e3c5c14bd19fce3c2c208c1c50f450f1602d815e820f10743cc8bc917a20f1420881071d1e12046c38e331796038c33d4411878a1814289841097a31e645e4841d00433f9c5e88e8301c619ec010802c97a303d474147998c0a1e62083c51d0a2a420c0838e331a2d2f2e7f583ea9793182c5e28d4b0a92328a5e2c5530a8e10bc4aa4bb18c6e160c752879f10392e6e31b901a973317ac2398497197d16fe31486270b7d09d62078274971f177c2068efc9707144c7024b7f842a0fba5b8c5a501450c3e2d1830f0a492d9e18f835696b303b485a4b1f8c760aaa556c0d51a69066631d81991a1d2a4e23f84de9523071477e4a85827a36a458f499d8aca26724d8c083070d267613c8fdb04b2096c025860504e203340cf81710cf61f224cdc7bd0e25265e24d87211f59233624d8427002d0ea60bf83a89193235c23e88ee918f34d413c88b988a60962452c8f90a9e2272440cae30a9e2552437c28d1fb921861e7877c90630a0c7ff42af855e20c4463484f919a0a3c4d74843852628da26bc493090e10d426b483788fe3672418c2af08f62a12415c28f1d69207631b881c904305dc843481d8912137a40cca91092e127c54948158c7a3202408c1a31ee5203631d8d1a901318ec70b48058506064a400c1a701aa382a1d4c42707511ff613c8cd68fe314f455647e98aee1bfa3f2c09319191f8609c905f04be06ac19447dd828a2f7c5c5825e800f001c7c147db800e2e3a3ecc00721ad1f5e0038c748f93001c86647bd800e432a3dbc0070f911ed600390ce8f5b001c7304215800e085206ec00701b91ea600390a481c3001c07047a3800e42023cfc00719dd1e7600390528f33001c8324793800e2dc23c0c00717c1033e00380ce8cf7001c33d477d800e26723bdc00720d51c4e00387128b43001c2d04329800e0ca23b9c00720091db60038dce8ecf001c70f4677800e3efa336c0071ded19ae0038f708797001c1e54649800e2ff2320c0071bcd17ee0038df28ba3001c71544cf800e355a121c007048513360038d988967001c6644453800e12ca20dc00719090f0e0038c868147001c051402d800e00b21dfc00718c90ef60038c688753125465e43998bde108c6d14381914a22e4147899a855f11f423c88c8854b36ec2e886fe8547159446542998b161a02139c58319a909462f886fe841f36341af846483af021c00f8ca4838715dc2b789b0829712540a58d6b1eaa1b520a5c14b1e1905ee2a4852f128d04a600381f119820bbc16d900281370b64176809a81df0114023825e81af069c063c0ed04bd026e00381431ef9023614684770e4d01862c38c9280bb0b6467b405b800e03bc7b340238c6e16f2010c1c5132d001e0468007050a001c1cc802108b2023466980070bf621843d44021800e326404640198772424a003c0070f6e006402d806102f61d8c04d4019800e023420e828301ae00840e1845308861ea47cc879f0f460ee46d8808d0506035c003876d0bc6017400c80230f5a15043da82470f2606e414785771c1603546e3409b800e1e7204bc5871ad1017602e80210136001c170808d012e1eb204dc02100c2016c1ab40998dae347c3e740978a821ed402fc63917ad017600387b680a3189c15740219eca001e0108e71000e017c010808d0332207426783a8800f017c010808d00ba016c3d4800707e63ca422d8e67103a1ce423c83b90dae0f7c06a8283025d001e0108c1b00be00840468007012e1ea47bc808d0506269439c86d70be2207423c80070ece018402e80511a3e0f7c1db83bf077a02642498cbf0fca005c1c780b5052e0a6482386770d7e0c045e84099800e018402e841b0c0614f441540979ade1f6202fccd90119008602f808d05060084313808f84b6046c155405f83860234141845300be04a4030805d16d2008404d80972025017e046828300be016c60781db17310086267845300b6017c0468021011e0a8c1528ec6811f0234141805f00b6031c3158ec70132) (ReplayFast.packedGroup 6 0x27b444b85bf1092213c2f6853d055e2424854899d1e0e0a3c68f484f855e27d44d7884f154a2a242f8842d0dfd27ce38d8eec912f041c4f688970c161f824f6c17b036633ac7f88f1109da382402680db00592126246858305d6212478889ad81c62dfa44bc897020e093244bc53b0aa6041c44b891112cb0a3c44f4897912e17c40838964912f14ec2a98107112d267608389490a7a2ad24b2c53b0aa626744c189111c42227a44bc02112411f8609a817a8b7f041c0bd425588f21bfa079c0f30fc109462439056820f041c152825504a2361c01089f30a9235ba2a3c58b1aed095612a82a5020d09562a382510b7d036606c825490d339ec5cb833518690a962748d5684a33364083c1071fe60a94128886904a2154c152854d12b109461528251112e0084687896513530a4c4fb49658a9e00845e48d0e912f041c3cccd23036e06bc14184e918c619da128c2a5020e00842a9854d085e1e6412889391226249467c847d08ea228409e896e84a3094408388970c761d4a44bc02504a3041c152854d04a211f423c847511e623ac2c3883684a3041c15285530a9a09443ccc56b18c23a22128c54d0aa60a94128838191420a3c4894251885e15342a982a50042094449242a5820e3fcc4d682a500423d842a98a2f052627b2152c1070c16070c152879915050a9608389ad03863b0c165860b026a0a9431083810aa6241c44b42a5820e3c542c082a50c6e16f4485c5a51b690a9608381c30bd63b0c165860b026a0a9430685530e720abc6cc86d71cba26a42b88a9883873c540d781c2854b041c3058f15035e3b0c165813511360a9478a81c39d86013c274860303850a962f58deb0549226e23e847911350a961528e5d121615c44b24907851e0a3448349ad820e160431c85bd0b460a0c0c34843813a36d20efc47d1d41070e3a78766820f182c38081df020e070c6c48c6b038700842f581c31b3a2a1c4f989ad155e15c46d188cb10ba210a6d1c28f1f8536762a981c303be17ac4aa89610c1a1cfc71c8b6112e5070e0ef85470a92070c10185e3121224f45e2889308fa0e648444d99855e1bfa0efc60b0e02077c6358d899ae216fe2df8d8785263b2a635c0210c16151c2a487011ae23b2c5e4c293122d16fe010891f0aa627ca291c67b0a45077e0ef860b0e0200846358ecb034633a46da819f1f76169411085bf1b32361c5cd8bc89b0f37646c38d890e7136660128191078936260108d890a92363614989f29b13251449e8893038621ba6c3c5531b0d31ae31c8283030e0aa467e8c6a83bf077c12f4c6b8b460c5429241878c72061c15441df8042036c07280e91a463b2c12c877d034604741e68c6b1a12077c6c3c2931adf008448b8547123d061e15581870965344e2c481b30a0d318e16d900e968f344c29e8ae6930b261429e853518c507160e2826e82bf011c025815e93ab13a472482b71dd126164ea898494f32d1c2a7853d14f132fe2c0907d05c213b465f4d5785d6403a6a5c7bd08dd34fe1ab831f1e1240c41bf8095010d34ae1968cca9a3f15c437f4d1b8b1236724eac56d0aea2752664c3bf1991345665b83529a27255c29a895898d331a429a89570846258a634c9590846259a26dce890c52189478b8b6509be344c26d49d78a7a275a4bacd151a2e14d463489749a2f43244bb4d158a9e14f459a842d15cd2d1e5a389388a07140c4e1c25f09da270a5a3c535126904b668a854f0a7a2b9c23c8b34804304b4680883300420b84680812d106600845a38df09a2b345429a897508f2255a68ac97708f22562631cc6312252d1e010900f09da315a4c2cb470ae2275a419c9850c1620cc4a5853d156d26162a9854d0a7626123ebd0c70fad344e5c490349a1f24a42a78a3c9a03008467bc4e90b0e403c74482db18ad332606e8f84935f2ad42b889ae96ff3dec27f85df0bb62dfa096cb61025932465b28c9109d63d3a096c021199204b2679c1f30442344a664c58104f233cc0db81af199239b416b867699e709e4280906f199133be1728eea86bb13fc1ae806b0ed91ed6172844f0f6933267b780ff0ed932fe1bf8d151c5e3af265cc0871a2238f23dacf7b09fe177c27787b4994b336422d4ca38196097a44bcf91112d324620d84ed0c812f7669f85bc825f3454753837e825b09e40108bdd05b63ebc305858117a6116c097812d01fe106a096c581025e04b4642c0db083504be28085fb0bb603fc138412d825e42b40964c57835e1e8a5eec0210b0213fc2ed8bdd0eda03fc1204bdd804206dc7f44bd39ef60bac42484ff138713bc06e499d8aa614ec4ba48a985160a34454424d8c6e2e6c2c18d3f21750086010899d02f6323401089c30fe22f7429e824d17a62c04733813d163611cc3574bd3804223de6dc8f0a849b00845e989c318ca2f7429e87f1049a23da5eec5650042270c3f88bd318ca2274126c47b02fe3ebc3f88c81049a2f824e1c02117a614bc2a4893502f6182c4e1856518ad270e7a885490a5e11ec14689c317ba15bc0f5898293873d444e18c85187d323622a8bb0990f161412185c6990b31d46b98b0c990332043f8849b17c132067a8849b16192ff62168bfd1f9531d629785491ea231a6216895698cb29bc60fc53d1265306e015801f03712ff629e89548fe31fc44b94bd397a626725f0c9610a7a)) (q (ReplayFast.packedGroup 6 0x122c1258fd90c060c440358e9702be06e46ae81de849703d412681910326122c010810701ca11540e3874105c2403c84f858710e60d742ed824a849b093426d80f510ef0a4c53c424d8332041a0c9c60b0276064c07a829319c9064e66c8192827717ac083813b01ca064424587411cb2064408382e1201e427c2c38873049904ee07a85e3061204cc26d813b09662d1c306847d1a4d064e07a860b0506064c26d8fd890cb22143d888788fe300ac16083bc8e83057c836443793ae244a157c9770a7a2cd2099c0f5020e0b9428181af036e0efc157802107da10dc099841d06121bfa157c4710b0e0aba1f6c2e507da32ec27680dc861303d40838e5906122612359c9670a922c12290c67b15ed136e0838e590a41071e3018f1d120a08ac0e3819d04b2097c08c84da8a43008424c86db0a42153c2a085bf923e044e149893280d7044c035452189321b6c290443b88762b8a035c10708aa16fc12c825b00d606ac08687ac8227041c22a85bf00d6044c08e87ad0cc306ac12f45bf9e36041a290c0f50c1612766728293095912660838e590b7e03d4010823b0a9e15044b9897d1102247c2168520847716fc07a84ad0be20d5c37f829101ea08ec62a43578246345c216854915c5048e0918b30852303d45a08549131108ee07a84ad020e008416387a911022cc411d842d134a0c44221873f0fe21c242e58b6d09263e0484b8f8b0506358211dc0f5095a1ea44bf8b31110216fc083832118ce2c144d287390e7e1d0436b87090d661f3c06a823b1a4a425a11dc87710f22cc41ab817f1f020a8424e8499052208ec33047a981ea15242b78988896712cc29a854f113d1c3e241858b070e17be04187728bdb3f3c47c45bf81ea041c2df830f1cb2150444d45bf861e14d42d2c5a508f211f447845a595ae11ec46c45218be24002259c8a10a7a23f2092c021024a2492256c0211446152449243cb8a9e15046f28880873f03d47ed43579662219447c430f861e236c23d8ada861f11e423e88f2827731a429e90d915cd04ce2f785f11411049629e8a26824715244bb41038266032c09840f5820e03d422785ec81eb041c08180f517520b8c169870b010a124474b81ab0cd6016c1e5813b024a048c65b835a83cb10b42138ac6820703d42c281070206024404a8c870c4e2a7c03f838707060b4c3b98370820703d4083810306120c3c0f2841d176214920f2cd710612161404f81e517ee081c12f8bdf06ca1352187c107020600840d1830e83cb35c42c285eb0c1a1cdc3aa87390de20d8c86985c70b8212cc313858d073e2334149870f0b7e12b4484410381ea041c1848102827f079409f80a28207041c64680f51ae2040c29085a506c61c3c2598c8106ae32f4149817f111d169608180f5020e1ea42c685a50146148444b8a93002e127c0a0887e912f005c466849702822bba3d4c5c1112235c40f38bf704b2097c09080db023a00b4185835a86131ea40d980db04bd040e08380f502060794051410382060c240f38891027e00b2448c1b101d2097a424c8b904b51fc61de81ab04be2dc412c47e18622040e081817316d11c3e5868be087df3a64561435791ae15245bc425d8ba239b2126c5db0eda092e68e824b06a604ec65b424b8886049c69f40f581ea041c811802481eb03d4126824b020e0d5c12e436398ca14bc2a4893484bb092c083825d104e0b942ef8fb8855f26b41f7425d81ea0abc1b18c651152041c0108293112e0972157c24b01ea041c31c858317ba238a125c2af049603d43f08106855f092c07a810700421c3c157836318ca22a412e4363804214bc2a48921052624d2125c63901ea041c2c18bd71a8616f4125809f073e0a7c1b184830fb91f86292870f997e37c42d1c0471971149663a860b17fa12ce7a887f086c737c41708d1106fd0d5e20e85ec8317396408340f581ea062c811810680b7016c12d41df89ea149a0c5c02501e906260ef89fd08f622ba07ac18908e2041c0c5858305be238c1c3866906ae32dc1e3815901ea021c2898e9e8317041c72c81890316041c1b18455055f22fc14982ae86c7041c424854911910abe01081df0b7d062e66c81890c72160c80d8bd719aa168c12584b30316234a0c4c1071cb2062212ec293187e09744c9856f132909762b885771441075e6da82588313075c0c4888f052622420c4c1070312097431b8bd908aa170431485a30b4a0d8c6508197014509760c4825d018e242c2e0425d83ae241c2f582af0fc2041c2f18721187e1d6420e85210c060c44387858d1746124c0d28413079a05c20c4c1d7120e041c7178d090fba42cc48c81890a4a088412e4907851e0a344838549134124666848e2f020e17ac15785250a4230fc3f0c29313463a2c538452586223e2c06090391aa2169429242af8042182c15787e10b7e15c449186ff0a922462447c021111e152445a41d7850618e480d85a3030d062e2c190bb031636540eb9086924728642168c3e921300844848549141e378c50c49099e862e8a482c60320c523262f68bb11137235c4648ad4912f008445a847d08f611dc2df8a19141e213e22387ea90932ec42f6883391362de44a947e18042264c2a489048bdb0b7c47187eb1a2916fe0108f5313fd0abe0108a210a92248a083c1071066041c30587e1020e27b41268021020e) (ReplayFast.packedGroup 6 0x2a0c1d58c3c8647116c5418b5720162afc59d890316222bb424d85f51c7230f41918b450d1a393c3a6828f13bd0c8e1668d2a855f2bf424f8b16832b388c1918b908317175c3248283055e10740ca8b4d0b96062c1e1898b082e14e45a444178622180c81a8e9c8317172c157819503320a0c12d8b4d168610740c5852d1691062e7d780e901b60a0c188867b0c06096438890c51f6e042c5b484170f5a06740c5471199fa35d44418c4a8b973364157819515d62c3c20f8766855f0a0c12d8711032a1b6c2218283055e110c18885cb01d2036c7d787e10346062c3be42afa10a0aba2e5cc410b960f34706471199b206545758283161e0ee43888e4f04b624044ee828f05061a3406a87408e2306545a1871116991d9e0cc8b388e833364575847d21251c462a2898a832b0a0c31a825905560aa40ca8c4a8c9319242eb46ff8db62ce2359c6b315322a2c20f8aa68d671acc6fb842115f51ace6838ad88c93023c55e864916991a9e06d824a8d1b393c4ed46698db6116a047c6350506023c64c4661877220e484946498aa2262a2f6cb97068230ca2ebca7f0bae17b41438ee505f230843248a6b1e8a295420f849b1492311485984ae8c930a1c7728a7718da27a449b81bd182617ee0e582588bdb175c51d85ed14d610ac2128a49203a29522f6c287083a32d22ebc5d7050e11647728c21055d175e51d8a7d0aa224da2dac28719ad1626522842314a1141e44c84751129140e45d847714810ef607383bc831b337c0c644db916611dc50644b38ae621ba1e7c0ed08963e1433083ce895b039409c889104be06ac16a4499835e180c2748e0f10c21d9a230ca730a9e24ca1f1c47d07c5113e1be835f1b3d0f2e0d9889104be036c1e58780800f123417581af036e001a21dcb1308ee23ba21bc58708aa3964170909f19260c7c334835487c711d445e43cb85b6079c01641df83be00b2125c20f0836092a1dec19110e50bc672c8a46831b122c0c880e70896426c86f810905e20634780439f88fe0de21ccc04b0d2d0e064be857313110d762c382db0fe90d5e12c81a703f509a60d98268861321b46d6878e85cf083c09242d5975219ac38542c78c7a41a2157c2f918850a462b88ffc84d3270c6eb42558c161c020bdc17b177d02de05b90be84a317d46bc412b816a04aa126c0ad1829092e10785fa8493161c5e9423b85760f8a107c4ed18c5080e2f18d3083bf0f2434641c788e642620ddc47308c1003602a800c83271234804418b8bbe3c0a059c0b3206d04ee0b28d8082570e2c6af41258c92096206ec0dd175d048e1e6877c822711cc23d88e4820f041c23e84751161041e4fd8477115d038e460847714b9037e46a8479140d037617382d501ba0efc5ae406b80d6037c07180f58506393a071c0df01c603d40838113051e21742594107831601aa06fc06b01c603d408381230b123fcc0d98a790a0e0a3417480df0965048e03580e301ea041c72c8a790516044e21b85350a9e2442070ce770b6901ae08986db0042044c07a812301c6041c3058fd919ca0a2c14685ed01ca11540c8806b0d66042409590c101c210ec211812510e6080a092c87313a1038666e8eeb01c217741a6852680d703d409180e30c16339414685ed022606442458fd900d63a5c0af86968247049408981231d2e03940c882091b1d048e2a0854f0226038c487828b024504962a785410226038c07a88a5051a048e36d8932822703d408984ad0326044e07a860b1fb2044c09281230a9217c4071862101ea041c01080250522417c74b81a70356071c0dd835708761acc30683b907321ce43798711027a2e9c4b782cb041d048e2a480e301ea041c0ef8cd90506048c1c0843b10923cd409d896e83bf182c672828d0bd9049608980f51662038c0838021024a23e4072802520be097c0d581bb150a1aca092c62100420a3c14689d114e6224466c828306ae10ec12d8849134a035406d87f10e721df436b90210d65044e2a7854101c603d44b9897d024a217408941c7877e3afa0ddc3110c0619b41de8ff8824b153c2a08021114a0a3c146890f1266224466c828304b6220442480d501b61fc42c7877d10ae2582071c021024a14d42a780e31242041c72c80e3024a064e2a785410267008448f412d8b1e3a8a071c0e316b2041a071c0e3024a03d409983cb0266038c092854101ea04b4440854f0a8211e44b9413b89e60c2c16983d31fc904ce07181250a9e150436d8112825b038c2f881250a9e1504800897c81c7041c72c810701c61ed422780ed0c523802071c1250a9e03d408385350266038c2f8812c826715b472c898281c7041c09982e5203e2ebc28180e30792106a099c0f5020e093442e8e5910ed037e67580df0ba21e02092c0f5026612b407a8133020e39640924133832604cc2f8813b01ea041c30581231fb2071c2b5861d058e1ea479b808515c60d5c4d2873704921a9c1db85d707721acc221831116da3a7407b849304d2005c0dd8f5e838f17c479b812306ae095421d4193826617c4083830919de396409d80f5025b04b44ba86fe826704ec083813303262d6411d4193873e04ce09d81330932178c18480f5096604ec157847b0e421ce42f889750c1904ee0c980f5095a064c07a8107004204940e3813a8327064c128819301ea041c305824d0322))))) (q (q (q (ReplayFast.packedGroup 6 0xb161628f8c813b027404f85ae910305ec3b1c4f10ec5088e035857d01d613e474b808104451f062be8ed306c615f416c87c090572d9c8184081892202046fc4811892202046f7407d8afa327c2b4807d0fb51fa61b5802c8f3f29042398a4283cb07943cf454190ba03aa27bc36b05a613dc509452f8afa0d9c81842678616099a24ec1f100590d8e0f8866c81d7182c27c80eb06c6150424e43c9834e20421b1c06b09f20d8c0f5806b0b3a0f221b1c5490a5e03ac27c836305262482292c1eb00d50f2685883d90c4e07c43f0825f0d2e33a40278f5c8137026c66040eb89f215042a4806b1c3a03ac2f588a112ee11ec1e4860d0e7220ac0f58882879325dc21683c881d701ac70e85490a5e13e431c860f1ae242c407588d30bd6149444088a50fd122ce24482df0eca111c5d790d109be1a540ae837e8423020c108470f807e162c48e870e915f1ad46a947678c1e1d9c69148a99fde21fc71644db89b611ec23988b0914b2594440489f835208021e4ccd912b101761e4805c889b43742264897851a42e2447c0b51a81220e44185411d55220e487854f13a12206487852f122119ae3358d4a80f302ac03c487f8b1a3e6a439cdb902e209b2430c3ab173110a649e8429129d20e61b681d320660a7a0f4d04b05b6097c0f487e090231f8412f48098c6e405a110c2211a7920165b2806a8f7b1d8c38040238af2167401143818f7a430a12ac25507010d6e08b835a8fe3106c825451b81223bd20e4c51b03911ef686a8a8121aa1ef23f0c0db01d200b23eec95b15ca151457646698cd22d0a3ebc5e70e611ef611b89a68f6b26e44e0841f13991eb62ba8573121d1ea627284e712f50ea674a8ae48227044c4f38a19116a283c1d48a028f3f3a1456c4757961e2ce420f8aea84bb06bc12e4741966623ec0bf8a748a0f141c23b847d12a11a9e3eb897912d2107c4ad425d8eda0972352c3bf1f09183e241860e8cd32d24299898a887735f40354113822610ea2ebc90108f62ce22e9cc390ade353a2d5caeb08fa2402293c8fb08f62cca281caf50f9e2c62265c5e50ead114e5838ae50f9e2cca153c02d0f7a0a9a20bc59d09e23a4a183ca7f12020dbc85c8b38833b067418389a688030fac5ef4307833a0c1a1f5c09d03e50f8e35288c30ad10dbe53f828d1201033e06789df0ae6274a1a4c3eb193a17744d94327891a22aa18acf6316bd0c4e169857d0f810c1e14688ac8557311c1938c4d065a3122153c36f0591099e15f83070b59091620b8ad308ee2372102c3e30a0506862be8c92833b0a3c14588c481bb0efc06e418f8c6618520c3c9dd051e2402078c9df051e240a06ccbd1054d033e2ba8577168900fe141803f0e82096201fc85d007d01461d584ca807f00fc66980511f5e00fa028c28300a218e4154828304b6036402882470b0618e40678edb0d4a0d241bf40d980a2033c141803f062a061a028c0cf19b20a0c06c80f104b60a0c69181cb1d8e012c3528051056e1d440d7867680a3012c141837f00a206cc70985aa80a3063c12285d702360142078c28304b600fc06780d919b20a0c691804b09321d44025831308a635740dc8ec70342063c200824481b30a0c12d8cd9019e03643528d231a22012c1bf82b70ea20c640d98ef081b3033c66c8283007e180c6918d11009603640d581b30682352472840d98096180c06c8b8b0cf61df4200840d04ce04c2067c0cf0c72160c141803f05561e7c2e940d98786036c07840cf8506348c7e2828304b61a9c6918cd9019e067417980d90cd106760e58283033a3b1c434818e833b081460d40cf807e180c141825904b6012c06781a1033a149a067c0cf01b61df22ebc37d06fe18942c585d71a31174e12d810b0236104a295c6030cf614aa1a4c2b711860c642de8ef0867b013c2e94245848a0d2419e8343173d1d9e42187dc868313c41a045c78af2171a1a0ce0f04c3218401642558ade15b44bf418f84aa253201fc03f01ca0a0c0c7803f04c2322c7da418f807e37840c7803f100a32920c7c03f0506063c8394245848a0ce41a08bac807f336401f47638b3a20447c646b38b0213bc282466984aa25345598545157d19266538d2917490cbe1978b848b57344468c4323895e0c8a28fc51f0a1a143c61d451f9812142c609432f98120cbc606403f8506096c06d824b106200fa191c8191881099e0618eac848b31341a38ba0842b0134179403f850600fc31c9059055209140eb418b849605ea078c04b1952178410a84ed037103865ea8267182100fe0788283007e202464580c11faa098201fc0f103160c8c359845b050600fc0c58c8b0cce01ac0498095169a16ac070418b85061922078cd2303160a0c334832304b6012c06d8767035e1ea43b1851f01e230a480747a9957625242a78abc8a3f13a43b1868d0a3e146480782b7195a3bfa3b3c18b0646273a0c5c3230536182c0c54669811e19a22e9c5d305e51d0664590ad21890c8e03583228e23081478c403f84c200fc08b806f01824312346cd85195a356a324c63520ee42b46f445ed815a06122ebced906fd172e2f6834706722e420cace73032a39fc5cb42af9e7e0aba191c6db0645105e23e847511d90c8e141808f1506116c1918417153a2aac2c7849b188631047bf83a5096d105e19184170aa225e220bc32308b6) (q (ReplayFast.packedGroup 6 0x10944aa89450b1642d416f848d01aa0552028c97312c2126c0428945084a06ec4aa8c830c6225fc242875f0e1201440bb9006890b04b40f5897c837702144a281eb1c7225f43af812d1e9225fa042c58b1e6e255420f81eb010a25fc242882312d9064e1af81ba810b126c042858b12fa064c09689550eb21d7c1dc841f08f21b5c3848e348a1717d42c78ee68a0b193c62c44ff87ea0c9472386c10dd610ca22bc5b3076111463b6900e887b09dc7ff81f10af600fc7d98fb1019a17443b243e389aa327c65843dd888a02621a0cb651afa013c0d78340864708ac55f803f147a00844d4422b845609fc51e8601050231b46d0827101ee0f741918cd715190c8e55481b5093617d420f83b906460ffc09e86e5119e1c1c7c043dd821e096a115c9f7007e0a4c51e40a189d217f47748b77014208ac18b8e44847706cc40241b5927e08ec54b81b50a662a520dac03f146206d411d829313de096412d81b7019a36e43b68fe3159a0f720dac279036908ee11d8a95127e0f8c54e84290a8a2a6a214c5fd0b4d0f8e5e2823b836a0f7430284e904f6096430981af036e2eec31287c909fe08ec79843dd80422a721c8c1a720cd06d64f7803f052628c20d6c1b5035a00b2181c05900e60e4433242e38c4a41c2129c15f033e160c129869700360b8c023837f070e08a431384830b861c447ff82831a1205120afc19f02be160c040869704a741f42758cf2847f3cd44aa41a5964e285c0de897082bf057c0128579031a020434b418d99ce04d20afcce7026a122c34b819102bd01f61b6818d145a3e34514813d116e01f40f58999051e04a451284e30aee07746f684ca831b16c40d2818d047d069666081a5047f04f445b41a5834a27ac1758a010bce0db410e89f904a60f2c50e89f1133215d411f41a586da087401f418d945a28941298a1d06da01f40c683030a5a28a42788d910f3e180c0f581a486070f1c1e68a011416107c6f688b484a70c0c0a3825307c6177c2758dfb07ba28921f1c4830afa07ac41c43dd84a628b42b985e5031a1b7c565807d0afa124c6a6828d106e27aa181c36d1f1a28b4181807d88fa01f4500809b142d0c0e0f58999060615d41478e1d07ba28942f281dd18f90f760a383cb09120d9c4cc85b10af613c44f58239072a093c1ee850504be07c416d87e087bb285c23b81a7036e06bc1a08a0b093e0edc8158b52876f15d41478c7c87370b8409a439782860e140f882ef0cd50e560a1824a860708dc49342a59ffa397a10ec2e1209613ac83e8e590b0e16b404a852f06fe011c5ce41dd8352249a03ec47300fa28720c6c58d0b1e164451590b7145101f623a8477140222dc03e808b81ce022a03ec085092242440c6844b1e82076c2ef8a2506ea05cc03e893083b7039c7f641cf888e3f7a0c7c395163a19e2081c7390e6e1bc43aa88a8813317fc30b4015813225340108917052600544948b1f1285005604c894d00d6005401084f10f7a15ec27f82cb0206107448b85f10c1a1ce439b86d70eaa063c49e847907ba00c41db8c191281005604c8014831f02644a6806b004213c415287bc820702644a6806b00422fbc0818015128613c421687bd054a24f204cc18f1286073c449809917de325c3a48617129617fc0ee88bb049224f204cc47b083a1144222893d127e126c26380990e09073e0e7893d08a23a342ee8616839f063c4a181cf17de185c2ff88ba839f11e420e8445127e126c2fa83b9098e1c1438387030dae1b943aa83df07fe0ff475180d501ee142c46b8947207a386a0c7c457020500564a3894d004201ac0bd8805039600546be8be51186073a081ccd7020620740c741cf8a1e2faa0c7ccb51db9040e5f78103085225342fe818e820710f407cc94d0042015e01f8bc9125100565b28d7d0ab213e45f88ba500ae2fac2aa801480af35f45d28b65033e013c2758057174a0e6c6be82b917e215ec27584f9020603e40d18efe81f335f45d282b916ca013c0cf802d069a03e2081c559039e0f8c5f28321069a2fb410e850d16e616cc1c7859b03b6155c38c872881f30d2c0814057857200b47a78ca71cb20c7a00ac2b9002a068c5f281db03b22dcc02b8be6802b0ae41cb801516e643045f2805717ce351c39488db0a21015e0cf87e117f500562858335002a23642ab40158a160e5c38b86a90d761a4c36286550606002400a805701f22f948608cfd16e63e8c5f340578a160e5c0d18be5043a015c0ed859b17ce2dcc2d880c1189515562c682f5108e142c27c802111b62fb42d985550e2e1aec8178be905c22ae474d8ab691b70cb45f648d98b662fb21cac3890e85018e33886bb07f60e545be806291af116464a48b38c6631e2153c58718ed099e13382a68ecb06dc06d876d09fd0a66241829887d336fc6708d6a877f121c2258cc9077e0b741f444b98912111c3b288b319420d9c25c484f88fa11dc572884f164123562bd8eb0919b26342ba891489cf139c6e641c78596071a0e9c4eb03a50b36464898b12b625342b784e5059a132a464c93b051a228a439c8730c0a3952411cba90e160b2c1af88229177107c215893e86cf15f404a8367053d22e62ca8d4c916b2e0c75148a58bf2164424d8d4c91070f041d6479f9bf6074c5c781730fb510be52d879e885310a4211842f127d16be082905b16d9) (ReplayFast.packedGroup 6 0x3f4c606805918120e2c1d380a50caa1b4c04283b0816f0fcc202824d1799021605e8c030b72303202cc001181a2e246038059176602e405e80bb170a3b1c6018be51b2616e4033c1c10ca5016604a80011712100c1d38c0d014a016460180c1170a086403c8c1300ce0c7c60584191f8101e61c7845680cf303403a8001074e0294289806718160e241d784bb171d019e23486950342146a02cc0011712301c6068075012a100c1d3822d0b7201641a78b85018a3b1c00584d31936293c1c78c0b18260c7c234851280b31dac6ad83230a321702000cc0d012a02440498c11071a00042608be5017e13340618b851766300c005c3a7181a0294637808480033034608838d074e00046048067176601645f280bf01862e14601802f016e302c0058079045e309a05bc0bf170a00bc06180b7181a0e341d380a5075e309c3668b8d0cb213f40fa82288277042c5e6405980e20164606838d074e02940b5813b1aa505ae0b58b850182085c60140b7982602dc60180c1170a030c5f28059074e30340c485930022086636781e3874e14120c4cb8517ca01c460683a70276192c62c40b780e2016460683a7043216dc05b888f0d9e2f9432780bf0311019e0008c091822019c60580bb17ca02f46018059181a30441d382171b5d019e606838d074e02946a28c0d071a0e9c0528067075d01b6004904280cf02ec5f280b9170a30341d380a5000602f46018219182602e45c28c0d00fe0dd41148c07171a019a000cc1100da00020b5cc0d071a0e9c0528d45074e3162036cc0d071a0e9c03686cf0c9e085c60180bd018206245d9408583c63f82036c3a7181a02941d74001981a30441c68001176602e405e80bb180601b45c28be5181a0e9c052800380a61b3c365864f0276000c032406d874e3fd46064001981a30441c683a7014a01c40008bcd00aa05a4644400180e23034608838d014a00045f280bf170a014c0b5840880172e140298071181a0e341d380a5010900060388c0d18220e341d3809308020fcc20486b50276014c000800b170a0304601806d181601e418281f503ee15646da8bf880db014c5c2806d194d10261d38c0d014a354a200cc1102ca01c4606838d074e02946448177074e014c5c2806d103e209420484d8874f30341d38343181d0ede5e083b38756302a1d3cc0d012a0e9c1a38339170a301c06080b9017e365c5c48c0317662f942048c110b7213040b28bcd00aa085c606838d00e202941d943a7865e045605c8bb3017e2f9408f811517820e9c5e643ab828e03343394385821e2f320c4cc59170906162f285730e8d02be3658689015e130c0c2823d0d85037e06f8385031204f4149842e85333d2483f40df8532062409e80de870b21740c4430f850a389209ace5902690a662b2818985320e1444d80eb201611c40c488bf0d02160c18785451065062614c829303110e161c2858708e20eac340900a875711c42c383851baa0c3c2a78832870b0a640c48293117d0a66238829907c20e1214cc299070b00848054299861e20cc14c854511350a6641988d305320a962c386011c62396427482ef0bc21f2486d8f1e85330c3c29c85a484a717f430840d78ada3732042c16b1aa5001e04283cb000d021614c8b3f04a629ec15288ff010a2ba423e8385169215bc1498a29051a139406b82cb0722132a06bc25314f60a9447f8b37010a2ba423e85e7000e0a3406b8385169215bc3a386ef1bc641a4593438583d6001a06bc0070b16189c1be835f01ae094c53d82a511fe0214574847d051a314206bc1eb169101761e3848100ba2f2c3b94007854a23fc003847d15d202161298a7b05261ff4514400793b2035c59f8253130e0a9447f8a7b000e02145b08b49166e13ac094817f20fa2c9c69b8ab9092e1ac43848f8108560924574400793b2094c53d8b4b049e001c0d38259052609e4514400781ae2cfc1298a7b130e08d415288ff051a0a242f38b51169e2ba412b8006851315d463e40d784a629ec15288ff09f217942bb80d705110a961298a7b05261594514429996c23f62129c299167e261c1298d711fad0a6607a825399b2217447f86db166e11ec4ec828f01b228a457485e7007e17dc1298b4b0aea3ff43ac828905c20a645a48f21092e0e5459342998b0e23fc23d85e70e9a1bdc275838503762c9a144c987169608dc59f81a9076d094e141803f04a609620ddc4971c8621fc6a640d9887a3ecc13b8fb11b721c4406c4155845a171a042c9d90ae2156453d8085167e179406b893111fd035e4c3823505162d8459b817f054902164c389d914f608d42b885590b0226f447f80850d5a1a6c4378ae901ae0a2c2b881fa810b16044de88ff130e276453d8293145209e412d90671a6e06bc0bf840110122cda028c1bb12e6014444e847b12fe258424d84850ebe02143848933098a0eac4a2815512f614d44c0828905321164560415588f6126c242875f0e1213141d589450eb61cec0aa82891dc906ee4bf897312c212144b98961083e25540428cd9126501464b989610376109c0288980837725fc4b98961093601440dd812d1d46392c4be858d12f636441af836d12da0f042d98886837726044b089730eb61cec73340858eb61cec4b08973010a227402881559cce2602042c75f0e121d6433f849b051a11ec7c0817f083e))) (q (q (ReplayFast.packedGroup 6 0xc5f2810b179a0164036801187ee0c84008405987ee05a437d84a108ba05b2008c0b1071a12f432586cb0dd201a41da854f0865000e6068065001a301c01a8003181e2f341fb8177097a124c1908131069a3024209806312be1ba421986cb0a9e0042001cc0d016a0e340328c0f097a00d4190810d170a0ebc0b280b50d9e1b44001864f0d1e316403480330bda2ecc1188bf91a22300a006c065181e303401a832100b2304425e838d00f22f940068bcd021a2e14042d049195d00360b280b5071a12f41fb83af0d9e003433a829701f901e6606805918220e340328c0f097a042c5e683f702d205b422e84a1022e1bf45c2864f195d01b608b8b8480b301b45f2811700da2f946068b85195e192c35a805880db0b2c032803500da2f340ba810d06aa0e8420784b680db30340328c0f098602d401a832100da03340b98bab01820512036c161181a01946078147044e1a2c32c8bf500cf056c5d94065981a00d4221811b023e2f945c2806518120d2c6038caf0c961ad40368067182101b665786550da613041c6874280cf0e84676817318160214258406582362f940878bcd02c2047c5c28c0d016a00d4221824d07f6019c608400985ea2e1435f864f18b201940348bb300123b1c0ea873306f6147c112820c80cf2e1401a832119da05cc60580670c9e31640348bb31d8e07540ad8d1080cf000436783030426028c1d280791825014e05a84c100c61a246ff4035815e04ac05980af021e2f340298445036a01b460383f3006a0ac405b403581da02bc1f9811f170a01b46038035015a019432686b70c961ad4033841d01be035416783b907be1b5437080b91812329c60580bb10320e4c32b40bb98120fcc20e8c111f2a21f423585e90a2609d205cc0af023e2e140368c07006a02b4032864b0d6a014c0318c112052117473a816a80cf02bc08f8b8500da301c0a38c0d02b62f1c5d94053815e10740368c0701da116c08d83f3023e043c5f28b85179a02b401a80670b6202cc03280b90c96195433886d32142014c13180d501ca00fc0758a3f1556157c46840b9806a02b41f980650c96193433886b70e6a004c168405380a60044608406780da301c05780ed023e2e1401a811b17ca02b40878bcd08b60fcc05980650c9619c439a801300ce1c02059c0af00da301c0598c0c815f03b40578c0f150600fc7858c4e815f01b46038001015e02e46068fd5095e11745c28caf0c961ad433c8c0b073a3be47b184b6817302bc3058c0f00da301c00083f31bb618d4606833701722e1465786510dd610cc2618be502de066a057c60b0002304405785ff01763f545c240bb981e30441f9806d180e00d419f80bb17ca042c616816c817712fc3769042815f182c607806d180e02ec0578be48177045c0858b85179a0cfc1fb81b4815f01b460384bf09fe30246538c0b05660e4c0578b85006a0cfc05680651032192c22e86b506c102be0368c07021a2f3460683f7066e06d2036c001009a0454604806d0176303c0a48c1107ea02ba0a4c0bb01da01b46078a83022a3024606832b036a03141fc8b85179a02c4085817517ca0c5425b84c30c020e741d288290c2a302c6098631056a08ac2c8859302c6343205dc0ed00da046c5f2810f179a047c5c280ad08b604546048c0d065e0e2c12683fb182202ec10a82bb057a0ae48148c0b08ba1e7c73a81730d6a12dc36583a50762304c740888a8177303422d80bb029208aa0b5cced181505262dc85b31806304c11283a51b16219a05dc5811d36167c31883a51c36350a036c06d023e2e1405d8c0c8257046c5f240bb80da0fcc08a8c0901762f9412683848177046c036c3f3022a30246078149170a30340368be5000202ea036c38b066604ac36786bf0c9e01b41804149809a000403740af836a0ccc05740bd809a02f43a8411581da02fe0268751019a02f615b841b04b1010e02181308177055c01f8c70817300047ea40b798120acc6538c0a81670cec08f8b84815f01bc5c240a5822e2f92044d03f0d21021622e867880cf13e4735405982da117423686791815014e20180b71811002e0298163016602ba000c085170a00045d980bb17ca303405e8c03074e3b1c2dc80671fa5000604a8001012602245f284cf180602145c28059181e0e9c6068c59185619540fa81f70da62fe43a58db51826159c0058389181502260428b85005e01646078001074e303426190430c9a195432c86d3074e3034052809116c601dc1d78bc107120eca042c059181e00041d38c0d014a024405c80bf17662f942618085180e02240a3814917820eac5ef80c1981611741c488af0cf1022605c8bb3181a02146038059181e02fc5f284c3074e02945fa865d0cbe1a3c36983af0112089a042c085181203046018001074e303404a82b7069a38fc18b840b0a2616e42e08322810b30341c580bf17ca02e45d98059181e00041d3812b0d9e1b3435f86c70cb22d8c5e0808500120c04062c3f9018704345e6408581722ecc05f8be516c62f04052809100ee030c0a3845d17bd016608a808500b2302400083a7012a02440628be509a605ac6058bf3096a0fcc22e86bc82d7134c2d440c597662e140178c0d07160e9c05281e3016e196c36486cf075e12ec28d845d018702940488b6300ee39d41db4085874e02e405e8b851806) (ReplayFast.packedGroup 6 0x1c6c36e8ef304be03542298307131e31442c6835f0b820bdc26a407783ba2892037c1f31dde331a036c06d00de01dc0a0807f040e1f6c2e0407780da120c23783d30bde01be2c184d480db160c1b283690282090c3b981b1042101a603e8a1680cf17d424d83b9083e179c70c80190e8a1d346a68163016a1b9c1c7821f1f260ffa032c4470fd612e2031c5f905fe3e5202cc3bb020501560de800080a71804791403384f23ffa017c1e50ead003e300861704b6180421c400d801e00bc13d83e7005e003c13d800d04b100be4fe802f0a5200cc0078285008b17ec000402f801e0c3c01940138696422a008c28704b1003656d801112a600344db85451fe62b52008c953001e2b5c00886310a722b6a008c00f19e2003c4fe81cb0021003e009800d03d626da006c00d15b6003c56e854f12a5004e0358adc801f003456d802f14860c3c4a9853915ad00364a9800f15aa00342a48adc801b00bc521828504161804006801313f9003e0178a430c721604022827f13fa0c3c29481cd001d0116022802f0f32290a022c95315ba14f456b4043807e00e6275907c805f00e40174041850e00d201cc04100723d1c020c02115b900e656d80df050200d611c828b053607d412c824f034e2d441444033948600be14989fc802717f4008c529001e0a4c521400f850a0002006c5fd0c62160c0e6400b8b2a0782001c0031e2241ec1a682e906a23a1c651876c8007002c16b80030835002e001804108a1000e1708002800b0a0c002400380060104002c029004e19da001c44302020f44002841500060c346be80292182241400585811a86189c203909c801706cc86089051afa0be41e880272032095c1f6806b000e4214141824f070230bc6128bc307b60026576853912b500162ed900e800735f48608905203204740808e871cda382417c8283049e01ac0038381210a3012000c25b00020014004800b180e00346048003179a032c606810d170a00cc0088bb3071a0e2467f8c111816042c20782bf118e0c52001c0db0016301c0078c110006045c5c28c0d071a0042001c00f00121364001400f80aa0034604800b180e001400083a102e62eac5ef80a3181611741098073001e2f940b08c0d071202d4331400f8016301c00184bb022e30340c78b84801b0bd40058009000a000c000800d1766011467f800f179a032c086810b103a1e0445983550e01003e0008005001a2ecc67f858b000612240048c0f0016301c19282f507f2003c0da837d06aa045c0668bab09b9003e00480f7001a2ecc17a80030826128c2558faa801b30340048c0f0016301c192800309760e2c0558011075e2e14367810d0d7e3ea45e6400b80061224606800d18120024607838b0656003c36786cb0c9e002c6058375176631645c2810d022e2f345f283f902c2004a007c00d18120024607832b0716000c25d800f005e2e12007c00d18120024607832b0716000c25d810d022e2f346968be509be0fe40078161016a40b431b821300261a24600823300a500be05883ae80170024607832b000a000c25d86bf0c9e3e9c1fc80c5179a2e140858c5917ca002c5d9400d801a00bc5c2400d981a00345d980cd00670024607834518b2195436980a7000a000c25d83af071a0e246088bab181500360048c0f000a000467f8c0d005e2e140588345001a1b3c327803304122fe2017c04d00020d34037400d981a00246078003097602c41a2800c8013000c0048035005e00e4603804d07ca02f43a884890b0e34bc80884e91c1d00e6606802f0012047c5c28011071a0e246088ff7181500d66068003000200142448cff001200d4223843507ca423a01ac003000200142448cff023e2e1401a8c0700220e3460884d1191d00d6004834b017d0026001811f170a12ec6048c0d065e0e2c0588011180e0ebc00486ce805f11540014011800612ec0424005800a019a006c375002100160a3800d180e00bc5c2815717ca30340028321065e0d1415b8c0f024a4052017c0a5181a000c0068c07005e000408f8c0f028e12ec0bb84d9006a3024195838b018605846ff83f900261a2201ac34d1956010a017c0a903222f92006c00d014e02a40528b84801b055c5f28039028e000c25d80770cba1a3c0b1818280070194607800d006a303400184c306b62f92006cc0d0006019460784c3001a2f92001c02f02162f340018c11005e0194607805907e60fe460483a11df101660178003182200d4190800d181203340ab816d1756117435e8c0a801b000c608816f001a301c0268001056e0e8405180cd03da00b2017c00d180e01946078c0d006a0c845f280b5005e0d340868c09179a0fe41c5800f02c2084c00986890d9630048168ff5053616c4029c7691805004e35d86710602004c07d402f981a2f9405a8003182200346038065181e00d41908b8501ca002c5d98c59000a04c432a81750da60eac008d0451815002e05a8375181601cc1c483af0d9e193c034803317f234440058c02800b02d40178c5a800701946078c0d006a0c8425e838d0006051c0028bcd021a2e14058801117ca02245ff4011827600160018147181a0e340328c0f097a00d4190816907ee014c5c280110ce2016407d8be5000a2f8a029c003028e30340068c07006a0c841a68c0900a60292001cc0d071a019460784bd006a)) (q (ReplayFast.packedGroup 6 0x174241858b1bbe0f840b780df02e6026c3b9417385b21fd20b7c16500e605ac3c7888501c20a34628835d10f105ae039816b0e3e129a0b5c78d10d60a340bf8dad0cfa1a1c34287550e1a1ac43179095099105a602e81650f1a21ac3f68dad054a1a1c6aa887482bb026c29040ef80ba059414687751e6241e4025871281c30594039878f10da2214184828d08f61a0c628871d10f2158c0d680ee8107120c23783690906162c3b98083013637bc2c58083070e0bbc75984108137020c2c584831da101760b2879102d2057423d847d10e2211404d87d50896017204dc16902ca1e440ae847d108a015440d80e1111a01cc03880c50d321c6c253809b111105760b480551036038444681650f220a34038815d0faa15d406286a10d3e1a140a98dad01aa21c471387d7108905760b4816f02ba05aa0b7c5e50bce21ec134884482d7015440d81650f220a346de8055103605943c8828d00e2054c06a8d3505261fca0b4c0551036038444681650f220a34039885f08ee05a43ea81eb111215b42b0416980e203140b486ef0d31038602a881b02ca1e445b088711b5a19f4377800b01c2217a0b4c07302c617342324163851601c40b1416599ce05942b287f282cb015467382931035058e2ba8b7482c30a4c3f140ef81de0532070c07317b5015602a878b00aa01cc0b0888901c2059443d806d111a05a442281630e46129a0b4c05501c2187a0b2c0e102c2222402a87b10e46058c30f884481c318a42b58161111203843c8805500e601c43dc816510f6346c03687d5111a0a3c253823703fd05963dc856b02c2222407087910f621c9435181650b161f520b2c071051e227a0b1c0550c7601cc37b8d9b202e217a0b0ce1d00a9038602a848b0c7620341168cd9108a03843ea8161115622220b0c7b900e6058443d806d111a129c39186f71b3604f442f41618ae201c40d487b119f607f2070cd6500ab0584047816300aa214482a87f30506347469281a302e22f7c0b980e080ab01540b0808f00e6217c66c8845105e333a0b1c16100aa023c24b885e80ab21c4142830f04fe17ec3d5814d00aa1f9a0b0c08f02c221743c8416190e205843ea87b90c1e22340b1854510f5058e44687b91fe614e40a6416182c215d4307888c82c30a3c23d807119b221142f386230d0e1a8c0a988010401057600581eb111a15b4444415b82b60084003415b84f6056630080b682af1ff4075414b8c7a0c9a0a4c14702830084075413b8a1e30da098c9f9052628fa095cec70b960052092c93b114605fc4bc412383ce009208dc1970c89045e1de8930822b3ffc38841118b02043683f89bc820706cc83c400f84f6003a060c5dd18a502a606a86608143188424d841f0539004e2c08ec30026028202dc05b12720304054405b80b6023c4c640c180b6263413f893901823ebc4b340c180b6263406089770206107c2da895882071594450810312de016c4c6860104f609bc085c25b04b2067c6dc81430096266a081c0c112ee05fc44141018de234e202dc021124a016c080803f0a82021c4bf41018206051c4ac80c112ee04044b3849b05360602081c92501d60a4c4bf8939050620140d78103007d04060808939007e0a0c7d7854112fe20140d78103836e19dc16b843a82030a4c7d7892481fb156403540fb89120d9a062c28b018903e623a8d8281ef13d454840ef89d23fc2072c48f03b5032e23a814a818b15d46e040c3836e0972060c6db127202a463680211319016e1498938802b00fc4948bc90aca005202bc05b01f241e402b405b835e0054060820f00b5030614380f8802b224c00a803f125203e40bf80c11285005601f892901f20a4c48b860104f6014c138811100290306143884a817f057c74b40bd91021c0205dc0b30173008411140b79b7209ba059c0b31b1a02e47a380b31b1a02e463680b906462a8c13d80b7128a096c06a856511960a3473286ad0cfe342a05cc021156502de551817f054502ce01f8a368163286c1498a68815f3b3c50e40a19e2a083c05040ad85ae38c2055c46b0bc1019616f8d73175e111c03282e3078e33fc0ae8a6681530a4c49240a785060002052c5fb00a9024e1438c9680c30b84030407780ee2662044c4eb104d021e172843a810b0b946be407d887a150203dcf750a0101b62c0863718ed002e03d800b00da09cc09e848300fa0224709836d06d2050c016808508361aca042c6310c7201ac0ce8e1306be18dc06f82031eae3d7404380931b6a097c06a808518a20c1a044c00b090603bc7ae408594ea01fe1498a2480fb01f400e801f0f4501f603682730016384c1b6814306d200b40f6827903ad01ee00580ed02b1002e00582ed00da0bac34b80c680f324ec1498926801701b4005814304963bcc5588258801714542c1806d04e618c431b800b00f6050c0918079041e0b4c0bd4079828600b40f8848304e618dc2c1806d001601ec03c8143024638ec09e8d59053e160c74f83e280f704f45c78515010e135403cc36d06d2101a005c06d00f6191c03d839500f201ec24183cd08de0d7c71d82730c62080c0a1863701be01b409e863919e600740cf812300d635640ce8f57000e19a400587a91bb901ee2c1836d088205040f8807b0b4101e61398631072a080c31b80df00da04f431c858300d606747ab87470e9a) (ReplayFast.packedGroup 6 0x3143e384670f89054602a80710fa63da402d410b80ba121c5b7805505360044038810b02a21cbc3e9887900b6201411a81a703f10546008805500e203143e68805035e06dc1df410b82ae0042041c08301c307ac02e40838de201cc0708083034e042c6cd8151072a1f1a0a8c0730de2366c0d3869b00aa01c414580c503f208d40a4410b8d36015403887c3051607e411a87a081c31a6c02a807101c2042c3e18e290f41042e07086f10d36015403980711b36042c0628e290293016c00587a6821701cc3788d9b00aa1f1c005813d0fa612cc3b840e18de21a6c02a807300e220d43e68d9b018a2154005887881371c442e0406f8ada1c8202ac01100d60154008807d013601bc02a801101ba053429e87ae81bb18e4858409b80de038402a801100fa21e2037c01101c201bc02d855308760b84191406f80de004429e814d1d860b8406e4089802214f40a680dd082e01aa037c06d013601bc00880730f4e1eac6ec8da700d610c43d0808900290376008802101b9038602a801100de0384010854f0c1a14d40a6801100d6150401f87af0682021c3d284230f4103862f5801081bb004429e806b0ec6053204dc0550c1e0044035801100de026c06e8055007e038407788790fde15ec4d2883710da021c216883e81c3037402a803f00221ebc40284eb0af606bc0db800505060382077c54f0021038633b85d104cd037602a801100fb00842a0406f80aa1ce468180e100de01f430787390de2004403980dd1f62150442a8bdb16c2218a06ec63901ba09dc7d9811502da0ab206ec01100e6150442a8d9b01dd01f6432801100fa21e2037c7370eaa1ce4378873b002200fc11d8805035e06dc03780dd10b61e4c04b8c1910da1f4c00885e3110a0094148878e81bb01cc6cd8eb7107e0374436406f802220140d7823b007e18e42c0803900dd040e31c872a81c3015404d873901c2040c0088541021607ac43a410b802208ec07041039a0601cc25340e18e72340c03984a70022150439c869b020621d43e88575002220143d981a701c1040e008854102061f345c387390de201cc08587c71b361f0c6bb863b17b61f2a085c7370eaa00440e984830b1a04f47898396820700442a087390d361cec03980710aea040c0d380e104021ebc147876f11aa1eac75b813d0f4d040e0088541100a153c3d740ef99b220d2070c0711079026e010801080ab004402a88170a9e1e6a041c80500210156008805500d50176035801080ab004402e880b044601542b2877880bb015414c877880ab1e6c00880551016201411d806d034e1efc403828f08f601742b8881309d641f42a987f680bb00442f1807118f501560a480118022015404d80830f7e0a3c02e8073050e1e6c07086830cfa1a7c3778cd704b21fec0d38d9b1e0a200c005881681c3026c02a808300221efc147807101c20354076815308fa1fea070cce300b9004604d808300ba0a340088795050e0a4c3dd8c6d0f9636b40bf86850d6239941f387d28023004407082930f2d004602e80ef034e0042077c09b046a0a3403881f90d421a146d680e100ba0a1c149884b0fcd038602e81650c0209ec138826f021605c204dc05502ca1de404d80ef00aa05943bc876f01061dc411a80e10efe179c02e807300e209ec081878f049e058c5da8c1d01be0ddc6ef41039e8e0172077c05502ca1de4070877f0bce020c3b8805d08e2058c3c780ef1e8e1dd2077c16500aa0a4c3bc40e18b6a017204dc2930ee9020e04d808300aa040c077880701c200343fe82930fcd0386429847700aa201c146805d00e601c40708d9a81df05442bf80ee82a301743198103010601cc03881610e4a1c8c34386f702d605740b484771b36118c249816f051a158462881510ada208443c416f80ba18cc02a85470ff505a6041805500e6200c42a828d18a211c4647416180ba18cc041807302c205ac253856302d20534036825310b611246cd883e82d701cc42c84771b36119c231883b09ae21320b4c0730f62158c42a814d1b3617f4661883482c3017403986ef02ba0584253856310ca10a40a6416181060154409885910ea0a3423b818516c222120aec05d0c660a9a081c09b02ca01cc3c3815d0dea1c74081878d094e1ec43c7806d0f11057602e8633010605943c280731b36151c3bf410382ca15fc04d878701df409402e409b8106059402a807301361de43c28bdb05261bd43ba871d00ba0594081827b0f123ffc3d8878c8137020c02a807301360a344018bdb0dea1c7407781eb102503be02a80730f62158c4058ff30299026e23d808300ba015403980710136200c5ed80e18df21a1c416409b88f6020c02e80731b5a19f43778bdb02c2040c13d88551ffe314442c408383d6017402a807309060f842c58ddf0106201c4098817094e1c743ae812d0ffe017402a879b0aa240643fb408380ba120c0b2858b1bbe0f8404185df07aa0f4c1e683c701c2037c04d886b109a126c2fa816a8137037c03984a70b1e1c743ae809b051a1e1c7518782813701cc253871b0ada31443a385e70ee6372441a408380ba120c2c58ddf07c201cc0a180830b92173c2f985f7029a03bc04d8173177a037c3f685d50fdd026e0a180830bee17cc0a680ef0bd2173c2e4805d0906162c6ef83e100e603840ae80df0baa05a2041c0830926)))) (q (q (q (ReplayFast.packedGroup 6 0x298c0a6829318ae2852042cfff106202cc13c8a0e80fb01f4044828d01c62974418807d01c602140358b2081c70224146828f010a038c4e5897114ca03ac82c80fd8a8a2cb2075c0e3010a0224146828314c9038e075887304f203aa044c08511da01f40a088e4810b02242fe80e3010a169c475408580fa038c472808f0a8a0212071c08f00fa0a3452e808501c6151453140e388520226044808f11ce0a3452f4089811e022445e80e3052622c2071c07d011223947a3852d11d50226047808500fa0a342998a5c810b24bc146889880fb01f407e8085114e2264474828b117a10f4458816301fe23b407181bd0111058e04280fd114e01f4474828b117a00fc01c88eb0a6a3964071408581fa01f4147828d138e267c21e857b007e26440b189cb0346059407180851c6224144da82cb0eee26ea0b2c90d014f06f40534163851e0a344cf860b061e058c07140fd80fa08ec72781eb11d22cac146828514c101f60b48ff302d203f40b2828d02d625c4532800700fa14e4596416b9c9e004c1428a6314be14e4497416581fa22640b288e682d303f407f80e302c622640b2c8ed002614e44754163851e0a344e5890d133e09fc04481bd132103fe07f828f051a272c187899e81ff229c476828b061e22f2071c9c5051e239a05dcfb103563f1c0a5827701b2266c43940b384c603ac14980b314a202ec0498589118211f42f8860d0eee0b2c03586af1982297205dc06b018e07c405d8ebb03d606e205dc26300d607c414980eb016629442f88a5d01c61abc306841d07e102ce059829304c603ac035860b017629bc27884170f7902ee149826301d6307a059c26301d60a4c230407b807e014c03c405787de0ea200ac05301fe01ec0598057085200542a2832280f702ec07f8e8909d201ec24c805701fe02ec71885fd0346275207fc0ff13ea00fc1498a38826327cc3a340ff80ae03fc00983230a72005207fc0b30a66005205dc0570c5202ec1f08322817700fc029801500ae14e405d8a39052627d205dc62501fd015e098806b00ae02ec09840318776125c0e3803080af04c402b83230277014c01f87630275015e2a78056826300fc029813082c303e462e8ac880d301a4515415b8126107c52c413b8276014c0ad82930a7a154c4fa413b82b6014c09d415b82b6015c29d893482b714f42a98a388277015c149853b1241043e0368013052622dc50e817f1a6e1aac639800b1dbd004e0478f47021e0f2c31885811ace004c09d8d7b0b7904ee1078b65050e04467de841a821f18c43954013802635b2081c125000e02bc0de89eb02fe22da03ec2470205016602c8a530526043a02cc08f000e016403e8b0080b3016457c806d1616001c2a7896280b333640ad8007158a10b46ec813b160220140d781b70c120444584857b09d601643e48af08223001c4b18ac5085a376439c813b160208ec4df85e30522153c46f8111161504ee05c8006821f056c5024093812629140338a4b0a8a24aa041c08300422932049c083012633dc52340938106024c52686010a1236e47704083810628bc0338a4b0aa224aa07fc2871c35020e041892b05e2019c29c8a4a812724ac033854f1495020e522808304462932041c4590106024c523408381fe2912033c083149a019c523853d1255020e0338a4712563d1c04140ff8a6624aa041c0e113c1019e2148067148a33dc0338a45149a01ac72c876280cf02e452640118022019a02ec0110c85014e13c825900ba020c029827904b6036c125870080bb017413c825b01b6020c029818a80bb020c02982790c0a096c02580db0cf601741258d5d18363c2c774405d80ba159401088d10ffa2a3c23e803f147e0a3413c825b01b6012c06a81ab0366231c4cd80b3058a2a8455e83bb0ade424c5d88faf1505020e28e808304f2096c13c810f04d9020e3028db880bb09e4041805d032a020c02e825b023e0aaa041d0670106013c69a80ed1a921804302817a810703fc082827900ba058c0b082dd0e9e1804135800104b6043c0108083000e2a0c09d41638c0a1d3c0b0cc5720cd03fe13c826d00ba4304434408380420584003405d80ba0adc5ad82410106017415b8b5b020a03fc346804f20dd020e02e8083056e2d6c13c8105038a30a2041c2b716b6090202ec0830586007c01587b700520b04389831d012a017413c85ca810709e404141618a6e14fc0bd806d00b5020e5ad85cb00ba025418c83171c06020c137415f943a282c21289f881830bac060415d836236920abc4431e1e0c44851867a82a30454154414d86d6087208ac11504b103063198449018212920a5c01b0009052606181b70009042e58c8d3b14c903be4d58f25133d03860de8045850e0112039c57502fe3ff403940c585060112044c285061e0112041c40d0a2d01ce356821a80e308dc63e405d8cce2c0a02ac5711dd90046008802100ba1e5c149805480bb015414980ef002201c439c853d029a01743f7808900461f7c73387e680e3020c063814b0216031407086f10d3619fc02a807300e2069c0af8151051607e411a814917b61eaa0a8c0550f9636b43b8414b8216031407080830d3619fc02a83091b8a0542085c0c50106017402a829b0022182c2d8814a818b038404186f10d36017402a807300e2121c5b7810b027a370c66d81a702a2) (ReplayFast.packedGroup 6 0x3fc49981230b06002c073823f0009048e05c89330252376439d811701fe12ec30585e30c7a41d4337889c822f04a46ec80b9022e24cc05c82930265039e09480b901fe12ec0058005092e3e0444e813901ce1f040918ed3065104a607f80b9086210b407ec0fd0029045e089805b04aa07ac3d641138e721bc407f80b900163b340028de312a9042e05d823b0109041e72c80ba810f021404340ff8172008407f85bf08760b8405d40ff8176052c07f8805035e174421d40ff817602e40cc897281fb2d644aa40eb836e2012072c58b0912113a06ed06901ba18f2054c46f000901260738049022d0296210801480ff098c052800680af015c03f8a7520aa28940a58d250506260469180e90346067c000802d037a03aa02bc05700fe29d469283991a45015e0f580fd16662c1c03f8a75168603fc02b8b45025a1d6466c8d250dae039202bc0fd027a149c0778b33160e01fc53a8b950c722b9402b8d25050602a207fc07f14ea03fc42e88fa81ff03f45838b33000a01fc53a8cd905062b94101805720b2174c06540fd80fe359453a407f80fe2bfc47d40ab851603f46fa407f80fe0a6c5998293144a051c3a08d350ffa03545728dd11f5e2c1a03fc0ff00fe07ac5b085d280ff03fc0558891079e080c572800508ee0a347ee87470eb21c6c03f80db03ce07ac0168b431dda001c7ad8b070a162d845a2407f9a6a01fa07fc9d301fa03fc10187fd00fd03fe055800508ee0a3407f40fd96c2033a055c0fd01de04f447d828d0ff22b94101847d01fe274c1cf8293015503fe4c08df50526069c8338a2481fb2ccc07e8b070526289409e829b0e822ab46e887fd15c903f61498faf144903ce3be8fd881df002c06781eb0ba503ae7ad800681af183c00240ab944a2d144c0813d11f607ac5a185d30b1e14e4003860501d61ab473281770ec2213c26e80d709c202aa075cd031fba157457284e115ed039606a845281c7378c04940e18296051206ec283007e19dc169870e808b06ac691400f818a003c52b80dd001e295c062804508520162022c92d037a14241318045018903767a389e2801f003c52885451259003e0628013001e295a062ca5900d602ec05c8a5109d602e45288e5920fa016429a8a56801f24b429c80590aa2003a05dc053010d02de0598112814725a411189608117154c2a6805a8113120c002408780d601f400a85530a9a04ec02d40498116039402481f10d4901f630580bd00d501ce09e8004808304a4002c04119ce0012020c08901460014039804100fa01ac83f808680e701f405b891b011201ca05bc0410a9e01f404480e2814701f4111804081132174002407d8aca0012020c00500822cb403e81eb017d01f60028041165a0194590807d126201940448ba90a2a2ea407982f2811324c40158029003e0b5203ec9311eb22ea438582d306e23af404a8bf71d2d01962c1907f0d3a26f2020c0051eda2c84020869d00ca161c17080251d6203aa032c0051eda2c846bf806509da13bc33640659eda403c59040419eda2c84002858700ca14bc67a804080cb00147b68b2105de0b6c1b1405f86260d8a020c1ef026e028a007ce59002900160028287000a0224772800501123c9c00780050082279449780e114bd0106007805f001e010414985331235017e1498a10801f003c0024041800a0224020805f04f6180477280b680bf25b4507805f01c22c6a02fc30f1e65001600280fd1daa01945328041164217944b8807d0176272c2bb81a90e621a7c0fd8f05045a017c59640bb800a01945328041164203bc2b9856f01762cb459580dd034a0312077c00501fa3b540328a6500822c842f2807d0c7e1b6466c8ad301de20bc28140ef800a01f40208b2101fa3b54044806514ca179414188490e621c7427b8b2b1eb63bb40034065800a25c40208b210bca022403e80ef139615dc0d4823501fe01941228c7c81ff00144b880ef139608d40208b210aee0a6c2f288ed00fa3b5408540ef800a0104590807d01fa2c6476a80ff0ade03ba07fc29b05263b7c7d787fd15ea004456940fd800a0104590808912e2323407e40ef83d62caa075c0531dbd03062a58014811300fc02980eb002a152c01f80530082021e7998a0e80830f2c0028087008202244b88b2d0a72396400340898082021c03e844d203242bc72c84371392037c04480c10bce254429c8ace8183030402c853912b90306390875901822c540968b228183229429c896a8113037c5688af316522c9415785e70bea22e2020c03f000a022402080c1040a16d453240c1800a022402080c104920912060c0890082014c07780c10526041a077c29309b5022601f805301d501ce149892e8083021c01f8015008215445314041810e0014039804104922b4a020c05305262854020899080e7161c01f8053010e00142f38edf05262854458899100e640945064087800a004c0428053007e3b7a042c5811be241f472c82e1041e13ac2d182e3025d019603281ce800b0504035808901fe021c0028084810f022407f85e300fa058c05988050476069c077854f121a0a24043850682c702242a78021123503fe2a6801481130224029803f01fe02cc50740ff807e014c09d80e281d724bc149891a81c7298c1498a14811302140448005900a06bc0db821d000a1fa2044c8050072)) (q (ReplayFast.packedGroup 6 0x69600381a500f501360268921144e151450f404d809a14e42998a22809b016c296891e803f007c00d8f2b009a1fc2009c01300f1073e19082d083970c841d84015865a00520e3c3470029071619a801483830d0c00a41b5866200520d2c53f0029066619c8014832b0bec00a4191885600520c3c5430029060e22e83d6800b0db4002418186d200120a1c143000905361e98004828f0f54002414188fe001209ec3cd0009032e20f80ca812f107c04b413b80120692065c61b0195004623c8010812f11e445a408d906e0012004c00916b2025c046847100a6068c22580ed0691025e004824900ae001c0048b590a620052004c13b011a050402b806d027a002472c814708fa025c02980838106052e1498136828f02340a0805700da04f40048e59012e014c0a2c0ef01d50506046854516c204f6043847d02c504ee0b4847d0165002600382490b62002429c847d02d1023606f8b59007e014c0c88293020e11ec05b4067807e049400a816d011a00a4033854b00ad023601f8053024a005404681870ec614fc0034105878207ac79681970e8d019e01f800b079615c4089400b807e02340c3805302760f2c0cb81050492019c09e800b030104f60058dfd000904ee083829302d9044e0ae817f022d04160bf80ef852602da046c03f024a01f62a88014806306cc2b681e9005100be1a982ab002900a60178b590052052c02981ca805f00bc002807d0062002c0bb4031805e0014014808d058e00bc018408d80fa00bc002847f0ad603bc1ae877305de26c203ec0290296072c0828113028e00a40468195033200bc002826300fa0e7c09e8faf002204ea03ec07d020a044c014814b005e00140a2823d118e419c13c83d3177a1c440c28c22820b051c2f38029011a06540cc81c1028200a40a5807d072237d2046c073005f051c0da802f08ba060c1dd85e70052052c082808d029904162b281c4805f11740da813d028e00a40a581c7031e04144118d33005e1c2c5d48cb71b66398c0e5c293028104160da813d028e00a40a5814d02fe07040a08aad020a374447b813a820b06d409e8147029a00a40a5817f155a37441f4813b083a34cc08283111d2203dc3ec41c7879605dc014814b052605040298565010906d60da81c7031e01b40bb41c78052052c0da81130516051c23a85e700fa0a4c0a080531bea069c0d48df100ad06d60da81c5828207060148293029506d60da8b61079605ca0dac14708ea179c0148565032a1d1c377807f1f5e04ea03fc49f1dc5005e00b807e8157005c0554057802e015a077c01701dd01e600b807880f7005c03d4069802e01a2081c0170205043e00b810e835b005c3da415b802e056a0afc01702bd049600b812480ef005c03b40af802e02ba004c0170011001e00b80068357005c46641a5802e0b320d0c0171191067600b90d48337005c3ee4199802e16aa0cbc0170339065600b836e8323005c76240cf802e033a0c7c0171ead03c600b80f08317005c1c04189802e429a0c3c0171965061600b90848307005c7064181802e3ce20bbc01713b505d600b8ed682e7005c2e94171802e2c420b7c017141505b600b8a6c82d7005c5404169802e228a0b2c01711e9058e00b890282bb005c456414d802e24020a5c01714fd051e00b8aea828b005c5a64141802e28aa09ec017167104ee00b8b0e8273005c4f54137802e2802099c01712f104be00b89b88253005c4ef4123802e273208bc017134d044e00b89dc8217005c59d4107802e287207fc017133103f600b8a2c81d7005c46240e7802e2702070c01712d1037600b891481af005c49d40bb802e249a05cc01711c102de00b88b68167005c4ad408b802e2372043c01715d9019600b88408053348c014871110ba0a0c7db80e0805300a46b280648053005c01486fe80fb005c4c5406b802e24c43a98056805300a413e8f4b0c0a0362014c0170976009451580291316005c1418d250296348c03f80e910861df41e68bde80530a0c00b802919ae2baa014c017161e28ac1dc841f002e12ec01281870bae00fc69282830296262c06a80e900fe424c33d8f5720fa276a011c3c70009005e00b806b0176008c40280eb035e053433640238052008c7ed40298a4a02fc00b40218052030c60d4017804202ec035807d002e0b840a6814b0fe1005e0438023011621dc01180170a9e289a045c53d002d021e085807d8176008c00b80b900fa2d6429e8b3d143e2cbc56f8087016501f60358e1d004602e40598a1f16c214d45114023820e01ac4188d01020e01ac05c807d002e008c02f80b30a9e288a02fc57d1022017a011c06b1a02041c05c807d03de07c4292859d004642c420b800b0b820f6405b8627199a08841e240879e6a035a032d0690c720a0c0ae884900560372018c00b0009005e018823b0062005c002813d010d005e045803101fe182c0738017086200545ac8e59112a255c032853500b5005e07380ff092e11cc04580310976376400b87390b1a1bc407e835f08c503f66628ba5004a2252073cf3501fd022e0a38031010f008421d808705c2022c00a403181fe12ec05c81291bb21ce436b86f101ce044c02d8117113a4104091800510c200c407e41238172045c09e889c822f02e40948dd90e72045c07f85e31ffa149448740e7825202e46ec873f0e12) (ReplayFast.packedGroup 6 0xa4c0d781b7000a03fc3bd8ae101cd019e2ba81170ae6015c72c8053033500c62b9803100ad01960d981e880bb071400a8b96804f10f47d880d904ee3ecc3888605209a09c200dcd23001900662c580890705003625680090796015c02181eb001a006c01b801902ca05b4146802704b209e41498106804f00a45c0858d013500660a181e7003600a42c284ad00ce020c00c80d504be08240d880650059006602b84e50ade17940048027112e003c0ad85f509360ee43e780190daa203c42b86e10bb205e40be85970b320ffc13280c900b9020e033814300ae00a42b785e5095a04f404180d5112e22443be81d28107002412f81b10efa001c2ca80d11701019e25680eb0286079c448802d00ce419c07740678b0a0824032c08903020e0a01bc0ed03ce00340a1904f03bd006e0a08378801b00343fe801a801b010c00d84ad00120f2c02b81eb005215bc5b08067170216642f2874d0e12188c34387470dde07d4041809d0116019400680271b5605fc14a803702ce2ee204ec043003612b400483cb00ae07ac014856f16c2019c5c08595000e37f405581748107038c0b6406780a62d6404180eb02da024c065806681070a340b2808b1bc61bc438280a100cf3ebc05c401b8346006c1e5805703d600a42b78043095a2d84041809d052603ac0b68497013e024c1dd80cb1e1a02e437a871d1dda001c7a68a3500ce0eb204fc16d203a2d6405c873d00ce220a04ec0b7051a04e2041c3cb00ae07ac014856f0bca12b40048b81010618b4393408387820eec012901d0105009e0458093112e003200dc58d03d600a41e58057095a002404e8fcd004e006c06980cd1702034412f81c915c2001c0d380b902ae4074061409d8122027c04e40d18a66068204ec1eb095a04fc7e6809d0b1a07ac01483cb00ae12b400481e7170222441308ae10171010e0f580428173003c14680b881573d6c463404383c60f2c0b980570bca12b4004816302d60a3439887150e3a010c01484ad02c617945568897021602ac16580e481570e445d340038092000a040c089000a0df2020c0051f19000e80e80030082007c04080ab00f3001c0048539016601ac2f380788157000c020801f007e42bc7ec408181b2016c07e8283002d01e6003802902ee0614273401f8082001c0018009032e062c127804700f2016c299805709d6007c02181f10f6d01e600480030082065c0c5824f008e001c29c80d705263f6464880ba808f001c0148177030a0be45aa8130808301047608341008e000c127804109d2383c7608f5b0836097c1e181770c8e24140298079023a03a4090811903a2002c2548c310a56102c26c404381fa0a4c0b540419eb6000c004901d00ae080c0678043032e01042a280d70e020a4c18880bb01ee1e8a021c0431eb6180c02385e109ea1f84692404787a204f40558d228087000c067901d04063d6c7ff81f10506062c0688009032e0f2463e404180b604a40b581a91be9000e0018041082e014c3b140418006011c02180810006011c02084eb16c240745b28641010a01ec004810d00ce05b40498a351b7e125c1dd8f2d0e0504360a28293021e04dc08389f10b1a0eec24b817f03262e92040c003008e13ac0278117052603fc3209066809f00fc0a48d22808f000c7ff808100ae001c023853302d1011e001901d16c23ffc6dc820300ae001c023804f0506045c1498f0b01fd013e12f80d51a4615dc004874d0a661a14092814e808f3ffc0f8820300ae001c0048c1b0372013c023810d0aee04ec1b9808906fe0d7c3a685330dee02cc72181328277015c2bb800700121c8429986ad024a035c15082e302a9043614180d1822e0a4c3d180fe81030a0c0cb407381160a3c097400396c200a4004901d0102065c0018f5b0386015c101818f09ca01cc12f86470fc213d46e6858d1ae901ce01480030386015c272818f203a3d6c3018081032e069c5c58073059602ac09e8f2f01860c4422183588187030409d40ab833e0fac7e640038102065c80e8007015606940018df1018603440668db50fca42aa05fc293022d02ae01480090406063c0984081807e02143b3406b80d60372039c009099501ae147816880bf001c2fc81951995012600e8e97035e35fc107866c805712b4086801c804b07540b7401d895a009400e81b91d2d00960249041010241b200ec049095a009400e802b06c501260358eb109f6012402b81f3051605ac2a280d68093015c0398eb109f607cc2bb85e5009202fc02f847502d6035c0d4807080bf12b402b893100e607cc05f847501560a4c05d805f00a501ae31284ad0afa01aa0f9c85d095a045c2b2819a83df045c0cdc29301fd02fe05f8087033607bc003419b83e63ac4049819b0297014c0a540ab80ae080c0d480aa833702fc72c819a83e702fc42e8814817f12b405f41ef8a7202ca0f2c1e303ca0a0c72781ed8a8a015a0f2c1e3007e2d642568009026602cc24b82831a4a393c0f580d500ae00a42c784e51702341442b8fd9017616bc07041e3895a00240f18e4f00ae07ac014858f0a8a06845c041e383c6035c14982790175078e2a283cb00ad075e377875509e2042c0b881d706be15a42c68ea283c3029400c41dd81c215140b841db8166151404341d78216317c0b841d58526003a0e9c00700ae14cc06b8d711fb1))) (q (q (ReplayFast.packedGroup 6 0x146928d23050610f401f8169016e005e00b80211ffd007e002801f005210f409b800f007e012403980b3025e002c00d8013050634946918017034e00841018070804315ec0568c84803f001401f8049001e002c2d8855903b6004403c401b800a1b6c06f400f801e0d7c0058005008a162c01f85b11ad2079400d81b10112050c01682d31ac5003e005800f003e163c01d401f803606cc02b81b1000a009c2c5808d001616c40f580290ab6151438e81330eba04b4051813d028603ca007c58b001616c40028d6903c9002e00782590016003c002803f1ae20084088800b000a003c31c815080170014141800b009203c4424800b009203c4002803f02c6016c03180fd002e021c0098f5b061613cc0b8800705a6042c065814d03020b22007c2830009002e003810b01be021c2f3800500261d3436e800b02e220bc3e7400b8006006c0318005007e06c40d181b302ae3f62003c6db000b00140218013000a01240048007010e058c094816b051a179c02d819d0526188c07e86a3009d001e0038093009200240028043025e00d41498279026d001e002800b009200242f3800f01d605a40c48043032e05741448539034e06a400380570af63a22007c00b00920014009802b01ae179c0048043003e045c0cb818b001e00c406a825f034e31f2018c5e70e8e1bbc03f81e1028631f43ce81a900ad00ae02480050062007c002804303160a342f380490012004c01580dd052631f41c880ba8057002c0f880050086062c024800900260a342f382930c46225c343853902a6001c03a8033005601dc0b7810700c20782019c05320ce1e8c72c8c1a8063035414685e700920024002804304be096c0c581a704f200ae144819a8023396402b400b8052163c00280490012002c2f380290086065c037872d00261cc438e803100061d3436e818b0b760044015403180523cec02b402b833201f40e08e5d01c100460028043049e062c024819700123964023400b800a0124049804303b60a4c02b813719ee01e2002c00d16c200ac0198013000a04bc091819b04c6000c00880e6800b00ac0198013000a02cc0998293000600440704005806600ac002802901be004c00585e704060a4c09b805300920212005c7470e3637d477681a70352001c78a8056800b037c0158033000a04bc00582030072052a005c0b3046a004c39882930d3e013c09b400581be00cc00985e70e8e1bbc0058f8d06be001407c800302e9002e2c1800700160374299803100ad002e00380df002600cc2f387470dde1c84356802b0b06002c02b8533026601041658de30101010606f80330a66004c02080030d4d01062f3874d0dba397400180e0801741fc01c807b001634da015c0330b06004c08b80930bce00ac02b806d01be05b43a687470dee1c6c0208ec3000e17cc02a802909d606ec04040418bce00cc036874d0dba05b416582e10322397400180c48057024c2f380330b06004c015800316c2017c004800f02da138c272849b000e00a408280408067065c248803280bf024c2f38583002600ac0018b610012003c0b685f50772126c008872118fe056c371826507fd013e13c8356806700ac00e86251c2900c603681230056000c073804f022e044c1498dd1155a03fa009c01300ae15dc018805f0ade00a42b58033087a18e407f90b101ba001c0e680a68067015c2bb856f0052045c149803301fd00c6018805e80c7009c021405f8026033c02b856f007707ac01440319ae20032009c0130796000a00fc043003d004e2b58013005215c4018803b00be018c02983cb03dd018e1708d130109017e0c68491073604d4173909d10560c7c093802e8077013c018c013005215c40188129008600c4014857101ea04a2009c0310c3a15ac009808702e20ee401d848900be018c24f80650b1a2dac3ac86f11466117a032c03100ca004c04381710076017c24f84eb0c3a15ac1ec856906be058437986e500ce18ec0b5829301fa01240348bbb000e10dc0ca80a504a101a6069818280cf00ec244856b0c55018e0188013010e05c401d805f0c3a0b2c17080a51cba1b54377806306be39e2031c61d0062004c0b882cb010e0b840528e5d0daa1d5401d805f174a16345b5405f891218742b5800500be02045d280a505960b6c17785f50b1a397436a87550c5e124c0548147093900ee018801302e2021c2b5810b007600145d2858d01020b2c04b405f800a087201dc013006242f4085808702e20ee42ac84f90c3a125402f8e59000e17e4033806307fa0bf401d8e5d0daa1bbc22f835f043900ee24a83b900d21c1436b86f10f9e117c01d83051c82073a034c4c7098a02d40e586cf0d9a1ae436381cf207600ec5bd406782021b8a02fc031002642f404384eb0c3a15ac02f82cb201d017e0858171092a397436a81d700bd004e036803908b62a0c032907f007201b42ac8053007e068c3b18013000e19240338c17037a02bc08180ff02de01a409c81bf1b6d019e01c803f00a6065401240318ae615b402b802900ca00c42b980570ada00a42ba812f00ce00fc72c821d000e0d7c690800480cf16c40d580670a72001a018c049010600c42b980f500ad020e01885750ad635a409140318ada00a42ba8031024603ec2ba81170b6215cc02b856d005213ac30e856b00ce001c5b285ad0b22) (ReplayFast.packedGroup 4 0xc1438005172500260018287000a07140e38c34800f339c001400580060a1c00183dd0006096412d804b007e014c0d180050bfa0c7461480950cce2fdc09540059b0a0c6c1d180cd0a45000e0018249000a0034001901d16b2014c00e8007000a015c0cb800f0aee002439e829302bd0026001901d1596001c0088175000a0074004800b00ae179439080250dc62eda008c005000612340118037018e3ae434b4007800e00740018b591f0e004c380844b091a0042009c00316b2014c05e40118b0618dc752811b0d2a0a7a007c0ff000a02fa005c01d000e000c5ac8057030e03040da801500b6000c5ac817b000a065c0048057001618dc5cd8607216216341af8e370051002e02b800316b2030400281970012179480e80dd01c204cc2bb8744800f0034002ccd90007001401f8049001e002c00b85b100f2004400384bb0092003c001800b003e179c00d85b1002615140ee806b0d4e17d44cb40078016001c09981ed002e001401f80490016003c2d88e5900f1005e00f80051c3a0084024800f00060384353801680430014830800b000a012400780031c3a179c00d80130042009c07381ad002d009e14780708043012401040178042001469280d5087a006c00780130772424c14780ff000a3494691800f050600fc00b806a8043)) (q (ReplayFast.packedGroup 2 0x1400085d10eda3bec30c4001800602640848c9704b609640cf8cd1022a1d240d18007009a10fc000805b00a214b400180590162107c2da8956800300040ec8bce800f212c001400580060014003828704b2096c004803d0cce16d406d811f0122092c0178fcd204e171400c833c8013000c143800900ba) (ReplayFast.packedGroup 1 0xc1438003011e000c00080531dca000c0ac80018006001422c800304b2096c025819f019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26066 : (runProg 6 (evenMask 217) (s26066,get4 s26066 0) p26066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h31 h52 h63 h64 h76 h84 h90 h93 h94 h102 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u13 := (R u77 Z599 77)
  have u21 := (R u85 Z1023 85)
  have good : Claims4 f s26066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4438,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1101 u21 21),Z5471,(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z2217,Z7548,Z2217,Z2217⟩,(R u121 Z3048 121)⟩,⟨⟨(R u102 Z291 102),Z4702,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u76 Z1430 76),Z5650,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u126 Z2380 126),Z3454⟩,⟨⟨(R u76 Z523 76),Z5052,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1787,Z5802,Z1787,Z1787⟩,(R (R Z2608 u116 116) u122 122),Z3757⟩,⟨⟨(R Z779 u12 12),(R Z5181 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6805,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u126 Z2809 126),Z4086⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4478,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u71 Z1158 71) 85),Z5495,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2244,(R Z7694 u28 28),Z2244,Z2244⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z332 71),(R Z4918 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5685,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2423,Z3533⟩,⟨⟨(R u76 Z588 76),(R Z5097 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1818,Z5826,Z1818,Z1818⟩,(R Z2660 u116 116),Z3806⟩,⟨⟨(R u65 Z847 65),Z5241,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2021 71),Z6859,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2855,(R Z4151 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1207,Z5609,Z1207,Z1207⟩,⟨Z2276,(R Z7763 u28 28),Z2276,Z2276⟩,Z3322⟩,⟨⟨(R u71 Z366 71),Z4985,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1700 65),Z5754,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2463,Z3647⟩,⟨⟨(R u93 (R u77 Z641 77) 93),(R Z5130 u84 84),(R u93 (R u77 Z641 77) 93),(R u93 (R u77 Z641 77) 93)⟩,⟨(R u52 Z1834 52),Z5857,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u52 Z2677 52),Z3864⟩,⟨⟨Z938,Z5283,Z938,Z938⟩,⟨(R u57 Z2095 57),(R Z7097 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z2927 u104 104) u116 116),Z4206⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4650,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5628,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R (R Z2318 u13 13) u61 61),Z3382⟩,⟨⟨Z473,Z5027,Z473,Z473⟩,⟨(R u102 Z1750 102),Z5775,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2507,Z3716⟩,⟨⟨(R u7 Z710 7),(R Z5159 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1893 u38 38),Z6740,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z2744 u21 21) u61 61),Z3899⟩,⟨⟨(R u52 Z986 52),Z5433,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2162,Z7400,Z2162,Z2162⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4446,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1108 85),Z5478,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2224,(R Z7590 u28 28),Z2224,Z2224⟩,(R Z3069 u127 127)⟩,⟨⟨(R u7 Z315 7),Z4715,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u76 Z1439 76),Z5667,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u126 (R u102 Z2388 102) 126),Z3469⟩,⟨⟨Z545,(R Z5061 u84 84),Z545,Z545⟩,⟨Z1793,Z5807,Z1793,Z1793⟩,Z2613,Z3762⟩,⟨⟨(R u76 Z791 76),(R Z5187 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1981 7),(R Z6813 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2816 126),Z4099⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4487,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5501,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2250,Z7714,Z2250,Z2250⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z336 7),Z4931,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5690,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,Z2432,Z3613⟩,⟨⟨(R u76 Z593 76),(R Z5115 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1822,Z5832,Z1822,Z1822⟩,(R Z2664 u116 116),Z3821⟩,⟨⟨Z877,Z5249,Z877,Z877⟩,⟨Z2036,Z6866,Z2036,Z2036⟩,(R Z2873 u127 127),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1224,Z5613,Z1224,Z1224⟩,⟨Z2280,Z7799,Z2280,Z2280⟩,Z3337⟩,⟨⟨(R u1 Z401 1),Z4995,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1706,Z5758,Z1706,Z1706⟩,(R Z2478 u64 64),Z3665⟩,⟨⟨Z663,(R Z5134 u84 84),Z663,Z663⟩,⟨(R u52 Z1838 52),Z5864,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u52 Z2681 52),Z3874⟩,⟨⟨(R Z966 u84 84),Z5289,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2117 121),(R Z7153 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2933 57),Z4226⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4658,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1365 u28 28),Z5633,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2332,Z3390⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5032,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1754,Z5781,Z1754,Z1754⟩,(R u121 Z2535 121),Z3725⟩,⟨⟨(R u7 Z723 7),(R Z5163 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1902 102),Z6757,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R Z2766 u125 125),Z3947⟩,⟨⟨(R u85 Z1056 85),Z5439,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R Z2183 u122 122),(R Z7445 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3018,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4454,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1128 u94 94),Z5483,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2236,(R Z7594 u28 28),Z2236,Z2236⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u71 Z320 71),(R Z4908 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u31 Z1558 31),Z5672,(R u31 Z1558 31),(R u31 Z1558 31)⟩,(R u126 (R u102 Z2394 102) 126),Z3475⟩,⟨⟨(R u76 Z579 76),(R Z5068 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1799,Z5814,Z1799,Z1799⟩,Z2632,Z3776⟩,⟨⟨(R u76 Z797 76),Z5214,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u7 Z1990 7),(R Z6840 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2830 63),Z4115⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4554,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,Z5589,Z1187,Z1187⟩,⟨Z2259,(R Z7741 u28 28),Z2259,Z2259⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z341 7),Z4958,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1663 1),Z5695,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2449,Z3618⟩,⟨⟨(R u76 Z597 76),(R Z5120 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u52 Z1826 52),Z5840,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u52 Z2669 52),Z3833⟩,⟨⟨(R u90 Z907 90),Z5254,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2053 u38 38),(R Z6907 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z2878,(R Z4171 u84 84)⟩⟩,⟨⟨⟨Z88,Z4615,Z88,Z88⟩,⟨(R Z1231 u84 84),Z5619,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2284 76),(R Z7833 u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3355⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z5000,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1735 u38 38),Z5765,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2486,Z3692⟩,⟨⟨(R Z676 u13 13),(R Z5149 u84 84),(R Z676 u13 13),(R Z676 u13 13)⟩,⟨Z1859,(R Z6493 u28 28),Z1859,Z1859⟩,(R u52 Z2685 52),Z3878⟩,⟨⟨Z971,Z5300,Z971,Z971⟩,⟨(R u121 Z2125 121),(R Z7250 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2940 57),Z4239⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4667,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1390 u89 89) u95 95),Z5639,(R (R Z1390 u89 89) u95 95),(R (R Z1390 u89 89) u95 95)⟩,Z2348,Z3422⟩,⟨⟨Z484,Z5037,Z484,Z484⟩,⟨Z1758,Z5791,Z1758,Z1758⟩,(R u121 Z2544 121),Z3735⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5170 u84 84),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R Z1923 u69 69),Z6782,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u62 Z2781 62),Z4055⟩,⟨⟨(R u93 (R u85 Z1067 85) 93),Z5447,(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,⟨(R Z2188 u122 122),(R Z7452 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3022 57),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),Z5488,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2240,(R Z7623 u104 104),Z2240,Z2240⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u71 Z328 71),(R Z4913 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5676,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2406,Z3527⟩,⟨⟨(R u76 Z584 76),(R Z5092 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1814,Z5821,Z1814,Z1814⟩,Z2656,Z3795⟩,⟨⟨(R u76 Z803 76),Z5220,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1997 7),(R Z6844 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2840 63),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4571,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1197,Z5593,Z1197,Z1197⟩,⟨(R u76 Z2272 76),(R Z7751 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z361 71),Z4979,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1692 65),Z5700,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2453 u127 127),Z3635⟩,⟨⟨(R u93 (R u77 Z631 77) 93),(R Z5124 u84 84),(R u93 (R u77 Z631 77) 93),(R u93 (R u77 Z631 77) 93)⟩,⟨(R u52 Z1830 52),Z5848,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u52 Z2673 52),Z3859⟩,⟨⟨(R Z913 u84 84),Z5275,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2086 57),(R Z7017 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u52 Z2897 52),(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4635,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5623,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,(R u76 Z2288 76),Z3373⟩,⟨⟨(R Z462 u12 12),Z5016,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u102 Z1743 102),Z5770,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z2502 u104 104),Z3710⟩,⟨⟨(R u77 Z680 77),(R Z5154 u84 84),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R Z1868 u116 116),(R Z6721 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2719,Z3882⟩,⟨⟨(R u52 Z977 52),Z5305,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2136,Z7274,Z2136,Z2136⟩,(R (R u57 Z2948 57) u61 61),Z4322⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4683,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5644,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R u62 Z2360 62),Z3428⟩,⟨⟨(R Z514 u12 12),Z5044,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1770,Z5797,Z1770,Z1770⟩,Z2560,Z3741⟩,⟨⟨Z762,(R Z5176 u84 84),Z762,Z762⟩,⟨(R u102 Z1968 102),Z6793,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u126 Z2800 126),Z4071⟩,⟨⟨(R Z1097 u21 21),Z5452,(R Z1097 u21 21),(R Z1097 u21 21)⟩,⟨Z2198,(R Z7491 u28 28),Z2198,Z2198⟩,(R u57 Z3032 57),Z4430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4439,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1102,Z5475,Z1102,Z1102⟩,⟨Z2220,(R Z7578 u28 28),Z2220,Z2220⟩,(R u121 Z3058 121)⟩,⟨⟨(R u102 Z292 102),Z4703,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5663,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u126 (R u102 Z2382 102) 126),Z3455⟩,⟨⟨(R u76 Z526 76),Z5054,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1788,Z5803,Z1788,Z1788⟩,(R (R Z2610 u116 116) u122 122),Z3758⟩,⟨⟨(R Z780 u12 12),(R Z5183 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6807,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u126 (R u102 Z2812 102) 126),Z4087⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4482,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1161 71),Z5496,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R Z7696 u28 28),Z2245,Z2245⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4919 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1651,Z5687,Z1651,Z1651⟩,Z2428,Z3534⟩,⟨⟨(R u76 Z589 76),(R Z5098 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1819,Z5828,Z1819,Z1819⟩,(R Z2661 u116 116),Z3808⟩,⟨⟨(R u85 (R u65 Z849 65) 85),Z5243,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u71 Z2022 71),Z6863,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2857,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1212,Z5610,Z1212,Z1212⟩,⟨(R u76 Z2277 76),(R Z7765 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3324⟩,⟨⟨(R u71 Z368 71),Z4988,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1701 65),Z5755,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2472,Z3651⟩,⟨⟨(R u93 (R u77 Z644 77) 93),(R Z5131 u84 84),(R u93 (R u77 Z644 77) 93),(R u93 (R u77 Z644 77) 93)⟩,⟨(R u52 Z1835 52),Z5858,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u52 Z2678 52),Z3866⟩,⟨⟨Z940,Z5286,Z940,Z940⟩,⟨(R u57 Z2099 57),Z7127,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2928 u104 104),Z4215⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4651,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1341,Z5629,Z1341,Z1341⟩,(R (R Z2319 u13 13) u61 61),Z3384⟩,⟨⟨(R u90 Z476 90),Z5029,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u102 Z1751 102),Z5776,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u57 Z2509 57),Z3718⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5160 u84 84),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1894 u38 38),Z6741,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z2745 u21 21) u61 61),(R Z3903 u84 84)⟩,⟨⟨(R u52 Z989 52),Z5434,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2171,Z7412,Z2171,Z2171⟩,(R u62 (R u57 Z2966 57) 62),Z4339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4447,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1112 85),Z5479,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z2226,(R Z7591 u28 28),Z2226,Z2226⟩,Z3071⟩,⟨⟨(R u7 Z316 7),Z4722,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 Z1515 62),Z5668,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2390 126),Z3470⟩,⟨⟨(R u76 Z573 76),(R Z5064 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1794,Z5808,Z1794,Z1794⟩,(R u52 Z2619 52),Z3763⟩,⟨⟨Z794,(R Z5188 u84 84),Z794,Z794⟩,⟨(R u7 Z1984 7),Z6817,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u102 Z2818 102) 126),Z4103⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4494,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),Z5504,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,Z7717,Z2253,Z2253⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z338 7),Z4934,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5691,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,Z2434,Z3614⟩,⟨⟨(R u76 Z594 76),(R Z5117 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1823,Z5833,Z1823,Z1823⟩,Z2665,Z3823⟩,⟨⟨(R u90 Z895 90),Z5250,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2047,(R Z6869 u104 104),Z2047,Z2047⟩,(R Z2875 u127 127),(R Z4163 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4603,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1228,Z5614,Z1228,Z1228⟩,⟨(R u76 Z2281 76),Z7804,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3351⟩,⟨⟨(R u65 Z415 65),Z4996,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,Z5759,Z1712,Z1712⟩,(R Z2479 u64 64),Z3689⟩,⟨⟨Z664,(R Z5135 u84 84),Z664,Z664⟩,⟨Z1846,Z5866,Z1846,Z1846⟩,(R u52 Z2682 52),Z3875⟩,⟨⟨(R Z967 u84 84),Z5290,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2119 121),(R Z7192 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2935 57),Z4227⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4659,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1387,Z5634,Z1387,Z1387⟩,(R u77 Z2334 77),Z3412⟩,⟨⟨(R u76 Z481 76),Z5033,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u102 Z1755 102),Z5784,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z2538 121),Z3729⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z5165 u84 84),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u102 Z1903 102),(R Z6759 u104 104),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2772,Z3955⟩,⟨⟨(R u93 (R u85 Z1058 85) 93),Z5441,(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,⟨(R Z2185 u122 122),(R Z7446 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u63 (R u57 Z3019 57) 63),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4455,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,Z5484,Z1129,Z1129⟩,⟨Z2237,(R Z7596 u28 28),Z2237,Z2237⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u71 Z321 71),(R Z4909 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5673,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2401,Z3498⟩,⟨⟨(R u76 Z580 76),(R Z5070 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1805,Z5817,Z1805,Z1805⟩,Z2651,Z3778⟩,⟨⟨Z800,Z5216,Z800,Z800⟩,⟨(R u7 Z1992 7),(R Z6841 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2834 63),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4562,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,Z5590,Z1191,Z1191⟩,⟨(R Z2267 u12 12),(R (R Z7743 u28 28) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z342 7),Z4959,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1666 1),Z5696,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2450 u127 127),Z3619⟩,⟨⟨(R u76 Z598 76),(R Z5121 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1827,Z5841,Z1827,Z1827⟩,(R u52 Z2670 52),Z3837⟩,⟨⟨(R u90 Z908 90),Z5256,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z2054 u38 38),(R Z6961 u28 28),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u52 Z2884 52),(R Z4175 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4623,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1233 u84 84),Z5620,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2285,Z7837,Z2285,Z2285⟩,Z3357⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5013,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u102 Z1739 102),Z5766,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2487,Z3696⟩,⟨⟨(R Z677 u13 13),(R Z5150 u84 84),(R Z677 u13 13),(R Z677 u13 13)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6521,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u52 Z2686 52),Z3879⟩,⟨⟨Z973,Z5301,Z973,Z973⟩,⟨(R u121 Z2126 121),(R Z7253 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2941 57),Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4675,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1391 u89 89),Z5640,(R Z1391 u89 89),(R Z1391 u89 89)⟩,(R u62 Z2351 62),Z3424⟩,⟨⟨(R u90 Z485 90),Z5039,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1762,Z5793,Z1762,Z1762⟩,(R u121 Z2547 121),Z3737⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5172 u84 84),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u102 Z1956 102),(R Z6783 u28 28),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u62 Z2783 62),Z4062⟩,⟨⟨(R u85 (R Z1072 u69 69) 85),Z5448,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z2189,(R Z7469 u104 104),Z2189,Z2189⟩,(R u63 (R u57 Z3029 57) 63),Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4463,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5489,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2241,Z7627,Z2241,Z2241⟩,(R u62 Z3190 62)⟩,⟨⟨(R u71 Z329 71),(R Z4914 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1606,Z5677,Z1606,Z1606⟩,(R u63 Z2407 63),Z3528⟩,⟨⟨(R u76 Z585 76),(R Z5094 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1815,Z5823,Z1815,Z1815⟩,Z2657,Z3800⟩,⟨⟨Z808,Z5235,Z808,Z808⟩,⟨(R u71 Z2016 71),(R Z6845 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2848,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4575,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1199,Z5594,Z1199,Z1199⟩,⟨Z2273,(R Z7753 u28 28),Z2273,Z2273⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z362 71),Z4981,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1694 65),Z5702,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2454,Z3642⟩,⟨⟨(R u77 Z632 77),(R Z5125 u84 84),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1831,Z5850,Z1831,Z1831⟩,(R u52 Z2674 52),Z3860⟩,⟨⟨Z917,Z5277,Z917,Z917⟩,⟨(R u57 Z2089 57),Z7023,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2902 u64 64),Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4639,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5625,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,Z2289,Z3375⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5018,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u102 Z1744 102),Z5771,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2504 u104 104),Z3712⟩,⟨⟨(R u77 Z683 77),(R Z5155 u84 84),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6724,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R Z2740 u61 61),Z3883⟩,⟨⟨(R u52 Z980 52),Z5307,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2151,(R Z7283 u104 104),Z2151,Z2151⟩,(R u121 Z2955 121),Z4330⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4687,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1424 90),Z5645,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u62 Z2364 62),Z3430⟩,⟨⟨(R Z515 u12 12),Z5045,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1773,Z5798,Z1773,Z1773⟩,(R u52 Z2576 52),Z3750⟩,⟨⟨Z768,(R Z5178 u84 84),Z768,Z768⟩,⟨(R u102 Z1969 102),Z6795,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 Z2803 126),Z4074⟩,⟨⟨(R Z1098 u21 21),Z5465,(R Z1098 u21 21),(R Z1098 u21 21)⟩,⟨Z2207,Z7500,Z2207,Z2207⟩,(R u57 Z3033 57),Z4431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4442,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1103 85),Z5476,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z2222,Z7587,Z2222,Z2222⟩,(R u121 Z3059 121)⟩,⟨⟨(R u102 Z293 102),Z4711,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1433 90),Z5665,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u126 Z2384 126),Z3456⟩,⟨⟨(R u76 Z529 76),(R Z5058 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1791,Z5804,Z1791,Z1791⟩,(R Z2611 u122 122),Z3759⟩,⟨⟨(R Z783 u12 12),(R Z5184 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u102 Z1975 102),(R Z6808 u28 28),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u126 Z2813 126),Z4091⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4485,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1165 71),Z5497,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2247,Z7711,Z2247,Z2247⟩,(R u126 Z3201 126)⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨Z1652,Z5688,Z1652,Z1652⟩,Z2429,Z3550⟩,⟨⟨(R u76 Z591 76),(R Z5099 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1820,Z5829,Z1820,Z1820⟩,(R Z2662 u116 116),Z3809⟩,⟨⟨(R u85 (R u65 Z856 65) 85),Z5244,(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u71 Z2023 71),(R Z6864 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2858,(R Z4155 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4583,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1217,Z5611,Z1217,Z1217⟩,⟨(R u76 Z2278 76),(R Z7767 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3326⟩,⟨⟨(R Z386 u104 104),Z4989,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u65 Z1703 65),Z5756,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2475 u64 64),Z3661⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5132 u84 84),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1836,Z5860,Z1836,Z1836⟩,(R u52 Z2679 52),Z3868⟩,⟨⟨Z958,Z5287,Z958,Z958⟩,⟨(R u121 Z2112 121),Z7145,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2929 u104 104) u116 116),Z4219⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4654,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u31 Z1353 31),Z5630,(R u31 Z1353 31),(R u31 Z1353 31)⟩,(R (R Z2320 u13 13) u61 61),Z3385⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5030,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1752,Z5777,Z1752,Z1752⟩,(R u57 Z2512 57),Z3719⟩,⟨⟨(R u7 Z714 7),(R Z5161 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1899 102),(R Z6743 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u85 Z2758 85),Z3923⟩,⟨⟨(R u93 (R u85 Z1051 85) 93),Z5435,(R u93 (R u85 Z1051 85) 93),(R u93 (R u85 Z1051 85) 93)⟩,⟨Z2177,(R Z7413 u28 28),Z2177,Z2177⟩,(R u62 (R u57 Z2970 57) 62),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4450,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1114,Z5481,Z1114,Z1114⟩,⟨Z2230,(R (R Z7592 u28 28) u104 104),Z2230,Z2230⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4723,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 Z1516 62),Z5669,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 (R u102 Z2391 102) 126),Z3471⟩,⟨⟨(R u76 Z574 76),(R Z5065 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1796,Z5809,Z1796,Z1796⟩,(R u52 Z2620 52),Z3764⟩,⟨⟨(R u76 Z795 76),(R Z5190 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u7 Z1986 7),(R Z6829 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2825,Z4107⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4495,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1182,Z5506,Z1182,Z1182⟩,⟨Z2254,(R Z7723 u104 104),Z2254,Z2254⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u7 Z339 7),Z4935,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5693,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,Z2438,Z3615⟩,⟨⟨(R u76 Z595 76),(R Z5118 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u52 Z1824 52),Z5835,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u52 Z2667 52),Z3827⟩,⟨⟨Z897,Z5252,Z897,Z897⟩,⟨Z2048,(R Z6874 u104 104),Z2048,Z2048⟩,(R Z2876 u127 127),(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4607,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1229 u84 84),Z5615,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2282,(R Z7808 u104 104),Z2282,Z2282⟩,Z3352⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4997,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1726,Z5761,Z1726,Z1726⟩,(R Z2480 u64 64),Z3690⟩,⟨⟨(R Z674 u13 13),(R Z5136 u84 84),(R Z674 u13 13),(R Z674 u13 13)⟩,⟨Z1848,Z5869,Z1848,Z1848⟩,(R u52 Z2683 52),Z3876⟩,⟨⟨(R Z968 u84 84),Z5296,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2121 121),(R Z7217 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2936 57),Z4231⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4663,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1388 u89 89) u95 95),Z5636,(R (R Z1388 u89 89) u95 95),(R (R Z1388 u89 89) u95 95)⟩,(R u77 Z2336 77),Z3413⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5034,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u102 Z1756 102),Z5786,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u121 Z2541 121),Z3732⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5166 u84 84),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u102 Z1905 102),Z6779,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u62 Z2774 62),(R Z4050 u84 84)⟩,⟨⟨(R u93 (R u85 Z1060 85) 93),Z5444,(R u93 (R u85 Z1060 85) 93),(R u93 (R u85 Z1060 85) 93)⟩,⟨(R Z2186 u122 122),(R (R Z7448 u28 28) u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u57 Z3020 57),Z4355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4458,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),Z5485,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2238,(R Z7613 u104 104),Z2238,Z2238⟩,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z322 71),(R Z4911 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z5674,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2402,Z3501⟩,⟨⟨(R u76 Z581 76),(R Z5071 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1808,Z5818,Z1808,Z1808⟩,Z2652,Z3780⟩,⟨⟨(R u76 Z801 76),Z5218,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1995 7),(R Z6842 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2836 63),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4567,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,Z5591,Z1193,Z1193⟩,⟨Z2269,(R (R Z7749 u28 28) u104 104),Z2269,Z2269⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z343 7),Z4960,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),Z5698,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2451 u127 127),Z3620⟩,⟨⟨(R u77 Z626 77),(R Z5122 u84 84),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u52 Z1828 52),Z5844,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u52 Z2671 52),Z3854⟩,⟨⟨Z909,Z5269,Z909,Z909⟩,⟨Z2055,(R Z6982 u28 28),Z2055,Z2055⟩,(R u52 Z2885 52),(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4627,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1234 u84 84),Z5621,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2286 76),(R Z7843 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3359⟩,⟨⟨Z440,Z5014,Z440,Z440⟩,⟨Z1740,Z5768,Z1740,Z1740⟩,Z2490,Z3707⟩,⟨⟨Z678,(R Z5151 u84 84),Z678,Z678⟩,⟨(R Z1866 u104 104),Z6529,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u52 Z2687 52),Z3880⟩,⟨⟨(R u52 Z974 52),Z5303,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u121 Z2128 121),(R Z7254 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2945 57),Z4247⟩⟩,⟨⟨⟨Z247,Z4679,Z247,Z247⟩,⟨(R (R Z1393 u89 89) u95 95),Z5641,(R (R Z1393 u89 89) u95 95),(R (R Z1393 u89 89) u95 95)⟩,(R u62 Z2354 62),Z3425⟩,⟨⟨(R u90 Z486 90),Z5040,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1765,Z5794,Z1765,Z1765⟩,(R u121 Z2548 121),Z3738⟩,⟨⟨(R u71 Z749 71),(R Z5173 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1957 102),Z6786,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u62 Z2787 62),Z4063⟩,⟨⟨Z1076,Z5449,Z1076,Z1076⟩,⟨Z2194,(R Z7479 u104 104),Z2194,Z2194⟩,(R u63 (R u57 Z3030 57) 63),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4474,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),Z5492,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z7691 u28 28),Z2242,Z2242⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z330 71),(R Z4915 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u31 Z1609 31),Z5678,(R u31 Z1609 31),(R u31 Z1609 31)⟩,Z2408,Z3530⟩,⟨⟨(R u76 Z586 76),(R Z5095 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1816,Z5824,Z1816,Z1816⟩,Z2658,Z3801⟩,⟨⟨(R u65 Z840 65),Z5238,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),Z6856,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2852,(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z5595,Z1200,Z1200⟩,⟨Z2274,(R (R Z7759 u28 28) u104 104),Z2274,Z2274⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z363 71),Z4983,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1695 65),Z5703,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2459,Z3644⟩,⟨⟨(R u93 (R u77 Z635 77) 93),(R Z5128 u84 84),(R u93 (R u77 Z635 77) 93),(R u93 (R u77 Z635 77) 93)⟩,⟨(R u52 Z1832 52),Z5854,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u52 Z2675 52),Z3861⟩,⟨⟨Z926,Z5279,Z926,Z926⟩,⟨(R u57 Z2091 57),(R Z7027 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R Z2925 u104 104) u116 116),Z4202⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4642,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5626,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,Z2295,Z3376⟩,⟨⟨(R u76 Z470 76),Z5019,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1746,Z5772,Z1746,Z1746⟩,(R Z2505 u104 104),Z3713⟩,⟨⟨Z689,(R Z5157 u84 84),Z689,Z689⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6726 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R Z2741 u21 21) u61 61),Z3884⟩,⟨⟨Z982,Z5308,Z982,Z982⟩,⟨Z2157,Z7287,Z2157,Z2157⟩,(R u121 Z2956 121),Z4334⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4695,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u76 Z1426 76),Z5647,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u62 Z2367 62),Z3451⟩,⟨⟨(R Z518 u12 12),Z5048,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1779,Z5799,Z1779,Z1779⟩,Z2585,Z3753⟩,⟨⟨Z773,(R Z5179 u84 84),Z773,Z773⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6796 u28 28),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u126 (R u102 Z2806 102) 126),Z4082⟩,⟨⟨(R Z1099 u21 21),Z5466,(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z2210,(R Z7512 u28 28),Z2210,Z2210⟩,(R u121 Z3046 121),Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1105 85),Z5477,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2223,(R Z7589 u28 28),Z2223,Z2223⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z294 u69 69),Z4714,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5666,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u126 Z2386 126),Z3458⟩,⟨⟨Z538,(R Z5060 u84 84),Z538,Z538⟩,⟨Z1792,Z5805,Z1792,Z1792⟩,(R (R Z2612 u116 116) u122 122),Z3760⟩,⟨⟨(R u76 Z790 76),(R Z5185 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6811,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u126 (R u102 Z2815 102) 126),Z4095⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4486,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5500,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2248,(R Z7713 u104 104),Z2248,Z2248⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z335 7),Z4929,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5689,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,Z2431,Z3572⟩,⟨⟨(R u76 Z592 76),(R Z5100 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u52 Z1821 52),Z5830,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R Z2663 u116 116),Z3818⟩,⟨⟨Z864,Z5245,Z864,Z864⟩,⟨Z2035,Z6865,Z2035,Z2035⟩,(R Z2872 u127 127),(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4594,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,Z5612,Z1223,Z1223⟩,⟨Z2279,(R Z7798 u104 104),Z2279,Z2279⟩,Z3328⟩,⟨⟨(R u1 Z389 1),Z4992,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1704 65),Z5757,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2477 u64 64),Z3663⟩,⟨⟨Z652,(R Z5133 u84 84),Z652,Z652⟩,⟨(R u52 Z1837 52),Z5863,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u52 Z2680 52),Z3873⟩,⟨⟨(R Z964 u84 84),Z5288,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2115 121),(R Z7147 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z2930 u104 104) u116 116),Z4223⟩⟩,⟨⟨⟨Z164,Z4655,Z164,Z164⟩,⟨(R u31 Z1358 31),Z5632,(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R (R Z2321 u13 13) u61 61),Z3386⟩,⟨⟨(R u76 Z479 76),Z5031,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1753,Z5780,Z1753,Z1753⟩,(R u57 Z2518 57),Z3722⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5162 u84 84),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u102 Z1900 102),(R Z6754 u28 28),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u85 Z2761 85),Z3927⟩,⟨⟨(R u93 (R u85 Z1054 85) 93),Z5437,(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,⟨Z2180,(R Z7434 u28 28),Z2180,Z2180⟩,(R u62 (R u57 Z2971 57) 62),Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4451,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1115,Z5482,Z1115,Z1115⟩,⟨Z2233,(R Z7593 u28 28),Z2233,Z2233⟩,Z3107⟩,⟨⟨(R u71 Z319 71),(R Z4906 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1520 62),Z5670,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2393 126),Z3472⟩,⟨⟨(R u76 Z576 76),(R Z5067 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1797,Z5812,Z1797,Z1797⟩,(R u52 Z2623 52),Z3775⟩,⟨⟨(R u76 Z796 76),Z5213,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u7 Z1987 7),Z6832,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 Z2827 63),Z4111⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1183,Z5588,Z1183,Z1183⟩,⟨Z2256,Z7729,Z2256,Z2256⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4956,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1658 u94 94),Z5694,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R Z2448 u127 127),Z3616⟩,⟨⟨(R u76 Z596 76),(R Z5119 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1825,Z5838,Z1825,Z1825⟩,(R u52 Z2668 52),Z3830⟩,⟨⟨(R u90 Z899 90),Z5253,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2052 u38 38),(R Z6875 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R Z2877 u127 127),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1230 u84 84),Z5618,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2283 76),(R Z7823 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3353⟩,⟨⟨(R u65 Z422 65),Z4999,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1734 u38 38),Z5763,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2481,Z3691⟩,⟨⟨(R Z675 u13 13),(R Z5148 u84 84),(R Z675 u13 13),(R Z675 u13 13)⟩,⟨Z1853,Z6357,Z1853,Z1853⟩,(R u52 Z2684 52),Z3877⟩,⟨⟨Z969,Z5299,Z969,Z969⟩,⟨(R u121 Z2123 121),(R Z7238 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2939 57),Z4235⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4666,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1389 u89 89) u95 95),Z5638,(R (R Z1389 u89 89) u95 95),(R (R Z1389 u89 89) u95 95)⟩,(R Z2342 u125 125),Z3415⟩,⟨⟨(R u90 Z483 90),Z5036,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u102 Z1757 102),Z5790,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u121 Z2542 121),Z3733⟩,⟨⟨(R u71 Z740 71),(R Z5169 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1914,Z6780,Z1914,Z1914⟩,(R u62 Z2777 62),(R Z4051 u84 84)⟩,⟨⟨(R u93 (R u85 Z1064 85) 93),Z5445,(R u93 (R u85 Z1064 85) 93),(R u93 (R u85 Z1064 85) 93)⟩,⟨(R Z2187 u122 122),(R Z7449 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u57 Z3021 57),Z4359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4459,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5486,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2239,Z7614,Z2239,Z2239⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u71 Z327 71),(R Z4912 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5675,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,(R u63 Z2404 63),Z3505⟩,⟨⟨(R u76 Z583 76),(R Z5090 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1813,Z5820,Z1813,Z1813⟩,Z2655,Z3793⟩,⟨⟨(R u76 Z802 76),Z5219,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1996 7),(R (R Z6843 u28 28) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2839 63),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4570,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1195,Z5592,Z1195,Z1195⟩,⟨Z2270,(R Z7750 u28 28),Z2270,Z2270⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z344 7),Z4964,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1689 65),Z5699,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2452 u127 127),Z3633⟩,⟨⟨(R u93 (R u77 Z628 77) 93),(R Z5123 u84 84),(R u93 (R u77 Z628 77) 93),(R u93 (R u77 Z628 77) 93)⟩,⟨Z1829,Z5845,Z1829,Z1829⟩,(R u52 Z2672 52),Z3858⟩,⟨⟨(R u90 Z910 90),Z5270,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2083,Z7012,Z2083,Z2083⟩,Z2888,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4631,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z1328 90),Z5622,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u76 Z2287 76),(R Z7845 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3372⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5015,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1741,Z5769,Z1741,Z1741⟩,(R Z2501 u104 104),Z3708⟩,⟨⟨(R u77 Z679 77),(R Z5152 u84 84),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6553 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u52 Z2689 52),Z3881⟩,⟨⟨Z976,Z5304,Z976,Z976⟩,⟨Z2131,(R Z7273 u104 104),Z2131,Z2131⟩,(R u57 Z2947 57),Z4318⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4681,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1421 90),Z5643,(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u62 Z2358 62),Z3427⟩,⟨⟨Z493,Z5042,Z493,Z493⟩,⟨Z1767,Z5796,Z1767,Z1767⟩,(R u121 Z2550 121),Z3739⟩,⟨⟨Z758,(R Z5175 u84 84),Z758,Z758⟩,⟨(R u102 Z1960 102),(R Z6788 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u62 Z2790 62),Z4070⟩,⟨⟨Z1088,Z5451,Z1088,Z1088⟩,⟨Z2196,Z7490,Z2196,Z2196⟩,(R u63 (R u57 Z3031 57) 63),Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4477,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5494,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2243,(R (R Z7692 u28 28) u104 104),Z2243,Z2243⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z331 71),(R Z4916 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u31 Z1614 31),Z5680,(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R u63 Z2413 63),Z3531⟩,⟨⟨(R u76 Z587 76),(R Z5096 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1817,Z5825,Z1817,Z1817⟩,Z2659,Z3803⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5239,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u71 Z2019 71),(R Z6858 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2854,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,Z5596,Z1205,Z1205⟩,⟨(R u76 Z2275 76),(R (R Z7760 u28 28) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3321⟩,⟨⟨(R u71 Z365 71),Z4984,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1698 65),Z5705,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2461,Z3645⟩,⟨⟨(R u93 (R u77 Z637 77) 93),(R Z5129 u84 84),(R u93 (R u77 Z637 77) 93),(R u93 (R u77 Z637 77) 93)⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,(R u52 Z2676 52),Z3863⟩,⟨⟨Z928,Z5280,Z928,Z928⟩,⟨(R u57 Z2093 57),Z7031,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R Z2926 u116 116),Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4643,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5627,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,(R Z2316 u61 61),Z3380⟩,⟨⟨(R u90 Z472 90),Z5024,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u102 Z1749 102),Z5774,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R Z2506 u104 104),Z3715⟩,⟨⟨(R Z704 u94 94),(R Z5158 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1871,(R Z6738 u28 28),Z1871,Z1871⟩,(R (R Z2743 u21 21) u61 61),Z3885⟩,⟨⟨(R u52 Z983 52),Z5310,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2159,Z7398,Z2159,Z2159⟩,(R u121 Z2961 121),Z4335⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4699,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1427,Z5648,Z1427,Z1427⟩,(R u126 Z2377 126),Z3452⟩,⟨⟨(R u76 Z522 76),Z5049,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1782,Z5800,Z1782,Z1782⟩,(R (R Z2607 u116 116) u122 122),Z3756⟩,⟨⟨Z774,(R Z5180 u84 84),Z774,Z774⟩,⟨(R (R u102 Z1972 102) u104 104),Z6799,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u126 Z2807 126),Z4083⟩,⟨⟨(R Z1100 u21 21),Z5467,(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z2212,(R Z7547 u104 104),Z2212,Z2212⟩,(R u121 Z3047 121),Z4435⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26066 ok26066)
