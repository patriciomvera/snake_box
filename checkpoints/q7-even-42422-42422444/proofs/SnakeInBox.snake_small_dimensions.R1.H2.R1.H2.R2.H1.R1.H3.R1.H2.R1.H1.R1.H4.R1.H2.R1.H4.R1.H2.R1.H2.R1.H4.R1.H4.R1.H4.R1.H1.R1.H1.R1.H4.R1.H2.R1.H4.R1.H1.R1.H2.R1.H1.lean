import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s23986 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119856968712216) (lf 155653) (lf 155653)) (node (lf 87046200935750735069642768) (lf 15436021862) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 1071978769453793374) (lf 55531042086981) (lf 55531042086981)) (lf 7449960495)) (node (node (lf 112710479093893) (lf 100067101294636) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637880999) (lf 1071931485487398920) (lf 15637880999) (lf 15637880999)) (lf 5436465223) (lf 3260685)) (node (node (lf 46732801122309) (lf 918833288083767348) (lf 46732801122309) (lf 46732801122309)) (node (lf 11745452199) (lf 936831191234412566) (lf 11745452199) (lf 11745452199)) (lf 119311441748167) (lf 3424597)) (node (node (lf 7969714099905612644488) (lf 8412697184591615311930) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515703) (lf 891803990382641190) (lf 1515703) (lf 1515703)) (lf 15504007363) (lf 10469212167))) (node (node (node (lf 1335443) (lf 7822230220953321111580) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 675614715459846152) (lf 6644097059) (lf 6644097059)) (node (lf 7047012421) (lf 1044946171204288580) (lf 7047012421) (lf 7047012421)) (lf 2023651)) (node (node (lf 1433735) (lf 8043735273822407524396) (lf 1433735) (lf 1433735)) (node (lf 1044936280432230536) (lf 7305604284502109274124) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 16040714439) (lf 3326231)) (node (node (lf 117108525670533) (lf 119858847760436) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879686289) (lf 7305649331493499338784) (lf 11879686289) (lf 11879686289)) (lf 119311441764505) (lf 3375461)) (node (node (lf 120409073868947) (lf 125358016593996) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 7453376411968333201450) (lf 102816283967642) (lf 102816283967642)) (lf 57731273252903) (lf 13690830855))) (node (node (node (lf 10000375941) (lf 8633995046589074866204) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565667) (lf 7305649318299359805448) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 8560226109981379395658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575)) (node (node (lf 5436219409) (lf 981879284820557868) (lf 5436219409) (lf 5436219409)) (node (lf 1053944579064430763) (lf 118756651597836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5704933443) (lf 3309863)) (node (node (lf 118207768879251) (lf 8412553067204515938358) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187621) (lf 7453376406470775062560) (lf 3557187621) (lf 3557187621)) (lf 120410617757850) (lf 3506547)) (node (node (lf 88521223348365) (lf 125358553464916) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292319) (lf 8560181059691454447664) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266394310) (lf 6346382606463792283672))) (node (node (node (lf 10268778629) (lf 6715425585324827770924) (lf 10268778629) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 936849886690279432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1679437) (lf 3227907)) (node (node (lf 5570224147) (lf 8043600170231632674868) (lf 5570224147) (lf 5570224147)) (node (lf 96768634470540) (lf 936830091722784788) (lf 96768634470540) (lf 96768634470540)) (lf 1744981) (lf 3227975)) (node (node (lf 1261021641035644936) (lf 100063611977782) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717107957911) (lf 118758262210596) (lf 101717107957911) (lf 101717107957911)) (lf 122609909481630) (lf 3506559)) (node (node (lf 6375858207) (lf 119854821277786) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 122058139484228) (lf 4765294659) (lf 4765294659)) (lf 1630363545429098570) (lf 98966247473176)))) (node (node (node (node (lf 548875) (lf 125354526933016) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 828739306377019400) (lf 10805829789) (lf 10805829789)) (node (lf 6912925767) (lf 118760007041086) (lf 6912925767) (lf 6912925767)) (lf 131407344877774)) (node (node (lf 918820095555379332) (lf 837764095133827116) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15637815461) (lf 8560181037701221892104) (lf 15637815461) (lf 15637815461)) (lf 6375989323) (lf 3211535)) (node (node (lf 99516071190675) (lf 8634031088580233429044) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 8560181045397803286550) (lf 16040452263) (lf 16040452263)) (lf 122610110881943) (lf 3490135)) (node (node (lf 7969822190145161560200) (lf 125356808634426) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 7674737338654227218470) (lf 12416622745) (lf 12416622745)) (lf 8634112179769926238370) (lf 981879285827190828))) (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 8191029983444245594120) (lf 15235063971) (lf 15235063971)) (node (lf 7047012361) (lf 127557845188676) (lf 7047012361) (lf 7047012361)) (lf 1859763)) (node (node (lf 1695919) (lf 116559775957036) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 828753600296828940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510223439) (lf 3244315)) (node (node (lf 7822122132367603810436) (lf 12080382004) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959873587) (lf 7305676353091263610912) (lf 3959873587) (lf 3959873587)) (lf 14564376728) (lf 3457383)) (node (node (lf 981886983818403986) (lf 13691191372) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 434221) (lf 999917875941326890) (lf 434221) (lf 434221)) (lf 108203214782563847118798918) (lf 1053958868151468043))) (node (node (node (lf 73735) (lf 116558702215196) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 747672309497905160) (lf 15369347237) (lf 15369347237)) (node (lf 120410282221763) (lf 8781695128555888640080) (lf 120410282221763) (lf 120410282221763)) (lf 135805122822326)) (node (node (lf 14026940557) (lf 94566053838892) (lf 14026940557) (lf 14026940557)) (node (lf 26941055131685) (lf 972888579582279692) (lf 26941055131685) (lf 26941055131685)) (lf 6107586627) (lf 3178801)) (node (node (lf 118209782145171) (lf 112162400469046) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 972891879459389472) (lf 99517816152213) (lf 99517816152213)) (lf 6510338135) (lf 3424633)) (node (node (lf 86321998758028) (lf 14228062292) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819308721) (lf 999917876343980080) (lf 12819308721) (lf 12819308721)) (lf 9076870068535266164902) (lf 702645112806801432))) (node (node (node (lf 221195) (lf 8043591158634331406380) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 1071957875511640072) (lf 15503515811) (lf 15503515811)) (lf 44535388872717) (lf 3350935)) (node (node (lf 14161191059) (lf 7822257255745224917044) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 999917874464931860) (lf 3288719403) (lf 3288719403)) (lf 1531270608053633044) (lf 3457353)) (node (node (lf 119307280507029) (lf 12214796342) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841239) (lf 999917875538673700) (lf 105015642841239) (lf 105015642841239)) (lf 1585320401457250336) (lf 112159246352395)) (node (node (lf 14966595743) (lf 1035947769116541018) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 999907981276201030) (lf 5570617411) (lf 5570617411)) (lf 131407411962027) (lf 8633913979596758794264)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641602571436743295004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 972854494452875272) (lf 10805813393) (lf 10805813393)) (node (lf 127008023044291) (lf 8560181067388035842110) (lf 127008023044291) (lf 127008023044291)) (lf 131407076245678)) (node (node (lf 647179) (lf 837764096744439852) (lf 647179) (lf 647179)) (node (lf 12416589961) (lf 8560226073697495678984) (lf 12416589961) (lf 12416589961)) (lf 14027448523) (lf 3326223)) (node (node (lf 117110136283283) (lf 963869282746941492) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369121227842879504) (lf 1044953870872936470) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 135804653068487) (lf 3473755)) (node (node (lf 85232590957989897477251082) (lf 116561923440716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 8560226090190170095654) (lf 34638576050203) (lf 34638576050203)) (lf 1603338648727093284) (lf 981883683873701940))) (node (node (node (lf 1409392645) (lf 7822257242551085383708) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 828750301493461000) (lf 12013887651) (lf 12013887651)) (node (lf 7047094281) (lf 972891882009526342) (lf 7047094281) (lf 7047094281)) (lf 991351)) (node (node (lf 2214731789) (lf 8412679162496524402732) (lf 2214731789) (lf 2214731789)) (node (lf 129204227498147) (lf 101164465553420) (lf 129204227498147) (lf 129204227498147)) (lf 14027440332) (lf 3211553)) (node (node (lf 1237015) (lf 125356405981236) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 891813892027105312) (lf 12148170899) (lf 12148170899)) (lf 1558297154224275482) (lf 3457387)) (node (node (lf 18143888236557) (lf 981901273442500692) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341815) (lf 1044936280431722544) (lf 4228341815) (lf 4228341815)) (lf 131407277777063) (lf 1106016))) (node (node (node (lf 1122439) (lf 119857237147676) (lf 1122439) (lf 1122439)) (node (lf 99517413499013) (lf 8560036922513145774088) (lf 99517413499013) (lf 99517413499013)) (lf 129206509461699) (lf 25233924200)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (node (lf 3020251149) (lf 1044953870201847820) (lf 3020251149) (lf 3020251149)) (lf 14295916739) (lf 3391797)) (node (node (lf 7896026202252887867526) (lf 116560447045686) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101167217803412) (lf 972870989006585892) (lf 101167217803412) (lf 101167217803412)) (lf 6376087631) (lf 3539321)) (node (node (lf 2214846487) (lf 14362083414) (lf 2214846487) (lf 2214846487)) (node (lf 1564849) (lf 118760007991358) (lf 1564849) (lf 1564849)) (lf 7047274597) (lf 8043555118842196099096))) (node (node (node (lf 42334217707533) (lf 6863008545114027376684) (lf 42334217707533) (lf 42334217707533)) (node (lf 8486322024707295297670) (lf 972881982243979272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912724082829) (lf 3178761)) (node (node (lf 12013756563) (lf 8412553066105004310580) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 828753600967917590) (lf 3154468903) (lf 3154468903)) (lf 14497259730) (lf 3342667)) (node (node (lf 88520954912905) (lf 112162668904506) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 101166210383910) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7181475939) (lf 1105931)) (node (node (lf 12819095703) (lf 125352379449440) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 118761215950928) (lf 15235342531) (lf 15235342531)) (lf 130857656139946) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597573) (lf 8633850931400998748188) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 972858892499451912) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575395639430) (lf 936857579513495620) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 811091)) (node (node (lf 1302673) (lf 8633995055385167888428) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 8560289124092278980616) (lf 828759099600830600) (lf 828759099600830600)) (lf 13893198023) (lf 3211543)) (node (node (lf 99516071190661) (lf 981883681256456244) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702701) (lf 1044936278955327514) (lf 11879702701) (lf 11879702701)) (lf 9076798002144061571222) (lf 3408225)) (node (node (lf 102814874558611) (lf 119860458373196) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 7305703380186586021930) (lf 102816351084699) (lf 102816351084699)) (lf 127558718603428) (lf 12080021515))) (node (node (node (lf 4630814725) (lf 102265050841116) (lf 4630814725) (lf 4630814725)) (node (lf 10773132750418740527108) (lf 972865489569316872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829174317131) (lf 1071975471858434118) (lf 58829174317131) (lf 58829174317131)) (lf 974951)) (node (node (lf 3288473609) (lf 8412697176895033917484) (lf 3288473609) (lf 3288473609)) (node (lf 129205167055019) (lf 118759604977676) (lf 129205167055019) (lf 129205167055019)) (lf 14027423888) (lf 3162407)) (node (node (lf 84022336846697872777953286) (lf 1053941276905127988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 7305766425083811184672) (lf 12550824099) (lf 12550824099)) (lf 120410684874907) (lf 3482023)) (node (node (lf 2214830101) (lf 1026937269984690260) (lf 2214830101) (lf 2214830101)) (node (lf 12819325111) (lf 936845484885573680) (lf 12819325111) (lf 12819325111)) (lf 127008828350631) (lf 126452897874022))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 7674638242969750470664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1053955576194228418) (lf 210014640521278)) (node (node (lf 1543675923) (lf 6863008549512073887796) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 828753600833699860) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 3277119)) (node (node (lf 18143619768341) (lf 963870383869182006) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 999900283352629284) (lf 65424633159703) (lf 65424633159703)) (lf 122610177982670) (lf 3359103)) (node (node (lf 4228112411) (lf 14362280022) (lf 4228112411) (lf 4228112411)) (node (lf 1515681) (lf 108863999754308) (lf 1515681) (lf 1515681)) (lf 15638249700) (lf 774702706844860440))) (node (node (node (lf 95118293082253) (lf 8043600165833586163756) (lf 95118293082253) (lf 95118293082253)) (node (lf 15637733541) (lf 936823494653018120) (lf 15637733541) (lf 15637733541)) (lf 13758972044) (lf 3293449)) (node (node (lf 29139004497941) (lf 7822338320538517733428) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 891813891356016662) (lf 7449468967) (lf 7449468967)) (lf 1761367) (lf 3490125)) (node (node (lf 119309428007061) (lf 116560715481146) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653868811560468630) (lf 118759605190694) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772459235) (lf 1026904286984699928)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (node (lf 5704818755) (lf 122060287705182) (lf 5704818755) (lf 5704818755)) (lf 1957999) (lf 963853889584152600))))) (node (node (node (node (node (lf 286725) (lf 981868289704280088) (lf 286725) (lf 286725)) (node (lf 10625756950164884619280) (lf 15704457322) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 1071984267011932264) (lf 1630279) (lf 1630279)) (lf 13503516619794991923246)) (node (node (lf 112711552835717) (lf 7527109346167288709164) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637733513) (lf 7674737322161552801800) (lf 15637733513) (lf 15637733513)) (lf 6376005711) (lf 3293453)) (node (node (lf 83417800140907063963435012) (lf 8043735278220454035508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 1071939182068793366) (lf 12819226795) (lf 12819226795)) (lf 119311441748119) (lf 3473749)) (node (node (lf 7969822190145161576596) (lf 8634058113476532584506) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639129) (lf 936839987327434790) (lf 12416639129) (lf 12416639129)) (lf 15504007331) (lf 10470088732))) (node (node (node (lf 1597587) (lf 7896017197248293535772) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 7305586267904576503816) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 118761215098948) (lf 4765294601) (lf 4765294601)) (lf 2023635)) (node (node (lf 1695879) (lf 954857685445673004) (lf 1695879) (lf 1695879)) (node (lf 1044936280432214152) (lf 7305631306099873546252) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 16040845519) (lf 3424537)) (node (node (lf 117110136348821) (lf 981883682867068980) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450129) (lf 972867690203217952) (lf 1450129) (lf 1450129)) (lf 14564376788) (lf 3391845)) (node (node (lf 837756402579759250) (lf 1026932873280389196) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 483381) (lf 7674737340853250474026) (lf 483381) (lf 483381)) (lf 56631493189671) (lf 13691314252))) (node (node (node (lf 11074117765) (lf 112160655638556) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436579) (lf 7674584199774221926408) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 999917878491463760) (lf 113813212455107) (lf 113813212455107)) (lf 16577781975)) (node (node (lf 9731940489) (lf 1026915279752134700) (lf 9731940489) (lf 9731940489)) (node (lf 1053944578930204834) (lf 7674737324360576057356) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5704933395) (lf 3162411)) (node (node (lf 100615985504407) (lf 8633913996089433210934) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557072917) (lf 7674737335355692335136) (lf 3557072917) (lf 3557072917)) (lf 1826911) (lf 3252619)) (node (node (lf 720662262378037388) (lf 1026937271326900308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911309487) (lf 972891880533131312) (lf 105015911309487) (lf 105015911309487)) (lf 9076870068535266394278) (lf 6641530511643681980440))) (node (node (node (lf 10268844169) (lf 6862999537914772619308) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 118759604944904) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 44535388921925) (lf 3260675)) (node (node (lf 10134659219) (lf 819754094670823476) (lf 10134659219) (lf 10134659219)) (node (lf 95119165653132) (lf 7674737328758622568468) (lf 95119165653132) (lf 95119165653132)) (lf 46734814781461) (lf 3260743)) (node (node (lf 1261025489527668744) (lf 125356540198966) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015777091735) (lf 7674737337554715590692) (lf 105015777091735) (lf 105015777091735)) (lf 53332689952801) (lf 83571943604235)) (node (node (lf 10805829787) (lf 8486529214475047567450) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 127555697705028) (lf 5033730115) (lf 5033730115)) (lf 1630363545429098538) (lf 810731503863889944)))) (node (node (node (node (lf 286739) (lf 126454038577176) (lf 286739) (lf 286739)) (node (lf 10805829785) (lf 630578719186059272) (lf 10805829785) (lf 10805829785)) (node (lf 98531217821735768159698950) (lf 1044939574134472766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407344877742)) (node (node (lf 918828891648401540) (lf 8412553061706957799468) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416491657) (lf 7674755336560062316552) (lf 12416491657) (lf 12416491657)) (lf 7449731147) (lf 3244303)) (node (node (lf 117108257235091) (lf 116560312827956) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040583343) (lf 8781541974282720559126) (lf 16040583343) (lf 16040583343)) (lf 135804250415303) (lf 3359067)) (node (node (lf 1269787) (lf 1053944575440011322) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 972886382303821862) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 11543085063))) (node (node (node (lf 872488965) (lf 810733702887145500) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 8781325793804024987656) (lf 11476983971) (lf 11476983971)) (node (lf 7047094341) (lf 1044957166320730180) (lf 7047094341) (lf 7047094341)) (lf 1728691)) (node (node (lf 927837191354318982) (lf 954857687056285740) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 7453232280287582666764) (lf 102816082665643) (lf 102816082665643)) (lf 6510223437) (lf 3277083)) (node (node (lf 7822230220957885309074) (lf 98964100350004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 7305703374689027883040) (lf 12282405043) (lf 12282405043)) (lf 14564360344) (lf 3359083)) (node (node (lf 981886983952621714) (lf 8043744303011894837332) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 434205) (lf 936849889374634032) (lf 434205) (lf 434205)) (lf 108203214782563847118798886) (lf 14228185172))) (node (node (node (lf 188423) (lf 954848890963263516) (lf 188423) (lf 188423)) (node (lf 12148056197) (lf 7305658325498614562824) (lf 12148056197) (lf 12148056197)) (node (lf 129206375243971) (lf 1044957173837004894) (lf 129206375243971) (lf 129206375243971)) (lf 206716307161192)) (node (node (lf 10805715081) (lf 8634103141776224976940) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 972891878117212172) (lf 26941055131661) (lf 26941055131661)) (lf 6107586579) (lf 3211569)) (node (node (lf 118209782210711) (lf 954863183003811894) (lf 118209782210711) (lf 118209782210711)) (node (lf 101167217918116) (lf 999917875270238240) (lf 101167217918116) (lf 101167217918116)) (lf 6510338127) (lf 3449251)) (node (node (lf 87971467526284) (lf 8412697199984778100822) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819308705) (lf 1044953872617766960) (lf 12819308705) (lf 12819308705)) (lf 9076870067985174806694) (lf 6641602569237720039448))) (node (node (node (lf 352267) (lf 810742497369554988) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 855758700554993672) (lf 12282355879) (lf 12282355879)) (lf 1495239061920104516) (lf 3514795)) (node (node (lf 10403111059) (lf 7896044232040197341236) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 828750302432985110) (lf 3288719399) (lf 3288719399)) (lf 1531270608053633044) (lf 3162443)) (node (node (lf 88520954929289) (lf 7822338323837052616762) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642742935) (lf 828755801064947750) (lf 105015642742935) (lf 105015642742935)) (lf 193520556703776) (lf 117656804573195)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1044943977549987910) (lf 6644359235) (lf 6644359235)) (lf 131407411765419) (lf 102264782405656)))) (node (node (node (node (lf 1106053) (lf 6862963500321660567580) (lf 1106053) (lf 1106053)) (node (lf 10805780625) (lf 666607516205088776) (lf 10805780625) (lf 10805780625)) (node (lf 127008023109831) (lf 972891881472655422) (lf 127008023109831) (lf 127008023109831)) (lf 1076488969238724782)) (node (node (lf 385031) (lf 7822338316140471222316) (lf 385031) (lf 385031)) (node (lf 15637881009) (lf 8781587002582412951560) (lf 15637881009) (lf 15637881009)) (lf 14027448519) (lf 3195157)) (node (node (lf 86321931657349) (lf 8412679166894570913844) (lf 86321931657349) (lf 86321931657349)) (node (lf 1369121227842879504) (lf 7305631313796454940698) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 122609976533143) (lf 3490139)) (node (node (lf 87421711769747) (lf 954875279242330188) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276715) (lf 999917875672891430) (lf 105015911276715) (lf 105015911276715)) (lf 128108474425509) (lf 981883680853491723))) (node (node (node (lf 2483134469) (lf 7896044218846057807900) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 720650711733633032) (lf 15235113123) (lf 15235113123)) (node (lf 1477237857751449668) (lf 8560226107782356140102) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 8121147495)) (node (node (lf 3288473613) (lf 8634040091381441675308) (lf 3288473613) (lf 3288473613)) (node (lf 129205167038635) (lf 891813890684928012) (lf 129205167038635) (lf 129205167038635)) (lf 114912791199888) (lf 3244321)) (node (node (lf 30238247673875) (lf 1026919679140855860) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 118759605141536) (lf 12550856883) (lf 12550856883)) (lf 1558297154224209946) (lf 3506539)) (node (node (lf 2214830107) (lf 8412697198885266473044) (lf 2214830107) (lf 2214830107)) (node (lf 4228309039) (lf 1071957878195994672) (lf 4228309039) (lf 4228309039)) (lf 135805324288199) (lf 786443))) (node (node (node (lf 1237127) (lf 10469769244) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 7305676339897124077576) (lf 125906229502117) (lf 125906229502117)) (lf 129207314800843) (lf 7449862207)) (node (node (lf 14027071633) (lf 128654404042796) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 828744804740546580) (lf 26941055082509) (lf 26941055082509)) (lf 14295916691) (lf 3359031)) (node (node (lf 7896026205551489900678) (lf 954863184614424630) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 972874287541518372) (lf 1499191) (lf 1499191)) (lf 6376054863) (lf 3187075)) (node (node (lf 4228128799) (lf 117655798022230) (lf 4228128799) (lf 4228128799)) (node (lf 1564833) (lf 999903583229689918) (lf 1564833) (lf 1564833)) (lf 8121032807) (lf 8412490000317058220056))) (node (node (node (lf 80999653353768227677749252) (lf 7527091331768779194412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 8191210127429340741640) (lf 11879637157) (lf 11879637157)) (lf 13960323274) (lf 3211529)) (node (node (lf 14161240211) (lf 8633913994989921583156) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 7305658333195195957270) (lf 4228243499) (lf 4228243499)) (lf 118761551708308) (lf 3391821)) (node (node (lf 101715631349909) (lf 7896161328929044070458) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 891813892429758502) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6778806307) (lf 954846692946640920)) (node (node (lf 14966579351) (lf 126451891093600) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 999913478834339920) (lf 14161633475) (lf 14161633475)) (lf 130857655943338) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 94568469331996) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 5903633718300100444168) (lf 2885984291) (lf 2885984291)) (node (lf 1035945575865442438) (lf 118760543928388) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 811059)) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 1044936280432230564) (lf 8781695088973470040072) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 14966972619) (lf 3227927)) (node (node (lf 117108257235077) (lf 8412697181293080428596) (lf 117108257235077) (lf 117108257235077)) (node (lf 1450159) (lf 891797393312874522) (lf 1450159) (lf 1450159)) (lf 9076770979996205891734) (lf 3440993)) (node (node (lf 120407060603027) (lf 1053954470105055308) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155454634) (lf 972874287944171562) (lf 104466155454634) (lf 104466155454634)) (lf 15369781412) (lf 98965107179572))) (node (node (node (lf 9463472261) (lf 837755300651417628) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 8560009900915381501960) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 8560289158177139441734) (lf 58829979623499) (lf 58829979623499)) (lf 974935)) (node (node (lf 5435957257) (lf 8486484153190006341676) (lf 5435957257) (lf 5435957257)) (node (lf 129205167022243) (lf 999900281742016524) (lf 129205167022243) (lf 129205167022243)) (lf 1728595) (lf 3211559)) (node (node (lf 84023517438318590189256710) (lf 12080578612) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 891800691847757856) (lf 12550824083) (lf 12550824083)) (lf 122060489244874) (lf 3359091)) (node (node (lf 88521223397525) (lf 1053958868151566420) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 118759067516976) (lf 12819325103) (lf 12819325103)) (lf 135805726941383) (lf 15704342539))) (node (node (node (lf 1677795333) (lf 128653330300956) (lf 1677795333) (lf 1677795333)) (node (lf 1368103) (lf 972874285662470152) (lf 1368103) (lf 1368103)) (lf 1053962173398221003) (lf 3162371)) (node (node (lf 1812111379) (lf 7527091336166825705524) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 118759605043220) (lf 97318390243469) (lf 97318390243469)) (lf 14698569923) (lf 3309887)) (node (node (lf 13745439023113) (lf 8412697182392592056374) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 1044936279626416164) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1004422578034032798) (lf 3383707)) (node (node (lf 6375596059) (lf 1026940568519573594) (lf 6375596059) (lf 6375596059)) (node (lf 1450145) (lf 111063023042628) (lf 1450145) (lf 1450145)) (lf 1925227) (lf 7527082313574408159256))) (node (node (node (lf 112710479126669) (lf 819749696624312364) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 118756383162376) (lf 12416589991) (lf 12416589991)) (lf 13960323212) (lf 3178765)) (node (node (lf 46731190542357) (lf 8043699249423435006004) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 118759605059606) (lf 7449600047) (lf 7449600047)) (lf 52232641372183) (lf 3342673)) (node (node (lf 119307817394313) (lf 8043744288718243676218) (lf 119307817394313) (lf 119307817394313)) (node (lf 12416639157) (lf 999900283486847014) (lf 12416639157) (lf 12416639157)) (lf 15369789635) (lf 1035911486239457304)) (node (node (lf 53328528777241) (lf 128658162139236) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704884293) (lf 127557845844072) (lf 5704884293) (lf 5704884293)) (lf 7449960551) (lf 117657945423896))))) (node (node (node (node (node (lf 548871) (lf 10201333784) (lf 548871) (lf 548871)) (node (lf 10625756950164750401552) (lf 6051162634893771505672) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 6912794691) (lf 891817184522174526) (lf 6912794691) (lf 6912794691)) (lf 131407411994831)) (node (node (lf 112711552966797) (lf 7822257251347178405932) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589989) (lf 972886380290555912) (lf 12416589989) (lf 12416589989)) (lf 7449747535) (lf 3326221)) (node (node (lf 83418980732527781374738436) (lf 954862083492184116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 7674737329858134196246) (lf 16040452267) (lf 16040452267)) (lf 122610110881991) (lf 3490133)) (node (node (lf 7969822186296669536392) (lf 119859250413626) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639129) (lf 118758396428326) (lf 12416639129) (lf 12416639129)) (lf 15772442819) (lf 10469212171))) (node (node (node (lf 1597603) (lf 8412526031313100505116) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 7674521149379438624776) (lf 11476967587) (lf 11476967587)) (node (lf 7047094343) (lf 1044949469739221060) (lf 7047094343) (lf 7047094343)) (lf 2023603)) (node (node (lf 1433759) (lf 8412670155297269645356) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 972865489837752332) (lf 1400875) (lf 1400875)) (lf 8781650092566125297862) (lf 3490073)) (node (node (lf 117110136283269) (lf 1026919677798645812) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 828753601639006240) (lf 1466419) (lf 1466419)) (lf 119311374647448) (lf 3457381)) (node (node (lf 981871590655615122) (lf 126457528238156) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 483373) (lf 8560181056392919564330) (lf 483373) (lf 483373)) (lf 61029808136231) (lf 13690830859))) (node (node (node (lf 11074183301) (lf 8412670146501176623132) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 972867688592605192) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 1044953874765250640) (lf 120410416455883) (lf 120410416455883)) (lf 16577781943)) (node (node (lf 10805715085) (lf 1035922479141093420) (lf 10805715085) (lf 10805715085)) (node (lf 1053944579064422562) (lf 972886380558991372) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6107619411) (lf 3195179)) (node (node (lf 118208171548823) (lf 102266795671606) (lf 118208171548823) (lf 118208171548823)) (node (lf 1387137825643986964) (lf 972886381901168672) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 53332690034775) (lf 3375481)) (node (node (lf 87971467575444) (lf 126458065109076) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911309471) (lf 8560226095687728234544) (lf 105015911309471) (lf 105015911309471)) (lf 8781695141208057757862) (lf 8412417942723020161048))) (node (node (node (lf 684626317392527492) (lf 7527082324569524437036) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 999900281473581064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535388921869) (lf 3285391)) (node (node (lf 10403094675) (lf 100067638165556) (lf 10403094675) (lf 10403094675)) (node (lf 96768634421388) (lf 972886381095862292) (lf 96768634421388) (lf 96768634421388)) (lf 186922681647172) (lf 3293511)) (node (node (lf 88520954929301) (lf 1026920778652483638) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107859607) (lf 972886382169604132) (lf 101717107859607) (lf 101717107859607)) (lf 193520556818512) (lf 85770966892555)) (node (node (lf 10805829783) (lf 8634103167064992415834) (lf 10805829783) (lf 10805829783)) (node (lf 5570601027) (lf 936857586492899398) (lf 5570601027) (lf 5570601027)) (lf 1630361895557480490) (lf 7822257240352062128152)))) (node (node (node (node (lf 548883) (lf 128653061865496) (lf 548883) (lf 548883)) (node (lf 88521223381137) (lf 7305541231908302716936) (lf 88521223381137) (lf 88521223381137)) (node (lf 118211393151171) (lf 7453376422963449479230) (lf 118211393151171) (lf 118211393151171)) (lf 1076488969238724782)) (node (node (lf 918828892453732493) (lf 8633913990591875072044) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 15637880997) (lf 972891877848776712) (lf 15637880997) (lf 15637880997)) (lf 6375989319) (lf 3260687)) (node (node (lf 99516339626131) (lf 954862085102796852) (lf 99516339626131) (lf 99516339626131)) (node (lf 8781505959783715651750) (lf 972891878788300822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311441649815) (lf 3391835)) (node (node (lf 85231410240267290920763402) (lf 12483231802) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515673) (lf 8560181054193896308774) (lf 1515673) (lf 1515673)) (lf 1603338648727339076) (lf 11543830572))) (node (node (node (lf 1409359877) (lf 7896026204447548293148) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 7305604282303086018568) (lf 12013854883) (lf 12013854883)) (node (lf 5436383241) (lf 1071984262045827140) (lf 5436383241) (lf 5436383241)) (lf 135255098540210)) (node (node (lf 1187857) (lf 8043744281021662281772) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 972870987395973132) (lf 129204361732267) (lf 129204361732267)) (lf 6510223377) (lf 3326235)) (node (node (lf 7822230218758660702340) (lf 8486529193584326639668) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 972874287273082912) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 3391851)) (node (node (lf 1286173) (lf 963886874932985940) (lf 1286173) (lf 1286173)) (node (lf 368669) (lf 118759605272624) (lf 368669) (lf 368669)) (lf 128108608643271) (lf 117656804655190))) (node (node (node (lf 319495) (lf 8412679153700431380508) (lf 319495) (lf 319495)) (node (lf 15369412773) (lf 7674593206973476683784) (lf 15369412773) (lf 15369412773)) (node (lf 129207314784459) (lf 1071978771601277022) (lf 129207314784459) (lf 129207314784459)) (lf 206716307161192)) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (node (lf 3020251173) (lf 8560226075896518934540) (lf 3020251173) (lf 3020251173)) (lf 14430150867) (lf 3244337)) (node (node (lf 6715326495144419672198) (lf 8412670160794827784246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101167217918100) (lf 1044953871544025120) (lf 101167217918100) (lf 101167217918100)) (lf 6510338079) (lf 3473785)) (node (node (lf 1302559) (lf 119861129461846) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 8781695110963702595632) (lf 1564857) (lf 1564857)) (lf 1908841) (lf 6862963498122637312024))) (node (node (node (lf 614411) (lf 98967589650476) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 7305766411889671651336) (lf 15503581351) (lf 15503581351)) (lf 1495239061920104460) (lf 3547567)) (node (node (lf 12013723795) (lf 8043618184630142189620) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 7305631311597431685142) (lf 4228259887) (lf 4228259887)) (lf 186922681532436) (lf 3195211)) (node (node (lf 119307817394327) (lf 8043699252721969889338) (lf 119307817394327) (lf 119307817394327)) (node (lf 135802505322647) (lf 828759099599880230) (lf 135802505322647) (lf 135802505322647)) (lf 1859683) (lf 9060483083)) (node (node (lf 12819095707) (lf 14630715482) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 936859785516154954) (lf 13624729795) (lf 13624729795)) (lf 129207851638955) (lf 7822338305145354944536)))) (node (node (node (node (lf 1204357) (lf 7822194192156302082076) (lf 1204357) (lf 1204357)) (node (lf 725166411895472272) (lf 7305577260705321746440) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 963883583311200390) (lf 8560226103384309628990) (lf 963883583311200390) (lf 963883583311200390)) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 8043699245025388494892) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637815433) (lf 999917873659625480) (lf 15637815433) (lf 15637815433)) (lf 14966989007) (lf 3227925)) (node (node (lf 99516339658901) (lf 8634040095779488186420) (lf 99516339658901) (lf 99516339658901)) (node (lf 167129056133136) (lf 828753601236353050) (lf 167129056133136) (lf 167129056133136)) (lf 9076798002144061571270) (lf 3318163)) (node (node (lf 102815008792731) (lf 117661435084876) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 1044953871946678310) (lf 105015911276699) (lf 105015911276699)) (lf 15571132642) (lf 12080021511))) (node (node (node (lf 4630618117) (lf 8412553052910864777244) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 7305631303900850290696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857751449608) (lf 999917877820375110) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 8121147479)) (node (node (lf 5435957261) (lf 117659287601196) (lf 5435957261) (lf 5435957261)) (node (lf 102816082649251) (lf 909828289194442764) (lf 102816082649251) (lf 102816082649251)) (lf 114912791199888) (lf 3277089)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 999900283084193824) (lf 12282388643) (lf 12282388643)) (lf 1558295504352788506) (lf 3285391)) (node (node (lf 15944730714125) (lf 8634058127770183745620) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309023) (lf 7305766433879904206896) (lf 4228309023) (lf 4228309023)) (lf 128108608413863) (lf 15301640199))) (node (node (node (lf 1368199) (lf 8634103132980131954716) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 792708305771692040) (lf 125905692565637) (lf 125905692565637)) (lf 129207314768067) (lf 210014640652382)) (node (node (lf 14027202705) (lf 1053936878858616876) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 828750302298767380) (lf 97318390292645) (lf 97318390292645)) (lf 14698602707) (lf 3522871)) (node (node (lf 7896026205551422750854) (lf 963870382258569270) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 936849888569327652) (lf 30239992635415) (lf 30239992635415)) (lf 122610245099727) (lf 3219847)) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (node (lf 12416589985) (lf 1044939579503476798) (lf 12416589985) (lf 12416589985)) (lf 8121032805) (lf 8633850929201975492632))) (node (node (node (lf 81000833945388945089052676) (lf 7822239236948668891180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 8560145008904202862600) (lf 12416508069) (lf 12416508069)) (lf 114362968260748) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 102266661453876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 7305703369191469744150) (lf 7449468971) (lf 7449468971)) (lf 14295908500) (lf 3440973)) (node (node (lf 119307817394325) (lf 8043735281518988918842) (lf 119307817394325) (lf 119307817394325)) (node (lf 9076626847213796245654) (lf 909828290939273254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7181492323) (lf 963853892201398296)) (node (node (lf 14966841503) (lf 15704342624) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1044949475108126800) (lf 15235375299) (lf 15235375299)) (lf 129207784521898) (lf 954846691940007960)))) (node (node (node (node (lf 1335431) (lf 774704905868115996) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 6124994647185017716744) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 999907975236206660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 679987)) (node (node (lf 1695889) (lf 918828890037256236) (lf 1695889) (lf 1695889)) (node (lf 1044931881714614408) (lf 7305586270103599759372) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 16040714443) (lf 3277079)) (node (node (lf 117110136316053) (lf 8486484157588052852788) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450157) (lf 7674737332057157451802) (lf 1450157) (lf 1450157)) (lf 9076798002144061472918) (lf 3490145)) (node (node (lf 120409073885339) (lf 13690994764) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454618) (lf 118759605223466) (lf 104466155454618) (lf 104466155454618)) (lf 15571132580) (lf 12483354682))) (node (node (node (lf 10000343173) (lf 7896125283639350624284) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 6272631650169745866760) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 8781695123058330501190) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 974903)) (node (node (lf 3288604689) (lf 8634058105779951190060) (lf 3288604689) (lf 3288604689)) (node (lf 837765199746654370) (lf 1044936278015803404) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839167571) (lf 3227943)) (node (node (lf 84023517546408279781031942) (lf 7527109351664846848054) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 936836688792551456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122060489244826) (lf 3391859)) (node (node (lf 88521223397517) (lf 14227865684) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 7674737344151785357360) (lf 12819325087) (lf 12819325087)) (lf 131407143297191) (lf 1106040))) (node (node (node (lf 9739988966106397196292) (lf 1053928082765594652) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 101164197117960) (lf 56628540203047) (lf 56628540203047)) (lf 1053962173263995074) (lf 3195139)) (node (node (lf 1812127763) (lf 7822239241346715402292) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 1044936278552674324) (lf 792728653582860428) (lf 792728653582860428)) (lf 14698569875) (lf 3350935)) (node (node (lf 18143619768329) (lf 119858981978166) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 1071957877390688292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610177982622) (lf 3408255)) (node (node (lf 4228112407) (lf 1053962166686449754) (lf 4228112407) (lf 4228112407)) (node (lf 104465954111648) (lf 114361557975108) (lf 104465954111648) (lf 104465954111648)) (lf 61030076801099) (lf 7822230218754297856024))) (node (node (node (lf 112711552868493) (lf 8412535047308448284716) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637129) (lf 999873890375729160) (lf 11879637129) (lf 11879637129)) (lf 1695823) (lf 3195149)) (node (node (lf 46732801155093) (lf 918833286473154612) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 1044936278686892054) (lf 11879702699) (lf 11879702699)) (lf 12618104422856248672326) (lf 3375445)) (node (node (lf 119309428072601) (lf 8412679170193105797178) (lf 119309428072601) (lf 119309428072601)) (node (lf 12416639157) (lf 1044936279760633894) (lf 12416639157) (lf 12416639157)) (lf 15369789603) (lf 10201653272)) (node (node (lf 53328528744465) (lf 1053967665184194660) (lf 53328528744465) (lf 53328528744465)) (node (lf 6778626117) (lf 130856380727406) (lf 6778626117) (lf 6778626117)) (lf 61030076833839) (lf 963853891194765336))))) (node (node (node (node (node (lf 286731) (lf 8634103130781108699160) (lf 286731) (lf 286731)) (node (lf 88521357631641) (lf 6272523563778688778248) (lf 88521357631641) (lf 88521357631641)) (node (lf 6912860231) (lf 936853181466968126) (lf 6912860231) (lf 6912860231)) (lf 131407411994799)) (node (node (lf 774704907479523460) (lf 8043618180232095678508) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879620745) (lf 8191246156226359771144) (lf 11879620745) (lf 11879620745)) (lf 5302214727) (lf 3162383)) (node (node (lf 86321931657363) (lf 8412670159695316156468) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 972886381230080022) (lf 12819226791) (lf 12819226791)) (lf 135804653084887) (lf 3359063)) (node (node (lf 7969822190145161576584) (lf 12483035194) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515701) (lf 1044926379994939430) (lf 1515701) (lf 1515701)) (lf 15772442787) (lf 837764092583575559))) (node (node (node (lf 873787397950718084) (lf 8633886960198017777692) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 972859992011096072) (lf 12013838499) (lf 12013838499)) (node (lf 5436399625) (lf 122060286967876) (lf 5436399625) (lf 5436399625)) (lf 1859795)) (node (node (lf 1695903) (lf 8634031084182186917932) (lf 1695903) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 972867688861040652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1712209) (lf 3195163)) (node (node (lf 6641530511650192507012) (lf 1053941275965521972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 7305658338692754096160) (lf 3691421747) (lf 3691421747)) (lf 119311374647448) (lf 3506533)) (node (node (lf 981886983952629915) (lf 128656551526476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 483357) (lf 8560226092389193351210) (lf 483357) (lf 483357)) (lf 65427854647335) (lf 1053958868151468039))) (node (node (node (lf 1105927) (lf 8634031075386093895708) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 828753600028393480) (lf 11611185285) (lf 11611185285)) (node (lf 129206509478091) (lf 8560289163674697580624) (lf 129206509478091) (lf 129206509478091)) (lf 16577650871)) (node (node (lf 11879456909) (lf 11543511084) (lf 11879456909) (lf 11879456909)) (node (lf 1417261) (lf 8560181039900245147660) (lf 1417261) (lf 1417261)) (lf 5839151123) (lf 3244331)) (node (node (lf 118209782161559) (lf 918834385984782390) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 8560181050895361425440) (lf 101716973740181) (lf 101716973740181)) (lf 6510338139) (lf 3408249)) (node (node (lf 87971467575436) (lf 128657088397396) (lf 87971467575436) (lf 87971467575436)) (node (lf 860289795624386718) (lf 8781587024572645507120) (lf 860289795624386718) (lf 860289795624386718)) (lf 9076843046387410583718) (lf 85772107743256))) (node (node (node (lf 106507) (lf 7822230229749414133804) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 1044936277747367944) (lf 12282290339) (lf 12282290339)) (lf 42336231399437) (lf 3318163)) (node (node (lf 12013707411) (lf 7527109350565335220276) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 972891878654083092) (lf 1433647) (lf 1433647)) (lf 186922681647124) (lf 3342663)) (node (node (lf 84122774184073) (lf 128655075131446) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 972891879727824932) (lf 105015642841255) (lf 105015642841255)) (lf 193520556818464) (lf 100064618266635)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 118760544862278) (lf 5033746499) (lf 5033746499)) (lf 131407411962059) (lf 8412553050711841521688)))) (node (node (node (node (lf 548899) (lf 10201530392) (lf 548899) (lf 548899)) (node (lf 10805813401) (lf 7674476113383164837896) (lf 10805813401) (lf 10805813401)) (node (lf 127007486173379) (lf 7674737351848366751806) (lf 127007486173379) (lf 127007486173379)) (lf 131407344681134)) (node (node (lf 385041) (lf 102266124582956) (lf 385041) (lf 385041)) (node (lf 15637717129) (lf 8191291192222633558024) (lf 15637717129) (lf 15637717129)) (lf 7449862223) (lf 3293455)) (node (node (lf 117108525670547) (lf 8043744285419708792884) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 999917874599149590) (lf 1450033) (lf 1450033)) (lf 135804250415255) (lf 3440987)) (node (node (lf 85232590831888008332066826) (lf 8486457149184428113996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 972891879862042662) (lf 1531963) (lf 1531963)) (lf 1603338648727339044) (lf 11543085067))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 7674539163777948139528) (lf 15235080355) (lf 15235080355)) (node (lf 7046995977) (lf 8560199086184591867974) (lf 7046995977) (lf 7046995977)) (lf 2023543)) (node (node (lf 1140957193) (lf 963864884700430380) (lf 1140957193) (lf 1140957193)) (node (lf 102815948431523) (lf 972874285930905612) (lf 102815948431523) (lf 102815948431523)) (lf 12396644407632502292496) (lf 3178785)) (node (node (lf 7822230220957885309060) (lf 8634103146174271488052) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 101165807730720) (lf 12148170915) (lf 12148170915)) (lf 1558297154224275530) (lf 3441003)) (node (node (lf 18143888236565) (lf 117661971955796) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 999900284157935664) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 126452897726560))) (node (node (node (lf 581639) (lf 8634040082585348653084) (lf 581639) (lf 581639)) (node (lf 15369281669) (lf 972868788104249352) (lf 15369281669) (lf 15369281669)) (node (lf 120410416439491) (lf 1071984269159415912) (lf 120410416439491) (lf 120410416439491)) (lf 25233924214)) (node (node (lf 14026940553) (lf 1026915281094344748) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 999917873928060940) (lf 24741897609229) (lf 24741897609229)) (lf 14698586323) (lf 3309873)) (node (node (lf 7895918115861830975622) (lf 8634031089679745056822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 99517749035156) (lf 828753601907441700) (lf 99517749035156) (lf 99517749035156)) (lf 6376087639) (lf 3506553)) (node (node (lf 2214846491) (lf 981902374564741206) (lf 2214846491) (lf 2214846491)) (node (lf 12819243169) (lf 936853188446388286) (lf 12819243169) (lf 12819243169)) (lf 66527500755045) (lf 7822194189957278826520))) (node (node (node (lf 1155085) (lf 810742498980167724) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 7674701293364533772296) (lf 15503646887) (lf 15503646887)) (lf 1495239061920055308) (lf 3383707)) (node (node (lf 14161207443) (lf 837768493180338228) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 972867689532129302) (lf 7449485359) (lf 7449485359)) (lf 119311307530389) (lf 3260747)) (node (node (lf 119307280507017) (lf 8633995063081749282874) (lf 119307280507017) (lf 119307280507017)) (node (lf 7010591510958326464662) (lf 855785095410728998) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6913040483) (lf 126452897726475)) (node (node (lf 14966579355) (lf 15301640288) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1044946176573243466) (lf 14161600707) (lf 14161600707)) (lf 130857656139978) (lf 112160387203096)))) (node (node (node (node (lf 1335429) (lf 8412490002516081475612) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 7674512142180183867400) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 1044953873557291070) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931)) (node (node (lf 1187975) (lf 918828888426643500) (lf 1187975) (lf 1187975)) (node (lf 15637880969) (lf 1044953869933412360) (lf 15637880969) (lf 15637880969)) (lf 16040730831) (lf 3162391)) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 118759605092378) (lf 11879702701) (lf 11879702701)) (lf 8191327264458147414166) (lf 3375457)) (node (node (lf 120407194837147) (lf 8634058123372137234508) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 8781695105466144456742) (lf 105015911211163) (lf 105015911211163)) (lf 127558718603428) (lf 12080701492))) (node (node (node (lf 4630683653) (lf 8633913981795782049820) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 7674566185375712411656) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1044953874094161990) (lf 1663051) (lf 1663051)) (lf 8121147447)) (node (node (lf 2214731785) (lf 981879283209945132) (lf 2214731785) (lf 2214731785)) (node (lf 129204361715875) (lf 936849886958714892) (lf 129204361715875) (lf 129204361715875)) (lf 14027440272) (lf 3195173)) (node (node (lf 47832447000599) (lf 128654940913716) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 1044936279357980704) (lf 12282388627) (lf 12282388627)) (lf 122610245001371) (lf 3342703)) (node (node (lf 18143888187405) (lf 119860995244116) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 891809487940780080) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407143526599) (lf 15301640203))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 7305703361494888349704) (lf 125906229436549) (lf 125906229436549)) (lf 981897982156300482) (lf 210014640652350)) (node (node (lf 7674638256168252833928) (lf 11543707692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 7305631310497920057364) (lf 97318390292621) (lf 97318390292621)) (lf 14430134467) (lf 3244351)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 118759605174308) (lf 34638307581975) (lf 34638307581975)) (lf 122610245099679) (lf 3416479)) (node (node (lf 2080595991) (lf 128657222615126) (lf 2080595991) (lf 2080595991)) (node (lf 1515697) (lf 1071961177267748926) (lf 1515697) (lf 1515697)) (lf 15638257893) (lf 94568200896536))) (node (node (node (lf 81000834017446539126980612) (lf 7896026213243641315372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 891787497708224520) (lf 11208532105) (lf 11208532105)) (lf 114362968260748) (lf 3260681)) (node (node (lf 1220629) (lf 837768494790950964) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 972874286601994262) (lf 4228243495) (lf 4228243495)) (lf 14497259668) (lf 3457357)) (node (node (lf 119307280490633) (lf 8634031091878768312378) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651826838) (lf 936849888703545382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504023779) (lf 83571944194072)) (node (node (lf 8191210140627843104918) (lf 983136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1017928978064261315) (lf 1071971072872398928) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 1071985919098699946) (lf 8043744270026546003992)))) (node (node (node (node (lf 1597575) (lf 6862999529118679597084) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 7010438362724686807048) (lf 3422871587) (lf 3422871587)) (node (lf 5436399685) (lf 1044943972181000260) (lf 5436399685) (lf 5436399685)) (lf 1666396739890462770)) (node (node (lf 1302663) (lf 7896161321232462676012) (lf 1302663) (lf 1302663)) (node (lf 1044936279761125512) (lf 972859992279531532) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 14966972615) (lf 3293463)) (node (node (lf 99516339626117) (lf 8634058110177997701172) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 999917874867585050) (lf 11879686289) (lf 11879686289)) (lf 9076798001593970114710) (lf 3514795)) (node (node (lf 120409073901723) (lf 8486529206778466173004) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155389082) (lf 1044936280029069354) (lf 104466155389082) (lf 104466155389082)) (lf 1892455) (lf 12482723851))) (node (node (node (lf 11074084997) (lf 918820092333621276) (lf 11074084997) (lf 11074084997)) (node (lf 15369281699) (lf 738665110243147784) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 8191291228506517274698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798647)) (node (node (lf 5436088337) (lf 119858310889516) (lf 5436088337) (lf 5436088337)) (node (lf 1053937981860438178) (lf 936825693676273676) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6107603027) (lf 3260711)) (node (node (lf 100615582834835) (lf 7822257256844736544822) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 1044923081460056096) (lf 1482805) (lf 1482805)) (lf 122060489179290) (lf 3424627)) (node (node (lf 86322065875085) (lf 8634103163766457532500) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 972886382974910512) (lf 12819292335) (lf 12819292335)) (lf 135805189808295) (lf 983051))) (node (node (node (lf 9731907717) (lf 10469965852) (lf 9731907717) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 891813890416492552) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1053962173398212802) (lf 3219847)) (node (node (lf 3422740499) (lf 7896026217641687826484) (lf 3422740499) (lf 3422740499)) (node (lf 96768634470564) (lf 891794094777991188) (lf 96768634470564) (lf 96768634470564)) (lf 8043744303020015894674) (lf 3211591)) (node (node (lf 18143619751945) (lf 12214599734) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 936838887815807012) (lf 101717107957927) (lf 101717107957927)) (lf 122610177917086) (lf 3441023)) (node (node (lf 6375596055) (lf 14630518874) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 14497022020) (lf 1597507) (lf 1597507)) (lf 61030076604459) (lf 8412526029114077249560))) (node (node (node (lf 95118293049477) (lf 8633895976193365557292) (lf 95118293049477) (lf 95118293049477)) (node (lf 15637815463) (lf 1044909887320522760) (lf 15637815463) (lf 15637815463)) (lf 5436465227) (lf 3244301)) (node (node (lf 46732801187861) (lf 112162266251316) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 891795194289618966) (lf 16040468655) (lf 16040468655)) (lf 12618104422856248672278) (lf 3391829)) (node (node (lf 6789122479188201341064) (lf 8634040099078023069754) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107974297) (lf 1071957877524906022) (lf 101717107974297) (lf 101717107974297)) (lf 15772475619) (lf 83571944390680)) (node (node (lf 10625473221738958618640) (lf 15301804132) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 6778691653) (lf 1044957171689521246) (lf 6778691653) (lf 6778691653)) (lf 7449960527) (lf 981868288093667352))))))
set_option maxRecDepth 524288 in
private def p23986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x642132c04d04c9098e0268262827b012c09e413b809604ea09cc04b027110f6036843c80eb019c03a444180da110238fc74b0e7d1a8e3a586a28de71d5c37946618e86198234ac7430d291a1e3a986868cb71d4c32d46eb8ea61baa38ec71f0e391c4e38f87128e131c7c38447058e3e1c1237cc71f0df11cc639c87308e531ce439446f78e721bda374c7390dd11c9639c87248cc71d6c331472b8eb61caa36ec6dd0e6d1ad639a86b48cbb1d5432e46b78eaa1ada30fc7410c3d198e39d861e8023198c00846618cc2004232ec65d0021196e32d80109a6b02dc0248d349ac30e440ec82f3076d339e0268ce68d73037402586b89aaf073c6ab4c9b808a326a635c05718d5357e0678c6c9abb034c6394c6380aa318a138c05504e1105e02b8416829b014c0a6415380a6054a0aac05302a905460298150829f014c0a7441980ae106220dc0570835105602b841499070fb46414c5180aa31426adc30b1a45356635981fe9a6b34d402e4cf383ca014c0b28cf29aaf01a406d81af031935562c280269a2b14342784cff81723452362ccff0d89354e0ab8c5f8076014462f441d80ae10726a8c0d3096d1c562af856109aa150236dc7150db5353e2a488ac8de31b74378468d80ce02cc169803300e5184e182861284c30134130406580a2019204ac68d0129353606a8d4b892602aa6a4c0d51a8f12540554d45863602aa6a1c38506e11a2604a86ed0d11339e1788ce68dbf1b7c376c7550dd90346068821499f7025467d813a9a830dac1e34d3f83b201a469f400386ae000a69fc0dd06ae346a69ec02b00ed19d633a86c699db33b404a46918d220252681c04902ba04ea343c687012933a667482608e7b1d5c39e861e99e30124017805c8d83057405b82eb0005002e0248ce28007012468187150d82097c005800319e1340e02486790d3e340a36cc7350db133d604a8cf50405197e00880950cbe197269dc05303e614240a74d39844a0b82373c6dd0dcd343668680949a6f1a2404a4d359a3a07fa699c6750cfd1bee26285450a610a9e03582a68d0b1bec36e86849a27031c16d8d129a63083c0e246698cd21bea697c51f02da145266cc4bf19b119ae33587049a5b12e42b34d2b8c621932694c2db03951c363ab870c8e931d2c3a4468f8d1e025237fc7570dfd349e31d85490cb134960f683c699f3031467c47598eb61d646674d23892e02aa690c4a30abd342e0618d0a99c302646704d1f80a607c41b1814c8d871d4c36146bd8e861af268ec6b30ceb1d0c33a4d15809a345268dc04b012a33ec09e4d19814e0f1a68bc6c519fe0c4a68ac02d00b919f63aa867c9a27010c0434d0580d6013410e8d0505521aec688c7550d89343e0e781b1012a01d4686c6870ea619ea685c03b010d34263738669812a19a4348468b8d160252370c7430dc1341e36087150dc9341610e8260991700f46454d0380ba000409c4d0180e60c4433e8cff8eaa1b2a67ec49101551b3e36780948d371d0c34d4cfb8d361d0c34546cf8d1a1a7409c46678cce1b3a67cc1c119c11a5e3a9869699ef012c01780b702ba338e02e809519c619c2355c7350d551ae60eb81388d4f1d4c35c4665844a0b1232fc7550d1100160c786a70d56197c33286890dde0254002843c99db33b43474cf599c61aba679c0e3029933c609c805d19df1a5c3a986708d271d543494ced84be33ae33386c08ebb1d74396c7570e5933a636080950cce1a3a673c21d04bd339607581aa8d930c4404a86c919c71d4c3434ce18082021a66fc09919bb026c1e34c5f8186019236ac24d192d19b63188c5e845f19b436a422d845a08bc3164cdb874e205a66cc4e719af1c14327866b8cd61d3a337c66f0eb133560fd856699a7051c1ba4cd180f611ea667c6310cb11b463ab86d08cdf19bc3a2864e999b0cac1a64ccb8c62193a664c229004d331e38084e6998b18f432c46d38eb61b4a661c6ff0eae1c62660c20d197f045c0e24cbd899a148408b84f2987310441fb4409881230e265dc13706b91cfe39f861e8e031d2c38046a58cd61a9237ec6fd0e171d6c3854cb98c3e1c3c3a5873e996f13f437e87078eb61c1a65ac39d073e0ce415f4cb38042008c2c44cb184660c1415f4caf842201ec0e34cad8c8232ae09b84fe99530c0c15e4ca786020afa652c44d08e5328e2b284b98e921d2c38d44b18962027425c4bbb897a1392560cac105a62eea650c227044a0e8264fc39d0742089464ec303057d326e1a480e7024d31be1f68c6e993312641f6845e992f0e1c1a54c9581c6049a649c5ad0c59324654684251509323e35c87530d91323604e80a70429322e02880cb02e2019234ec7350d393226196834a990f07a42af4c858146009a114c227045218b228bc6430a2e015c24c84169907015c24c8414990305f42954c7f894602aa63ec6210c4e146263dc0cb03ca05ac10a4c79819601440bd806498ef05d42954c7581c604a2639c495096d31c617f861098df126422b451d8a3a188c28b455d892a12dc04c855e8ab31574053855898db124c25b4c6b89261052121c2570486009a634c22b0579319e3a387238eae1c8a632c43b0a69318e2de8c5098c303a407981c498bf193462ec6570e8a316e3ad875898b318d43274c5781e6069262ac6370c9d314e26884d3004d3146115830104e1) (q (ReplayFast.packedGroup 6 0x12b42128427083e1ef432887470e8a1d3c37f8c5b0e3a1e743d58bbb09da13942b380f70c2e13040fc8a3f143a056453ec38d0ef928763b8805500a601440238a1d0cb219540e982f70b4a34242054a3f80a60144531817f0a551e76742838d1d0e109425587a3083e109c25484ad00a21df453d8a3f0f3a14a251fc05300a228823cec4cd0f7a19443a7871d19aa1e0c352874518b61dc425380a30142027c02a80511646058c0e88a4909ea048c3cb83a30f3a28fc23d83cd037e021465a8dc90abe29f251fc5d905260a342cf8a55147e086473e4e87884a107c213805114fd3a16213841f00a22972591c1590acd284e5778a5e8cbf015c32f8427085a2b7a32fc05700a2285420f8a12826b04d4099865e95df109c2168bd895d703f42764ad595de29140ae8b2295a72b540ae815f15a52b5656a815b15d53a0e21d846c84a7094c6eccdd9069529462118a509d03015c02a85770b8d39fe0518097096d39f617587529cf70ccc1ce4e7983d639de286816f029d39d6278812c9ce7321420b4e718942105a6a0c3071a8104f60eb80dd027939be02581df0d1d39b606281bd010d39ae26b8e6987ea18b20b2c165029d099617882648fe311146c747df808a166a3e2c7df0fe21f1407e88448fe303e407f87f08fbf1f7c41280fb120d399e3a387230b193996319864a9cc71334730c6470c59186e30d83449cbf0ffc72ec5710b19396e1bf8ccc9cb30ff42ea858c9caf0ffc6ea4e55889a11e2729c44708ed1cae2a3852e8e4315c4390872b0bc1394604282e09c9f291c726cb7108462dca725cb6b16ea177c5bf4e49848a0b72723c24506a1391607d8dec9c8703dc2734e418e0a139232bc5f90cad38fe2b8858e9c7b18a41a74cbb897e139a320c641197538ee21d85e48ea3133c2a0422f8c6e0d74327822f0ea138e6382874f18a938de2a385308e3f1c7c3af4231846208cc31646df8c5a08cc1d04441890e0f9c20586df0881196e02682190cb538d624583e70b4a102a719c06d09121a1a718c38902320d42717c0c705ae022a716c1ed072e068a715c6390cad38a60f380aa9c4f07a40554e2597be10b45f84e238942106a710c2fd05aa387e11282bc9c3b1d643a24e1b897e14c270ccc670c99144626b851107e218b270ac0531c29385e26a8dba9c2b015c28e4e138a5a10f2708c0450259383e69980729c1b0a345484e0b860602aa704c5f1193103c607881aa99f7012c67d46758cea0a9a703c2cb1c0b08741534e038b0219143164e01813a026c3074dff864201f417046c585d20c4436282a69bfb07ac07581549bf7127c20d4ddd893237726fcc397195137de2f183af054a0e6a6fac0c7011537ce1dc8333073515462a885ff0ca937c604281ca9bdf316c32a4ded897a139a6f4c4bd1bd137ae2a48d270ace1c743b04de99a4e139c380875e9bcf09141a54de3822a378a6f2c11d1bc70e241a64de189aa14f2097c0e5034504ae09780150255377e26784f09bbb0fb420b4ddb88e212c26ecc6290b35375e2a385669bab1bfc391858d0c3213926e9c4cf09e937263188579089a14ec6e485ee9ba3191c28f4dcf8c8e0dca6e6c5490acd372e12683509b9317e42a186549b8f191c0a383729b8b0acc1d04dc38af217ba6e0c44d0a7536fe37f85491b7b1c642b24dbb833a14f26dcc5470a65331e51484bf198e1c3a6dbc7470c9d36d609084f49b6715f42bd80269b63129c2b24daf894e15aa6d6c4cf0a7536ae3a48c549b530acc2f84da78af2165a6d2c2b30735368e196839a9b43089415f4d9f870e32226cec06d00d629ca397c7490e5d366e37d8d998e1e34963a4864e94e715c42f24a29897e14d2372c303072e3492003c04d0dca1b84675868b000e0982358c0c5015507fe0ff86b100e5287e5398a1f03c228a2539c1dd03be29ca6a3c1e901a6351a6cbc6970cf536560db80729b2715fc2f74d91807602226c7c5551b1b135429d4d8b83d603ac0d14d898a0614ea09cc1dd06ae04e26c3c14d02aa14240c44ced81ca078c0dd81a281e7068c0d380f30a750766034804d05ee07646764d55810a071a2ddc5871aa916de01180e701d210742db85bb0c5936162868d669b0716243164d8187e20fbc3164d7f8926105a6bec4cd09e1358638f870f0a5d1b6636c8d609af715141004d7986560d2a6bbc4830d0d35d602981f1015535ce0f9814c9ae315e42ca4d6f815e00ac02e4d6d877a02aa63fc1f518fd35ae094812f01ce0d2a6b4c0e302a9356e0f880531ab5359e0a780230829359610080750d6319f43584d638946345a1b6c36d06d218b263fc30b18fd35362bc85f49a3b34741004d3f88d201d2008c13b0d3a004269ec4930965345e18586109a1f043411e80269a0b00fc0324d0383e23406071814c85530ba468b82a899ef0084076834d04b133be0ed86868d73017467786b899d30bac3adc0b300660b4c3aa475781a612ca1bbc14f0c8e0dc21b7c36f0c4a0dda002c06d00091d560338d008ea70134674474b8162343a3a1c03d00c91d060e88cf68a2f145c28c431585da0c5239fc2f71a7d1cee02b8d4c8e73074468146c183a21b0239bc0671a791cd61788d0480bb012402e418d80d2063212fc04d04bd01de0338076855301ac154418f80d2063a039c06700e510fe036843e8817013c205419180d2) (ReplayFast.packedGroup 6 0x87c0008179013e025c1e58a1f042a07040dd81ad07aa015c02a8c810a5213bc28f8625073a0a34351848d0d961cfc2d38135083e293239fca0f083e282a365ca55083e29622d3c067008e0bac05985a70d911a8e02b805500a2292c52b8a0d19d22902260c05300a2288420f8a2482eb10940ba421f80a2087a06fce7f098210bc21680df000202442a1805700a62f945718c3302f20a34295852909de016c28f859b0c861762335c3570d8119a60ae865d9a3a0172274c2d300ed130606f80010122015c5ec8adf1cfe015c60c8483017605e40298aff0a5213e426085690ac605743bb44c180ae01545c0805315fe027c04b8215079606ec39f44058aee16521a3c74d0ca1037e06f84270846014c260834702ba39fc58043479cfe0f6459e40df884e028c04b8057143a0004211842701be05e456b40df8846109c0518097096e2b8421184270852028c04b8091000213a427d84b7184a150c3ba805b080a015c02986430a3e13bc1a380df0efd13a6051809700a612dc580434782f2006c009812d0a4e1dcc1a3805b0c8613a425d862c880b1764146859a86ab014c02881d503be286a12fc669095d05ce10c825e81bf19ac328405b80ae014c31386210a3d000604885431c2a015402980510ef239fc32e87ad0002016c24686cb14b62a345138a4f01820bac27d876b051a39bc5228ceb0432097c1ab8a7107961a8a02dc05700a22a12000c65d0002015c110835500a630c45df8b0709060bac1468b6502e62d142b1876d0e81000632e85431c2a0154029848d0d7610a42138b8f161a2f0c14681df09f602e40008b670ed6055c02d82191cfa101406f4001891a011c0ef84fb0ed602e4175868719f619c4000805c8f5b015c3d68ae5084e2b9a3d6c05114311de6051809707ae12dc32ec0570cba2f9c3b2c42717e11b2e35d86ca8e37306c2178c368dc3108c2148c288d47150c70a805300a228e45468a270ac613ec3d6430f861e0a4c36586bb0d451b2e02b805119222a5a35dc4270852311235cc21d0ea51ade01586b88d47015c1108293177d197e70e8d2a8cbb014453145c98d6e1b2a2d3c0a100a2007416382bd0b4e28141648a068b4f0b2c1698a3c8b43067473d45699676109c59e440794c20fae20f8a5c87d3192c6f7874486b3015c57784c0812302443d84173813e025c02b8173042a06b40e08ce915890d5602b8055171508866188431186d087e32f8a1682c7088410f8662801b169417c868b0dc2102c00683eb07d2346c1ac83550c96198c3a240918146025c02883c90b92024425b8a16812317241e480a3012e015c0288091096e2a0a048c3c90b9202440b180a3012e014425b8a4314f210847064175884229e20b1c0a3012e01442e483c9096e2982048c5c9079201540288237012215a438d87490d46058c0ba85cd08420a7c09a84070b421dfc3bd85d50c9e1de43178e8082eb17241e480910ad21c6c35181630e9201442d386510efe05e40ba45a78b920f24051809700a212dc546417582ea28c2203c17902e628e21f0c5770b2d04d602a80511491038631386210a35024605180970b9212dc1e48051151a01441e48a8f14c205e453c83e10072108454880e101220a4c52c409180a6014451281d100aa293410c80bd0122037a070c05100ce01a43b18a0f145e07ec0df876481bf0bac0238d370d1e39f432e8ceb0b4e168c06f80e104be198c09a87450c961dfa048c05500a229341758053144a028c04f80470122101c243826115161aec32e80dd145e1ef629b855e8b930f2402a80530f7a2c4c2e48acb02f22c8c5a48423157e02dc73f8b83160208640ae8cf10ec619c414986a717720bac3a0840704c11d2e034874a957f05e4051809f012e015425b8b3d17060a4c10a81c1177206b46748abe969305e4051809f012e015c02a8b49096e2e245a18293042a07045de81ad19d22b0a5a4c5cd0146025c02b8053096e2c140ae8aa10efd2c8e3de85c907922c8c211828d0146025c02b84b716c52c8e1e48b230f7a0a342e44b238146025c25b8b5e959717242e683c91542172458987bd0792028c04b84b7051a2d9c1498bc315960e343bf4acb80aa2e3c1758053161a027c04b815702ba2d2410a81ad03821d6c56545c987921724591842f0146025c02b84b718312c8e051809700ae12dc61945c98792028c04b8423085212dc61245c58b9218842e24b138792028c04b8057162612dc5714b138792108c56bce7f15c12a86651865094fb00ac6714a3f896e2f9250ec4b717ca28562118bdc8f7b0f24260c4c1084639fc5ee44c180ae39fc5f243c980ae014426083c914251e8e3d18b13036a2a8a3d1c1b7035e2a821e4c3c9085a130402b805314fa0f6457f815d16751cfe602873f16351e0e02b805315da056c56b477d899a13d23b8c6310ca912b622685ee879313040288057150e1dc425484ad0146027c542877d02ae05e40be8a15146a0f2427c85608793014402b80531446074406c8055149633ec17b82eb14da0f2452b477d80ae13040288a8500aa292c0298a23095212b404f80970a5213e43be8a35042a0f2c53681dd06ae0bdc39f8a2d037a06ec5068a1500ce036468d477d80ae13040288a850a56014c51184ab094e1e8c3be815903f628543c181230f2e1e741d4878c8f3b021423d44c18952))) (q (ReplayFast.packedGroup 6 0x20363828dec8ff723d41d388288813202c40684090ff521be18f82e4881317ec20447bd8f7a209e1d183ab10611ef641083a711d11ee61d583a3106d1ec6182860e8f5f23cc1d388268f5b07cc6c347a38496343a3c7c0e319ed1d5605987548007173c00142058162081238dc5211af916de25085b68c13033c3a144e9894e1822019c03309d105d621481748dc31b8438d4783816a34fa3bfc0311b290c5605e8314844707bc11141ff83de07fa203c031080d05960f281648ef707c46a0477981d639e23bbc3871b951cde05787368eeb045472d47738bd232c23b7c30118d11db602182588ed7186429a4769833a14fa3b3c19d0a7a18ac1d0476389461d0618280aa8e7306741fc46cf87521e3a365c33306e11b0e31485c68d7718ac1ba46b3865a0e7233cc1531ad2062233ac49d060a17ac3064265843a0992334cbef1806177c5cf465d87560eb4437465b95a6298a305c8090fde10043f94609884e006a110c2211921169e54b82218d7608821acc02b06b113060b78c5e8903030c6c843f9899e14f21f4c583004d0f5631883e8879716bc73843c98456329a1acc0af1c1e0172111c49b0f79087e2c2844b0bdd014e1118270808f1824054860a80270acc16f40038c6615bc733864c8003000400180a3012e12dc02984c10846109c58040018026011c00085290a5603dc3be4219897e139202bc0570e9d08063378654837306e410042058062087a0ffc5370349004e1c68012830306dc0bec0b103fd04e6033806d155502461778686808f028c04b84b70006011c21384231845015e38e856a808f015c0238e7f00a2000407b8053030228e42d38a8c808f004c0018e7f0002036402b8051151a120402a8051149e011c1ea83cb14b629c417580c106ae0774367876307061d9a02bc0510002056451c83d9002701441ac8e7f14c20fac001400d83be13ec09d40038146025c02b800d00062bbc51f40038006003400080f700ae39fc009817d0122320200dc01b085a10bc619401b983210c460f4013983610b46184003801a015c0018b3100262cac02b821905262d1a009c00100ae014c0018aed01b201545938b3101ee00343c1809f003633fc17586710d861a5c09c8b39040a06b40098aa30f4638b40d18b29071e381a009c001001a000c02b8b31040a06b407b878300aa2c9c67f86790cce0bac05c80970026021c1638310843310bc59d420580ae014c57680d901ee1e0c02a8b2719fe19c433986930cfa02e40168105040a2d0c59d842f07f60fe45a3807515460a34590865b00da1da42388b40840b015c253842d0ad1000e000800d00ae015402980b702be39fc00182190cba07445798b0515ea0f2467f86770d6a081232ec00d0002057c016805700aa014c32e8b89160a2ef406c8cff0ce219cc34b86930e72041427c84e10a4630c232ec00d0002057c05b802d0792197210cc003001a02dc000802d00ae014c10c83c90cea19a457c467584320f2400684310006000405b802d0cd2015c029829316110c3e0e88d348433000c73f800d0002015c5f2805300ae2c1406c815f016e00b4187805d0ce219cc34b86930e72041427c84e10a45000e73f800d0002057c05b809f012e015c02a80530036004c0d681b7035e1acc5c48b0515862c740e8808703460b1c1c780031a260b5c5b18ba319e2086417886748007006c04f81a3071e014c02b8b0500aa2e245de874119fe000c3388c0f0d8638b47028ba28d6700040db81ad001a057c05b8057012e01540298013085a10c436586b315f22bcc54e8b09010e0b1c1498af50e8233fc39fc6790cce0c42359c00d085a015c02a8b81000206b4006842d0d960034000873f0d6610c421680570526307a39fc76b0e82027c00d81a5085a015c29b8c1d0ac6120c3b6873e8ed71d0404f801b03a2068c0af80b700ae1dac39f84a90f611dae035806d17420e5c0018c0c8e83015c00d82eb05ee0bc45da8e2d17311cfe0e8815f016e00b40238ce28d9706bc02b8b1a8cd3074433446b39cfe0034000815f01ee015c029805117ca05fc2d3c3c90eed0036028805700a6288c0008a5f001a0f6451a81d101b2056409d869b0d6639fc54180bf079208040d681b70b4e28321e4c5630791169e028805700a6288c0e880d902b204ec34f8667012e004c04382c70d96169c52946cb817e014402b80531446074406c815902761a6c35986991a220154525809f003601ac178821d19f60a9c254838f0402068c0d78a2c8b4f025c0098087058e015402b805114960b5c52b82eb017a0c4a203c1b7016201d21aac6950d51087e0db8d64801b028c04b84b7001904d631384f4801b014402b8a8314be04d4542817d146a003402b805109f2028c04f8561150d04d627c805100ae14a454240018146025c25b800081bf14ac048c77d0a51000606f805700a200042038a5e8003037c2d3809100ae014409a86cb00022a0c006c5630f61000606f821f0b4e00040bc80910a86015c02985290a5613bc28f86430e7e04d436584f906aa173402a8051091a1304006841f0ac6292454085a50f5d003602a8051008e293454985a50f5e1dec3dc876f03fa003239fc0a301421842365c05700a21a8e5198a37083e28d22d3c05700a2169c53b8a8308562a222d3c17514fe107c54841358122150c02980df00a2) (q (ReplayFast.packedGroup 6 0x16542eb864898b3318426f48df8a8e247a3acc6fb0a8a2b8a385c6370c6a237a384c5650e1614ca283c70918b2133c39c819d09e213d42a185411b96043c0908123093615842838c3f193a0ccc3ac89290f3723fc49d8c9111c91d6664e84491cf21d643cd490f8a92151c4874c598e12316426684f50246387449d8cc1125223fc49088e50a8e3242660ccc119fd387662c84cd09ea048c384893b18b2133427a8e8b198216542e6859b0e12048c2eb8e1c9d1733e4108847908f62bd4744c443096d3876144828d07ba0ebc57c89369983133427a8121021e15f42bd8e1d190a027c02dc55f00b5316666081171d1e330408b8e2b0e1233040918c591d16062c2e6839d075e3a22747c62b1c553a3605082be9d17189c62c85990316327a744c93b125234ac3a28c5b1a4e245a62cccc10e12048c49d8e8918b2245a744c9290e8e1c347454cc189ee33042944e8783ce0712660c4f50c56189c7448e8719813a2e48b86fb12413a1e2cd820f0396010c706808b1bfa026c061817f14423a1a744ce891c3238ac313862b09a2166c64f81bf15e93a2608b820f09ea072c0e286270b3616541478e0d1bfa0a340bf4e87879a0e6a706c3831c193a1673c839c9d0339e40138e7d8332327273cc3390676009a572cc9908b62b9428f49e989e227a427a4cc1822e072464e8cc1002e022a57acaf508f139c623c8e6f819212da734c2fd057d255631a863712a9399e1fb80269c5714a42784e1981be13da384c709099e06742a08739093613d40908dcb0ac213c42838c3f021e150c6878e65193a0ccc3ac8ca38752226c4408c9198aa12ac6514759993a18a42248595004e17340508d2b196a1d141d78758987f0ce42be862c8e131c2461f8e2b0ab2133427885050a0e35046878e5f09ea048408783a9113610ec648878d0aee0fdc70c4e2b8aba11ca6fbc5750bf637dc7154c3f987e39961d488d6987f1c246878e651cbe35041d4889b0876226c2a384b1095630fa60ec117183939963848d0f08e6129c72e8e5f875222fa72ec6310a8e396e651864e9c830ee419983790d960e0c0a74e1d8c4e15f42bd8aff09e9386601383390c59385625d84f09c1f17342024e0d968237cc1dc81bd1c0f288417e83dc9c0b171c2e18def89421052384c7090936088c2af8dcb814a07d465a4db78e1236561d488a89923151c60f88d08e130ea468787391a8222fc39c84370a8e235c3848881183e23442bb83270b36165411b85cd1a561d1c3a486d119020d143158c9099ef0a9467b4d0f8752231a384cdf31a1e116c384845c9a1f2d046f98a21013602a422f83f3096e343a29ac18b0a6914be262852e96cb0ee46f9864716c9364607b81f903892d9e6f983b916cd361e2a48cd49acb17544fd4d418752234a69fc14d0a3d272e2a389ca93d3045c294475d8eba27a269ac041018e021a696c54f0a8e274a68ec6430a51346e1e4839a9a23020423d4d0f88f606fc27a4c9d874232741ce4d098956159267fc3331cc533de1d7839e99d718a41cd4ce39a5a193a658c65d1055329e321862c992303dc27a4c818a8e1c3c3af8db9148b2914667475d8bf62d143ae8e2a9443288415f4c6987522282626ce191cb91cbe5a285cf0e5d307e5a2875d17dd1c9e1ff8e5f1c821c9a40bc3ab102d307610781ca983303f42734a218afa288245ec8bd0752247a606c76117df17ec31c865497b30c9c5e1c73d1b6d2efe3278bb58e8e1c8c5b14ba38802375245cc3a911712cf61378b3c859b15c469587470e461cb42c782cd14e51c260548025057d1c1606280868c7f0c9c31f866289fb1c7438487050c7612f42a484fc9743067429e86270c56327c2cd4b998c8a0dd2555c07b038e2aac0e44b6787921b2a5b2c3c907021b2a5b1c5d51cbd2d7e1d4881c96930fcc7344b458aea17ec2f048178752205a5a0c33307720e7259ec6450d952ce62e78e64941737545054b2b87ea1622594c2a309020b92593c6430b812c8e1f6849908b12c86315839c963b092416f4b1b873607b40d24b13892212da586c6430b952c1e18e829b053a0e340324b0198a613c257fc10f004d2be651c866c8a5f153c2974af588be124423d49cb8a92272a579c6311a492bb61c0836e95cf0b6416b829895cb029c0a64ae38e1a36f2570c023003204b256fc02103552b5e193834495a702145204a93803e2a4a565c26f06e12b1626b8026954712fc5514ac383f237c255fc20701552aae106812c9547193c3a386ff0e1a139c51480f70316072254ec195038d2a4e051845e951f12dc06981c695170fd42ca4a878c62366451b4a8186e629e60f580eb0349294e30e84e6949f12743074a45875e062c1ce4a438756215a520c31d11e528fe15082d5053d28f61d588469357151c2a489aa947317ec49a4a37897e1caa27ec4e509fa107c2b24a2f804e0cec2d3c4d90c59088611085a68dfb1cac37e84e493e727844e989f30a9e17ec6264a2d87fe37543a34a278a8e197a3aace2514c51c5e17687548e171c2c38b46798cf2061a512c0fd0fd112e625c8650944738743274a21844a166a50fc3ff17751ebe3dc87ae943b0c741724a1b8bae165a50cc66f1a4d285e12a859a941f078c0554a0d8492166a505c7471a551cbe3978e64940f1d1c3254a05863a0f72479c24905c908ae11583010589) (ReplayFast.packedGroup 6 0xea449d47018e0227da62cc32d1bc628a462c470193920cb46328d9f193e062c02d870f0e0232ec633c0f718c131963ae89ec98c30e1c1a64c5d89ae380a62ccdf307720dec1e48a870c8e324261fc543097636ea606c3a912252f661d4890692670ea44994ba18dd619ea1a3c725068d2be65d1874695c7366470d4aab8c6e2f62551c64b18ce38fa549cc55195a1c1c3a2465b8e1a196a492c3a912492a1e1998d1b0d9528a60108e7c939b02040e549398316071245cc8b9123524566fe815100420cec64e4909922a2424491cdeb1b2237a2480c5471a9d1fde2a385490fed238e2b885e291bf17ec46846df8dbe327246ec19d1b7615046e587589183112473c48ab8752233244ec3ff043122662c08e808ab7126c2ad4751833a1d42439c5450acd200e28c851b093e157a3c9c1c5038e01040964703833a1c0c3594071813a158200fc01f00e21d760ce86b3065a1c0e64f83cd19111bf662e864e8def18d46cd46f58936116a363c24d0b3101c6038832d0da9177626b862c8a0f151c3188d250e1e1d7c02d8ccf03160ebc35944ed9b7e2eea261c4c300b5139626285451959130e3898c0c803f130c49d8071003e130c5d08543033a200c318866f126e333c5f78771075e139449a44c389863992272c39f073a17e41e4862b0c4a172c5918540898701c40ce8ba10a862d0400f8ca31a1d11be24d8458887303f465d42a78436198436382a686bb089473442d18706371a0bec32706b9028e1c6818880e3007c05185070eba05f40388901121a248c2ee893880e3028c00f85070eba05f437e86f711c221a448f88fb09560fec3c98e3909ca13b45dd86190c3a130c37a84390c6e193c3a3874f0de61cb438e846f0aca15ac03882d10a9a178c3008653045e056467d46f587f611ac6d586f48def23fc25f83fb09561bdc10c843b0dfe237c6de46fd8146007c283875d02fa23e4481890910ce12ac21d86fd0c321c0c3a386f30e5a11b416885e48dfb242421d86fc8e07315446e46fd8a8e2b8c395417d91fa238c495890502fa2462051c75d003e028a37bc3fb0956139423586f70e0505f61fd86371155028e28381ad014627341d4817d1182235444e85dd897e10ec1fd86fc82fb0ea42ee8879112a18dc1fd84ab0c9e1d1c3a786f30dfe1c7423784ed0aca15ac01880fd0a9a05f22eec7fd097e0ea44398899064e18dc54385471a4a193c3af87470caa177439e49cd8a0e028c1d488c9112e22dc31883fb1157335c10c40a3814631a41d4889311561ff631885470956396a3aec3811be60f245a08199032a0ee4365836f0c8e053c1078e06861b12fc632409788762a1a02dc4bf1c6d007e02d8caf003e025c70b84d50fe2155c2a084b7089234443fe83bb01430004055409780b6007c3ae80a1195e200c283859b012e327c14682890c56189473c89cd196a0f7405280a9041e0c342af852b193214524e6c3bb077a02ac22189cc8143200c2ca405b803e06743ae805b014216523aec01901022bd2050c01f00b61d7405049f38aea17ec2f140a38752228a050c19d0b360a34144823f012e0f7474081bd014602824aac3270c6e0d6a3aec3950776007c02d85cd032a06742cd85d7047e025c74084d70c5a18bc4aa855d139a11c41e981cb01ee0ebc3ae893715f224ea3aec437033a062c6a08db713e6331c3ae49f387522a8c45f49cd92aa11e41fb807b1a9525566688473088602aa02dc199032a06742be857b190a016c74048038c5215f464e47fd873a0e7c19c80ba803f007c0ce8ba11b96158424a844508e51d6624d85608cb726dc37d89ae89c70e6c26fc0011cf110266228b4d0ac6312a15ace790735058e00e8235056a02aa05dce8d1d01028e0698cd0803f141c291801f152615ec2ca859b051a1564494890f17f1025e04b80a281430c34744847a803f156462c80a1004615ec2cd859500320a3413c828f0512175c2e68507025a02ec291801f04220f4c0b1830d88f211cc0de84b7015232d20b1cc991b6e058c07e8ada82c7011c204401f804632440a8801f039607141ee865b00f6062c0ca83bb0156110c23984a709c618c418640a195ea020403d80a31d0215f42ca85cd014239e41d0818b07360f4c1e6850709be30fc3178c591be600840a8812d18be02ec291865b02c611cc253830d09c7200c3ac87fc861b192c3a7871d0aca07662a485471399058e2ac84371b6e203c32587470e1a28a440040bb8ab2316428385231526008c00c857b025a16542cd85cd0bae0a3413c8289051e011c6308c9102a21924316830d038a2aac1e98cb50152106c25b83f71b6e350405d855913e502ee4aa864b17f22fc45ef8bd115f62c5c5bc8a6315b61d1424180bb09c6058c1ab81d8861b007c0ca839507320f741868211037a02ac221847899232d041dc8195029e0dba630c023004a148c31583f3193a11e40ca81bd029e196c4024a9395ea020403d80a314423a02051c0a3152612dc2394a218afa08fc2cd40a19442028415a8e8089bf189c31584df0b36066464f4c598a0e148c1078c590af616542cd828d05120a3c1ee8189030e0ee41de8d6898b3083c283852315ea020403d8e0d18b2318423984b7014602a40538e811cf22884010857d07360e840aa85950b360f340df828f0309318657a8e0d01022a4c740857d187e)))) (q (q (ReplayFast.packedGroup 6 0x63600f8003017627c44dc88c3076a249205dc01f000602ec465818d07660cb432d43b3803e000c05d89fd137e232c1d9801f000602ec4fe89bf119606341dac32d07690ece4f28507031b0ea449740bb803e02ec196800302c722ac49840bb803e000c0c680bb0992058c45c83b3113224c21d9c163003e02ec264818d000622e41d986350cdd0ece60688b082c7196c05dc0bb16ca02ec0b1818d0006007c1d988b90a8e18c4456855087670634001801f0766141c4e043b3803e000c0c680bb02c6132c4d983b30e8e1d1437f872d18b637dc4f18643098606542b385430abe128c24f8cc501520ebc6d183c9057e08cc58645679452378c00f80bb02c6000c4d9818d07661d1c37f872d0e8a316c6fb89e30c86130c0ca814d0ace12ec29585188acf007c05d8163000626cc0c683b30e8e1bfc63384e68987327c36f834f0976390a05dca29031a000c00f8567017631646f983c913962d040ca8e410c8a062c45c84c30dee0ea445844c3920e130c49640bb8006007c2b3818d0b9e272c45c86010c62241c48984bd0175180631883a90c9e229445884bd1179173e2b38559003e000c0c68de30996149448a89cb161e173c6628dab0ebd173e1d783571b460f245c94567803e000c0c6819d073a0ebc38186310ace0ea450c88b08acf241c49189128aa32f6445244cb929a141c4ad43b398aa256a0c6c01f0006233c499832d0b9d000e001818d1a1d000e0c68003065a24a20c6c18d1a82000c196818d126d0b3657c8d2a831b000c199833b067218a431589090c3e0b341d986f5075222042b88631035a0e3c555864f0e8e1d143a7870d0e5a316c38e8d9d117e151c26585510ee2333c2b385650c02237c0e980bf0f1a1e2c0c646f587660b34484800306660ea44408571155622fc25f88a88767187c37a82cd1212000c199832d06760ce431483250c561c2c4728631197a15c40d6838f12421d743a387450e9e1c3439e8c5b0e3a1e5c3f087990f2a132c6678bef0aa2159c1d981d3126a07f40c6c0950d56063429984371b6a30e4013470b8a8e248237ac2cd1212000c19683250ae218c4490890b097e2f0a348c6f515c90b36001861f1c2e150c48482cd06660ea4440819d0c56150421b8690859b0674001862b0a8210dc30f8e170a862424199832d059a2184348c69118a90b360018909033a18ac2a084370baa0b32348c7470e8a1cb462d8a7319ee333a30fc90900060ccc31588dd0c3e0ea472f8571110222d4555461f80060cb431588dd121e187c1998909124222ec472869111c1187e001862b11ba2424199832d064a243c2b889210e1622ec48588e5122e23840c584bf041e071430f80f7101924267328003065a24ea348c18b022e34c2001c0031a1e1a4236ec6430c5a0fa62c083e88d23000c34889288993058c26446918cb61a4431880030dba249c4dd870318d2277236ec0030dba24a2468c19d07391b76348863100061b741c3834d01ee33644de46dd8d221b7400189de8e03153c45e46dd8c6206741ce83a1075e0a9436e4691800624ac2e7c65b0e01000e0018d410006173c348891d11330ea42a38631121212ec25f88a90c9e151c3a387450e5a316c3c68df7199e23441d78643073636d411888990c5924762a383a9121222d626288b4921318c405dc8bd0c9d000e00180bb126d22f63a387450e1a316c52285308177173c3488003117a02ec08b8cbd041e07140c588bb8dee245a05dc8bd0b9e1a4400188bb16ca239445d84cd0a8e31543a387450e5a316c6fb8ccf126a0ebc321839b1b6a18b41188581017522ee51489091be60f2445d490991ca151c470c9170fc2131454948bd8d22000c3d5890a91770e0464848ad8f220ebc1ce818b15c51e463188a228cdf19bc69383af073a1e260c586f68b9f173c0b18003117a173c5b287910b9e058c45684cd0d220ea443c878918aa1d1c3a2872d18b637dc48488ba8f23173c5b280030b9e058c48f88ad099a1e4434888e118aa1d1c3a2872d18b637dc48e89098c8618b42c185811b6a3a02456c0030b9e058c45e86910c62000c2e788ad02c60ea45df88a0915b058c4818163123e1eae2ea87a7976a34aa2e7c0030b9e132472f89208ebb175469545cf8d22000c514875d12421e9c6f98b41079206547208645117a0ea448085cf11751e9e45e85710752228443c88ad097a2aaa2e7c5fb0b9e0f523aec691000606741ce83a10eba23741d784bb07521e9c45987a99a4e2bcc3af47a7833a2d042b88aab11011d760ce82a5075e18c448486dd8c9e1d1c3a2872d18b629cc66784370a8614fa348c0031cca24ea0b1c19d193e32741d083c902c5132626788dc8007196c38080030a0e0ed426489ea8cb7048c6304603847a092c01344c98c62175463243b58c6206741ce8c9f075e0d3c07b864f0e8e1d1437f8c5b09ce30fc66740038e021d7462c865b136a1e9c3d4894f0a8e31543a387450e9e1d243868c5b0e3a320466787710ace15941d783b3076a121405f86b31a6e1a440c586ed0dba14c4264843f08c6000c301465b8eba1c0432d863118c9196e62c85cf192e327c11e824b03161eac4e289511d0231542c087470cb6190c2ee4c6998ce3362632caa3046e325a380c70111ad058e0ce83a1046600941ce83bd1c2e13542aa854102c632bc22c47018e02) (q (ReplayFast.packedGroup 6 0x1734214801a8d8718943614e9382ee0192748c02500460cf2747cc5f05c93a3612287fe9d17008c26d81a38a82068c29d4e89841e045c6f842b59d120abc15a4e89804e06847424551833a15440e38e8187a60e72063c2e3018e022273ec57d0482166a73cc24505bd399622384729cc30c2c2f84d33893a345a39bcd330e6d39660658d049c87111c2f74e418b96176271cc0d903be04ea71bc7230b2138d60ce8b40937f0acc6f9463f8ade18fa0eec1dd137d212e42580fd1055028e10780a29c3b104c28e4e118a0a320a706c0e7004d37566ea8a0694530abc1d04923819608523b4c923004d17262268768859307bc514423981720ba410d802f05920c442e4823899e30bb43ad401d804a007400b82b48e7f1cfc6784147899a191c0a3851a8ee3151c3b84af980762be265bcbbb097a32da703c0e501d214f25e1c3051785381617b82628ff3188c3fc4deb860a0b126f4c4930835372e137829a9b7f0ff42c64d7384fa35ca57bca6302ba2bea52dca5b02ba2bda6dec021024d01ce01580729b6f181c15b85f09b5708c415e40f383da0e5c0794d9f85960ba41884d9b846232a26ccc86d0746223a0d1c1ef034536460f981529ae70dac1b283dc8d8b086c16486c48f0703ac3c14c95807a32523a9c03d0259107600a8064801f12641f6841c801300240078752943715dc50d4d6d863a0b7a6b4cc5f0531353e22685409a97038c0a84d4187562192640c543190134c61d188829a5b24540138109069934962a1853a9a37160420885c69a0f048c66646338c6617ec32a4cff8c4e14f42a083f508dd1c7e38f8658958f18ac31285188aa730445e08ac719520b2c5d240958aa6025267bc3c107b933661268cc699af115429d4cd38706083c1ee4ccf86f63332663c37b1af1318606084830d911c962b887250e6231842c74cc18e461bfc2c8834309d532d615c82ab000532b60f180d319f90b0606d81cf031d08ce16082bd046617ba0ffc0eb03fd1ec62f587b09957032424884710112006422b4ca38af217c264ccb7906ae2f42590c57f1b511ade0ce8b208b5702bc35b44c781b2131c27f425d84ba16aa648c4370bdd30962118c24990307e46714c69871a061a633cb7309f62dea632c6290c420dd2630c8e3046e0a9416f4135826a166a62ccda9056633aa606c159181930fe0428478806702cc019477f81621dfa0b2c0e302c930e62d28e351a0e098a606c1d1137d2fbe01f8cc886430c8418c80aa97b305545e4c33106992f0e0698d22977f2b6c531815b15f52ef617282e306320b125dcc54719892ed603c886e97370294053860e972717c43b785ca929f2eb45ab8ab919d22de2370c6e114f6253c54b4b699bba35fc2394b6182920dd25a9c13f06e9248e470892296a319141378e0495f3030c0454af38af6165213dc27b06f12b96314862106e52b8e133823495bf05e40bb82a0958314ec2a08d8f03de02aa259c49109652afe26784d303552abe0f181aa955b072c0e380e51c21278619b81aa918734b446189e0954f009c0cc8e848bbb135c1fb409f8356027c01342578c8e1772121c25704852a4e1958e0294bf134427a45a78c86169a52ccadf057929165ce8bad05962ae2514c1f50739288e5118b9b155e0b3c5a94a2394460b241698aac94472a9c1658b5094332da456782d3179127f624a85608c3f171430f8c828e17066c38549f189aa398217ec2fd05fe17c24f2c2fd0579278e5ab8ab905a62eb23c1c1eb029d00d601a878293bb0cb41a649db83d603ac0a649cf83da06aa4e5c32d1bc527161d483a3111126fe06c813a93770c0c16249b986ea0dc44d9c1f1029d1326315862909911d663ac85409363127c20b46c1969a2a5c5e58b110d822e524d6c1ab038926ae224847286ef0ddc1b7495b94b22ee42118bbc929f1084542494d97a22fe43298bfc88b313740cd845908de150222cc53b0a7a11640cd8c849267065c29e492d95f6298c5d68b790d822cca121c243122a24b2497c64511c218b2496c10d069924ae1ba892781de18b2492c4250862297a491c6470b4d247e2cb8629069524760868026922b0cbc198802691c30cd44704909828205fc0a281aa8a1f143c281862c828305040bf4907989e305c3298c4a91c30cdc01348dd892a12ca37ec6310df908063188200919f12ac2b548c38a92273a3fbc9ab0fed23060918350917b191c26c83370c5922ee6298027021e13ca45ac54307a922b610381f69133191c669480d828e0dba3ffc11506a11fe631583708fef26b42a789b08f2f1fdc3ff854f0ff11e560cb85408f1b052c6e840e781ce03a4316401f8c62007a3c5c33706e108361068abe8ebf01e40e3470b89ba14f2381c07905c11bde25b847a8deb000463f46df8af22832342c3bb1ad919be0ca839e8cb701e419082e08c3f190c2e146018a3635cc28a45518c5636d40ce85508bc315c472c4567854a159a2e7c19d0a81159e21b85e48aa318ac46085408997099c1ba44c987ee39e2261c5710bc112be2e88a008767153c1d94137826e2bea1dac60306950ece2628caa831b1a1425740bb95822d8200fc63b0c7a2562001c003003e02ec46183b30006007c05d88c3124a196c001801f0176230c0c683b3865a24920c6c0030176007c4618925000602ec00f89b9031a276c4f8863118d1) (ReplayFast.packedGroup 6 0x190c28c4dd582ee1d0a6dbc1e51d6135661c58e8c992b059c64a4d1b8b0636da0a3c521028d33963218d1a8f6312743d842c1835e0b024efc1c113bd27860dd89e0987307ac6724bef80a22fba560c4d5158124ae19b892a85f30be461c4459802a11621d9c63b07651e3e00a878e99ab124c3ab47418bde17d4250874080a7014c1504cc9808a33225ddcddf02552bfe10583dc80e70b2c0394a59872e026404d89cf14b2039474f4a85860a17ac6d046bb8c461aea509ce9d150a306a49cca1317c910663108629083121ce090810f07d11bee2008dd4897312e466a44ff95e61654313857d09ea36d457f41b38df606cc43944c7897a18d43278ce30e8e1d143a786ff0e0e1c746f68bbb09fe131c2b2803703a2056408180bf0d2a3562320c3290c81183e251860e8a6312fc65d853101ee24e26bbc26f15d930c624b8d768b5315bc2e885a8950b2a146184b1d863a2c72769ce6718a20e6a768ca010bf6280a680c44908f129f60338049015e29f21b5c1f106d634021bfc37f1a5a04646664ecf83aa074c32f40ab9582114c05589338aae24ca766c57f0b060b12765c0ed06793b262fa8ebb8bde0c143084e919d223602751c51b01c618020aecb2515e205745234e67860e09c271ecaf902fd389e1dc83331b8d1cf6194873c8caf15b430a86570be1384e28487829ba308b419e4d9187fe0ff44c8498d92760e8c4c64ce18242399a508c15d14210c3e0ae830e98c314246c8454b83ae16246598017024d12a6254854b1541309e2bc8ebd1d5a3954112804305b23aea448c3ad074e22425b4cd8108292d4600b802102512ba608f810d07d12b2e062808c958b0e241a54a878912384a50cc1c70082071244cc267113103a60748ac4901b0e1413583bf1019069607281a493c303940f181a493bf0314044c041011110666c0841891e712bc2ea85d313f112be25789fe8587009415e82c3060a087a405c1770c1120161c587fe900336cc2cc474985660b8a30dc7230da2186c2c7437387722d04075838106e51c3e26684d116a1185e71e85988b1b10042c645c1998e0114667455b823e0d3a28cc581082217021bbc32b06fe22621acc61709cd0c061228cc683af008c00c8126835306a407d80fd105106a642480f91215064e24d8e2680ab0dbc0eb81a90a322efc13e81930352075c28c8bbf06ee0dbc02a83dd03c60d640d281ab06e606f46f986450ab60c0433a800f195a09dc630419386ee0cdc1b98645001e06a40eb8519177e0dbc02a855b0e1e3a8c0c98211037a09f41358277195a02ac24e8c608d630bec3ad45198a520dde0d488f30a3106a60eb837706de039435881a903762bdc11187490c8e373c6e8822d06660fb404f81210a551d260d481bb03ae1ac42948af683531ac407281d7034a06a40f1833313c22bda384c1d913bd075e0eb80e5031610dc1b78749034a06a405381e306660f746e7879704e60c746638ce11002049c00c845708f6129c38488048e93075c3a481210032088c1b7826f10162da4637480b86ee37443cb852517f11d260eb81bb04460dbc1ee80e500aa0ddc1338273004e331c1f68e751ba214a2358c36f0e1e06ec75141d78d620dbc75181d703c60d646e7470f86de3a8c299c1e31245075e0eb86b10f2e062c21b836f15ca3a8c0f1835906e6191413b859710021c3c29946b191e61ac2387c70f0e92202a4f0cdcf0a5123ce1bb84f50a551ac628c81d70ab61e5c54a8c27085e312a2adc1ef0ab514661bb86471b9e1464199833709e707bc0d54359866627820ebc36f03ae0ccc19b835903550dde311862b06e50d660f1827f07b9075e1ac8a791b9e0dcc1b7862304fe0f740f181a501ca14a4279835914f2373c2ac852706de0154565827f04f20a0c13583dd198e078c646812b0d622efc3cb85d915d2286447981d686b306b41bb8dcf06de09fc13c828307ba06ec0de85290ab22efc3cb8a95159e28641ac4377959617640f5878301d63394323837704f209fc1ee81bd143a3ab45434c6195722fc45ab8be717a22fe45fe8bad00ce0b4c02782fb03c23182565c64515952a1674e842d15093b1e2bf85790bb10bc60f1821480d70bc40354af795ee2cca380c4c50e012c4622a85ee86af2e541ab8b109d8b0e944774ec38baa1642760c1f50ac13afe15985f49d7b11342fa4ebb810e026c0648ca5057d3ae623984790192021a75bc6290c420dc2714c249143535de1858e28967302fc6bb480b9016203c59c88089d6b011c308849d0be93ace0408aa69d6305b40a74eaf8dca0f72756c5790b3539fe2d783cb0bb20fc42cd4e3381a6348e24b84b6978739fc5e142ff83aa38ca004c0d505fd001e00380090815179e2f3853d08bd0bfe17f8d229d57033c6394ea9814e026425b4ea784620b12752c1f102a911fe23f83e3087d3a8e13e83dc924f03b44934ea183a60bb434346b982da34ea0f9c1f3029d01ae03586b8991f323c1314e9f80f2072a74ece9d14f6109c6114e9d883e108c5464d7b8696333402281288553142c280862c81830304154405380a60a8a35ac6470a31075e0eb86b5102a03f440846b581f203ec43341d78f9e1f0407f87ca831f07940a7413b83ae1a7435586b5027635ec0c74a7f884e107c53f4e9b885630c274cc4cd194d3a5e13782a09d2b189431485c08037))) (q (q (ReplayFast.packedGroup 6 0xc4474b4b8b9a35c258fc24f047e3bca529c64f0e8e1bfc3688a530689185e1df836e8b3317342cc8617161f15ec2be88348b2f15dc2e68596959f380469148bd917a3cc254ac0e5073922f62e68af30b2a189c3108eea8b5715e445e43c595ee1e5c5678a95161e16ac58f41b1959e2c7c0d88b4a8287050c1e2836e9e6317342ce4cb3996622f2797c23105bd3cb6266851e82cb05941b7493389aa24ca119c2330be53c9679283749e57026404e855e80e302640384f29899e18b2766c03d09e90c0e1818ecc9e4f010417243c387860f140504f2586560d8c0a780e3069920d609288349e3b13c42688e8b09ed3c6e48e81ca9dd7332427a4b5387561f1a283c5d50a0d2a0619983b915022d02263c549098d2d461d1898691e335ec5a881491dd520d60888ef2904b23c441283a31069234619b8b528a0f27bc78e8f1b199e048c4e08f2513120ee428388d113cd3c9618083a5119903d60cd80f49e3723cc4988f1f1e353c8e0878ef29e43043c5494f1f87720e0459e4f1d90ae087418083ad119923c61d383ab11e124ae49589b8840315241004f1b8746262210ec21d10ad2ba61c389dd065a325c11e824b0c0e03a465386dd15d215fc0888109193d329e0748ca69e33135c36e4f178c5636d264fc32d192e0e1c1258c9f13ba3c5607281289e270e7c3af86848cdf1a142714607865a0e1c6f346059642181430386850cde0282788cde109aa363429589db0a2f147428b84111bb93c3e18e8d6914393c361c38e469e170e1c6ac8e47048a0c7408f82a3176a0192784c6050c0e028263fcc7f1b252fb653c83788c7f131431f4bdb899a1b72596c19506412ad65968465956a11942318ab0956b2f6c2348ab4965b2adc5f6846717b92abe55781c894b7110c2e8420794b62cb20aac189030a081c0aa4e878246333a387c6270e1d35160f68e86869f2d441a74c5786463512000c00118ad2a4e0008a928ec700043b14a0f8002283a775c0011dd53ba60008ee89dcf0004773476980021da21bfc00106fd33260008cc881f7000407d4e8b80023a2a571c00115c51d06000874090e7000443940ab800202aa618c001186113fe00084fe99c300046704801800220020c9c001032503a600080e887d300041f446dd80021b72574c00115d13ace0008eb299fb000467e40098002002215ac001056924be000892e8aa300042a84db3800236ca517c001145d35160008d44864300041904d2d800234b2553c001154d0836000820c899300042644ac180022b02121c00104851a1600086849177000445d491580022452470c00111c1180e0008602960300045804e0b8002382a6a3c0011a8d1e8e00087a29a9300046a44c538002314a783c32d0716379a656c001010a37c43ce8c3f195a0722780c2371e013c162e882e49e0718642c64535810a30fc0e484370a692e4e2bf8b929e030c7477b4e85810a0b8a6b1c0d5162533ae1598ceb1d7d1d46000819d0ea2115474247df8fbe13d235bc6b70b9d335e66b83971a9d1c56251871499af113475e85f30afe358a079cdc10b92189c2268ebd01e614fa013c0011dce335c0134eff8c5a16ee00085ba876b00041da41c38332070a3b3c0010ece36ec1578ee6955f2abc0e541a7872e069a48ec001023e247277ec0e3029d249e493814e9707108c5c145318a8e14c25a1c42316853bee09184f49df3048c27b4ef7810a0b9264ccc9915f5234619688d09deb048c27a862b06991d7e108875e98af18ac77382bb074130962678c569523206c1d5886c90ef18b41cc8daa905b18d431b8877075a20b2274c4e9152230946194e4184f239026f2c5ef0bea0c146d54a7f86063b6208ecde50c56047427a44e989d229fc5444ef38002009a71ec88b075a20d26b2cdfd1c7924665f58bf5084e299a488cd651405243e487891112313bc62918bfa9ddf0e8c442417182e20f7274dc4211d353bb66148c37083e311261acc35188610946254eeb8c8e146c070862b0ed12a4e62984f48ed3095c3b4437f95260dfa774c62d1dcf137426d802695270fcc5494ee587120f72771c7c91d910d6637f83589b533afc24e8da890570e9c1d1882a9dc327bc2a489d4843b0eac49840c1843a0302706c587056217c2677c2b305c129f60ad8a7c81eb137407a499f80d233ba4c7c98f07fe267a488c54f12210146028803d1c193b7e2ab8de08387041c0e14e6191e617645fd4d919b2226826dfc3031cc131fe64185ca978b06a43e380ff0fc12e9e1d383ad11092246448883b074a2072566cba7159a0b2c5e24ae388a614fc2a08c7f0c4e17da02ec02d016e057c02e45d181aa12da2e1c6250c52170a2b7c5d10ade36fa486c2b10b0e2b8a425c4f10c4e166a3fac52109e11f8e24e84568f93181c6c940fb8476091c01340f98f92212c07d80f912191f263fa87c901fe1f8a6c5c4d51b1614ea76ec27f04560b72179c2f705e62daa6c5c4d51bc2362c28b4ca398a209c41848ca29db714246c58de09db318943158ea69daf175442b47fb8ff63b561d183ab107103b60768ea49d6318a4312862b046208ac6f585c29d3f15246844e9d9d3a23ac1d388229d3b0eac1d188329d17042c08d80269863034c6184373866e0dca53fc42514fd367e2248e8a816702cc6cf44598042116223fc46308fd3a3606a8d228a33) (ReplayFast.packedGroup 6 0x3854331487d856a21e625389aa90eb0d0c71f485588b206743c9473d8aea1cf2427c9050df623f23e9ce2904921f4a426c875197621e20d4cbc503521fca422c04717f920b630488158846299a362c3a30d89201611b815484bb15d42fe825c8fd309243f2c59b026a1f56510857b02423c8a3e9c2df05ca31446b447a78b362c3c09a473f875624da363c62b15d501ce05780728a33189c28c41a783da069a22cc02308b1179e1c98a7e89df13bc6704553858e154a09dc32b1af5037606e813a815713540554599817a3a822b3c1d5167114661fa85e687c302e439f4243848621c21bec5d7080905567428567187d04de5f18beb083e2fd2076c13701da0c043ba8f1f111d03b609b894512c616040768643194e10440aa8599022a2014107837d05123904772830b1a8a0f1a1bec20f100a329c4a2896319ca14641368273173605c61e38ee482ab04dc0768ca7023a03d40b88819102a1e9c1c588a481db04dc4a28963004604741c3837d1bc60454402820f0a4605540c1828701da3b921bec137128a258c2c0811d01ea0df40b88819102a1e9c45285d70d8d05c60b8813686fb0e1c07a832d0c0e32244ee86d5105a08dc07b864b0e8e1bfc1f08aa306f90f86422884d1bda0eb4458437d8dfe03d41f08855075a395c4534137826e26cc6638bef06f904de1c389b310c6008c5e481370c86135c20886018a56180209bc8cb109e0e1c5e480f512aa149c3ea87e50f4e2fec2eb87d30fd20e944be813712811fa6458813710f91f963f483a5127e1f9409b89728fd3227c43a81370f9d1f563ea83a50fd225fc09b89428fab1f5443f813711652f264d98ba7870e3bd240acba710620e9440a49b39196213c44749559a962f240a8481990320eb41d28836903322341d388189197213c001895490ab232c1d6885492ab2ba44278c9f158638aa427c8470c0e34fc78548478c0e0c741c38e47048a25546ab8d6b0c0e336a1f0c8471bda213a1bec645065609bc1be8ccd06e20dd408689b28717175c1f041718716379c7238f07048a0c7416f822b14fe05c414c486f80fa21ba615c01901062bd22e3c3f70c46171a54ccc2b1876108c54c4d65982229d42118c0a9a7f09141c38f0d063a355c66d8d6b0a5634fa6abc041007a3b7414c4cdb863a3c341c3812519b53156321862918aa245266dc24505be08ac66d4d3f9bce18a43158e47048a218c08f8cdb1dba16d414183f71bb6284a66dcde7048a0a6462f80651c92026c76c4c5d882217724b5c3ff07fa25aa62ac4110b952fbe195864506fa09bc1ba814918ba180a5f2c8350c060d42575c32f106a13d24b1c38b122a258a561c3870c56134c26883b49523242c1d1897895070e941d488f484d309a443383a511d109a61d48eee846b09a411a48a59c7a0e9466d4845914a0eb44224a779976375c6ab805a93f3181c001460f9736183c69f488f911e20e41d2881a911f0e9c1d6888e92c734b401083b48f771eec6ce87b692af0b6c6fa4955870e091418e86071bce3ac416f4187830e21847524945849638c211ac2af0469249623d8473010601f42228685056921364228ded109924761d5882e91b318d431b895690c3062407181868fcf067c3f3853f0c560b223f3c19f0a811f4e3f383a50fa5096e12d83a507462182431c871049608f443148cd83ea147a438c34b06a2047c48a4863923a24541a6485783ea07c428e481f865a32246d0839a8f83029415f87c0869f0cbc1a747c1877a368a2e9c3a90f8103d607a85d311e617341268387123d174e79b80f50b9a17542e98f3b13f1058e1c6855081eb058c71480f48b33093440240f582c603d42cc881f0006170a40fc16301ea16647008174902723941d189448aa332f408b820f039635940e241759e6221b20b1c5d513de058c07a85d5063a141c4b185cd18aa1d1c3a786d10e3a05d44c4860712620eac42b881313423bdc04282370aa22b5c4f380f71586375a409c4ab1a1239742a1873913cd05d61d383a310ae3c2c49841638baa23347a1800302c5006e00d817514ee10ac5414597924a29842148be481eb03d47148f3701ea09342cb43e1849a0f82408ce011e6621b22e1ca911e723baa194c329074a0e9c1d1881086530ca443183ab10250ca61d683a9103d096e46c83a910e103d628385d512c6270407a89d518aa1d3c27e89ee82c70eb476b40f58baa03d40b1850712c6091462a87450da6181c28389630c6217344c4832907621bf41ad85f904b6170c64b40f58c6203d40b185d519961d1c37f88091262270407e83ab14a6215c11b831d1dee2bac117c3fb134103d60b185d50c86141c2e6838d063a27bc4988963064e332c3a283ab18b61b4c42b820f07ba0ebc37e8955045e2ee42fc825b0262279c28c85c305420a6c07a84d517dd058e0b185d515d23d0e46683a51311329e1c5832d1912277411e824b02120fa4653488b87460ea444541638baa058a0f9c0e303e53d0607381289e7b010c02281ca841b08340e542579de636cc12b4599849a166279cc33f07522a42707c4d3163d141e2838cd90a0e3cf47078f389e7f0ee41ee40f5820e03d279ecf3d1696141a79ec33f0a0e17347008f3b8492167265bc425196d3ce62e989349e6f380479ac86d1dd63cce0018f31874a23d2775c3ad105138061d483a31522)) (q (ReplayFast.packedGroup 6 0xdfe105838702760d2c31484bd0c4a32243158de484170e1c09d8351030e0d2c314803d097a18947a08cc71912322c0b88a1d090208841848472831319b4461413b830e0e1c25e803f050e09dc147824d048a342c0c48d051cb2026c04c809d019e0f74293847b0416320c09d88f30c222e545688c45185230dc4888c4e827715fc09d861f0d860f1c542834d1e2a0e82105c1870312341406782451a1612f4126847b051e149c04e809b04ee0dfc10588f30c222e546228c29186e313c45385a486ff061c0c48d05070e0a1c72c8071051e149c1ee80cf0132026c25e8245007e08f42bf813b1b2617d41e38df913ba14fc09485b706bb076461a4189830e0914685818909790d3e23b83098896258a0c4c523051e09340c488f315a20c242588c45185211a46c84309851e09340c488f30a46018c01f8221188a30a423a841f190630da110c4b7092e087c4b14189850e0e1c291828f00c6091411e8277007e258c0c484b10442320c57542218afe171c20781b115fe1d020d8c685123d06262bf844b043e1f242fa8f09057a0ef457f418783120e1c25e81b1030e0a8c75685d8830f06c41268387030e3982105cc831c4610642f74187830e149a0d8c189030e0e1c25e81b1069632241a882a3053218946b585b50b62010450e8b92836306c4122824b030e149c1c584bd0afe06241c388fd1426320c75c8221054216fc1058f41177d08862d78d92841709e4305898e8363091412581870a4e12f42bf813b03120e1c47e88cb09620f7457b8a490f8e27747a081290c4603946a78eb9195615640d84189870e061c25e831d0636082c663834f069632241a88ead0c5227946b580190442062413885d9053d062618d83230a4e06245094221990637bc2fb420b870e061c12685271cc212f40c3831b06460e1c0c485270ea906c63cb81b083133aa47468cfd1b25061e4a28189198e2b1448a832f070e12f411082a30532061c109820b06ba328c2ec4221928a06246638ac5122a0cbc3148387191212f418e831b13ca088414f82710a460e245098c830b7a17da110c4bd128a06245628629065e0e1c644831d13ca3ab448a85d90a460e245098c830b5e17da0c4c945070e12f41bf81890542148c11081870426082c4b1802306ba014c628830914a90d76784826d1b2611440504221870e093474b840883130dfc12689450a4606241058963064625cc4798a568313148c18d827306fe09144a28387097a31a40c4886106920f441ae86791bfa16ec75486b31c3e088449ccc830be90d76126835d081323cc52e438989623a3410f437f848a08f41268945070e12f41448ec70bb2148c204837f041624e449f8a1286ff0f740c3838906fe247e65485f488130e1c291824d0bb2091411e8945097a12c475489410426258c784821e809b312c2048ad1179631145ca8b4d03aa120c03382eb009a247a575cbf117ce107c5ef4ac997162e1420f8b8e8ecb2f9c3b28a6294ff2dcc2138b7687130e2479f818694f73ad42f84a61990616bc6e14305860a0af252ac5bb0be126ce6458350931f30a4611843114f524e66668a7e923f02c467a491188d216962d2898e897b12f4488891f070e149c5758a54923f0e245308939123e0e2425e8a610a462b2249cc4bd14c209144d988d4922329841c384bd1222331c64b8c8905460a7c197831b04e203b442e4911897a148c530824d1222297248cc919127129865308387191212f45778819070e094a577c98b10b9298625e824d14c12bae07a8a0286f729241ee413b86f604ea564c91117f529fe5ec818494c3262c501493f8692042449f4a5594aa325c1a886250c5200f47a04a55870e27461478bfa897b12f44e8852701ea295452ec38717f5295e6148a970dc210b46f48c4494ab12f44c58a4d870e292e1268dd8942b026c50a4a49925e3aa466e84b6942b029410a49d1897a27444d9418787123b94291818693a312f44c589d1071237624e8c24d097a262c4d9c38901ea3bc24c5c0ed0bb123f64aa832b11f925ce18d82730142103c2e28e8d04410d763228d4285ab0b541ae4943892617421b8c32b0c8a0dc41e0832b0c8a3c924a0c67906fe3ae20b8c09b013203340b8493f8b6636046428b68927324e452647218e4238fa49cca49083e292a48cc919085a109c5c0491997062e22274ca55083e295a00dc01b09d1241621684231609177e61e8c2f0bbe2e92459c8b3120a10c42158a5c920b299c2168be28b2f165c48c43eb92720fac50a8a608e132b0c27841d983b21c2241ac6290b02160c393c835069912f625e87268277333c09d864501cd203e4828bde8e4f27dc407885f13b227247228cc31b0d12f61c4852313ee217c4ec89c90a9218ec5fc807118e62fc425e89ff04a60eb446b44bd897a1c9c1ff8cb6927b12ac4d4470993a2153c38443eb95de0faa497c0a91a3123f61a5834d008a31d242ec8fd10b921167688844920b298c2118be691ab21741d688d491fb0e9c4c548cb991a3542459cbf514c210bc5ee445f9b6623847314087826a297c57a8043152639f4043809d0192117c23948b19c060fa449748a788c611a4564410b826a166c085811b1b65227e49f8941059a24f2402cf03198114d625f8cbb01ee14d2261c571100a38fa153cd9d098629cc17a82a690fb0ebc43e487f8ae2) (ReplayFast.packedGroup 6 0x333c75c8ddd06121c9a088c11901da3364663823d02760cac2e08ccf02d2398c08885bb023b2cac75c41198f8203b2084c5b7112103b607681690212046408e41259bba124c738411d9bba1694122824b1d71046607683870276104408c8351069a0cc43014119827603b40848387023201141a4823d0b4e16b42dc82a082330a8c2da8298821303b40b48387128604241a8834d1a260cc423a83ed0c0504260b480ed0212377418d831d1a6a11d4754873a821303b409d84130ba203b409d8413023a0e1c18d8323063a028469a8109069608f412582890eed042609d8ae902d203b42088643023a18ac31489151b5611d44a2852b0b7a16bc70485571b1503b608e80ed02d20e1c09d8109069a0d2c36a8045047a23cc2ec811912c6049415080531da6399c0548d9f07ba321c360412582760e1c084834b069a011436a88f30bb204644b1823d1bce0c6c1918d13024a061c1c4834e830f207c2d887f10d090496191831b0bb223cc11b8045070e38840928ea91d1a088467e85b70cd2235208cc52b17f504261c3813b0c561894198832d065e18044a289631b3e046412685d9030e0a840298e67014a02a40844187865a04ec19886250c5618044a28119048a09342ec88f3046e0e1c19181871d1a08842db8ed11805061e1268387024b17642cb4119870e16946ec831b0bb20a7a084c3dd0abe1b02076c13b0c8604740b4838715d20464122823d049604241a6862b0c520cc448a860101da1b0c74a826d00362b3c18484bc81db04ec5748245058608dc1c586430b9a39042fc80ed0bea2b3c23940ed95d20e2c21b844b01da27fc390885c8213190c1a480e90dba04242958ea2823304ec5748643070e0d441a5862b0662180408c89630e6a367c2ae83ea823b049409d84cd023a0e1c384850b01be04440c3836b19920d246c0436b823a0e1c1a587a7065e176425a831b053d061e2088186824b05a408e838702761c2406f8111024a0dac126823d0c06176425a831b0646006c7548c73029a33f479686210bb90dae1c3813b099a04741a587a70c520cbc36385d907ee12d452d801a824b04740b483870e12037c08881250276133457486dd030e20d41a483f70896110c42383f106d6174413f801a86d709b4321836b11960dea1b5c4d906d63cb40fa83c689b30f7467c847a87e3190c266811d05321a4418d860e82d305a41c387c9065604ec3238d810b82333c6638cd9060208f43e08e731362044426c878f07e21ad23e4c16919b21f042ec84b100351f066638bef02751dde2de83f18a560aa41f88d2c82d305a41c38777051212c4459477782d20c741c38c89111d1cd639a851e853f0d2c14f832f04e1061e41a8e9906620cbc5f2416989620e1c0c381690f821ddc2ec88b28b6f18c42db47c189620e1c2d2824d0bb2014c150830707ba31dc2de45a5870e0a8c6ec85d882d3061c2588387027605a41a8834d04961f0448a4169896204ec0b48045069208f407486dd021214ac2d285f682d304ec321838706960a8c14c862b04da16d43e48a1307ba14ac0b4851f03ea171a3e4cc7719e6146a39ac1690a29061e09d877d023a0e1c39a832f06920a643e48e67030e09c23e4c735070e049448a813b09621f0620883ea8e6b0444092811d070e04ec1a586d517b608f42ec84b48e4f0cac29588f08d831acc1a6862b0c4a34ba359ccf318ee1472348c64307d2172a33cc6790a5616f233cc4cd1df51176348802308b9187e609842d181116963218c931d45109e21385a5084610b46074427980e29ac2138c048c1715fc2d345f7896216f22d3c5a71e323bca1b8c42d084e2eda1aec57f1d31090e2398ddd0035062672c89b2827706241ae8387048604ec6678351069a0a1c198837107ba072c752818318bd0dc61078e5886bb06241c3824302760454086811f1916182462f80650136026404e832307ba071c2e3828f049a0d741b888f308363bb21aec3870276090c0328863004a026c04c85c7048a37e4147807103120f1c0ce89f906ba16ec49c45c7998e32241e34243848606260c4852289db2a7c5088aa4848713b409d8387048615ec126859a89db13b42de813b09da1b842588c83092611e42dfc07b096d13b609d84ed0147045405144ed89da0e1c3aa44ed8bb20e1c09d837110c616044aa8ef9094e12c475485bf04f209142e380031316292464c895312c225944ac83ff09d9171e225821f08f201ec78445bf89620e1c64b8c890c5616fc23c83f700f631b22dfcea90962008c2248ddb088606ac54745bd931e16f4215842d152d16f6546842f188916de40c8aa3114916c61968c9d0f8206921abcc1706ae1b022d2ca6d083e29ba25ece1f0be912d615080531cce061a227cb410772103e3c1836e841716c414c413b82762b0c10584f08813320c7118dc28743113c050437f94fe291a1b8c26f06e1082e09d8189823a14a20c3ca1507b905c648a8726827712f41c381870276331c1a58c8906a218ac3128629065e00f46458f4100a205c40bb820b03123794641844b08a23ab425a88f30bb23bb20c4c1870416342c1c3813b06a20d2c314803d097a18947a08177198e32246458171065e01442ed859f06fe320c225845108aa12d41d083dd075e32a476085f106ba288c2fc85cd05062b240c4873517510e8614a827d0d85))))) (q (q (q (ReplayFast.packedGroup 6 0x257c04b895c8863015c3f284b508b23ab428d83890c6e19343a38e29009a14941d18431126d154e51082c4896b015c28d8b1d063a2874157807f0b3615ec6d98aa703320f341e987d3020e071222cc51b00ae3ab422c854d096a166a2a6c19d19fe166a292c971130a1ff44c3451b80ae144675684e9809a2042221c3a9088513661d288ec897b231c44d87fd117d12d62be8db300fe2ef2254c3a3110d110e1d1888c8863242c49088f5126a12fc39e425d9d8a21aa0fec90b1976248202bc417143a120418e8e29163a314414c804d071210c4258838d063a38a416380570c62192c023874d0e9e0eac394871d0f02214c41787851086216c3e38859119e12ac684825d0bf612a42a681fd0d922f1a218c417163a013415987fa80af20a447f89290fc2194425581fb00ad109621283ab0ba510963e583ad0f85105e02685c288271cfc420440f875a35021f8c7371add0f1622684ad1d920ed624b847287430eac40d430580f201fc78483048113031c044809b05890e2e5f6839c871317346d380f4870f31bc3a0437b8afe31fa1bbc44701410dd61148d8286e3252c37d894686d712c45f8435192e226241668978869f23643f787f30df62022043cdd3010d0d3644a86fb11410d2e2e68d7101e90d264ad837109d10cc65f58be3105a04da197c26704d60432196c52b0bed0c2e207839c861314945fd43078ab20f12074c5bb01d23bca182c5bb16223bca180c4a31d910be63e88cbb0f9d0b0e6ee8dad136214446fd429f8d4615a42168b4284db29d4605842d1829094e5818b0b084628aa126c4ed15aa0b4c103424b9aca092c53584291809092e217842114d909164ed8c6107f108f65898478845f1034764420b9dce14f20d8c42f0862301a094ca3102522cba0d1c19d09b611542a041898b0a03a616180e8830f026c04e861082e32be40bd81ca82cf3bb474d8c23084a306a0a2c20b0545031e06382de827704ec0a289c282cb17d418285ee828b0fec1ff89a282770ff41ff89928253108c598412588ba0fda08fc61f14e1046606682e4822b3b44600410d857a29ea051c559014504260b283dc81db09e45fd40e9889617d2060c7590a79028e4618bf8811724cc1d08ac080a70f6c0e3404d870e014c09d84f9009a0d4c6638ccf0b820cac323828704ee322c1ee837706ea0ebc1dc8c5f00ca0a3c304814919b20c0411e809d076a32a45f78d171b0239ac479808b0146177c5d28b8d1782154c06040a3883e2e1c61082f91859022e6248b9118820be4619404d809a014c43180230116083c4e581150ffe356414383dd06f6072c57c81c51356273a045c8630032008c029813b18be0624032809b01320c8c1ee85c7078e071c122800315d2067452c80518b7629ea026ca4d009a014c09d82451bce0c743038f0d0c4a18a41978c8b00a20f74045829b16520b9473c892f1cce21bc62f8e0b082205dc42b404d80a6028c13b8287007e08dc09d828f047a01344ee834d0c5618943148331122a3394074806301da04342068ddd036223cc084410d821a31ec63c851a821b32a41d788f31a160dec4978d170be216dc46b8ed10aa62b3420f8c2c81db0f7457f8c7b18f2146c4018ddd034503a60298287007e06240328cdf07b9013609d805301460a3c11e8277050e00fc6858c8b069203a4076864311e604340ab806302ee34b40b381191abe14440264119827614746398eec821b190c3048065013a04342858417004613c4094410d91e604da076c053014600fc09d823d01d20d2407681771a5a059c6c0851a81db014c051803f027608f40748349050e322c1ee828f0c120194681809b013202741e38ae911e603b40b884170a56146a076cd81026d028e1a5805306a200f448a832f0c4a18ac6458c890276022c051829b07ba399c183877b078e104446640a381160d2c0298351007a245409d80cd04fa0194672817711e62fea045c34b00a60d4401e89151916322409d8283052a176462a83dd08220c2c1e380991d26215a029c05319b2014c2e0832b0276191c07683871a0e333c086877510c6360429580a30dc1014e1c3805304a6014c0768d5900a603b41c3813b10c609146f3831d1e16008c26b88c10c4a08ba029c38714960464076838701160d34092805303763a02029c13b070e03b41a6810d023e028c1a583dd0776051436e8052828b135c3d1412581da0e1c045834d0246378c08c813b024a14ac2de837b1aa2357424986b2824b03b41c3808b069a047c086813b0147176478c886281170464076838702760cb4092820f022a1ffc051817f07ba072c0a28509008607141e389151212026c6c684490115049619783310c4a18ac076813b030e092c29586010bee19e42498125096e354420880c91e35092e0c383310c4a18ac07683870276218c30084110bb108be14c86010b6a176208cc187023203b41c3834d023e04346f1813b10c63c6408ec52b1cc1046608e81870231088611789c082330d24196833101da0e1c09d886306360c8c1258119041e05fc0a281cb0142255c3f889ac830f2e9c076416987fa0ffc449411d870e03b41a5813b11821ffc4388351021a0466312862b0a5618044a184110bb216f2088c44b1a9903b60768301023203b409d832b0b82331c0b4838719b208f40888187023a1da20c3c13b0b82) (q (ReplayFast.packedGroup 6 0x1d1c396874d0c6203cc5d1895102d2271c2b88c4d155612ec12d865f1772150c6dd89b684b718c455182370ae21c9416f8653054a2a8423185e482d30acc62c839f0bf206743b889b680bf34ac02f8746823f08dc1d786570b1d017e4ce8ba31379000602f83af01e634ac32f87470e9a1d3c2a187230de61ba438e800102d21ce412d85471cbe151c070c43311f5000602f83af0cbe150c07980e1041e0c6c001800108820ea4318811f0a8e0d32000c19d1b762864000431b8882162c1d18350823f228c37d889681c30ebc32f85430c6203cc070854706360cb41a683a9023d0cb60ce870b07a61e4a18dc44107520e8c44182cd1109017e02f816904b603cc001817105220ea425e429789722a9a148cd2b0e9e1c743a686e90e8e1bcc391843311fd096e687892882e31d440908dd282d334ac3a7871d0e9a1ba43a386f30e4609742198169075234c20b4cd2b0e9e1c743a686e90e8e1bcc39185c7074a21920b3c19d0761047e48182cd11f50386687884e80bf03cc328874700be173400183a904b605a431b8c4d0885017e25880f300be0e3410783dd06460c6c1b8852302e202ac1f588b318de140428685050a163b1c3a088ad10ee17d202fc11f0ca21d143838747096214ac14b80e100be0dc4149829106590386295858b096203cc104821101420cec1c38e57069e1564690849f142603840b38283161a17621a7c52b0b160d5c1a7438788a61ada19dc9db029a0cec1ce43579c3a14742ec84a1120d017e079858b076206740ca89db1cae017c2ac855f1a42088c24f80e10bdd017e0ce834f13b606741c38c7d158e147404e839b18de0aec2f78ec90c16318c2d7805f06ad0ec61ce833b0f250e1e70b819513b631f41c3851c852f03cc2c580a5196a0e7c1cd819d13b618ac31288031cae0d3a08fc4b101e6047c1c6820f07ba0c8c18d829706e32fec14a8754852f12c4291817101560fac4598c6f0a02142c7638de4823f12c429586510e8e1d343a787230de61ba438e811f052e18c41d88370852f25ac2e383a9184622242558882823f2f4460b8297023d177e43984ee8ba7190c28f8627164e0a0458645cd8e4624dc2f08e5711f1171e477843311cd0dc6325874f0e3a1d3437487470de61c8c2c58371113e10cc1d188da8ae7133c6e08ca518e6032472a456590ce227443444b98576138a079c5d501e5046e462887b115e18fc45b40f3809a105c1a385730ff603cc69587470e9e1c7438683ab1252046c490854709721f8438d81b3122d046e69583ab12521d3c38e8dd30b8e1c6c08d89170a921ea443e85648b8f1f840eb81fb1b5e2492079c57301e60eac48540f38f5603ca2b9c63101e634ac3a387231c7e08dc20b83470ae21d3c38e872d0e8a20a44178327063a198c16f84bb054a29cc21b847310a6129c72e85651a4a2142079c04d01e624dc1d580f310b5086631884bf00b632ec51b8a770432198c06d810107c61aa42b9866082c324140b0446b875205d21d3c3a9105103ce02685c301e634ac3a28c5b0b8e0eac1d3846a8b8f34ac3a28c5b0c62214442987710a8e17e432c83af18b21fea288c7710a221caa079c3470b861fec2268ebf19d6189c07945c1856636946d48dff0d0911ae48e88e4874f20a44908929074e1dc45dc846b11e916e64148921121624a465d805b035e375a1fec4cf095a37042fc88b4868f01341fe83470756210a1fec8ff068f175410e823707fa0d1c76145b58e8e1c8c2c8c3fd0b2102260448bbc89d71004275454d8bf217ba10ec54d009a015c10e454d8b6a15341d58853108634ac3a7871d0e9a1ba43a385838de61c8c219454d809a23fc6958747009a160c2a645b78a562b6a2dac58301e916c632088f48b0701342e1831d00261fea12ec9c504b908d62c182348b5b32f44f44519893a14622d3c4d109e116960228d5689df043c2774339809a3cd211ac339046915be19d8a9481e7335c0794569813a2b8a0d3ca59034d110622088fe8aa7004c3a48bb500fe154c3428da90c5216ec0cc8dc488af3afc6d484568a4b1c8c2924561859215821d9c9911bda26521a7c34f12a226dc1d989ae8aa70acc675839f18b21274596454d8e46178449b446b875e17e462c4441859a242a219c56f1a1212ac1fe85e10a8e152423584410865149620088048a3710042c8425f85de097a1b4c9f109aa0da2288c5f919210226020808886d30da428f44e9870a2fea25ac6270faa13d2185c647061512061c18524826b00540908aae80af015c18e81348887110c49b41358a2204d220cc333077237cc1e4830a826b015c18e841680af015c09a84b50bae372a178c5a71de618ac208851e826b0bc43f282f11d5a015c2a682e509020b7c09a822b0a3504d617283b907020f744ef813485e33ab402b82f108320b7c172838109d2334c1ee8c5f037a0a645a0822a89d30efc1dc855288333ab427482f082e305dc0b842f185e2148c2a682e5090212c42cd8419142515761dc89ba8a9b0bc47568057096a223c19983b91be60f24185852588b20a6225ac38100ad0bc6756805705e212d416f82e50456120428dc381053112d602b8ead111e0bc619983b916822d9417283811b8e0f7406282f088b30e0c1ee816b15d910c61048cf680af015c3f2804d0862204c2188ead00ae15344a889671292) (ReplayFast.packedGroup 6 0x3542028c0f3000200240b0858b00a2051403d8cbd0efa047408785bb023603a41ae84df08963172074c169030e348a03dc001001203cc0a280510b16133465e81610efa13c408785bb01d2085c08e813319a211ec23981bf088e05a42cf86431a3601ec11880a114aa17e433683d5075e150c0fb850d07d60a7c48c83d705ee0d2413086bd0d9a0c520b4c5d9048504ce7548169037e04ca0b4c1c7195e05a208ec11d00c90146079800100120584028805f00060a5c26889e882c304844e641138bf207641ea405f88d63662028c00901e600041d7805100be000c2b983bd0afe044c65781a70be217e4336407b9ba218b2028c00901e60004324805f00060eec03d89cd038a1b940cc805080f7043c09085bb14f60aec1c98c531dfd017e1d7805f0c620584325405f801203cc0008117183a017c0e28d4500f607f40fa8003033216ec08941fd81e600040048117038a1b9402f81f5000606641dd805083eb03cc0048117038a35140fa41618e8a1b4c6cc83a902c223942d8891683eb2afc27a416187521f82004c0f3000200240b081c3041e021418e8a1d1ca208dc32887470e4638fc49b861b01ee07d465a8cac83eb1c8c71f89370c360e8c512897683870844104831d1ca20ab40508447187d05860798001001202140e381610dca059e18e8e5082c303cc0008009010a05820b2cae115e9058618e8a1d07ba0e3455640098012051640880f2823b033c668411b843e17c415d8ef282273c240cb405f82262732004c00101e6162c02f8009041e04742bf811a823b083c1048211032e3c2408dc3d9023902ee2fa8bc308e5002602f800101e6162c00486290b0e15fc7698081079a0f4405d8f3d04b102ee763829a8103161c2c2862907363acc2f6847880c711342e7400980be03cc000811f001206540e280f701e619443a386ff0e1a07f41d488a9118e14c445f400981020e34079800100be047c32887470dfe02ec004809b013a01ec657832300c608340e183dd01ee044c3728a5514f605140b385648013017c04080f3071a00040cb85f91e1200241ee83af0cd902ee32887470dfe03cc1c68001023e0ea405d809b013a01ec10680f703f902ee0cb8f0900120f743428d330769002663880091cc9020602f80f301020ef40ca83b0810303cc000805f023e06b432887470e8a1bfc369808100f632bc19181cb155a06644ed80f70ea614ac05d82f9109a159456a84ed040e18dc193875b19d20bb41ad40bb875202ec12683ff0fb90206079800100be065c78480810bf219443a2811f02ca21b41ea866d075e0cec08d81f50e8205820fac675073614ac563411b9202046a0cbc5f10bde32d41bb408187520004079805f023e02040b2c55f1a42390a040c081075e1a1433684470a99020608f833b010217bc3a085f907aa243c0b0c52b0a3902062258447014232d433780810ded047e22684ad0b9206743f3871480bf0004079805f03f2047c318864f0e9e1c740b281611b310596313844d1b82353c0de8d5d08ed047e0798211041207e4000811f0ca21d3c38e816504ba375c254886882cb19443a7871d02c30ea41d288ef1bae23b208fc44d095a3af40b28f090ec62f0c00b8ec90a7e39b4729405f800205844978cdf00be189c310857f1b3618c468b864d0be61d1c226821880bf017c49780f3023e113425681971e123b220b0c00101e607d404c807b02c107d60fa86310c9a1d1c07980010432189c2268d4f0f2a066c0b080810b7507d60fa8001046a0e341ee811f089a12b425185d108e508d6079811f089a12b475e81650ec600840f7879283eb00040fa838d07ba08d43138dc1023d08d600080f3023e11342568197001211ca0fac00101e608d40fa8197023f03cc32887470dfe1c3408f8651048a1d1a0cbc44d032e14fa11ac6271b8218c43278747043303cc122870d0dfe047e1d4811e83eb03cc000816102d207d40e2879301ee008470380e702ca18bc326874f0e3a1d1c38686ff0e8a000412283a9046a0e8c426806911121e1c4428887064e0862122c70d0dfe03cc122886b10ce14c443442458e1a1bfc07983a504ba23a429888ec83eb39943288747031602847718437089a07d411ac44d086e1c341d483a3111236e444341f58e1a09746dc84d910d105a66ed85f502ca17bc15b84971e1218420b0c1cb038e0394099ce550355047e1d18887111214c4442405f83ea36fc1e340398cb61a12000c0f3000234ac3a3805f0e9e1a943a28c5b0e9a1ca439687230c6205a447f8949064e0e8c4b8811f134e15c46268aa310fe2aac25d83e5068603cc27a81170fde048411b8039134e25c43d08949058e12c4294825b134a190c4398235145e10442ef843708ba0a9c122813302c1096e31885fb0e5e16a46fb8437080613220b4cd2b0e8e05a43a7871d0e9a1ba42c1416980be00044948d2b0e8a316c3a3872301e626745a8811f0bc227d208fc5530566047c18e8553056633bc123823b073e06fc5494167846e186a02fc31b088234ac3a28c5b0c62000418e80f302ce0e3410783dd075e197c2a1805f1a4e05a20b3c05f1a561d1462d863101e6059c1d7865f1a4e150c0b4c54702d21bec4ca8e17133105a64d78e17136d059e69587470dfe18c4079816913221fbc07e84390766266470b8c8102cd05a6695874518b6))) (q (q (ReplayFast.packedGroup 6 0xe0415c832318ae33f424c80d103c30a541f540d1968206646f982bb0666065462b84511de6126415c832319fa17b471a800f1e3e0ee46d38381009a03440388e610a1e0152068c38100c2165a007cdf3137e003c06883db05123cf46b881e081a337cc15d8b41001e38d42f6838106663c7c02683b919a601c402a87690a1e093c730400f96820ccc11183811e3e01346f982b9137e0ee413283dd067603045768dcf04f209dc007802f0426283c22989e101a2141c13140c19be617b419982b9168229e44f8853908a603041098a0e84cb0e045a083b904e6050e0cb836f028629e42298c56832f0ee4199830b032d098e1808cb0822315e450b82b30222137c2e0425d898a153c6b0424d863a092412e424384aa0ad2120c25504823bca11cc6210c5209ec5724235844e3b2a106c04f00da121c34541518a1a05420fdcdb7101d05c60b88421085e28d20f0c225009a09620e5cdc50c523afa0e2c7470e8a1c3462d8510836316bc71140bb889a309c0318c3f017503c61ca80f0831f09b40d88a6f085629aa0b8cb3b085228ca07ccab31412108c55840c183ca096a051c4970c2101c60388507070200bc227806b0a522fec0518c5f052a0a3c520894f035a0ca2051c38100d601c42948a63014612c471240a3870214a42838bfb0bae0d344074071870201ac01781710a520e041be818f014621142bc8070805f01ac017828304ee1672017c0f900d60e040e285270256298c0d680c10396141c184827f04f210c45d68b571dfa00bc57d830f16660f4c0e08bd11572073e4f1871683970e0413780a3108a38d42bc832e831f08641b540f980d60e040e2852714c62b6c07c850717f609fc13c8bad00ae2d5c05c81a91dee063c71a876f173a1b1411c40f98a4e09bc1358267070203e40c788451c6a15e408680c195a603020e2c06b0a520cb20d3c28f15b9063e2ac8bf90f2e243c07e87f682e3188c126412f843a08d208ac0470ab2230c08a40d197aa2ec45338beb17fe2af457e8add05da12340f08a7c81672dcc2468b7a80d70e0429480b3035a03441e083b91cc2167c322826f02e204bc0358c5f05f22e6419b81cb0ea60484032824306460a3c4a7406b87022ccc0d38b7914c6063c05b831d13ca315c5ce847d00d5069e0e881cf15f61e0c58b418f86a60714496412f87022de41dc83bf06a60f3c5d682eb04c61af4366812f18be39644a7412f96f22eb41758a63053202e418882c71c3e1db452240d1870204ba059c52907020d4c0688c5f1572063c1df83c10772248c59980b1041a167c322826f02e22de405982c7063a2eb417581a681670e041a982bd173a099435e86cd01662eb4143829516ae2fec167850703f508362948e60831f0e04294812f831e3982068c529070239841c083530c8a09bc78f8171031e0efc1e080d1173a32a451f8303058a0c74493837b125a16bc618876481a3063c1e0838104de2de478f8a6306a6339c35e86a70d9a19c40688b3300ba2b6c1068efd025e049c5dd8041060d03460688215018a2eb40598ab8831f0e041378b790c8a05c478f859f06a62f446bb818f1c0a1e0c18e89e50d7e2c5c36c8b9c86af3b34032435189ae177428f849b0abd07163c181c4869f189c50b8c52823b092418e8a4101060474787829b053207f46d9834e823b29040418b1d0c8e099c13586df023a0b146d9833313e22a0216ec0fb05b90a6e323829a84bb3bdc02b411d963a0dcc16240c18492015c714831d163a2904787825d086201fc133826b1c6a3b9c06082c5033615e408e8ef2869f01847798af3051e166a1a6c00f1bd211ca1a4c32f0c2e043219dc0430e090c6e224831a8313062458f8eac865b169c4258e0f09e1071677e81c48637136c4d589fd0a750c560238314840f191410343159da22f3208ec455028a0472180c65d16bd08f611e84b085f33bf40e542b78a060db2153c585033216ec07d807f0e910a7e5b3864708310a6e19b8b6084c3075c52f41fb91921f640fd881c83df0cd40f7425d8ab2230c25882190a52310a12dc78301810936313862b125509162d388bb024213da121c70f09e1083619b80e3041908d641588f7075620ea09dc4b10a4604ea119c3331b4902ee72a80bb0b7e329209dc13b0432308a10fc4b1043223cc2ec8c46843324f44fb40c78462031a0f7c23b121901c66e084ad1d7a353c03881ef0ec508361378b98830b29e463489e10309081e5cc80e3137107f619a889883ef28e449b41f5856204720e1c8d11de504d603f8134831f09bc32283dd1aee1e2c0c741a7991e0c420cbc3b90d9505c6010833504ce26e20b4c2df04560a620b3cd11052e05862258472828b0c042f7411f88963bca031c0630c4e047a099c04d00010476385802682370f3414b4107875e05c449040e9810a28740e18aac8003175400040bb8152111c004823280a3072c0e38107139d002622383b4800303cc004800100a2017e61f807b0f3900260798009000201446f8810f02c219443a38c3f00be112c77982b102cd017e3ce8c3f092210dc6f880f7010a071c396805f032a0c847288ef7054a08dc539861b126d017e3ce8c3f0922174425b8e511dee026c332405181e60144004800100be000c1e980bb0c4e16146da829681770f4c1088209032e02ec3d8844b07363c5c271407b8922) (ReplayFast.packedGroup 6 0x2db4678868d16de19ec0f8814d029e39dc15b8b7301661464027899f05de2dfa04acb710132320c04a40998a1a02562108b7280ef008c523815700161d0a011c1f902ae01640af815d15b22de407180231c9a14340a8814f040e029c20d407381462dd2011c05903f22de40118b7b02be2b640ae80b702ae01cc554807706562dc401580591c9e10b42868c8316ee31ac3c18b7503ae2c540d680a280ef01640fc8b7902be2b640ae80e302ae0252039c05903f22de4011815f15b2057407180b70092055c0398077012b0544727407783d62c540f88b6f014a01045bd81d501c60ccc19a832b11c2052c09381ad041601dc5b582f3072202544bd852d16ea0fb472740958a9e0e4403481910d56025203bcae7057901ce314862502ba055c03b892680472c940398a4680172de40058b7700462df42158b70804705cc0058b77013a008c0d885af16e2143428281431bba2bc45bd80cd0186032c5ba84650272012c5b68aa9164a033c33d86eb0ace11fc17485db0c262daa011cb7f16e2008c5bd800b16ee1214056842d148e033406180cb16da2aa45928469019e158c0c6402380162ddc2428173015a027404c8e110a0a2dc45ba8415085a01b423180230032291c63c80cd018639dc5928b6d15522bc406782ef00960744686417380162ddc5b98145883e2dc2069c16f15e1033e019828f169d002e06480cf1552291c0698d6f00162dfc0678a4701922aa404e809b0ce21bac0a28b7b1c9e2dc42178b7d0b5e0f2c6ee860d07be2dd42ed8467091210fa0a2ca471c9e2de42828b71036210bc5be40d588c212c2069c0cf148e034c5928b7902ba02640ab815f15b23bf403bc50d1c9d002e067800b1c9d01ce0ab815d02be14240f98ad880172de40058b7b16e203545b682ef019e291c02480c9155200ac0698b250a0a01dc6418b750916119c3a58b1500e635ba005cb7901aa2db417780cf148e0324554802b00ce034c59280ad091e0754727800b00ef033c069809d0132055c6c2815c80e719cc33e867116e203545b682ef019e291c02480c9155200ac03380d3164a02b40a285990d0e2dbc0e88af101d601dc2338b750a6e07fc61c81ad00e60e5c5b5407780ee01d416581ad1c5a2daa0a2c48b16ea14dc7954143948e2ddc09fc42d16e1044e0cd84dd1a9d018e0318002821b0b9416f807f03e903b626884d301f5034615782bb0005030634083a90efd028e1f18467150e2e8403a408d802e36f2040c00f000501562918e60805f1b7c2bc804d001e015403886470b563ab458f84d7005e379202aca2100aa0e041be84090af2003c1a4832f021a04fc1df82fd07ba11640fd40558af20e04007880d03fa0df4086402f801e06241be8ddd1d5a2c7c54583811d5a12c414783ea80533bcc47084ca801f00540148b41001e0e041dc802f07ba06f423c402f802a2d040ca8c570052005400783b90102002600485ee8053005471a800f07023c7c1dc802907ba02340178055014609fc75b81130bdd028e2ac81d917fd01564df83331be63c7c1c083b900520f7404682d11b9e065c13f8bfb0a1e14243b98054805f0ccc1dc8df305723c7c1c0800f002a38d401483dd011a00bc2bc8dc3028a028c10c8bf517e609fc46182d1032d00be78f80151c6a00a4046802f1186156410f402f87720e041ee833305a2373c0cb8d7304fe299c5fd850d17d6108c5f14029968200540d683811e3e0ee410781bd032e00a4017808d969623ca017c4b1011a00bc13c8277116500be10c8bcf005e2ada046c27f04322fd2014c4b10051015613f80d117fd00be5aa8cf1175500a6283833307020ee40268015041e01c46e78df305722d041088a0f032e06f40078f1f137e00bc3b98e630a5601341998015041e01c44df8df307720aec78f8381001e2d040de8197057208445078dcf0a0e00bc3b981ad01da0f6c3b4802917a22ae40e78bac805f370c01784a50a1a3982017c1ad0a261424076802f04fe09f42cb402f805e0a0c3b2402f97aa300c55e8bb10d622d6a00ac333001e0e0478f804d1be60ae415d89bf16820ee402a83dd011a030410e81431b8617bc12c8eb715ca00bc00a803f04f21ae46a385bc8287141c1c083dd1596078c02685f90146061c10a82d10c6219343a28c5b0caa2ad4207883f0a9220f2046c00f07023c7c6f982b9011a17bc0178d4708e50236051847280ab01344df826300aa003c1c083331be60ae404682c91a92315c24f8473043a0a1c1448596811b141c1c08b4107722ffc144827f043a0dbc0468a7880ab003c1c08b410772150c02a827306de1fe429d8a78811b003c1c08f1f0119030602689bf04c5023601783c480ab150c00783811e3e37cc15c89bf005e17bc0518473043a0134131402f8c4e188429d8a80801f0e0478f8df316820ee41c787b10446003c01783db011a0304017805507022d041dc8142818309fc6d380c10a0e0346601865317a9030606084af1805030632984af17a902361a98bd318022d6459a81d305f60edc36b86bd02e62dec13f8da717fe141c257402f80aa003c5a0833304460e040268df3057226fc1dc83dd01822bb46e7802f0426283c2238453011a08744618b59175e2aec16988d680ab2d0419982231be61ec42f68381009a0ee471a80d119a601c402a850f129903465a081951be6)) (q (ReplayFast.packedGroup 6 0xac5ba8b7307ce121c0278037164a01b4002837f1c662dfc0198b7b03be003400886990d42085c37686e7087e102c2ed8e4b0bfa33ec05c80af16da2aa416b8e6880932bc45b98037164a13ec5bd8d5d06fd00ee01d80d516ed00ee0158b7508c62dc201bcb71006e01dc554807516ee158c05f802b16ea12240ea806d08c610b45238c5f0856107c5bc8b7d16e605bc14a828f15e22db4025825f1cfe2dfa01bcb7900762dc403a81d500562dd40118ad9000a017401b807b155202c42338407012a19fc33d867d0a8a1a6c17f8093181a01245b98af1148e124c07181eb012101ee02e8b79007601d40ea802b16ea008c56c809916e601ec106869b011e393a01bc03700562dd45b883e300ea122404c8b7301261bb41fd843c8133002c6364093807600ac5ba807509120754036804f00f634da02ec03700562dd45b883e300ea008c56c8b150a5a0b0435686f107f62a1a01bc02315b22dc401b807500562dd40028093162a036c0d7852d00ba041204ac4670409024e5bc803b00562dd40118ad900ea12240ea806d001612c425b846109262dcc027807b0d1634dc34d867d080e393c554808f898202d4065407b96e202dc05e8a4700f62db202ec355058100ee5bc805d148e00ec005809516e60b9c24980a1011e2c540f68b6f05da0bec0498b6c811f017452380750076002c27c809516e631ac00c806502de2bc4047802b16ea2dc41f1802315b200140d780dd0dde2a1c23080ce812b01d401180b509f6028c04c8b7880bb016401d84f916e200ac2178e4f16fa124c20d85af0b662dfc6c98b6905f60bd45b785e716d500ee5b8803b15e201745238b791c9e0b9c00584930a1a106c2178d7516fa2dbc2d782fb16fd024e7468b7e80bb00ec578805d16da0b9c5b88e8d16fe0bec5b781f10e762dcc03dc29508422df202ec00b05da0bbc5b78d5b16fd00ee04982e700562dd45b883e300462b6401b807509120754036800501b2303400886990dda017452380c1155200ec03d8b6c807700ec10b802b16ea0a1c5a7821b16d60b5c71782bf08c2176c21f407b80160bbc6918b7e80bb1a7433b805c80eb2de45bd807516e602cc0198b7a80ef008c56c81b7006101d6282849f082a0fbc01184f50a4500ae0158aa900ea2c940118ad9036e00c424880cc805701d4592807716f60754015847116ee01d4592807716f6158c03d80bf000a080a03bc07701a62dca03bc0eb005700ac5bb8b7116f203bc03b8505012901de015807716ed03be03a8b2500562ddc05f802315b200145bd81d50ac606e403dc6af00f601da04cc09915e101de5b8841f01dd01d603a8aa900ee1244238875680ef2ddc5b88b79085a291c0bd807680f72dc45bc8697083e2dcc28280e316f501de03a8c5f155101d65bc802315b201d40bd807b00ee00c203ac13909f2019c5b88b7900462b64002800b148e02bc03a81b5162a393c24c83ed0a0a14345078b7b15e20b9c06c81df19f6123c2178b7f07962df203aca47015e393c018813900462b645b8803716f23354282846116f601d46cb80e282732de40818c831c9d040e0bd852881df320c5b940eb88e202ce0a28b76806b0f4c5b7403196ee008c56c8031000a2dc42168035148e19fc34a842b16f22df4059828f02060d0c5a740b380462b6406c80db15e202cc58a40e380462b6400284f90a1a38e457840d39c222de2067c00b1a7a237463340c180462b6406c81b70062001460686990d3a1a4c0608102819b002c25b40cb981a2bc202ec02300ba2b6205ac4f909f6028c3c18af0814713ec0698b78812305bc6b34073809a049a034cc6d16ed00ce0058c7280472de45b8802316ee002c6ea842d148d00ae00584b280472de4005880b18da393a002c023164a002c0ab803316ee01a40d68023164a02440dd8b1516e2001455480a3148e00ac057803316ee002c63984b716f61244039409180462c940198b771aa2008c59280a3148e2b640ad8af103ca00140198b7702ae125424880911b1a072407581ab032e276a051c03316ee055c5bc880b01bd01a67548214800b055c065803316ee03342388b7508c2008c5928069037a2c540e08ad901b606b40ab815b15e22de405a80a307a60f6c5bd8b6f16da122429682ed01720012066c03309622dda065cc5f148d01a60118b2502ae002c10a8d53148e01240198b7716e2008c59281cd03c607a40f381e5162a2dec5b78af100d2056c56c83db13be2db4230847101720bb45ba83e309121a2454340a383ca028a05ac023164a055c0f281db16f6028e35c850901de096c2ac40338066055c62f813f148d02460a9804d00e100ce5b88aa9016a055c0058469083e10b42158b73148e2df41478065052a2d3c00c8b6d05a600cc1e5868316fe199c177831280ef06b40da85331629008e0ab800b0046291c03b8af102b2028a03bc023148e01dc0488b7716f22dc4059c779012b107c5b94091812a2df403b8023148e055c005828f0c12317c14a8b4f15b22aa45b68067016206dc678868d16f22dbc33d87791c26356c5b98b7b01662dfc02781d50121025603b8023148e02545bc40a38e862b6204ac77916e610845b840778046291c0ab800b00ee02545bc40998016025620e8d3b16f62b640058b71006e2c540d78d0518be2d3c55480b101462dd404a8b7d052a) (ReplayFast.packedGroup 6 0x32c779845507da11440298c8b0eae033428f81e906a103361b083ea80a7014c06080b1066a0cdc065804d0efa3bcc1f68147024e133422a80b70c52071c16c80790be20334323836d0dea147a066c0b100a6133406580c1066a0cdc77983ed08aa02dc026877d028e049c0e382db019a0d841ee40cd8162014c26680cb01820cd419b8ef307da115405b804d0efa051c09381c705b62bb41af83dc80a7133406080b1066e01343be833501963bcc1f68147024e115405b84510c5203342f882ad0702014c172807908620282029c2d700a503362f58d6c819703040588335066e18a42fa8ef30bba10342088eba818b047c779871b187e075a060c77d008a0104060847908f6111c78240c1809a02c419980bb8efa0114090812e817317c43f185f4816f0cdc19984f30f1a06aa059cc5f02320192058c77d0c8e013473185870b0a02c418e84cd1d163bfc09080b28163398c1ae80e5029215e427c82c71d8e23cc05880b506a60f341e98bb115fa2cdc58c80bd027a1a7c333831105d20bbc5cf85e9180502d61e882388167075c6648f27024d02c61c08dce815f089c1128b1b1941028e342839c813f163430c84ea813301340474097926e03d471f404b8bb603d404c804d0fc2025c02587230fae20240998e3f046e0e8c00987ea8133013402587d7049a2d4c3f040978c62176c07a8a0680970e942ed82c7009a012a027c171009d025631b817c8127003c14f40918706389a047c0011275021e0f680f080f7190c17840778c8e0da203ac249002501a62838d2a80c71bfc386853480631944516826880270c740098b411be63c7c1dc8381055e0f7450e81bd018a078c03182151c4e1204034821d01ea0e047138f1f1682148c02a84e900620a0c0c2406982ae004c02382c71da204545ae8bb317ae068417683e114d20184141880100a9018e06281bd03c608540238063043a12c410c8ed117ed018e041810b1e3a176463c82a280bb3c0430d404f968e2cfc2118a3a80971f841d487cd00061092024c00f026500ee199838a806b15ec2cd402d97822e345848b47182219ac544402b8f06384c6c440278e360982011c6e505c100467848b20800300ac49b80010af2009c4908011121624a40118cca805700ac01380110bb603d432887470dfe1d3c38e870d00023cdc56985b880570044494890b004e248404b88fe804f009c015800100ae092479b402b804e000402b82490056245c436801112160eb42638928805721b401386310002015c494802b0a861e446718a830b860ebc0fc81a31e7a0a5a015c86d09aa2a0c6dd85c2804f009c05d8000804f03d400080111216009c0158829125234ac3a283ad18b621b401888e50076245c016819f1dbd00b63f8802d006e00d46f080a10642150c03e8cc505ca0ebc121403b9a5613f43a7403785560eec1cf402d834200c40168035056a09041e886e505bd00d64d58449063634046c78e6e80630ccc5a08df3077206840cf82af005a0ad412b831a805b09540418a1c80572b4c03140278ff60004569817480030044485893107fe0002011c4bf03890006008890b126200042838a0a802300440118027068e24c2013c0110046087412485c30047008c498834b004624c401586df0022008c498802711ca18dc326802b0e8a1c1c02b886d150600b408b820f0aa2297c79e811a805b239449480110fc200b448b87a909ca041a016c79b0a86151c70b8920804f004449488ff1a561d3c38e802b004e3a7c48b4027804624c42bc801100ae24a447f84cd0c8e16ac3ef82291a12150c2a38027124100ae0118931049a3cda011c0010a0e24a40088290802b24dc07a8c4c8023008c0088015126224a4000800f0a0e23d4695802b0e8a1d3c4908c5b0e3a39743b88dd7074a129c2fc81f910da05846888d551c1a37c4072809e8057133c08983fd1b6a16ea011c02d002100560088929069619443a28c5b0056005449084cf1b9100561a586510e8a316c3a3870d096a2b4c2888e5d0a8e12ec253865f09ea0ebc0878167031100462e187fb0022044400a8022802303d4695874518b61d1c3968937125200c449a81f7168a18cc3b884370a860042018c7fb126e20a43a383ad10da1cb4018893102660ee46f98333054a0abc539843708f2020c5498c530ade22c2018c8290e8e24a41d6886d0e9e1c7438680f5010e39f42bb8a1b080a01141a78b010062347432185b31d16245c1fb81b308922482018c04510521d3c38e87470e1a039c66481270a42245c0d98549124221e4550402d81ea34ac3a3872d0e4624dc015893109860ce2015cad31e6d008e0998930802336b4490400d841e02140e3838d063a3abc728400b93d6151c4fa4005800a291c006800b16e210b4034400596f2004401b8b250056008c56c8005001605ec62f8aa9156a11d402680310fb606b40da80ff162a1fb40f18c2506ad00466af800d806e2c94011800d1c9e2de40b580de801b003400884f916f200dc0818b2480232dcc0158b7507ce121c578803b005a102c00886990dda10fc2ed80350b3e011a01acb7300562dd41f3848715e200ec016840b00221a64376843f0bf62dfa019c39713750046578802315b200dc5928005002100b60118ad9006e2c9400286e30d3a00460ee8034801b01240118ad9148e00b401d8af101b2)))) (q (q (ReplayFast.packedGroup 6 0x2b41268e5e816b082454e40b190d2008c48d40af97c229942118be8815b013442883ab124102ae15682fd05c102a6128855a80a7151c02940a781ee32b2052c07900fe08cc19983c31b8a36a40cc85ba813b3a24020409b870216da048c59b049e08fc7908b1e811b068c26f8ee88117290c0004089876e1b6c0444047808e33ea044c0470d1d021e29480190a5501ce5f1881517d501b648d83a31301019e07e8a5280cb0ea425440638492042a020c04d0081017e159860480a7018c3ce87191b6100262238008808f1efc02380530eba1eda029c7bf008e34ac02687990f7e0e2412486ce808f1d1c39680470f7e1edc3dd80490f3e013e1d18098808f01343a386f30f321b3c036806707561e1456987a50f6612ac2364041803201aa01ccda900670acc01c40318c4e134c26784d10066115c09a8ef28047013401183ad074d008e0998023058e02047438a828047008c1d682c7026601341d48929074a00c40408269098e23aa018c823098e2082011c04d02660b1c011832901220e04049402382660b1c04085070061006e5a88928800f1df46be8041021e13340038db50046006c016c05f1aa9008e2dd82b31b523c4a00dc041021e13340038db50056006c10c84b1008232f400384cd1b6a043c00c802d009e011c0118ed1189222f4479404f8c860fa42088124805b1d7c01b808a8037048c0008007008200b41ce83af003500b600380190ebe010401b802d0116009407a8cbd0ca21d1c36880f7099a36d419286250c520d1422e823709de166c20885d904e22c1a016c041021e13340038db50055006e020800701ea12c408784cd1b6a197c37e85430bf200ac65e8007099a36d4016801b031e109c20880228037006465e8007099a36d4016875f0082340c342840d00360fac2e98022808313346da8123021e01041f4831d009d0106003875f008212c465e84cd1b6a00b4091810f0032008c00d850b1d223bcc664822d160d013e00c84cd0c863a6419e82271e5d0106042823d0f3900b664580650186071a011c7e90bb1001e18e877d000e06ec0df80190017008c1ee40078efa06fc18e82e1197a00643be81bf14820c7402081230376043c4ed82a50dca287401d80fb04ea0a2c1468ce500a606740ca83990556002c05080d7096230fc1fa80071691002e3be810f037e287407d840d013a0a34145823d0035001e67288f3099a13e4050855f015a13c428584ef086e00b4125804f1532074c0398d2b0e8e1cb40038a51170d001e24682f7000e168c2f2800a80e7011c768831504a62e5c3358a9a80a7006419e82c50136029405484b703560b0c00d40418efa048c0dd81bf021e04842dd804107ae00ec17082e519de03ec06282ad04ea0a2c14684b101ae339405581ab014e3b241f6801a80831df408781210b7606fc65e801913b6133402082e10bea0b8c52a831904463ad428b8d1d045201ea020c77d037600643728a04807734e41724033804a161c15880b880573bcc26f8a28804f02bc77940198e36009c03b801900a6191c266802b06ea360427a83810bb202da015c027048e09bc00c864700560524019829a805700645ed40278e36133427a80191cc6009c323802b18ca00ce1e68378805700640138e6300a6004c11580b505bd009e058814900a6191c266802b004e13c476d8c2b00e5009e01380888057006473180b1010e052403b8053005635e404681270a96010417180530c8e1334278850915020fe40198b3c80570064731814900ee014c32384cd06ca347c01d8e7b0736377c01582310a1a2cac3d885c48163021c0a480770032133427881210a1a22c41c080b6810f021c090814900ee006426688b10bb1021e0a58053010e0694058801700822d045de40b1829201ca043c1490032191c2668ddf0a123b6c29d8b49010e049c15a83631af1021e3238019099a14ec5a483f91e5201dc02980170082162417182e500660a4c59e407787021334124807709ea010450e40778032398c2bd845f0292373c02980b5049215f4022c55d05bd009e00b80c6803318a450684cd0fea1df400c8027066e0cd402281211de601dc04380b1013609ac0328381054102c601380450efa048419a83371de601dc043833300a63b6438180b0816f23cc19840b1804e01143be8121066a0cdc7798077010e0064032838105420d9c1ee408786660a1413982db062e0c7c0e3808b010e30e41b7407780320c74747829d06be0a8a022c77d06560cdc19a833300a6049c64d8045025d006626684f50e360064029833307020c742d2401986560cd419b80190c52133473a850d0a0a01ec2ec401980ee0e0400c4077828e009c19b833506660cac3148053099a01143be8ef3024e17746aa8449016d006619a83330c52014c32384cd0962176413785cb1bd602c400c84f5066a18a432385d904de172c0a38027066e0cac2668e75024e071c27780b70a6e1274499807706420f7200cc3370032078416e40b18962051c62f83ea804f014c1998335004e02c4022c4cd010613d40228bbc8163009c199832b0175009e470832b004e133427a83d907b60cd41e983330c52014c32384cd038233b41708ea7045602a41b78d510f3a02c40608509160103062668de108b613bc28a40b1899a3452029c647099a01340588629066a0cdc3be80c1018a) (q (ReplayFast.packedGroup 6 0x13d457a84d30106009a039c023007a04cc00c833300020cfc283858b05ca0b7c041807d055e314c54984f11baa01cc745808680e7075c7018179069a1764039405d80ba0b5c6f9405d88f2358c23d403d812a000409980690e8e141c011803d00ba02441d1897f000e3c044bb83ff1c6d024602e80950f72000202ec001075604cc03487470e5a15c401185070e4638fc11b815516c600f401f8831003220ca01fc3a3000100f609980690e8e1bfc50f803d012a00043918507007e03dc43a83a31ba625da01fc03f026601a43a3809500021cb439185070046186c1d1805d098620e202ecf01106d00fe1d58000807b00041d18001026601a43a38507007e03dc30d8237012a008c01e8381012100fe000805d0132008c099850700d21d1c04a803f067e13d43d78571000204cc0118019067e3a7425d8001026601a43a286350682198a02ec0230266141c03487470002025404c803f067e1c8c71f87ae807f021401f8a5f15e900fe07b805c807b000409980690e8e141c011803f01ee00f430d83a3046e026404e811701650276099802300d21d1c000803f01ee0e8c04c85070c3608dc19f8c95007a02cc1c2817709d213c414186ba813304cc03487470dfe000c44e809500021cb43918507004625dc2618826807f04cc03487470dfe000c44e809500021c8c2838023013208dc01f823b1c7e0e8c54989768133008c000833f012a000c09985070132317c18e82df045611641d78a2700350266011809515ea00945de4095812a008c123813303de141c0348747000208dc30d80f70e4601242c7856d013202140558cac813304cc28380690e8e000471b83ff0c3603dc5498826812b008c18e8ef700923b540004091863a004c0b44089833a059203dc001067e06a4000813300d21d1c283861b046e0e8c01183ab002620e2000c04d0001008e0118133009a01ec78f8d9880f7013409980690e8e01ec011872d11be238c1528df31b3101ee011804d11a601246cc407787f2000a032c19d1b76173c02380370ebe064c42a4059854e3afa023c19d05660e7c32d85690d09010e0428003016a067401b875f1aaa02841e984450d6d00360068075138200641c789ff01ea27bc034874f0e3a275431a87b506a63b843d482011b9a396c17d85ff017e3b3c044400d93f6271c03b89d714060134047806906660eac1dc885b0b420032002c06700ca010c002817b13a10016021806500ce00140b789d0800b01940048067008619443a686e900b2129c13b8005050e055c03d8bfb15fa2cdc09b8bb115be148c0e880bf05d62b7427c850501b2011c2418bfe80f701ec021405980b210d44e8816f02ee069c07b828702ae060c29184f901220a3c5fa409184ee0014755828f17fe2bf459b8bb1091a075406c80bd05d6011a03dc28f00c9010e021880f14c63894249806702ae12c425b846101922ae41d483f08087019c0048065046e010c69587470e8a1b4436983a9075625441938ad700f603dc098816d012a0ebc1ee88a91a52212203dc34501ee05fc10788488087019411b800b0ca21d1c03d80430b2a22cc039857b0aee35fa021c00b00ca164c004852300ce013407b81010086024410783a904920e82021c0f702ae07e40a0817f0f5a143428783eb015e08d40ea83a9030203e40218ddb099102460bf850d0251019e00480650016026411b86310492365403383a90fad023607e807b86b2294a036c24900c90026032800b0492105c005806d00120194124816280db0024005806d096215e4032804d1ae238641468121021e0a3c1f58755013a143428085050552142c113833d011a332403d8c6f045d01b6005824d00e1002600584ff00da175c25a80090122112c764409d94c21022036c09d00150196036800b00ae019404ecad300e3013479b406580ca01b6756800a80cb002c0268a1b0c620e2432587470e5a023c2e183ab163a216c42c82a513e5003638080028017002c03281331155002e005813314860192005c06502660c74005800d1dee091c1d1806d026627ba036c085009a01b4253879c80db332c3a7871d0c62397472d856b0006150c2a481f9155a1d9c003897c801718c418e813300da03d447989ef134212ac72d8e5d0a863b8400180071e22190c6f0870b12661354086820f071a08a4182800a80db12c40998d2b0e9e1c744f789a11a1212ac2a18ee10a8e001c00182211e220e345ee4065826601344984051814a1d22001c04d016e000c03689ed000602dc026805100ca02c2028c9ed026601a43a7871d0e9a1ba43a386f30e46141c02680ad063a01c44948051046e3bdc0704051800601344f6813300d21d3c38e874d0dd21d1c37987230a0e02dc056809701c20c74026809d01d20214107805119a501c64f6813300d21d1c3918507000602dc02680ad00e208dc11d8247074638fc30d898301ee02e44b68df1013a083c07440b9859a2a4c4ba4071863a27b409980690e9e1c743a686e90e8e1bcc3918507000602b477b83a3130e10cc4b64003816e01344f680ad0176000c18e80c101ea34ac3a38723017204cc6f983b90026334c0388cb3055608dc1238041025a025c71f89b5195a14944cb40c1816e27b402489e6800702dc02689ed0006012445c40bb93da3c7c09980b9816e279a001c003015902de026892113da) (ReplayFast.packedGroup 5 0x241c08075001e0ee46f98b410666024c6e383c902160dbc16a8a790212374a006c00100120084002800109c20054007800c801702040044005802a009c0058005005e01c2005c009000100160008009001600140008019063a013400a801b002e0e8c0098912802f002c002800100320c74026801512fa004e3d483af19a62092005c00500820002002c3810002018c1248b1d005e005a000c025000a09340098005004a00a400080fd009a002c126812b004500a60128005049a002c5a98000804b002c0028001009a005418e802500523bdc11b80e901ea19443a38031011a2702018c005004a0134014800b01d2005402588068053009400a800b19961d1c014880913821bfc002800b0002013407e8c19197612ec032800280530054013c03f1311009600a800b009a04ac3e280238016026c033400b800a002c126824900da015c1c2811d000a002c714824900ae0d340368a0d1442167401a86210a460092005c04d002a022c00083a3000a005418e838d041e0f7400583b913110016011800106a60084033834b071a0012011c02300e100961c2880f00c20a0c0e14023804200bc00083a911010086005802100020054040888a8043000400a8816802f08ac787401380da092402680130f790056013803d0266141c03487470e46005410e82370b2100560118027002a00940188133099e188c2c580ed002e0082012c015004e008c2c5804d004a087400381330b5a01aa012c133007a08dc28385b500d1008618e8041008a334a00bc0250042005c0208381047600a41078cbf002630e201ec027007a011c079821d0a0e01a411b87470e4638fc02489a6808f00f400a80270046001c4ca81331c6a2d044ce8789000500f6013804f12e10056099803d00d21d1c37f87230a0e011c028809f0802163428d80f70c2a0d0c667801480a3013c013802300a2004c4b84051804e141c03487470e4600f4023804f0e1a1bfc11b8e3f0b1e25bc30c8b410316266c02d84e7000603dc71a8ccf0825011e01e8027009e012428382cd12e100f601e8027132100f603487470e5a00f402a8047138e15c471a80031c760a946f940478666008c03487470e1a1c8c2838dc500a2011c0c58059046e000c21b876b0b1d01560268a90807b01343de8507004e01a43a38723043a08dc71f804d009228f404b4027804e00f404a8001067e04cc011858b168237cc155805500f602140448cac80ab0ee419982d107063c7c02a4027804600f4099805d007a000409980690e8e141c01180271dee394411b82ab014e186a013c023007a04cc04a800100d21d1c2838073046e186c07b8a5f1ba6))) (q (q (ReplayFast.packedGroup 4 0x62c159801b19d6316421b85f91b721c4c3b086550c720044014401b854e00e2007c005000200c400d87110e6237cc0078034803700c40c58db9003610dc02c800a806300c400c8df31d120344043824480630064029800c803710ec6dc852f061a006c00389bc804b00dc3af802300be01540018b23149e11bc0c9849b0b02071c3428561073e189474a82d70b960a041ee40238082009400140118afe00446d4807906420b82002c02300920014018849b00aa18ac0238045073a090401583d100fe0b92018c049006e1d7c05080a30d0a02d4314839f05b2166a012c04b009e0282011c0310dbe167c011800b0aea2b4c58e8a41054a01bc01285e30e66006437c8e82800b012402b80050006189c1f982410b35015e0248056806b00d400540038a7a000a02bc53f000501562a0800280a3114c001404f8aaa000a025c557000501260ce8002808f136c001404589ba000a020c4d5000500fe31d825c807b14a412240358ae20a9471d40319c5200a2000c00113fd00be000898c805300045004027800204ea012c0010431008e0008ed0804300044ec401b8002274a00cc0011351005e000885e802b000446b4013800227da006c0011391002e0008a02801300044b440058e16000a000c001000a0034004824d0015002600680050002) (ReplayFast.packedGroup 3 0x12401b875f00460014342849b00ee009a001c00d0016001c024839d0c5601540018025086e150c60f8028801b001c02482b303960e7c0288032800f001c006800b001e001c009801116820022008c0190876151c00280010ae218f400d861d064a1cac1ce8713075e1d845dc400f800e00b2006c2b31b8a0e7c3148038800f004c0028001001e01340478011001615c40108085000e0abc00e83d10075001e00280010316003c026808f0022002c2b88021000e151c004800d0c7a0c9c0184007800e3a2401e4031897e32e470d40218016151c004863d064e006e00c843b1ac200fc25f8021000e0032008c547032a)) (q (ReplayFast.packedGroup 1 0x10c0028001001a002c2b88007009200dc5a0875f0046007c00183af001e015c02a8543097618ac02380450e3e00ac054808f064e0022007c003000e) (ReplayFast.packedGroup 0 0x134047802f07560ea400b8015000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23986 : (runProg 6 (evenMask 217) (s23986,get4 s23986 0) p23986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h56 h63 h64 h69 h84 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u120 := (R u128 (R u126 (R u96 Z3305 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have good : Claims4 f s23986 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4880 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z780,(R (R (R Z5866 u56 56) u120 120) u124 124),Z780,Z780⟩,⟨Z1729,(R Z7767 u28 28),Z1729,Z1729⟩,(R u63 Z2840 63)⟩,⟨⟨Z291,(R (R Z5219 u56 56) u120 120),Z291,Z291⟩,⟨(R u84 Z1005 84),(R Z6862 u98 98),(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u7 Z1984 7),Z3376⟩,⟨⟨Z460,(R Z5371 u124 124),Z460,Z460⟩,⟨(R u71 Z1167 71),(R Z7267 u98 98),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2217,Z3710⟩,⟨⟨Z594,Z5560,Z594,Z594⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z7605 u98 98),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R u121 Z2547 121),(R (R Z4109 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4942,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z6756 u98 98),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1821 36),(R Z7806 u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z328 71),Z5269,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1021 84),Z6925,(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u71 Z2022 71),Z3430⟩,⟨⟨Z484,(R (R Z5394 u56 56) u120 120),Z484,Z484⟩,⟨(R u96 Z1222 96),Z7404,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2272,Z3775⟩,⟨⟨Z644,(R (R Z5740 u56 56) u120 120),Z644,Z644⟩,⟨(R (R Z1498 u94 94) u125 125),Z7667,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2623,(R (R Z4541 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5008,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z897,Z6799,Z897,Z897⟩,⟨Z1897,Z7835,Z1897,Z1897⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z344 7),(R Z5290 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1073 u69 69),(R (R Z7012 u44 44) u98 98),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u57 Z2091 57),Z3505⟩,⟨⟨Z523,Z5425,Z523,Z523⟩,⟨(R u30 Z1293 30),Z7468,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R Z2346 u110 110) u125 125),Z3840⟩,⟨⟨Z689,(R (R Z5776 u56 56) u120 120),Z689,Z689⟩,⟨(R u96 Z1585 96),Z7716,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2660,Z4734⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5193,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z940 u20 20),(R Z6843 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1924,Z3321⟩,⟨⟨(R u1 Z402 1),Z5319,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7147 u98 98),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2136,Z3645⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5492 u112 112) u124 124),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1370,(R (R Z7542 u44 44) u98 98),Z1370,Z1370⟩,(R (R Z2452 u112 112) u127 127),Z3885⟩,⟨⟨(R u7 Z725 7),(R (R Z5821 u112 112) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),(R (R Z7745 u28 28) u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4796 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4891 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z787 96),(R Z6721 u28 28),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u36 Z1773 36),(R (R Z7772 u44 44) u98 98),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R Z295 u69 69),(R Z5228 u112 112),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1009 84),Z6867,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u7 Z1992 7),Z3384⟩,⟨⟨Z469,Z5378,Z469,Z469⟩,⟨(R u71 Z1174 71),Z7276,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2222,Z3722⟩,⟨⟨Z598,(R (R Z5574 u56 56) u120 120),Z598,Z598⟩,⟨(R u96 Z1432 96),Z7613,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2556,Z4222⟩⟩,⟨⟨⟨Z35,(R (R Z4949 u56 56) u120 120),Z35,Z35⟩,⟨(R u65 Z847 65),Z6761,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1828 36),(R (R Z7813 u44 44) u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5274 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,(R Z6961 u28 28),Z1046,Z1046⟩,(R u36 Z2035 36),Z3445⟩,⟨⟨Z488,(R (R (R Z5400 u56 56) u112 112) u120 120),Z488,Z488⟩,⟨(R u57 Z1248 57),Z7427,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3789⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5750 u56 56) u120 120) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7682 u44 44),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2634,Z4575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5018 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z6810 u98 98),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1902,Z7848,Z1902,Z1902⟩,(R (R Z3069 u124 124) u127 127)⟩,⟨⟨(R u71 Z364 71),(R (R Z5296 u112 112) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1077,(R Z7023 u44 44),Z1077,Z1077⟩,(R u57 Z2100 57),Z3545⟩,⟨⟨Z535,(R (R Z5461 u56 56) u120 120),Z535,Z535⟩,⟨Z1322,(R Z7479 u44 44),Z1322,Z1322⟩,(R u63 Z2407 63),Z3860⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5786 u56 56) u120 120) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u96 Z1637 96),(R Z7727 u44 44),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2664,(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5200,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),(R Z6847 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1937,Z3328⟩,⟨⟨(R u65 Z422 65),Z5330,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R Z7167 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2160 u44 44) u58 58),Z3656⟩,⟨⟨Z576,(R (R (R Z5506 u56 56) u120 120) u124 124),Z576,Z576⟩,⟨Z1379,(R Z7561 u44 44),Z1379,Z1379⟩,(R (R Z2479 u44 44) u64 64),Z3931⟩,⟨⟨(R u71 Z740 71),(R Z5830 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R Z7751 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2758,Z4822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4921,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z798 96),(R Z6727 u44 44),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1805,Z7780,Z1805,Z1805⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z310 7),(R Z5233 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1013 84),Z6876,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2007 71),Z3390⟩,⟨⟨Z476,(R Z5383 u112 112),Z476,Z476⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z7288 u44 44),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2232,Z3738⟩,⟨⟨Z623,(R (R Z5714 u56 56) u120 120),Z623,Z623⟩,⟨Z1461,Z7625,Z1461,Z1461⟩,(R (R Z2586 u54 54) u58 58),Z4282⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4969,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z6783 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1837 36),(R Z7823 u44 44),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z336 7),Z5279,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1056,(R (R Z6993 u28 28) u98 98),Z1056,Z1056⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3470⟩,⟨⟨Z493,(R (R Z5405 u56 56) u120 120),Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z7446 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2318 u46 46) u61 61),Z3806⟩,⟨⟨Z654,(R Z5761 u112 112),Z654,Z654⟩,⟨(R u63 Z1566 63),(R Z7695 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2646,(R (R (R Z4662 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5033 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,Z6816,Z907,Z907⟩,Z1909,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z5304 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1084 30),(R Z7032 u44 44),(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R u121 Z2117 121),Z3564⟩,⟨⟨Z543,(R (R Z5470 u56 56) u120 120),Z543,Z543⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7508 u44 44),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u63 Z2415 63),Z3864⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5799 u56 56) u112 112) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z7737 u28 28) u44 44),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u36 Z2669 36),Z4776⟩⟩,⟨⟨⟨Z263,Z5208,Z263,Z263⟩,⟨Z969,(R Z6852 u44 44),Z969,Z969⟩,Z1954,Z3351⟩,⟨⟨(R u65 Z430 65),Z5334,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R Z7217 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3670⟩,⟨⟨Z583,(R (R Z5539 u56 56) u120 120),Z583,Z583⟩,⟨Z1389,(R (R Z7589 u28 28) u98 98),Z1389,Z1389⟩,(R u57 Z2512 57),(R (R Z3963 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R Z5841 u112 112) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R (R Z7759 u28 28) u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2767 u118 118) u125 125),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4933,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z6744 u44 44),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R Z7798 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z320 71),Z5264,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),Z6881,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2016 71),Z3424⟩,⟨⟨Z480,(R Z5390 u112 112),Z480,Z480⟩,⟨(R u96 Z1210 96),(R Z7360 u28 28),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2238,Z3759⟩,⟨⟨Z631,(R (R Z5729 u56 56) u120 120),Z631,Z631⟩,⟨Z1490,Z7636,Z1490,Z1490⟩,(R (R Z2610 u98 98) u122 122),(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4976 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u20 20),(R Z6789 u44 44),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1874,(R Z7829 u44 44),Z1874,Z1874⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z340 7),Z5286,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1064,(R (R Z6997 u28 28) u44 44),Z1064,Z1064⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3498⟩,⟨⟨Z514,(R Z5413 u124 124),Z514,Z514⟩,⟨(R u121 Z1279 121),Z7454,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2339,Z3830⟩,⟨⟨(R u30 Z664 30),(R Z5768 u112 112),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u96 Z1580 96),(R Z7707 u98 98),(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2655,(R Z4702 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5048 u56 56) u120 120),Z141,Z141⟩,⟨Z915,Z6834,Z915,Z915⟩,(R Z1920 u69 69),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5313,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,(R Z7097 u28 28),Z1108,Z1108⟩,(R u121 Z2125 121),Z3610⟩,⟨⟨Z547,(R Z5479 u124 124),Z547,Z547⟩,⟨Z1361,(R Z7528 u28 28),Z1361,Z1361⟩,(R (R Z2448 u112 112) u127 127),Z3880⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5814 u56 56) u120 120) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z7741 u28 28) u98 98),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4782 u124 124)⟩⟩,⟨⟨⟨Z287,Z5214,Z287,Z287⟩,⟨(R u84 Z1000 84),(R Z6858 u98 98),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),Z3357⟩,⟨⟨Z452,Z5363,Z452,Z452⟩,⟨(R u7 Z1148 7),(R Z7250 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2189,Z3677⟩,⟨⟨Z588,(R (R Z5548 u56 56) u120 120),Z588,Z588⟩,⟨Z1393,(R (R Z7593 u28 28) u44 44),Z1393,Z1393⟩,(R u121 Z2538 121),Z4026⟩,⟨⟨Z758,(R (R Z5854 u56 56) u120 120),Z758,Z758⟩,⟨(R u36 Z1714 36),(R (R Z7763 u28 28) u44 44),(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2825,(R Z4869 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4881 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z783 u32 32),(R (R (R Z5869 u56 56) u120 120) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,(R Z7768 u28 28),Z1765,Z1765⟩,(R Z2848 u56 56)⟩,⟨⟨Z292,Z5224,Z292,Z292⟩,⟨(R u84 Z1006 84),Z6864,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u7 Z1986 7),Z3378⟩,⟨⟨Z461,Z5374,Z461,Z461⟩,⟨(R u71 Z1169 71),(R Z7271 u98 98),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2219,Z3712⟩,⟨⟨Z595,Z5562,Z595,Z595⟩,⟨(R u96 Z1426 96),(R Z7607 u98 98),(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R u121 Z2548 121),(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4943,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z6757,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),(R (R Z7808 u44 44) u98 98),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z329 71),(R Z5270 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1022 84),Z6939,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u71 Z2023 71),Z3434⟩,⟨⟨Z485,(R Z5395 u124 124),Z485,Z485⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z7407 u44 44),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R (R (R Z2289 u100 100) u112 112) u124 124),Z3776⟩,⟨⟨(R Z646 u69 69),(R Z5741 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z7668,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2629,(R (R Z4542 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5009 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z899,Z6801,Z899,Z899⟩,⟨Z1898,(R Z7843 u44 44),Z1898,Z1898⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z361 71),(R Z5292 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1074 u69 69),Z7017,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u57 Z2093 57),Z3517⟩,⟨⟨Z525,Z5427,Z525,Z525⟩,⟨(R u30 Z1305 30),Z7469,(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2401,Z3854⟩,⟨⟨(R Z699 u94 94),(R Z5777 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1590,(R Z7723 u44 44),Z1590,Z1590⟩,Z2661,Z4735⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5194,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R (R Z6844 u28 28) u44 44),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1925,Z3323⟩,⟨⟨(R u65 Z415 65),(R Z5320 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7153,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2145,Z3647⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5496 u56 56) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1373,Z7547,Z1373,Z1373⟩,Z2463,Z3895⟩,⟨⟨(R u71 Z733 71),Z5823,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),(R (R Z7746 u28 28) u98 98),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2741 u54 54) u61 61),(R Z4797 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4895 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z790 96),(R Z6723 u98 98),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1791,(R Z7774 u98 98),Z1791,Z1791⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R Z296 u69 69),Z5229,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1010 84),Z6869,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u7 Z1993 7),Z3385⟩,⟨⟨Z470,(R (R Z5379 u56 56) u120 120),Z470,Z470⟩,⟨(R u71 Z1175 71),Z7277,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2223,Z3733⟩,⟨⟨Z599,(R Z5582 u124 124),Z599,Z599⟩,⟨(R u84 Z1434 84),(R Z7614 u44 44),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2560,(R (R Z4241 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4950 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z6763,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1830 36),(R Z7815 u98 98),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5275 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1051,Z6965,Z1051,Z1051⟩,(R u36 Z2041 36),Z3446⟩,⟨⟨Z489,(R (R Z5401 u112 112) u124 124),Z489,Z489⟩,⟨(R u121 Z1265 121),Z7437,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2294 u100 100) u112 112) u124 124),Z3801⟩,⟨⟨(R Z651 u69 69),Z5753,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7692 u28 28),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2635,(R (R Z4578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5019 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z6811,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1903,(R Z7849 u44 44),Z1903,Z1903⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z5299,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,(R Z7027 u44 44),Z1079,Z1079⟩,(R u57 Z2102 57),Z3546⟩,⟨⟨Z538,(R Z5466 u112 112),Z538,Z538⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z7483 u44 44),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u63 Z2409 63),Z3861⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5790,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 Z1638 96),(R Z7728 u44 44),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2665,Z4768⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5201 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R Z6848 u98 98),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z1945 u46 46) u54 54),Z3337⟩,⟨⟨(R u65 Z424 65),Z5331,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R Z7192 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2161 u46 46) u58 58),Z3661⟩,⟨⟨Z577,Z5532,Z577,Z577⟩,⟨Z1384,(R Z7568 u28 28),Z1384,Z1384⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3939⟩,⟨⟨(R u71 Z742 71),(R (R Z5832 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z7752 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2761,(R (R Z4823 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4923,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z801 96),(R Z6740 u98 98),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1808,(R Z7787 u44 44),Z1808,Z1808⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z312 7),Z5258,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1014 84),Z6877,(R u84 Z1014 84),(R u84 Z1014 84)⟩,(R u71 Z2010 71),Z3413⟩,⟨⟨Z477,Z5384,Z477,Z477⟩,⟨(R (R Z1205 u20 20) u56 56),Z7300,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2233,Z3739⟩,⟨⟨Z626,(R Z5715 u124 124),Z626,Z626⟩,⟨Z1484,(R Z7627 u44 44),Z1484,Z1484⟩,Z2590,Z4283⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4970,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),(R Z6785 u98 98),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1839 36) u44 44),Z7825,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),Z5281,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1058,(R Z6994 u28 28),Z1058,Z1058⟩,(R (R Z2078 u100 100) u112 112),Z3471⟩,⟨⟨Z496,(R Z5406 u124 124),Z496,Z496⟩,⟨(R u121 Z1274 121),(R (R Z7449 u28 28) u44 44),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2319 u46 46) u61 61),Z3808⟩,⟨⟨(R u30 Z655 30),Z5762,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u63 Z1571 63),(R Z7696 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2647,(R (R (R Z4663 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,Z6822,Z908,Z908⟩,Z1911,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z369 71),(R (R Z5307 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,(R Z7043 u28 28),Z1088,Z1088⟩,(R u121 Z2119 121),Z3572⟩,⟨⟨Z544,(R Z5471 u124 124),Z544,Z544⟩,⟨Z1341,(R Z7518 u44 44),Z1341,Z1341⟩,(R u63 Z2418 63),Z3866⟩,⟨⟨(R u7 Z713 7),(R (R Z5800 u112 112) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z7738 u28 28),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,(R u36 Z2674 36),Z4778⟩⟩,⟨⟨⟨Z268,Z5211,Z268,Z268⟩,⟨(R u84 Z997 84),Z6853,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),Z3352⟩,⟨⟨(R u65 Z431 65),Z5336,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z7220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2185 u110 110) u122 122),Z3672⟩,⟨⟨Z584,Z5542,Z584,Z584⟩,⟨Z1390,(R Z7590 u28 28),Z1390,Z1390⟩,(R u57 Z2516 57),Z4010⟩,⟨⟨(R u71 Z749 71),(R (R Z5845 u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z7760 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4865 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4934 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z6749,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u100 100),(R (R Z7799 u44 44) u98 98),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z5265 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1018 84),Z6883,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u71 Z2018 71),Z3425⟩,⟨⟨Z481,Z5391,Z481,Z481⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z7370 u98 98),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,Z2239,Z3760⟩,⟨⟨Z632,(R Z5734 u112 112),Z632,Z632⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7639 u44 44),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4977 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z6791,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,Z7830,Z1879,Z1879⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z341 7),Z5287,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1067,(R Z6998 u28 28),Z1067,Z1067⟩,Z2083,Z3500⟩,⟨⟨Z515,(R (R (R Z5415 u56 56) u120 120) u124 124),Z515,Z515⟩,⟨(R u121 Z1280 121),(R Z7461 u98 98),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2342 u110 110) u125 125),Z3833⟩,⟨⟨Z679,(R Z5770 u112 112),Z679,Z679⟩,⟨(R u96 Z1581 96),(R (R Z7708 u44 44) u98 98),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2656,(R (R Z4711 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z5051 u56 56) u120 120),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z917,(R Z6835 u44 44),Z917,Z917⟩,(R Z1921 u69 69),Z3317⟩,⟨⟨(R u1 Z392 1),Z5316,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1114,(R (R Z7133 u28 28) u44 44),Z1114,Z1114⟩,(R u121 Z2126 121),Z3611⟩,⟨⟨Z548,Z5482,Z548,Z548⟩,⟨(R Z1363 u28 28),(R Z7529 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2449 u112 112),Z3881⟩,⟨⟨(R u7 Z720 7),(R Z5817 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z7742 u28 28) u98 98),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2719,Z4788⟩⟩,⟨⟨⟨Z288,(R Z5215 u112 112),Z288,Z288⟩,⟨(R u84 Z1001 84),(R (R Z6859 u44 44) u98 98),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),Z3372⟩,⟨⟨Z453,Z5365,Z453,Z453⟩,⟨(R u7 Z1149 7),(R (R Z7253 u28 28) u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2207,Z3696⟩,⟨⟨Z590,Z5551,Z590,Z590⟩,⟨(R u96 Z1421 96),(R Z7594 u28 28),(R u96 Z1421 96),(R u96 Z1421 96)⟩,(R u121 Z2541 121),Z4030⟩,⟨⟨Z771,(R (R Z5857 u56 56) u120 120),Z771,Z771⟩,⟨(R u36 Z1723 36),(R (R Z7764 u28 28) u44 44),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u63 Z2836 63),(R (R Z4873 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4886 u56 56) u112 112) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z784 u32 32),Z6717,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u36 Z1768 36),(R Z7769 u98 98),(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2863⟩,⟨⟨Z293,Z5225,Z293,Z293⟩,⟨(R u84 Z1007 84),(R Z6865 u44 44),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1987 7),Z3380⟩,⟨⟨Z462,(R Z5375 u112 112),Z462,Z462⟩,⟨(R u71 Z1171 71),Z7273,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2220,Z3713⟩,⟨⟨Z596,(R (R Z5563 u56 56) u120 120),Z596,Z596⟩,⟨(R u84 Z1428 84),(R (R Z7608 u44 44) u98 98),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2550 121),(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4946,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z6759,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1824 36),(R Z7810 u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z330 71),Z5271,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1023,(R Z6942 u44 44),Z1023,Z1023⟩,Z2024,Z3437⟩,⟨⟨Z486,(R Z5397 u112 112),Z486,Z486⟩,⟨Z1235,(R Z7413 u28 28),Z1235,Z1235⟩,(R (R Z2291 u112 112) u124 124),Z3780⟩,⟨⟨(R Z647 u69 69),(R (R Z5744 u56 56) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7671,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2632,(R (R Z4543 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5015,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R Z6802 u44 44),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R Z7844 u44 44),Z1899,Z1899⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z362 71),(R Z5293 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1075 u69 69),(R Z7018 u44 44),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2095 57),Z3519⟩,⟨⟨Z526,(R (R Z5428 u56 56) u120 120),Z526,Z526⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7470 u44 44),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2402,Z3858⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5780 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1591,Z7725,Z1591,Z1591⟩,Z2662,Z4745⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5197,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z943,(R Z6845 u28 28),Z943,Z943⟩,Z1928,Z3324⟩,⟨⟨(R u65 Z418 65),(R (R Z5324 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z7154 u44 44),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3649⟩,⟨⟨Z573,(R Z5497 u124 124),Z573,Z573⟩,⟨Z1375,(R Z7548 u44 44),Z1375,Z1375⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3899⟩,⟨⟨(R u71 Z736 71),Z5824,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1668 1),(R Z7749 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R Z2744 u54 54) u61 61),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4898 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z795,Z6724,Z795,Z795⟩,⟨Z1802,Z7776,Z1802,Z1802⟩,(R Z2874 u120 120)⟩,⟨⟨(R Z297 u69 69),Z5231,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1011 84),(R Z6874 u44 44),(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u7 Z1995 7),Z3386⟩,⟨⟨Z472,(R Z5380 u124 124),Z472,Z472⟩,⟨Z1177,(R Z7283 u44 44),Z1177,Z1177⟩,Z2224,Z3735⟩,⟨⟨Z620,(R (R (R Z5584 u56 56) u120 120) u124 124),Z620,Z620⟩,⟨(R u96 (R u84 Z1437 84) 96),Z7616,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4957,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z6772,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1831 36),(R Z7817 u98 98),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z334,Z5277,Z334,Z334⟩,⟨Z1053,(R Z6978 u44 44),Z1053,Z1053⟩,(R u36 Z2048 36),Z3449⟩,⟨⟨Z490,Z5403,Z490,Z490⟩,⟨(R u121 Z1268 121),(R Z7440 u44 44),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z3803⟩,⟨⟨Z652,(R Z5754 u112 112),Z652,Z652⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z7693 u28 28) u44 44),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2642,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5023,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z6813,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1905,(R Z7850 u44 44),Z1905,Z1905⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z5300 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1081 30),Z7029,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u121 Z2112 121),Z3547⟩,⟨⟨Z540,Z5467,Z540,Z540⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z7484 u44 44),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u63 Z2411 63),Z3862⟩,⟨⟨Z705,(R (R Z5793 u56 56) u120 120),Z705,Z705⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7732,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,Z2666,Z4770⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5205 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z6849,(R u84 Z950 84),(R u84 Z950 84)⟩,(R (R Z1948 u46 46) u54 54),Z3339⟩,⟨⟨(R u65 Z427 65),Z5332,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),Z7195,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3663⟩,⟨⟨Z579,Z5534,Z579,Z579⟩,⟨Z1386,(R Z7578 u28 28),Z1386,Z1386⟩,Z2507,(R Z3947 u112 112)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5835 u56 56) u120 120) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z7754 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2764,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4927,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z806 u112 112),Z6741,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R Z1813 u100 100),Z7789,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),Z5260,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1015 84),(R Z6878 u44 44),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u71 Z2012 71),Z3415⟩,⟨⟨Z478,Z5386,Z478,Z478⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z7322 u28 28),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,Z2236,Z3756⟩,⟨⟨Z628,(R (R Z5722 u56 56) u120 120),Z628,Z628⟩,⟨Z1485,(R Z7628 u44 44),Z1485,Z1485⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4973,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,Z6786,Z859,Z859⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7827 u44 44),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5282 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1060,(R Z6995 u28 28),Z1060,Z1060⟩,(R (R Z2079 u100 100) u120 120),Z3472⟩,⟨⟨Z499,(R (R Z5409 u56 56) u120 120),Z499,Z499⟩,⟨(R u121 Z1276 121),(R Z7450 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2320 u46 46) u61 61),Z3823⟩,⟨⟨Z657,Z5764,Z657,Z657⟩,⟨(R u63 Z1572 63),Z7698,(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2649,(R (R Z4681 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5043,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z6831 u98 98),Z909,Z909⟩,Z1914,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z5308 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,(R Z7072 u28 28),Z1103,Z1103⟩,(R u121 Z2121 121),Z3579⟩,⟨⟨Z545,(R Z5474 u112 112),Z545,Z545⟩,⟨Z1355,(R Z7526 u28 28),Z1355,Z1355⟩,Z2438,Z3868⟩,⟨⟨(R u7 Z714 7),(R (R Z5804 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1649 96),(R Z7739 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u36 Z2680 36),Z4780⟩⟩,⟨⟨⟨Z269,Z5212,Z269,Z269⟩,⟨(R u84 Z998 84),Z6854,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z1973 u98 98) u118 118),Z3353⟩,⟨⟨Z436,(R (R Z5337 u56 56) u120 120),Z436,Z436⟩,⟨(R u7 Z1145 7),Z7241,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),Z3674⟩,⟨⟨Z585,Z5543,Z585,Z585⟩,⟨Z1391,(R Z7591 u28 28),Z1391,Z1391⟩,(R u57 Z2518 57),Z4014⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5847 u56 56) u112 112) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z7761 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4866 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4935 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z6751,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1817,(R Z7800 u98 98),Z1817,Z1817⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),(R Z5266 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1019 84),Z6910,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u71 Z2019 71),Z3427⟩,⟨⟨Z482,Z5392,Z482,Z482⟩,⟨(R u96 (R u84 Z1219 84) 96),Z7378,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2240,Z3762⟩,⟨⟨Z635,(R (R (R Z5735 u56 56) u112 112) u120 120),Z635,Z635⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7648 u28 28) u44 44),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R Z4410 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5003,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z6794,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,Z7832,Z1893,Z1893⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z342 7),Z5288,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1070 u69 69),(R Z6999 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u57 Z2086 57),Z3501⟩,⟨⟨Z519,Z5420,Z519,Z519⟩,⟨Z1282,(R Z7463 u98 98),Z1282,Z1282⟩,(R (R Z2344 u110 110) u125 125),Z3835⟩,⟨⟨Z680,(R (R (R Z5771 u56 56) u112 112) u120 120),Z680,Z680⟩,⟨(R u96 Z1582 96),Z7713,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2658,(R (R (R Z4722 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5052 u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R (R Z6840 u28 28) u98 98),Z935,Z935⟩,(R Z1922 u69 69),Z3319⟩,⟨⟨(R u1 Z398 1),Z5317,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),(R Z7135 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 Z2128 121),Z3613⟩,⟨⟨Z551,(R (R Z5485 u56 56) u120 120),Z551,Z551⟩,⟨(R Z1364 u28 28),(R Z7530 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2450 u112 112) u127 127),Z3882⟩,⟨⟨(R u7 Z722 7),(R Z5819 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R (R Z7743 u28 28) u98 98),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,Z2731,Z4789⟩⟩,⟨⟨⟨Z289,Z5216,Z289,Z289⟩,⟨(R u84 Z1002 84),(R Z6860 u98 98),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1977,Z3373⟩,⟨⟨Z456,(R Z5366 u112 112),Z456,Z456⟩,⟨(R u71 Z1158 71),(R Z7255 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2210 u44 44),Z3707⟩,⟨⟨Z591,Z5553,Z591,Z591⟩,⟨(R u84 Z1422 84),(R Z7595 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2542 121),(R (R Z4038 u56 56) u120 120)⟩,⟨⟨Z776,(R Z5858 u124 124),Z776,Z776⟩,⟨(R u36 Z1724 36),(R (R Z7765 u28 28) u44 44),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2838,(R Z4874 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4890,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z785,Z6719,Z785,Z785⟩,⟨(R u36 Z1771 36),(R Z7771 u98 98),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2864⟩,⟨⟨(R Z294 u69 69),Z5227,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1008 84),Z6866,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u7 Z1990 7),Z3382⟩,⟨⟨Z467,Z5376,Z467,Z467⟩,⟨(R u71 Z1172 71),(R Z7274 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2221,Z3716⟩,⟨⟨Z597,(R (R (R Z5569 u56 56) u112 112) u120 120),Z597,Z597⟩,⟨(R u96 (R u84 Z1431 84) 96),(R Z7610 u98 98),(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,(R u121 Z2551 121),Z4197⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4948,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),(R Z6760 u44 44),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1825 36),(R (R Z7812 u44 44) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),Z5273,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1044,(R Z6955 u44 44),Z1044,Z1044⟩,Z2030,Z3443⟩,⟨⟨Z487,(R Z5399 u112 112),Z487,Z487⟩,⟨(R u57 Z1239 57),Z7416,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2292 u100 100) u124 124),Z3782⟩,⟨⟨(R Z649 u69 69),(R (R Z5747 u56 56) u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z7680,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2633,Z4573⟩⟩,⟨⟨⟨Z88,Z5017,Z88,Z88⟩,⟨(R u84 Z902 84),(R Z6808 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1900,Z7846,Z1900,Z1900⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1076,Z7020,Z1076,Z1076⟩,(R u57 Z2099 57),Z3521⟩,⟨⟨Z529,(R Z5457 u112 112),Z529,Z529⟩,⟨Z1317,Z7472,Z1317,Z1317⟩,(R u63 Z2404 63),Z3859⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5783 u56 56) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),Z7726,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2663,(R (R Z4748 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5198,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z6846 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1931,Z3326⟩,⟨⟨(R u65 Z421 65),Z5329,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R Z7163 u44 44),Z1129,Z1129⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3651⟩,⟨⟨Z574,(R (R Z5503 u56 56) u120 120),Z574,Z574⟩,⟨Z1378,(R Z7557 u44 44),Z1378,Z1378⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3915⟩,⟨⟨(R u71 Z739 71),(R (R Z5825 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R (R Z7750 u28 28) u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2757,Z4820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4901 u56 56) u120 120) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z796 96),Z6726,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1803,Z7777,Z1803,Z1803⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u7 Z305 7),(R (R Z5232 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1012 84),Z6875,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u7 Z1997 7),Z3388⟩,⟨⟨Z473,Z5382,Z473,Z473⟩,⟨Z1182,(R Z7287 u44 44),Z1182,Z1182⟩,Z2225,Z3737⟩,⟨⟨Z621,Z5712,Z621,Z621⟩,⟨Z1447,(R Z7623 u44 44),Z1447,Z1447⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4963 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z6774,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1834 36),Z7821,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3018⟩,⟨⟨(R u7 Z335 7),(R Z5278 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1054,(R Z6988 u44 44),Z1054,Z1054⟩,(R Z2054 u56 56),Z3469⟩,⟨⟨Z492,Z5404,Z492,Z492⟩,⟨(R u121 Z1270 121),(R (R Z7445 u28 28) u98 98),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2316 u46 46) u61 61),Z3805⟩,⟨⟨Z653,(R (R Z5758 u56 56) u120 120),Z653,Z653⟩,⟨Z1553,(R Z7694 u28 28),Z1553,Z1553⟩,Z2645,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R Z6814 u44 44),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1908,(R Z7851 u44 44),Z1908,Z1908⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),(R Z5301 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R Z7031 u44 44),Z1082,Z1082⟩,(R u121 Z2115 121),Z3550⟩,⟨⟨Z541,Z5469,Z541,Z541⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7491 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u63 Z2413 63),Z3863⟩,⟨⟨(R u7 Z707 7),(R Z5794 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1640 96),(R Z7736 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2668,Z4774⟩⟩,⟨⟨⟨Z247,(R Z5206 u124 124),Z247,Z247⟩,⟨(R u84 Z952 84),Z6851,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z1950 u46 46) u54 54),Z3341⟩,⟨⟨(R u65 Z428 65),(R Z5333 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R Z7211 u44 44),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2166,Z3666⟩,⟨⟨Z581,Z5538,Z581,Z581⟩,⟨Z1388,(R Z7588 u28 28),Z1388,Z1388⟩,(R u57 Z2509 57),Z3955⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z7757 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4856 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4931,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z6743,Z811,Z811⟩,⟨(R Z1814 u100 100),(R Z7792 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z319 71),(R Z5261 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1016 84),(R Z6879 u44 44),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u71 Z2013 71),Z3422⟩,⟨⟨Z479,(R (R Z5387 u56 56) u120 120),Z479,Z479⟩,⟨(R u84 Z1209 84),(R (R Z7358 u28 28) u44 44),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2237,Z3758⟩,⟨⟨Z629,Z5728,Z629,Z629⟩,⟨Z1487,Z7632,Z1487,Z1487⟩,(R (R Z2608 u118 118) u122 122),(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4975,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z6788,Z864,Z864⟩,⟨Z1871,(R Z7828 u44 44),Z1871,Z1871⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z339 7),(R Z5285 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1062,(R Z6996 u28 28),Z1062,Z1062⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3489⟩,⟨⟨Z503,(R (R Z5412 u56 56) u120 120),Z503,Z503⟩,⟨(R u121 Z1277 121),(R Z7451 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2336,Z3825⟩,⟨⟨Z663,(R (R Z5765 u56 56) u120 120),Z663,Z663⟩,⟨(R Z1574 u32 32),(R Z7705 u98 98),(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2651,(R (R Z4683 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5044 u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z6832,Z910,Z910⟩,(R Z1919 u69 69),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z386,(R (R (R Z5310 u56 56) u120 120) u124 124),Z386,Z386⟩,⟨Z1105,Z7075,Z1105,Z1105⟩,(R u121 Z2123 121),Z3609⟩,⟨⟨Z546,(R (R Z5478 u56 56) u120 120),Z546,Z546⟩,⟨Z1358,(R (R Z7527 u28 28) u44 44),Z1358,Z1358⟩,Z2440,Z3875⟩,⟨⟨(R u7 Z716 7),(R (R Z5811 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z7740 u28 28),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u84 Z2696 84),(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨Z270,Z5213,Z270,Z270⟩,⟨(R u84 Z999 84),(R Z6856 u98 98),(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z1974 u110 110) u118 118),Z3355⟩,⟨⟨Z440,(R Z5338 u124 124),Z440,Z440⟩,⟨(R u7 Z1146 7),(R Z7244 u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2188 u98 98) u110 110) u122 122),Z3675⟩,⟨⟨Z587,Z5547,Z587,Z587⟩,⟨Z1392,(R Z7592 u28 28),Z1392,Z1392⟩,(R u121 Z2535 121),(R Z4022 u112 112)⟩,⟨⟨Z754,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z754,Z754⟩,⟨(R Z1706 u98 98),(R Z7762 u28 28),(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R Z2771 u125 125),Z4868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4938,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z6755,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1819 36),(R Z7801 u98 98),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z327 71),Z5268,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1020 84),(R Z6913 u44 44),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u71 Z2021 71),Z3428⟩,⟨⟨Z483,Z5393,Z483,Z483⟩,⟨(R u84 Z1220 84),(R Z7392 u44 44),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2241,Z3763⟩,⟨⟨Z641,Z5738,Z641,Z641⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7650 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2613,(R (R Z4411 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5005 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),(R Z6798 u98 98),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,Z7834,Z1894,Z1894⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z5289 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1072 u69 69),(R Z7011 u98 98),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u57 Z2089 57),Z3503⟩,⟨⟨Z522,Z5421,Z522,Z522⟩,⟨Z1288,(R Z7466 u98 98),Z1288,Z1288⟩,(R (R Z2345 u110 110) u125 125),Z3837⟩,⟨⟨Z683,Z5775,Z683,Z683⟩,⟨(R u96 Z1584 96),(R Z7714 u44 44),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2659,(R (R (R Z4723 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z938 u20 20),(R Z6841 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R Z1923 u69 69),Z3320⟩,⟨⟨(R u1 Z401 1),Z5318,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z7145 u98 98),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2131,Z3644⟩,⟨⟨Z557,(R (R (R Z5491 u56 56) u112 112) u120 120),Z557,Z557⟩,⟨Z1369,(R Z7541 u98 98),Z1369,Z1369⟩,(R (R Z2451 u112 112) u127 127),Z3883⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5820 u56 56) u112 112) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R (R (R Z7744 u28 28) u44 44) u98 98),Z1659,Z1659⟩,Z2735,Z4793⟩⟩,⟨⟨⟨Z290,Z5218,Z290,Z290⟩,⟨(R u84 Z1003 84),(R Z6861 u98 98),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u7 Z1981 7),Z3375⟩,⟨⟨Z459,(R (R Z5370 u56 56) u120 120),Z459,Z459⟩,⟨(R u71 Z1165 71),(R Z7265 u98 98),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2212 u44 44),Z3708⟩,⟨⟨Z593,Z5555,Z593,Z593⟩,⟨Z1423,(R Z7596 u28 28),Z1423,Z1423⟩,(R u121 Z2544 121),(R Z4042 u124 124)⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5860 u56 56) u120 120) u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1726 36),(R Z7766 u28 28),(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u63 Z2839 63),(R Z4876 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23986 ok23986)
