import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s22291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918833289358835764) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 8855392017465150701620) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 7453340371076686266388) (lf 5436416071) (lf 5436416071)) (lf 2007219)) (node (node (lf 1155211) (lf 1035933476740448320) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 1035933474257174592) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 7453277329477995986980) (lf 62128917192781) (lf 62128917192781)) (lf 3195163)) (node (node (lf 10403094675) (lf 1053968765970890854) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 1103486371437723656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12765696389844703002650) (lf 3178833)) (node (node (lf 15944730714125) (lf 6715425585324827770924) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 134705074339934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1892455) (lf 954848892238331932))) (node (node (node (lf 1597575) (lf 1080962875944468532) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 8043645207327418089526) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478226456714) (lf 7453340372176197894166) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1007675)) (node (node (lf 6346382602072256233604) (lf 128652189450312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 1035933474257403968) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 7453277332776530870314) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3162407)) (node (node (lf 14295474325) (lf 7822230220953321111580) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 1103492968776024076) (lf 34638307581975) (lf 34638307581975)) (lf 15101305045) (lf 3318163)) (node (node (lf 2214846487) (lf 7896071249239915102252) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 972888579313844232) (lf 4362477601) (lf 4362477601)) (lf 925769) (lf 837761898996252712))) (node (node (node (lf 2483200005) (lf 1053942377691824182) (lf 2483200005) (lf 2483200005)) (node (lf 96768365985928) (lf 8855392018564662329398) (lf 96768365985928) (lf 96768365985928)) (node (lf 121510062301325) (lf 7305676349792728727578) (lf 121510062301325) (lf 121510062301325)) (lf 3260675)) (node (node (lf 1695889) (lf 116557561495636) (lf 1695889) (lf 1695889)) (node (lf 97318524526761) (lf 1080981565829988424) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 8191264192615101841456) (lf 14698569875) (lf 14698569875)) (lf 3244337)) (node (node (lf 10134659209) (lf 864776897073512476) (lf 10134659209) (lf 10134659209)) (node (lf 1405158271735988264) (lf 1103489671180615706) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 15101321423) (lf 3482023)) (node (node (lf 53330676293661) (lf 7527091336166825705524) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 6272631652368769122316) (lf 14161600707) (lf 14161600707)) (lf 15906726061) (lf 810742500255236140))) (node (node (node (lf 1122439) (lf 1053944576715079738) (lf 1122439) (lf 1122439)) (node (lf 8633913990596238000266) (lf 1035930175722291258) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 909817289648668704) (lf 14027448519) (lf 14027448519)) (lf 3211535)) (node (node (lf 3288473609) (lf 1053962168901124186) (lf 3288473609) (lf 3288473609)) (node (lf 7084346957107568115856) (lf 1035940071327170636) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 122610110881943) (lf 3244351)) (node (node (lf 85232590957989897477251082) (lf 810740298614734888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466155389082) (lf 1103496268921569316) (lf 104466155389082) (lf 104466155389082)) (lf 123709958062288) (lf 3506557)) (node (node (lf 29140078370853) (lf 864790091213045812) (lf 29140078370853) (lf 29140078370853)) (node (lf 112163408068740) (lf 7453376395475658784780) (lf 112163408068740) (lf 112163408068740)) (lf 1080992568866095278) (lf 1008900883859898412)))) (node (node (node (node (lf 548869) (lf 1008905281637974068) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 1008905279289163828) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 972888580119150612) (lf 44535120437257) (lf 44535120437257)) (lf 1859763)) (node (node (lf 1155085) (lf 116553870278667) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 8633995066380284166208) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 7453376408669798318116) (lf 123709085573325) (lf 123709085573325)) (lf 3375389)) (node (node (lf 12013756563) (lf 1080992562758418538) (lf 12013756563) (lf 12013756563)) (node (lf 3557072917) (lf 909801899774525448) (lf 3557072917) (lf 3557072917)) (lf 121510733373595) (lf 3391829)) (node (node (lf 10478020867438799962132) (lf 8043591158634331406380) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12953575599) (lf 7453160220494521352200) (lf 12953575599) (lf 12953575599)) (lf 1108012517094375590) (lf 85768618082315))) (node (node (node (lf 1335443) (lf 100064618414134) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 8633941017687197483062) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921925) (lf 972888580253368342) (lf 44535388921925) (lf 44535388921925)) (lf 1941725)) (node (node (lf 7527046286980775231620) (lf 981896878281670732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 1008918473160097864) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 7453376411968333201450) (lf 5704933443) (lf 5704933443)) (lf 3309863)) (node (node (lf 117110136348821) (lf 8855247889082935050268) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161190) (lf 1103503963892465676) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 14832803997) (lf 3473761)) (node (node (lf 4228112411) (lf 954857684640268332) (lf 4228112411) (lf 4228112411)) (node (lf 1581246) (lf 7010429357724455305228) (lf 1581246) (lf 1581246)) (lf 1630370142498865226) (lf 918826692289069096))) (node (node (node (lf 11074084997) (lf 102263910105146) (lf 11074084997) (lf 11074084997)) (node (lf 58827831894059) (lf 8855446061760190873654) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898132676) (lf 7453277323980437848090) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3178761)) (node (node (lf 1433735) (lf 1080980468130512980) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 1080983764853276744) (lf 132503030849705) (lf 132503030849705)) (node (lf 1531270608053633044) (lf 7453376422963449479230) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3506485)) (node (node (lf 10067542152) (lf 963856087936204828) (lf 10067542152) (lf 10067542152)) (node (lf 34638576050203) (lf 134701180551200) (lf 34638576050203) (lf 34638576050203)) (lf 14967070879) (lf 3473779)) (node (node (lf 1335331) (lf 8264961099116549947444) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 6494019602851450667020) (lf 1613893) (lf 1613893)) (lf 1080994218401956012) (lf 864785690750451723))) (node (node (node (lf 1122313) (lf 105562444988480) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 8634031091878768312378) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972619) (lf 909831583300042784) (lf 14966972619) (lf 14966972619)) (lf 3178773)) (node (node (lf 5436219409) (lf 1035951066443415563) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1035945568885309526) (lf 1466419) (lf 1466419)) (lf 9076798002144061571270) (lf 3408193)) (node (node (lf 120407060603027) (lf 837761894499958824) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094124077) (lf 909818392448942118) (lf 4094124077) (lf 4094124077)) (lf 7181475939) (lf 126452897726475)) (node (node (lf 88255274414891845003001860) (lf 918833285130944564) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56629748359235) (lf 7453160227091591118868) (lf 56629748359235) (lf 56629748359235)) (lf 16175177905) (lf 1053936877918584843)))) (node (node (node (node (lf 1106053) (lf 98965375451188) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1080962874132430900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 8191048005539336503318) (lf 58829979623499) (lf 58829979623499)) (lf 2007221)) (node (node (lf 81000834017446539126980612) (lf 123154631229512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 8855392024062220468288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556881) (lf 7453250308979743342630) (lf 123709085556881) (lf 123709085556881)) (lf 3178785)) (node (node (lf 46731190509587) (lf 756690504137375772) (lf 46731190509587) (lf 46731190509587)) (node (lf 134152566751380) (lf 1103463281961631756) (lf 134152566751380) (lf 134152566751380)) (lf 999920078253867162) (lf 3424599)) (node (node (lf 86322065875085) (lf 7084369473998944649260) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 909801896485847048) (lf 12819325087) (lf 12819325087)) (lf 7584145481) (lf 1053928081825431563))) (node (node (node (lf 1089541) (lf 954863185889493046) (lf 1089541) (lf 1089541)) (node (lf 3288670217) (lf 981884780365283382) (lf 3288670217) (lf 3288670217)) (node (lf 1495239061920104516) (lf 909811792090497050) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1827007)) (node (node (lf 253963) (lf 1035940071326973963) (lf 253963) (lf 253963)) (node (lf 1433767) (lf 1080976068271767624) (lf 1433767) (lf 1433767)) (node (lf 14430150867) (lf 8191264189316566958122) (lf 14430150867) (lf 14430150867)) (lf 3260715)) (node (node (lf 10256777031044682629126) (lf 819740900799725596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362526773) (lf 1103496267847827476) (lf 4362526773) (lf 4362526773)) (lf 53332690034775) (lf 3457381)) (node (node (lf 10671579287) (lf 1035922479140896812) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 693631310576697356) (lf 4765294659) (lf 4765294659)) (lf 15906726091) (lf 1008898681950502923))) (node (node (node (lf 13221601413) (lf 1008908577555300363) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 864793387868880954) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 7453376403172240179226) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3293449)) (node (node (lf 1695919) (lf 1035945568885194763) (lf 1695919) (lf 1695919)) (node (lf 132503030833321) (lf 126450683117640) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406084) (lf 972888583340376132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277113)) (node (node (lf 14496727176) (lf 1053928081825792028) (lf 14496727176) (lf 14496727176)) (node (lf 94905178124558541550600218) (lf 134704133701664) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1843297) (lf 3449251)) (node (node (lf 11208532131) (lf 8855256909476329340980) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 7674611223571009454092) (lf 55530505183301) (lf 55530505183301)) (lf 1974503) (lf 918828887084204043))) (node (node (node (lf 9740205152082650513412) (lf 981890277923356683) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 1008908577824047162) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 936859778536783904) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 11879456905) (lf 126450683117579) (lf 11879456905) (lf 11879456905)) (node (lf 12282405043) (lf 1080990361923141732) (lf 12282405043) (lf 12282405043)) (lf 14564384981) (lf 3178821)) (node (node (lf 6862900449933387776138) (lf 8633941009990616088616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362575901) (lf 909831586588475454) (lf 4362575901) (lf 4362575901)) (lf 15772475619) (lf 810733703893778460)) (node (node (lf 99517413499013) (lf 98962757976116) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 972862191839690772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1007699) (lf 819754097556504628)))) (node (node (node (node (lf 1597573) (lf 1053941277911760948) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 837769592960401462) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 7453232285785140805654) (lf 120410282221763) (lf 120410282221763)) (lf 16577781943)) (node (node (lf 112711552868493) (lf 9328951368) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 8634058116775067467840) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 7453376409769309945894) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293473)) (node (node (lf 10182981046450943836164) (lf 774704902646890524) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3691405335) (lf 1103472078054785036) (lf 3691405335) (lf 3691405335)) (lf 15101305051) (lf 3473755)) (node (node (lf 120956816408716) (lf 8633895976193365557292) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592305) (lf 7453277314084833198088) (lf 4362592305) (lf 4362592305)) (lf 7584129097) (lf 774711497837576203))) (node (node (node (lf 4630585349) (lf 100064618643510) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 8265060179407863906358) (lf 97318121808009) (lf 97318121808009)) (node (lf 1495239061920055308) (lf 7453232287984164061210) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3195139)) (node (node (lf 81605370723245044590002182) (lf 981901273039798283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 1080980466318344264) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 7453376415266868084784) (lf 14698602707) (lf 14698602707)) (lf 3506477)) (node (node (lf 14429642899) (lf 837755299309240348) (lf 14429642899) (lf 14429642899)) (node (lf 450601) (lf 1103492969447112726) (lf 450601) (lf 450601)) (lf 123710025195735) (lf 3506539)) (node (node (lf 14966579351) (lf 1035922479141126188) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 972862191302819852) (lf 13624713411) (lf 13624713411)) (lf 15772246187) (lf 1035920280117379083))) (node (node (node (lf 73735) (lf 102263910334522) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 954865381221662778) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 8191264180520473935898) (lf 5436465223) (lf 5436465223)) (lf 3244301)) (node (node (lf 2214731789) (lf 119853479051275) (lf 2214731789) (lf 2214731789)) (node (lf 106114751733905) (lf 1080990361923141704) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761367) (lf 999917877820375110) (lf 1761367) (lf 1761367)) (lf 3473723)) (node (node (lf 50031738724379) (lf 6715425583125804515368) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 1103486373316771876) (lf 105015911211163) (lf 105015911211163)) (lf 193520556703776) (lf 3391869)) (node (node (lf 11476983971) (lf 7822284277342989189172) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 972874285930905612) (lf 117111747289283) (lf 117111747289283)) (lf 1925351) (lf 963864887586111532))) (node (node (node (lf 106507) (lf 105562176782400) (lf 106507) (lf 106507)) (node (lf 11068316684945203691532) (lf 963875879145504832) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843434569) (lf 7453250307880231714852) (lf 62127843434569) (lf 62127843434569)) (lf 3277079)) (node (node (lf 1812111379) (lf 131950455947364) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1103464381204840456) (lf 12550856883) (lf 12550856883)) (lf 1794139) (lf 3440973)) (node (node (lf 1286173) (lf 1080956277062434856) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1103496271203270726) (lf 1564735) (lf 1564735)) (lf 1053968771877191842) (lf 864776899422322716)) (node (node (lf 810740302977712260) (lf 8265060178308352278580) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489704943750) (lf 7453223277486374420500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 679987) (lf 98965106786356))))) (node (node (node (node (node (lf 90117) (lf 954862086109429812) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 963869283015376948) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453641) (lf 7453367392674450538516) (lf 44535120453641) (lf 44535120453641)) (lf 2023635)) (node (node (lf 1269899) (lf 1053947874981527616) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 1053947873035092032) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901283135817486237712) (lf 972874287541518372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3244315)) (node (node (lf 14161191059) (lf 1080990361923141643) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1103489669972656136) (lf 1482805) (lf 1482805)) (lf 12765696389844702937114) (lf 3244369)) (node (node (lf 33537051025429) (lf 7084360466799689891884) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115691405495) (lf 6272523563778688778248) (lf 106115691405495) (lf 106115691405495)) (lf 6912794663) (lf 981870490002604060))) (node (node (node (lf 1204363) (lf 837769595577647158) (lf 1204363) (lf 1204363)) (node (lf 335911) (lf 8265006136212335362102) (lf 335911) (lf 335911)) (node (lf 8634058123378647646346) (lf 7453367393773962166294) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 25502367804)) (node (node (lf 7526974222789667537028) (lf 131950455947336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 1053947873035321408) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 972874287944171562) (lf 1728595) (lf 1728595)) (lf 3211559)) (node (node (lf 12147925125) (lf 810733701544968220) (lf 12147925125) (lf 12147925125)) (node (lf 11437260579116744491030) (lf 909804098797781004) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15101305037) (lf 3375457)) (node (node (lf 4228128799) (lf 864785693166534700) (lf 4228128799) (lf 4228128799)) (node (lf 11806208975238779502624) (lf 8191264170624869285896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 925737) (lf 864783496760524840))) (node (node (node (lf 4630683653) (lf 1080963975456096310) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8265105215404137693238) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 7453250302382673575962) (lf 130306155323533) (lf 130306155323533)) (lf 3318163)) (node (node (lf 1302667) (lf 1035944469373550603) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 119853479051336) (lf 106114751783085) (lf 106114751783085)) (node (lf 46734814781461) (lf 972891880533131312) (lf 46734814781461) (lf 46734814781461)) (lf 3260721)) (node (node (lf 14563860629) (lf 8633941003393546321948) (lf 14563860629) (lf 14563860629)) (node (lf 1531963) (lf 1103492969715548186) (lf 1531963) (lf 1531963)) (lf 15101321375) (lf 3506545)) (node (node (lf 10625612834976808796176) (lf 7822239241346715402292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 7453223273088327909388) (lf 15235342531) (lf 15235342531)) (lf 16175177933) (lf 819749699509993516))) (node (node (node (lf 1237127) (lf 1080966174479351866) (lf 1237127) (lf 1237127)) (node (lf 8633913991695749628042) (lf 1080966172667084858) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 909818389160312864) (lf 14966989007) (lf 14966989007)) (lf 3244303)) (node (node (lf 5435957257) (lf 1080983766665396314) (lf 5435957257) (lf 5435957257)) (node (lf 8855234388183685070992) (lf 1080976068271964236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311441649815) (lf 3277119)) (node (node (lf 85232590957988797898440714) (lf 8633886966795087544360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816283967642) (lf 134704671260708) (lf 102816283967642) (lf 102816283967642)) (lf 123709823844560) (lf 3539325)) (node (node (lf 55528894308389) (lf 8486367063997741006900) (lf 55528894308389) (lf 55528894308389)) (node (lf 116561454579844) (lf 7674755338759085572108) (lf 116561454579844) (lf 116561454579844)) (lf 1974385) (lf 94564711235595)))) (node (node (node (node (lf 548875) (lf 1008905281906409524) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 8855446060660679245876) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899512329) (lf 8191264177221939052564) (lf 4899512329) (lf 4899512329)) (lf 1728691)) (node (node (lf 42334217805837) (lf 116557561364552) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 954868680830386240) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 7674755351953225105444) (lf 132505178595533) (lf 132505178595533)) (lf 3473693)) (node (node (lf 14161240211) (lf 6641584557038233780252) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 1103496267042521096) (lf 33538661720085) (lf 33538661720085)) (lf 122610245066907) (lf 3424597)) (node (node (lf 10478020867438799962124) (lf 8264952087519248678956) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953575583) (lf 6272586614173472079880) (lf 12953575583) (lf 12953575583)) (lf 843877) (lf 85771235917852))) (node (node (node (lf 1597587) (lf 100064886849590) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 8855301946572114755638) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 8191264178321450680342) (lf 44535388921869) (lf 44535388921869)) (lf 16376496348)) (node (node (lf 139275) (lf 1008918476045942860) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 112156897542216) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 7674737340853250474026) (lf 6107619411) (lf 6107619411)) (lf 3162411)) (node (node (lf 7822230220957683957892) (lf 7084369465202851627036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 134700106776596) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14832738461) (lf 3490145)) (node (node (lf 6375596059) (lf 963864884029227052) (lf 6375596059) (lf 6375596059)) (node (lf 12953567408) (lf 7453151215494289850380) (lf 12953567408) (lf 12953567408)) (lf 1630370142498865194) (lf 954855489308098600))) (node (node (node (lf 13221568645) (lf 918836587893719098) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1035927976699265078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 972874286870429722) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3211529)) (node (node (lf 1695879) (lf 1008923970718318603) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 123152013983816) (lf 132504104607919) (lf 132504104607919)) (node (lf 186922681532436) (lf 7674755366246876266558) (lf 186922681532436) (lf 186922681532436)) (lf 3522869)) (node (node (lf 118757323341960) (lf 981870486714122268) (lf 118757323341960) (lf 118757323341960)) (node (lf 32439015923739) (lf 134703328296992) (lf 32439015923739) (lf 32439015923739)) (lf 14967038159) (lf 3506547)) (node (node (lf 2617548835) (lf 819754094939258932) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 7231889365801174908940) (lf 46734412128323) (lf 46734412128323)) (lf 16175161575) (lf 864785695783780396))) (node (node (node (lf 9740061023700435124228) (lf 918839886428602432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26941055131661) (lf 963872581550260282) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 118760006991904) (lf 1695947) (lf 1695947)) (lf 3195157)) (node (node (lf 9731940489) (lf 1035951068926492768) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1035947767908565082) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571222) (lf 3522881)) (node (node (lf 120409073885339) (lf 837761896379007016) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124061) (lf 1103492970789290026) (lf 4094124061) (lf 4094124061)) (lf 7181492323) (lf 756690508633669660)) (node (node (lf 99517145063587) (lf 954862082686779444) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151028807) (lf 6272586620770541846548) (lf 56630151028807) (lf 56630151028807)) (lf 16174948529) (lf 1053936880133685292)))) (node (node (node (node (lf 1138821) (lf 1035926879402246196) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 8634112153373526245428) (lf 1384489) (lf 1384489)) (node (lf 58829979639883) (lf 765694402843901974) (lf 58829979639883) (lf 58829979639883)) (lf 2023655)) (node (node (lf 86321394720901) (lf 6711476231) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062946280693858444) (lf 963875880085143616) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178579089) (lf 7453277330577507614758) (lf 132505178579089) (lf 132505178579089)) (lf 3211553)) (node (node (lf 46731190509573) (lf 8633832917002489233436) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 1103466580496564236) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 999920078253801626) (lf 3359067)) (node (node (lf 121506572181645) (lf 819749695013699628) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 7453223270889304653832) (lf 12819292319) (lf 12819292319)) (lf 843849) (lf 1053928084040663068))) (node (node (node (lf 872488965) (lf 981884783653765174) (lf 872488965) (lf 872488965)) (node (lf 335881) (lf 100062269603894) (lf 335881) (lf 335881)) (node (lf 12248998395249496195084) (lf 118757590827034) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16510599358)) (node (node (lf 647179) (lf 1053954470104891403) (lf 647179) (lf 647179)) (node (lf 1564847) (lf 116554944118856) (lf 1564847) (lf 1564847)) (node (lf 14698586323) (lf 7453340386469849055280) (lf 14698586323) (lf 14698586323)) (lf 3309867)) (node (node (lf 10256777044239291965446) (lf 8633895967397272535068) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3691421737) (lf 134700240994326) (lf 3691421737) (lf 3691421737)) (lf 53332690034767) (lf 3359083)) (node (node (lf 12819095707) (lf 1053936877918814252) (lf 12819095707) (lf 12819095707)) (node (lf 6644342851) (lf 6272586616372495335436) (lf 6644342851) (lf 6644342851)) (lf 15906726059) (lf 92368037249064))) (node (node (node (lf 11074183301) (lf 1008908580441292858) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 7822284280641524072506) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898083468) (lf 972886381498515482) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3326217)) (node (node (lf 7600842271574581133446) (lf 1053959967663112203) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 128649974808648) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 972891881875308612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3309881)) (node (node (lf 1269787) (lf 1080949679992668188) (lf 1269787) (lf 1269787)) (node (lf 94905178115550791936065562) (lf 16443441184) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 53332689952801) (lf 3187075)) (node (node (lf 11476967587) (lf 837768491569725492) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 972870987395973132) (lf 55531042054213) (lf 55531042054213)) (lf 16175128751) (lf 918828891312324652))) (node (node (node (lf 9740205152083120300038) (lf 981890281211904064) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124849165) (lf 1035930175722520634) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 118760812396576) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 14026940553) (lf 126453166162020) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 1080992560946430052) (lf 12550840499) (lf 12550840499)) (lf 15101272279) (lf 3162439)) (node (node (lf 8043492070650799079562) (lf 954855485617012776) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094074925) (lf 1103492972534120516) (lf 4094074925) (lf 4094074925)) (lf 15504007363) (lf 810733704162213916)) (node (node (lf 6641602578041397330052) (lf 1035926877187407924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583311200390) (lf 765693303332274196) (lf 963883583311200390) (lf 963883583311200390)) (lf 1007667) (lf 837768496066019380)))) (node (node (node (node (lf 1138823) (lf 1053941275965161483) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 864791188845625398) (lf 2751782949) (lf 2751782949)) (node (lf 129206375243971) (lf 7453250300183650320406) (lf 129206375243971) (lf 129206375243971)) (lf 16577650871)) (node (node (lf 95118293049477) (lf 126450682888203) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 8855419045659984740416) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 7674755353052736733222) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3195173)) (node (node (lf 10182981059645083369476) (lf 6715425576528734748700) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309031) (lf 1103473177566429196) (lf 4228309031) (lf 4228309031)) (lf 14832853205) (lf 3490139)) (node (node (lf 990878240020267148) (lf 837764095402262572) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592289) (lf 7453340364479616499720) (lf 4362592289) (lf 4362592289)) (lf 7584129065) (lf 774711504212951080))) (node (node (node (lf 1409392645) (lf 100064887078966) (lf 1409392645) (lf 1409392645)) (node (lf 96768366002340) (lf 918834386253217846) (lf 96768366002340) (lf 96768366002340)) (node (lf 121510062301387) (lf 972868789312208922) (lf 121510062301387) (lf 121510062301387)) (lf 3219847)) (node (node (lf 1187979) (lf 981901276328181844) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 117654455763016) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430134467) (lf 972886382974910512) (lf 14430134467) (lf 14430134467)) (lf 3522861)) (node (node (lf 12282224791) (lf 864776895194464284) (lf 12282224791) (lf 12282224791)) (node (lf 532533) (lf 134700509429786) (lf 532533) (lf 532533)) (lf 15101321435) (lf 3539307)) (node (node (lf 14966841503) (lf 1080958476085919788) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 765688905285763084) (lf 14161584323) (lf 14161584323)) (lf 1062978719843958954) (lf 1035920282600914984))) (node (node (node (lf 188423) (lf 1035930175722176523) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 981886979388538938) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 972891879056736282) (lf 6376005711) (lf 6376005711)) (lf 3260685)) (node (node (lf 3288473613) (lf 119856096378970) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607913) (lf 1080992560946430024) (lf 132504104607913) (lf 132504104607913)) (node (lf 52232641372183) (lf 972891882277961802) (lf 52232641372183) (lf 52232641372183)) (lf 3522875)) (node (node (lf 50031738740763) (lf 7084360464600666636328) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 1103489671851704356) (lf 102816351084699) (lf 102816351084699)) (lf 1013431976714764496) (lf 3416479)) (node (node (lf 12013887651) (lf 7896071253637961613364) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 7453340366678639755276) (lf 117111747289221) (lf 117111747289221)) (lf 1925327) (lf 981879282806915083))) (node (node (node (lf 221195) (lf 105559827677195) (lf 221195) (lf 221195)) (node (lf 11068316686594672459788) (lf 981890277923422272) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192783) (lf 7674611236765148987428) (lf 62128917192783) (lf 62128917192783)) (lf 3293463)) (node (node (lf 1812127763) (lf 131948912345099) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1103466580228128776) (lf 12282388643) (lf 12282388643)) (lf 52232909840411) (lf 3457357)) (node (node (lf 18143888236565) (lf 954855486690852904) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 1103496271471706186) (lf 35738356244535) (lf 35738356244535)) (lf 6778806341) (lf 864776899690758172)) (node (node (lf 810742502000967812) (lf 918833286741590068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 7453232284685629177876) (lf 44535120453701) (lf 44535120453701)) (lf 1666398938913718322) (lf 98960878764043))))) (node (node (node (node (node (lf 155653) (lf 954862086377865268) (lf 155653) (lf 155653)) (node (lf 88859811120685952419553286) (lf 8634040095779488186420) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528713) (lf 7453376399873705295892) (lf 4899528713) (lf 4899528713)) (lf 2023603)) (node (node (lf 1400971) (lf 1053947873035026443) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 1080969471201968192) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298487312) (lf 7453340379872779288612) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3277083)) (node (node (lf 10403111059) (lf 1080990363735162982) (lf 10403111059) (lf 10403111059)) (node (lf 3557187605) (lf 1103490769484300296) (lf 3557187605) (lf 3557187605)) (lf 12765696388194831515674) (lf 3342673)) (node (node (lf 18143888187405) (lf 810742495758942252) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575611) (lf 7453115184498247565320) (lf 12953575611) (lf 12953575611)) (lf 15504007335) (lf 1008892084880637963))) (node (node (node (lf 1335435) (lf 864791193073483830) (lf 1335435) (lf 1335435)) (node (lf 3288670245) (lf 864791190724673590) (lf 3288670245) (lf 3288670245)) (node (lf 8634058124478159274122) (lf 7453376400973216923670) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007277)) (node (node (lf 7527046280383705464964) (lf 131948912115723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 1080969471202197568) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 7453340383171314171946) (lf 5839167571) (lf 5839167571)) (lf 3227943)) (node (node (lf 14295670933) (lf 8486313007608072929308) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 1103496267310956556) (lf 105015642742935) (lf 105015642742935)) (lf 15101304989) (lf 3408225)) (node (node (lf 6375612447) (lf 8633941012189639344172) (lf 6375612447) (lf 6375612447)) (node (lf 12953567408) (lf 6124985642184786214924) (lf 12953567408) (lf 12953567408)) (lf 598057) (lf 92368037019688))) (node (node (node (lf 9463472261) (lf 864793387331960843) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 8265123229802647207990) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 7674611231267590848538) (lf 121509793800333) (lf 121509793800333)) (lf 3416479)) (node (node (lf 1433739) (lf 1035944471856726100) (lf 1433739) (lf 1433739)) (node (lf 132503030849709) (lf 1035947767908483144) (lf 132503030849709) (lf 132503030849709)) (node (lf 186922681647172) (lf 999917876343980080) (lf 186922681647172) (lf 186922681647172)) (lf 3309873)) (node (node (lf 14563860617) (lf 918820090991411228) (lf 14563860617) (lf 14563860617)) (node (lf 34638710399003) (lf 909811795379175450) (lf 34638710399003) (lf 34638710399003)) (lf 14967070935) (lf 3359091)) (node (node (lf 10625756950164884652048) (lf 7896026217641687826484) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 972867688861040652) (lf 14161633475) (lf 14161633475)) (lf 16175177901) (lf 837764092583575563))) (node (node (node (lf 1368199) (lf 105562176553024) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 918836585276473402) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 909820588183601184) (lf 1712335) (lf 1712335)) (lf 3260687)) (node (node (lf 3288604689) (lf 123152013983755) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 1035944469373681748) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 135804250415255) (lf 3309887)) (node (node (lf 102815008792731) (lf 8855247895680004816936) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362575931) (lf 1103503965503078436) (lf 4362575931) (lf 4362575931)) (lf 1859683) (lf 3383707)) (node (node (lf 55528894341157) (lf 8633941016587685855284) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 972888579582279692) (lf 954875284410613892) (lf 954875284410613892)) (lf 202317723467824) (lf 94567328940076)))) (node (node (node (node (lf 286739) (lf 98965107015732) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 1035926877187637300) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436416009) (lf 7453178242589612261398) (lf 5436416009) (lf 5436416009)) (lf 1108019663920054450)) (node (node (lf 80999653353768227677749252) (lf 119856096297032) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 8486457142587358347328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353743) (lf 972888581192892452) (lf 132506252353743) (lf 132506252353743)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 6715371533333206204444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363464594523139899412) (lf 134704671031304) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 122610245001371) (lf 3473749)) (node (node (lf 10478020865789331144716) (lf 810742497637990444) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819325111) (lf 7453178234893030866952) (lf 12819325111) (lf 12819325111)) (lf 6913040457) (lf 1035913683047514123))) (node (node (node (lf 1597603) (lf 918834388870463542) (lf 1597603) (lf 1597603)) (node (lf 335909) (lf 918834384642572342) (lf 335909) (lf 335909)) (node (lf 42336231399437) (lf 765696601867157530) (lf 42336231399437) (lf 42336231399437)) (lf 2023615)) (node (node (lf 253969) (lf 112156897542155) (lf 253969) (lf 253969)) (node (lf 1433771) (lf 1035940071326974024) (lf 1433771) (lf 1433771)) (node (lf 6107586627) (lf 7674755355251759988778) (lf 6107586627) (lf 6107586627)) (lf 3195179)) (node (node (lf 1237015) (lf 819740898920677404) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 1103472078591655956) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 8265136760400524181660) (lf 3514795)) (node (node (lf 4228112407) (lf 981879282807144492) (lf 4228112407) (lf 4228112407)) (node (lf 1581232) (lf 6272568601973985820684) (lf 1581232) (lf 1581232)) (lf 1630370142498668586) (lf 981877083783626763))) (node (node (node (lf 10000375941) (lf 954865381221548043) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1053942375477182518) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707800064226900869260) (lf 7453340374375221149722) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3227913)) (node (node (lf 1433759) (lf 117654455762955) (lf 1433759) (lf 1433759)) (node (lf 106114751766697) (lf 1035951066443415624) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510599237829) (lf 972888582937722942) (lf 121510599237829) (lf 121510599237829)) (lf 3424567)) (node (node (lf 14496743572) (lf 85768618442780) (lf 14496743572) (lf 14496743572)) (node (lf 94905178124558541550665770) (lf 134703730999328) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967038111) (lf 3539315)) (node (node (lf 2885984291) (lf 8486322028001467220020) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 7305676342096147333132) (lf 55531042021443) (lf 55531042021443)) (lf 1974507) (lf 94562832187403))) (node (node (node (lf 9740205138888510980100) (lf 954868683447631936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 981886980059775034) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 909834881834975264) (lf 14966972615) (lf 14966972615)) (lf 3227925)) (node (node (lf 11879456909) (lf 1053965465221333003) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1035951066443448416) (lf 3959857203) (lf 3959857203)) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 120409073901723) (lf 864783492264230952) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362575925) (lf 909820591472197674) (lf 4362575925) (lf 4362575925)) (lf 6913024067) (lf 774704900767711243)) (node (node (lf 99517413531813) (lf 963869282075738164) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630151012419) (lf 7010456383720266088468) (lf 56630151012419) (lf 56630151012419)) (lf 132507057660081) (lf 1080958476085461003)))) (node (node (node (node (lf 1204357) (lf 1035926877187244043) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 8855491096656953032756) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 909809593067241494) (lf 113813212455107) (lf 113813212455107)) (lf 2023639)) (node (node (lf 95118293082253) (lf 9060515912) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 8855401031261475225664) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353681) (lf 7453340380972290916390) (lf 132506252353681) (lf 132506252353681)) (lf 3244321)) (node (node (lf 46732801187861) (lf 6641602571436743295004) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566636692) (lf 693631316683603980) (lf 134152566636692) (lf 134152566636692)) (lf 990912328639266970) (lf 3391835)) (node (node (lf 86321998758028) (lf 8264961094718503436332) (lf 86321998758028) (lf 86321998758028)) (node (lf 7084410014100092207262) (lf 7453232278088559411208) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 843817) (lf 1080949679992307723))) (node (node (node (lf 1409359877) (lf 1008906381149601846) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824421) (lf 1035927976699035702) (lf 97318121824421) (lf 97318121824421)) (node (lf 1495239061920104460) (lf 6272631660065350516762) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3162371)) (node (node (lf 647199) (lf 1053954472319729740) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1035944469373550664) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 7453367408067613327408) (lf 14295916739) (lf 14295916739)) (lf 3375405)) (node (node (lf 10671546515) (lf 837755297430192156) (lf 10671546515) (lf 10671546515)) (node (lf 450613) (lf 1103472078725873686) (lf 450613) (lf 450613)) (lf 53332690001999) (lf 3441003)) (node (node (lf 14966579355) (lf 1080958476085690412) (lf 14966579355) (lf 14966579355)) (node (lf 97322144410151951708749891) (lf 7010456379322219577356) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 130307900137643) (lf 92365687947275))) (node (node (node (lf 13221666949) (lf 102263641899066) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 8633941019886220738618) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 7674755346455666966554) (lf 1695823) (lf 1695823)) (lf 3178765)) (node (node (lf 1187857) (lf 1080981567642140758) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 131948912345160) (lf 132504104607917) (lf 132504104607917)) (node (lf 9002984002601856041108) (lf 7674755370644922777670) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3359035)) (node (node (lf 32437673631771) (lf 1035913683048103964) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124557991190806554) (lf 1103473179177041956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 193520556818512) (lf 3219847)) (node (node (lf 12013838499) (lf 864790089333997620) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 8191120057635816423436) (lf 55531042086981) (lf 55531042086981)) (lf 1974479) (lf 954857684640038923))) (node (node (node (lf 756683911430455428) (lf 1008911876090232843) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672508964) (lf 918839882200711232) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 53331750412365) (lf 999910174259494944) (lf 53331750412365) (lf 53331750412365)) (lf 3211543)) (node (node (lf 14027202705) (lf 128649974808587) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1103458883646619656) (lf 12148170915) (lf 12148170915)) (lf 15101272277) (lf 3342663)) (node (node (lf 8043618171440365453450) (lf 92365688209448) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094074909) (lf 1103496271069052996) (lf 4094074909) (lf 4094074909)) (lf 15504007331) (lf 819740903416971292)) (node (node (lf 810742502202319010) (lf 1053941275965325364) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1035941177349128326) (lf 855765297221861396) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 811091) (lf 864790093561856052)))) (node (node (node (node (lf 1204359) (lf 1053941278180196404) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 7527136373262611120182) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 7453277321781414592534) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007723)) (node (node (lf 112711552835717) (lf 126453166161992) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 972888581327110182) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227941)) (node (node (lf 12147925139) (lf 7084360458003596869660) (lf 12147925139) (lf 12147925139)) (node (lf 4228309015) (lf 1103475376589717516) (lf 4228309015) (lf 4228309015)) (lf 14832853197) (lf 3539291)) (node (node (lf 120956816359564) (lf 864785691287486508) (lf 120956816359564) (lf 120956816359564)) (node (lf 35738356162593) (lf 7453376393276635529224) (lf 35738356162593) (lf 35738356162593)) (lf 827465) (lf 810740301231980584))) (node (node (node (lf 2483134469) (lf 1035927976698888203) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 8633995060882726027318) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713566560397) (lf 6494019610548032061466) (lf 112713566560397) (lf 112713566560397)) (lf 3227907)) (node (node (lf 1302673) (lf 1008922871206674443) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1035945568885194824) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134419) (lf 7674755358550294872112) (lf 14430134419) (lf 14430134419)) (lf 3178801)) (node (node (lf 14429905047) (lf 7527136358968959959068) (lf 14429905047) (lf 14429905047)) (node (lf 434217) (lf 1103472078994309146) (lf 434217) (lf 434217)) (lf 123710025195679) (lf 3285391)) (node (node (lf 35736342732817) (lf 7084369478396991160372) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235326147) (lf 855760899175350284) (lf 15235326147) (lf 15235326147)) (lf 16175177963) (lf 1053934681110429736))) (node (node (node (lf 319495) (lf 1035930178205564986) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 1008908577555415098) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 999917874867585050) (lf 6375989319) (lf 6375989319)) (lf 3293453)) (node (node (lf 5435957261) (lf 1035947767908483083) (lf 5435957261) (lf 5435957261)) (node (lf 132503030800529) (lf 8855392030659290234956) (lf 132503030800529) (lf 132503030800529)) (node (lf 1540282755446358038) (lf 999917878088810570) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 3162431)) (node (node (lf 85231410240267290920763402) (lf 810740296735686696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454634) (lf 1103490771363348516) (lf 104466155454634) (lf 104466155454634)) (lf 123709958095064) (lf 3441021)) (node (node (lf 15235113123) (lf 8043645206227906461748) (lf 15235113123) (lf 15235113123)) (node (lf 116561924366530) (lf 7453367388276404027404) (lf 116561924366530) (lf 116561924366530)) (lf 1925295) (lf 981879286095626284))) (node (node (node (lf 352267) (lf 105562445217856) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 1008911876090298432) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 972870989006585892) (lf 53331750395977) (lf 53331750395977)) (lf 3326231)) (node (node (lf 5570256915) (lf 131950724382820) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 134699301470216) (lf 12282388627) (lf 12282388627)) (lf 50033349713947) (lf 3490125)) (node (node (lf 18143888236557) (lf 1035920280117870632) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 1103503968053215306) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 6778560549) (lf 85771235688476)) (node (node (lf 810742502202318980) (lf 954862083760619572) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4899528773) (lf 7453250299084138692628) (lf 4899528773) (lf 4899528773)) (lf 2023669) (lf 98965375221812))))) (node (node (node (node (node (lf 286725) (lf 981883684142137396) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 981883681524891700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 7674755343157132083220) (lf 5436416069) (lf 5436416069)) (lf 1859795)) (node (node (lf 1663115) (lf 1053947875249963072) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 918839883811356736) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 7453367401470543560740) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293467)) (node (node (lf 12013723795) (lf 1080992560946429963) (lf 12013723795) (lf 12013723795)) (node (lf 4094074901) (lf 1103492968507588616) (lf 4094074901) (lf 4094074901)) (lf 104576584825607806998102042) (lf 3375445)) (node (node (lf 33537319477269) (lf 7527082324569524437036) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953575607) (lf 7453151213295266594824) (lf 12953575607) (lf 12953575607)) (lf 15503777959) (lf 1008892087766876188))) (node (node (node (lf 1597579) (lf 864791193341919286) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 8486367065097252634678) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 7674755344256643710998) (lf 1679437) (lf 1679437)) (lf 2007261)) (node (node (lf 7527046286980976582794) (lf 131950724382792) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450159) (lf 963882476215304264) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 7453367404769078444074) (lf 6107603027) (lf 6107603027)) (lf 3260711)) (node (node (lf 99516339626117) (lf 8633886960198017777692) (lf 99516339626117) (lf 99516339626117)) (node (lf 855784546461073558) (lf 118756652048396) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832804045) (lf 3440993)) (node (node (lf 2080595991) (lf 918828887084433452) (lf 2080595991) (lf 2080595991)) (node (lf 12953567408) (lf 6272559594774731063308) (lf 12953567408) (lf 12953567408)) (lf 1925227) (lf 92368305455144))) (node (node (node (lf 10000343173) (lf 864793392365174842) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 8634085132875273601078) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 972870988335497242) (lf 130305886822541) (lf 130305886822541)) (lf 3383707)) (node (node (lf 1695883) (lf 1053958868151468043) (lf 1695883) (lf 1695883)) (node (lf 106114751783081) (lf 1053962166686400584) (lf 106114751783081) (lf 106114751783081)) (node (lf 186922681647124) (lf 7453367415764194721854) (lf 186922681647124) (lf 186922681647124)) (lf 3424565)) (node (node (lf 14563844233) (lf 954848888547246108) (lf 14563844233) (lf 14563844233)) (node (lf 33539064422427) (lf 936833393143447578) (lf 33539064422427) (lf 33539064422427)) (lf 14967070927) (lf 3424627)) (node (node (lf 10625756967207516225552) (lf 8043600170231632674868) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235375299) (lf 7453232280287582666764) (lf 15235375299) (lf 15235375299)) (lf 15906480301) (lf 837764098019508268))) (node (node (node (lf 1630343) (lf 105557948629003) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 954865382295502906) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 909823886718533664) (lf 13893198023) (lf 13893198023)) (lf 3293455)) (node (node (lf 5436088337) (lf 123154631262304) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497287824) (lf 1080980466318475348) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 122609976533143) (lf 3350935)) (node (node (lf 120407194837147) (lf 7084369471799921393704) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124085) (lf 1103492970520854566) (lf 4094124085) (lf 4094124085)) (lf 6913040483) (lf 98965375057927)) (node (node (lf 88253503491431971867082756) (lf 8855301945472603127860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 116561924366468) (lf 8191264172823892541452) (lf 116561924366468) (lf 116561924366468)) (lf 16175177937) (lf 1035922479140667403)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962757812235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1053941275965554740) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 972862191973908502) (lf 1663051) (lf 1663051)) (lf 2007253)) (node (node (lf 81000833945388945089052676) (lf 123151745351691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 8634031095177303195712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353741) (lf 8191264186018032074788) (lf 132506252353741) (lf 132506252353741)) (lf 3522845)) (node (node (lf 1220629) (lf 7084306414808068325404) (lf 1220629) (lf 1220629)) (node (lf 134152566751396) (lf 1103503963624030216) (lf 134152566751396) (lf 134152566751396)) (lf 999920078253867210) (lf 3490133)) (node (node (lf 10478020867438799912972) (lf 8633886968994110799916) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12819325103) (lf 972862191034384392) (lf 12819325103) (lf 12819325103)) (lf 925799) (lf 1035913685531148316))) (node (node (node (lf 7158066364012550996100) (lf 954863185621057590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 963870381587365942) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 855768595756744730) (lf 44535388872717) (lf 44535388872717)) (lf 16577716415)) (node (node (lf 385041) (lf 112159514984524) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 1053954470104891464) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 972888581595545642) (lf 6107586579) (lf 6107586579)) (lf 3244331)) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 1103489670777962516) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826911) (lf 3424613)) (node (node (lf 6375596055) (lf 94564711465004) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7453160222693544607756) (lf 1597507) (lf 1597507)) (lf 13355992207350703931434) (lf 981877087072370728))) (node (node (node (lf 11074117765) (lf 981886982677020730) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 1080963973644058678) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854109071898132620) (lf 7453367395972985421850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3260681)) (node (node (lf 1695903) (lf 117657073123414) (lf 1695903) (lf 1695903)) (node (lf 97318390276241) (lf 1080987063388209224) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311307415701) (lf 7674755369545411149892) (lf 119311307415701) (lf 119311307415701)) (lf 3227961)) (node (node (lf 118757323341960) (lf 1035913683047874588) (lf 118757323341960) (lf 118757323341960)) (node (lf 94905178124558541550665754) (lf 111058929401888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265145767599913156766) (lf 3252619)) (node (node (lf 2886000675) (lf 8633895980591412068404) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 7453250294686092181516) (lf 46734412161093) (lf 46734412161093)) (lf 16175161551) (lf 94567328710700))) (node (node (node (lf 79791760605864921497911300) (lf 963875882702389312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 8634058113476532584506) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695943) (lf 909835981346619424) (lf 1695943) (lf 1695943)) (lf 3277077)) (node (node (lf 14026940557) (lf 1053965467436007520) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 1053968763756265572) (lf 3959873587) (lf 3959873587)) (lf 123709622509781) (lf 3457347)) (node (node (lf 120409073868947) (lf 8265006128515753967656) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362575917) (lf 1103492972131467326) (lf 4362575917) (lf 4362575917)) (lf 6913024035) (lf 774704907143184412)) (node (node (lf 99517145063557) (lf 981883680853655604) (lf 99517145063557) (lf 99517145063557)) (node (lf 98530627489893313900199942) (lf 7453178241490100633620) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132506990543024) (lf 819754097288069172)))) (node (node (node (node (lf 1335429) (lf 1035926879670681652) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 837769591081353270) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 7453223278585886048278) (lf 120410416455883) (lf 120410416455883)) (lf 2023607)) (node (node (lf 112710479126669) (lf 6711476235) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 981890278594658368) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670284) (lf 7453367402570055188518) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3277089)) (node (node (lf 10182836931262867980292) (lf 7084324429206577840156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 134699569905676) (lf 1499191) (lf 1499191)) (lf 999919527894007962) (lf 3440987)) (node (node (lf 120956816408724) (lf 819749696892747820) (lf 120956816408724) (lf 120956816408724)) (node (lf 1581121) (lf 7453250292487068925960) (lf 1581121) (lf 1581121)) (lf 925797) (lf 1080949681804935196))) (node (node (node (lf 2483101701) (lf 1008906381418037302) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 1080963973643829302) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495237412451287052) (lf 7453223280784909303834) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3187075)) (node (node (lf 647215) (lf 1080976068271767563) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 1053958868151468104) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 972885283463266352) (lf 14295916691) (lf 14295916691)) (lf 3457325)) (node (node (lf 12282159251) (lf 7527109337371195686940) (lf 12282159251) (lf 12282159251)) (node (lf 532535) (lf 1103489670912180246) (lf 532535) (lf 532535)) (lf 12913153249393756454942) (lf 3457387)) (node (node (lf 12819095703) (lf 918828888695078956) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 7453178237092054122508) (lf 13356277955) (lf 13356277955)) (lf 15772442827) (lf 92368305684520))) (node (node (node (lf 13221798021) (lf 102261292744715) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 918836583665827898) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 972888580521803802) (lf 5436465227) (lf 5436465227)) (lf 3195149)) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 1140957193) (lf 1140957193)) (node (lf 132503030833297) (lf 1053968763756265544) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 972888583474593862) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440955)) (node (node (lf 32437539397651) (lf 1080949679992897564) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276715) (lf 1103475378200330276) (lf 105015911276715) (lf 105015911276715)) (lf 193520556818464) (lf 3375485)) (node (node (lf 15235063971) (lf 7527136372163099492404) (lf 15235063971) (lf 15235063971)) (node (lf 97926681079912863791333380) (lf 7453277316283856453644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974447) (lf 954857688331354156))) (node (node (node (lf 1138699) (lf 1008911878976176192) (lf 1138699) (lf 1138699)) (node (lf 11068316686594672508940) (lf 954868679756546112) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62127843434573) (lf 7453232293481722200100) (lf 62127843434573) (lf 62127843434573)) (lf 3227927)) (node (node (lf 1543675923) (lf 128652189450340) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1103463281693196296) (lf 12148170899) (lf 12148170899)) (lf 123159866687700) (lf 3375437)) (node (node (lf 8043618172539877081226) (lf 1035920280117641256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094009373) (lf 134704671522884) (lf 4094009373) (lf 4094009373)) (lf 15772442787) (lf 837755301926486044)) (node (node (lf 774711505958748292) (lf 1080962874132201524) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1035945575865442438) (lf 909808493555613716) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 811059) (lf 864790093830291508)))) (node (node (node (node (lf 1335431) (lf 1080962874132037643) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 7822284278442500816950) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 972874286601994262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007707)) (node (node (lf 112711552966797) (lf 128649974579211) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 8855446067257749012544) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 8191264187117543702566) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3309861)) (node (node (lf 12147990677) (lf 810733699665920028) (lf 12147990677) (lf 12147990677)) (node (lf 3691307031) (lf 1103489670241091596) (lf 3691307031) (lf 3691307031)) (lf 14832853149) (lf 3162463)) (node (node (lf 2214846491) (lf 7527136367765052981292) (lf 2214846491) (lf 2214846491)) (node (lf 35738221944865) (lf 7674755336560062316552) (lf 35738221944865) (lf 35738221944865)) (lf 827433) (lf 819747500486737960))) (node (node (node (lf 4630618117) (lf 1035927979182309430) (lf 4630618117) (lf 4630618117)) (node (lf 96768366002312) (lf 8634031089679745056822) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912724033677) (lf 7231889373497756303386) (lf 114912724033677) (lf 114912724033677)) (lf 3252619)) (node (node (lf 1433745) (lf 116554944118795) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491159056) (lf 1053959967663112264) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569923) (lf 972888581998198832) (lf 14698569923) (lf 14698569923)) (lf 3211569)) (node (node (lf 7896026205551422750854) (lf 7822284264148849655836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 532521) (lf 765696607303057434) (lf 532521) (lf 532521)) (lf 15101321431) (lf 3408241)) (node (node (lf 53328528777233) (lf 819754093060210740) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 909804095509102604) (lf 13624729795) (lf 13624729795)) (lf 15906726093) (lf 1080956278874701864))) (node (node (node (lf 581639) (lf 1053944574500093963) (lf 581639) (lf 581639)) (node (lf 8633913991695816810634) (lf 102261292859450) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 765702099425329184) (lf 14027448523) (lf 14027448523)) (lf 3162383)) (node (node (lf 2214731785) (lf 1053962166686400523) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607889) (lf 8043744298613848326220) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881991) (lf 999917878491463760) (lf 122610110881991) (lf 122610110881991)) (lf 3211583)) (node (node (lf 85232590831888008332066826) (lf 8264952085320225423400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454618) (lf 1103492970386636836) (lf 104466155454618) (lf 104466155454618)) (lf 123709958095056) (lf 3473789)) (node (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 972885281047347212) (lf 954875284410613892) (lf 954875284410613892)) (lf 1892559) (lf 1008900880973791243))) (node (node (node (lf 614411) (lf 1035933474257109003) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 105559827742784) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 8191120070829955956772) (lf 62127843418185) (lf 62127843418185)) (lf 3162395)) (node (node (lf 10134659219) (lf 1053968763756265483) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1103472077786349576) (lf 12550824099) (lf 12550824099)) (lf 12765696389844703002698) (lf 3539277)) (node (node (lf 33537319477275) (lf 1080956277062664232) (lf 33537319477275) (lf 33537319477275)) (node (lf 11732417495893935505438) (lf 134704671621200) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1603336999258325028) (lf 918820095219302428)) (node (node (lf 88858040197222780681601030) (lf 8634031088580233429044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 7453277320681902964756) (lf 40136939708425) (lf 40136939708425)) (lf 2007251) (lf 918833285130780683))))))
set_option maxRecDepth 524288 in
private def p22291 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aba35ec299192230e460c8bc700fa06a41a480fb04d6093435987210d0e0574339c17d18c506b66bf81ad1886306c0d4804501d60a640308da70ce61d4c34886bd18ca03941ce81c302f235d41328ddb0579377e2c782be835b377c60681ad01ca30c20d6c321035a073c02e829918620e746facde91be31d3c3528dbe9bd301f407586950d5e070c125817904ca35d26efc1cf00fa0a646e6c34904a21abc3a786a500ba0a646f58dbf843a353a6d3c1a900ba0c846d34d7f9872306402d81a919220d2407582991b7e05e433c8d7f0d5d36fe60c80fb00b606a41a4807d02ba1a0c6bfc74f0cee37ac6d34d719ae237d46264701805a07ea242cddf08b6154c32f87530d221c040e382b9090935c66df8c9319222e5461c8c191bd60ada33cc07d0102094412681cd04ca35fc63b42b78352038402c834900fa0a646d386730cf219dc3a9873d0e9e19246b886b10dc2093415b8dba9ae3016403e8d710e421acc6e682509b7f37ac14f8dbf171a312460680e1043e37a26dfc29f00ba01ec0d48dbf0692073c12886af0d5a1d3c3aa86a50dbe353c6f88dba9b7f36fc65043f980ce0fe26dfc29f0352306c5cb821f1b7d368612886859b421a12372c7210dc937ce14f805d035236ec6f98d4e9bdf08746f74df5992a32cc5cd8c21052e038410f86a9834e0c7c3544df38d4a1d3c3704df1873237be1108b989bdb0e641cd8c669bd70c6c18e8c189bd306b43544de78ea619fa097c0f7025d01d603080749bcb04040174d0f8092343a6f1c1d103ed378627e8cf29bbf03a422d80b88ccb199405c4db380ba36ca6eec0f508c2034a56fc0f508c6034a26dc4db15bd35de6bb80909bb7084c03a466f8e7a19ba6ecc6f30c9101ce02c80729baf0a6c6a74dd5810a0a840694421810e10826e9c2d701a5109604384249ba315442434dcf8636353a6e6c00700d5372e128800d02b9372601980908a6f154c29b4dc780b204c26e2c39b06fd370e1a58cf29b83197c05c4d519aa208026dfc0e10d5136f602c8219006e01aa6ddc34906f936e606f821f052e1aa26dbc39d057d35662a984868d5301646b887210d5207fc00680071ab135c602c86510cf635c2362c6c51a9d1b8e39e86e29b6b0e5c13282e09b6703ec0d3807d06920c840ae8da71b6335ac3414daf8e421aca6d6c1a900f636b237ac6e70de936b61be815d0dca1c843434d779aee02e2330c6610171361e6c381c29b57016406b808d00da36a66c286589b4f03ec0974da5895614c42804da39ad61a526d0c73d0d61367e0468d9d8d661c8432e4d9b81da0a0c1704d99810203b41418d7e8eb70de41d447158eb61c526cbcd6b0d5d199e33380b89a3b1aac68e82bc9b2b0bb436ac34f0c8f191c36a4d9388ca034a6c8c30903cd363e0758d749a9302f40618d489abb092c05c8d5d0d5936363a986aa9b170e5c15f4d898e9e1a926c3c6951b0b1d3c3264d6380ba087c6b14d838eca1b5232bc7550cad33ce2fd862319e61d123aec75d0c4536060778d7f809e02826bec07d00ba073c6b9824b0d4635ee3aa86ac9af301746b94d778cbe1d4c32a4d758102011405046638cc602e26b9c1cf04011b1636286a69ae301ac002812e9adf023415e86571adb1d5435f4d6b8e9e19da362cd1b025d190e32186c49ad31d4c339463780b618da6b3c73d0d0935566aa86a09acb069c0974d63806a01aa6b0c7530d41357e3aa86808de71d4c3794d5d8eaa19826a5c07d052a0e84072863a8c7f017410e83a103fe070c35087530d2118ee0e180b91a961a4231bc0fb0172197c33086630c6e18ec31f86910d0219dc0e2815f0a6204c26adc6790e7a1a9a6acc12f00d6355e3398d558ea61922335c7550cd507f604281fc9a2f021c68b4d538c861aa26a8c6a90172190c33341fd8556097a0fac1f5002e07f26a7c1cf03fd353615e80b90d7a352e3a9865e9a9301340504d4788e611220bbc08302ed3516307862a9a870b6c1d64d41827a0cb269fc09708a534f608f8d398c2234e2323c6470eaf1d5c3114d3b8eb2155269cc2f1062134de2ab87598e4a191632287590c4507560ea802e9a6b155c25287271a671c2c26347098aaa1c243ad87249a63183c25884f10a5204842694d2f8c1e0bcc09283108e8f1d1c2fd470b8ea21c2a696c7070e271d9438942ff86be0d8417f825c8af315e430646c78ea21b1a695c3ab05970b7c16580d28af300a401585789a5314ac693c09703311286154825c892f125c06084a09a4b12942624d23802a00ac1ef4d21870a0d7a685c3bf1a15347e0438467077e1092187c611061d34763a986bc88db11b40dc84e70a9d346e39e86789a330bcc18741d583aa075c3064d1788d2109268ac5ef054e343623880d287df148c22740098c0e13aa000c009000210041f78d0d09051c7e3a9871e9a27148c2294d118b8e18aa687c06101e208e403a4d0d8de61d4c3804d0b810e119c20e4d0988c2341e03383b707e93416230849e9a07018423083f49a0311841f94cff8b8e33f62ff8cfb8a5618aa67cc61f082233de27f8cf58c461c4c679c7650ead33c62d982ad04bd096e0ec825a99df187c20885ac99db187c13a8ceb8c461adc3a0875e99d3148c3154ce78c3e1044282410b821605ca672c4b5096e00ba671c62105de0dec1b2834c99c3187c29884ab09fd) (ReplayFast.packedGroup 6 0x1c0600c87008ea701e46b7475180f235da3a7c05d1aa1000622c80008e9b0a746cf474788b635623a0c0791b5504be0d0812e8e7b019c6ee47378342371a399c1a11b7116be03c8dc88b5b0a6c6be406f80b201ba035c05900d501c602c807080db016403645ab8c3a16b22d4c61d0b5d141e30e85aa8a0718742d444ff8c3e141a1f8c61f0a05093e30f84fe82bb01ec0ae41ff80ba07fa048c0790121092e03e824e840f01f4125415f80f6057a02fc05f07e1023603c808c82c301ec0b0420380ba080a102c05d040d080602e820082630174102405b80b604c2099c05b0265023e03c808e84a301f4128434d8c420d32282c61f0a09140630f850086ab18841aa43538c420d4a1a8c62106a10d3e310834e849b01f4126416380f6058a397c7510e8d1c463a887108d9b1d44366472d8ea21cba31ec74f0c791b3e3a786ce8d3b1d3c34e466d8e9e19b2376c7531b8118d63a986348dd71bb437546db8dda1b6a365c6ed0d951aee37686ba8d1f1bb4347472b8e5a1caa38dc72d0e351c3e396870e8dfb1cb437e468d8e5a1a321dac74107691cc63a087368df71d0437d47218e821cc2320c7650c811c163b287328dcf1b9c38246d38e421b4a34fc7210d3d1b4639e86d08d2f1cf434b46398eaa18e234dc7550d35188e3b186228e971d8431147498ebe188a2fdc74d0bf51d163a585fa8ddf1d242fd46418e8a17ea1dac6ef0769003e320800e8c7b18f400746398c72003a31ac635001d361e06f80591b0d364e1a481a9053a0df26c0c059033e038410f803502f6361a6bac2ab0b9a0e141314d7380ba375a6b2c0fb00b635926a7c19f1a9d358e30f8da4894302142504d0180ce3402682c0f31a091076043841c8153020405440a581020292189c61106250836032820c883f021c20f4423810e108a108c0650421083e032820e84c70214131425d810a097212fc08504bd096e042825a84c3021413044d38c1e134a678c08519e10fd603383f4827f018c09f40a38102028a050c0810141029e04080a689ab183c26a44d18c1e134226bc60f09ad0c463088310862b184418a410b8106042a0b9c08302e505c6041817082eb020c0ba43f780ce0fda1f9c06707e534663088d189a3b110c3154ccd85660e5235ec2b31b251aae22a86778566034a14cc1ad053232546598c4d194a0a5c03d81cf18d2039433b8bdb04d608741d0867e8cef32cc6348c4d194a2dc433b8b9b073e1a866008143199919fe68e824a873f087c072819f039e01ec14b805d01f205ec35580351ac60e7c32487530c6a19fc350800f1a9e057c6b9856d095a370a33bc081196631a40728c4d033e32940e7807b052e03ac022814118020e840bd81c30d2e1cf4358824b04ca35d405285918a56065a1bfc119095233ca14cc59106fe360414c867718722e345db8c431862087c03c826b039e092c35e8dca8cef06a433b805d1b762e5c5e78c6501c2087c019839d02fa361e6c3806a9b7701ec14c8349039e09446dd821f1b9936ee14c8b911be62e1233bc07b053232445ca8c63178e0d24070817d006609ac33b4db7970e06045c2437f8b220dfc6c0cc4919261936650807b06920a7c0e7864c9a9f01ec07c817b02b90dfe2c881ad06fe310c6488b97035231941ce86ab0dbb2ff435bc143195d1ab621f849a8d5703840bd8d871ac5197e3a086b686ff16440d6837f0cbe2e3461880b917de1a960a18c568cbf073c03e82990692193612886af0e9e1a921bfcb951872318c118829901c206a41a4839d00b201f43268251000e01ac32487530dba0dfa326c39d05321ab43aa8d4e81730e740d1821f01c2073c02e807d053202046b186490c9a1d4c3a7865f0d561a5436080b90496071c0e18db704ca099c23d8179186e360462a4d4f8dbe0dfa35fc17b1ae11a96352805d063637bc6a7468781c2358a2c8c5911892324c650829f00f6073c1a482510d5a1d5436f81a9063637b46dd4591835a1a1c35f85908d8705040ca459198ca0e740728c430352017414c83a5063608740a08bfd143605ec0e186950d2e1d3c39e86a50d8608142c882be8d7f0a6403e81cf1bb636fc5db8c3104d6092c35687550d7e08746e54df381b609ac0be86b29be337c40be817b175537c65df818117ed1ace03e834904a21acc390865d1b3e00140464dcb8532372a6edc1cf00ba0a646df8c31034603941ce831b1be9373e352874f1bd136fe0e7807d00ba0a641a482510d5e1d3c352831b1b7d3736357874f0d4a017414c8dce9b9703941ce82bc9b430c6c6f94d9f80fa06a41a48da102b91a1e14c8c91187201f40d4834918c603943628bc704d605f412686b30e4219743438df08d8b0e74072834903520a6407586c504ca35d40bc8d718d02070a6b6c553193d1a0603e86970d261cf43aa86b10d02372a362c299069203941ce81a900fa093435687550d2605040e1817b17f51af66b686ac8cef367c12641ad9ae206b464a8cb3194a308462680fb034e0a5c02e831f043a1b120d6c1ad1892324c6508c1d00f60d2414f81cf04a21abc3a786771b4d06b60d686bd1b9a310c60d8bcf01b631941ce817d1b4706a46d38da30385373614c807d039e376c6e68c0c9be30234002815c9bb7073c03e805d05320c846f88321039e01f402e82990692376c1284df1976e09ac1258ddb9be2)) (q (ReplayFast.packedGroup 6 0xa5c02e8db1028209941338c171b1e02941d08d4b023e37a40e184551b121a646bc86430b020afc2f182b301c217826dfc225043a1a941124dbb808608940bc8d8f04ca08746d84db99ad635f618f8d648b2303ac112821d0b212dc61368b70844b30e41128c90996b139c1f945ad81de0a6c0e7805d006200e465a843f014a099410385ad0d5e35ec2c08d850cc2342403983eb1971354601a80df033e01ec14d8d7700d60e5c3248d51017e2d3a660ccc108b2019c65c4d5181c60a6c02e806b0c922d3c37680c91981301607781930882028a26fc2651aa111de324864f0ca21bb45a786970c860e5c6be4465872e2d3c324429581aa03040398465080630141db84df07e5055606a805d052a01f4348815508ee1bb2070c5bf01c136de6b486689983116c35581bb198117ee36d85fa8b23010c11281cf008a36dc13285909b6303940e78db09b6f03946d8c07d074219fa6c5c427090531ce29a853300b636c40af4be788aa301c22d8c0b037619da342c45b0aef18c45d14155817a02fc14a86990d22190c6c58b4e81c316ec2bb81fa8087089410e8225039e0a5402180e102aa1a145df4b4f839e35846c686bf83fe094418b834307291a1613580330d7d133e26783e287f316041d7845507da116c5f08be709ce0fe20aac22502aa1a9460a837f828631ca134c15d0d0a09420aac0430d8a31840278b4f01c208940e7805d052a01f405c8bf701f21a1c01a86490c9635846c686350cd635e410382510ada0994134834b02aa0dfa2c8c591014105560bc815501421bb40778dab98e2116c6d2c63118e9367e6c2806e9b3b10fc603446581c21a1c0358039180503a61cc86ae8087010c06d8bbf008603a406a8225017202045c88c7100c20acc2328d9d01a5197622180a484631a9411842998d4a309a021c225039e0a540218bbf172209ac1038daf0cba0a245df8df105322fda636cb851b6e0a645c346eb8dd6188a236c6a70da20d02222c6a5175d0a6601d808c808708940218b91051305046ad4043844a02e45c8804501d61d7c5fb829918c2073c02280eb00c2020402e829500fa099414485ad040e1abc6d78d9d0d56010c33380a30356069c0cb8c75182a149428f846d0b0631ba021c0f901d601845a680810d56199c0d581a718ea305431585230a3a11142368c6d18de010c1d8863c9b3b06dc6adc6a5182934766818c248ec72ce468e8c268d4b0c7c6b98d5b1ac908c659c862a844b318c35282310426089463b8049074203940cf82950d822f1c0be81c30d26195c6bd826b0ea7023400382068d8303ac03a46ad8e2614cc12746a598c603943b18b950ea60164072819f052a01f41d0870118ee013c6bb8bfb0d4a09943608039192e1ab40bc80a101de326c6b780731aff192432786510dda1a5c3218d7d838e11ec15f46ad8742016407282951a96070c22a86950d32190c15f85e30d5a361403946ad809e35bc35646c180b2039414a807d00d6361c324864f0ca205e437686970c8602840e382bf01de11ec64d46a5852a01f415e867f0d82001c3524d77833e05ec01a8d869adf100c64e8c991ab3133c6abc3b707c51ab664d80ef0d5935466d782069967073401b86be8ec7318c07287630ea72f1c0be83a104d60a5403e8753000e19fa5b8c03d039a02346ce82068ec71d8c3b2c14719391d8e63183a1008a03ac072819f052a2fec0bd81c30d32190c15e876184ca1d7e6c785918b220292399c26502f2363a380c07d04ce073433f46e198320cc46b246df88b618c464f423184622e521dec6dd0c550eee1de83bb0c191b760278289088e0292367c06b1aae3592362c0e1052a00dc13381cd0d7f081c35786a59b0a01aa14cc29504ce01040d6424d888218aa0d6c1cd0612081c0f3869d0d5d02e614c8317049a02e40d6413183020cba05cc0b9049a0a640988c43194a2f3c63281a9073a05f415b821d0d422e5c0198d868d430514657464d8dfa1d2a098c24d052e02e414c8317039e04c45db826b0c9a081a098c1cf052e04c4326c6af1b1208740ff43999b1235ca098c251040e0d241358bda8173093409880b91966193462440b98262093414c83170172310c6528b9718ca0e74399837d9b021b7460d40b9849a04c414c831701722e6c5b88c4d18d21ccc1cf83278d42308205cc1cf052e0c5c05c821f17222e341ce83491b2609446bd86de8173073c14b83171ae61a8c6bd825106922e3461880b90e662fbc3528c0c8263093414c8317026206b66598c4919420a741a481a9039e094435886e31bda0df2098c24d05320c5c0d6832718ca329410e80e51886067c1ce829702822ff40bd81c30d2a1a646c486431bbe04c2193c297039e0c9c6268c31073a068c072821d1b9e35ca193c21d064d0cbe07c874c864f073c14b8d730d4635ec1288207069209946348d8f033e05e431f42b7864e1814197424d85320c5c61c8c951922324c1a4829d056e2f1c135824d0d621b8c1cc8d92856f30e464a81a919220a741a48c9305320c5c04086c5172a038415b8c1900c6318c1ce837d0d7e1b8436f8bfb0d9e35ec02680ff04a209340e481cd04ca00bc63b8701060608c41a047558d621b8c1be46c5987232546488c931afe1b14631448581d2121235fc19f0d7d18fe072863e8c6f06ac31b467f852a19fa359c29d0d65) (q (ReplayFast.packedGroup 6 0x16403d86430c92192c32786ed0cae1a5c22a808f038a109c2a884750932326a321c233054a035c019847a8467067c3398033072e08cc6c345778bda18aa23dc06b00da084c17385eb081a326a14ec07b0dbe1bb20f9c05b172a02dc5e380d70066324461c8043192a0a741a481a908f62dc40e6824b0d0231dc32a864904260234047806d04ca109c0f98bfb0c86326c07a8c630aee07141cb855105c2034424c464380a610246b78c9683e7073433480f90262045c08c81c906060f3c0f98057192d11ee61c80b70ce62f1a05bc05b172a2d9c02180ed016e084c23d82a5045631dc6cc804f0c8511ee61c8c9118c6325423d805b172a037c142447b816e010c02d8b9502f236641158c76816f010c076808100b62e5461c8c9116ce318c06f80b704963254152847b006e00e401a8c77192e2fec6cc85378dba064c315447b81be067c6c3806b072e19243278d691bce1a5c0e2847b183203ec39b8d6502ba057c29883170686327c0dd839488f7018c0db83cd01c235b464d44418a4e18aa125c1cd0c9201ac00280070e9907361a4829d1bce363423d800d04a102de06f819f01da05e40bd8d9917f631dc02681cd006e0284051806b04ca0a1c3248cb31b1a1c7c05b829d049632540ac8b670c5618c42208c9f0a6e326a23bc47705c911ee1a481a902b9016e021805b045a11ea142c29d06920e6c2bb41d781e2011403a40b9850a16ec30481d7062207e202dcc391922318c02d8bc7008602e423d4679804a1dac08f81f8817303640be819f039a00f41368b71011a19e432c865b17f635ac34e86970282079c37081c280b7010c61c8c9118c602e464a805b015e1d945b3867718ee01140788bfb0b5b01043b081ac8b230a940dd8ade80b72d9c33b8c770b5a016c2c88679839a03e4020830901ca19a43388de70d3e353c12281e68cef011415280f104723664321c28305c6029431fc5c319f5016e2d68591039a067c5b480f901ca09a4334866b068e35a46f3869302be07143ab871319c2016c60c8145193916b60bd85918eca2fea1bec1bb01c102e614e8349073602e45e3817d01b215da05cc39b06920a74078859101722fec0a08c191bd603ec6d640b9808a0d2407c8d4f06fa1d343418c770392001c3368239017116461cd8349053a05e40bd867917f61ac40a086e31bd6364a2bbc19f1ae1071e01d81c688f7343c63b44798472366a23bc5c30c550df60e6829d01f201043a68733035902e608b8283060607ca021c043189201ec6508c930536017405c837d173237bc3528c1d036e319c0cf80df08ee2f5c019817d00d6361c324864b0c9e0e5c37686570d2e2d3c22a808f038a02fc213855108ea126465e4477836e020423b80ef197a35445ff8143197d11de04080df033e06dc031807b0536017423b8cb90d561bb4324806b00e616b42018cbc88ef020423b83cd197911de06f819f036e01ec14d805d1aa233045ff866701fe354c6b98317027e138c65f43cd836e018c35e437d8086324c11180431942324c62486a5183a051465f42bf8cae1a4a112c04900e9071e13681ac81cb01041848116808708940218c4318ca071c0728b96843b00cc0be8d8681cb0a5c10e80e507421aa41be41c79886319414b821d0742071c6be86a118350af6323834c838f067c072867b1ad2190c34882bd038609940bc817d1b1e2f3a08dc3b50ddd03861598d0c81b701ec02e8031009a013c028806b17fa31e4653864b01f2072c184866b0d3618e408d83cd03d1010e11281cf01c209ac06d807d0086087433f83a11861010e11281cf052e038413582070d621a5c06d8043033e05f41d081c281c308940708bb7017215dc0e38155834a05520e3c0e5043a0e843808c37009e073c03e867f04ca16445c681c717de11e405f80bd01de315423b806b00e6315c01c8403189e356462841c781ca0a5c02e80350d0e361c324864f0ca205e437686970c8602840e382bf01de11ec62a4591843a073c072807d074219fc1328081052e017403080eb1b1e05e46a5863f08aa0c7c60681b70ced15de0708c30873f1abc18f8398835f06bc0aac63118b1038611280b90086038410e8b23088a05545c2839f090b2eac0a18be482ab087422281b7033e055414ac1411be1055610e80e507420a5c0e1869105660eb45a740e18086089405c80e10aee087c0cf80e5039e01f414a804d090a0e8433f826508f202fc05e80c101de164423b815500d601cc01c84030d8a050c6688cdd19ae0edc65a46c5984630946ac8c288b23309c0a18cda88f30e84026821f01ca0a5c02e80a1014a05e40c98d4b0386361c22a86950d3200e46c28d890c8601cc6bc82bf07d6160423c8591087e110c5b9862a8b23333c6838cd4890b087c352447781ca01f414b805d08ed0a5610f86c5033e03940e7807d052e01741d086a51b0219fc5f48bf904ca018c027859101de301c6048155181635fc14a4155839e039403e867f052e0174242855302aa071a2c8c3a10102028405281791a96361c5f38039087e300a2bbc0e5043a0e843808b93009e073c03e867f04ca067c14b805d0d4a2e2403181b70b2205e405080a901de109c5cf84850aed11b62368d728b23020402e8d4b08aa0acc069863101de2e8c22d8b9e81c3010c11280b91b7616446df821d008a03ac0cf80e5039e) (ReplayFast.packedGroup 6 0x2f6c10e8c68801f0e5c14d80f718d235dc6008027001d03de14d81cf00fa01741a4824b04a205e43578d7b1b3236146c486611b7a01ac0398d7908aa00e41f58581190e341c644403b81f2060431a815f011e04642b683ed095a0f2c08d402784ca0a0c6598c84801f2dbc02680a1014a05e40c98d870c5600e42238cc6800b01640218005001e2e3401d8027181a03dc0aa8c3081ef06dc0788061054a0a6c0e7805d186203dc0a08bef026607340bc818501fa2eda099cbef186202045db8195030a1daa07bcc3101e206dc03082a50536073c03e805d047230dc07b80d3039a11540bc866101fa35ec5db826d040d03de0408bb7038e03da013c0270077085c6878c36804f06bc0788061054a0a6c0e7807d00ba009c01d8c31063e35cc35186a71aa635ec68d86970cce081c09981c504ca14d41708c59047206ec61b81cd04da02045db403b872e30c40e1831f07321a52013c179004e2edc618818507022fba013c29b039e363c132839f040d003e152800f017a03c407680f5170a2e445cf817d0446067c01383970d0a04ba013c19f053601f402e81c30d221a14376400f844605845c8819f053609345c481b700c60a940078b8502fa073401380c7052a0e5c5a7803b02862e8214ac19f0536070c34a8d891af216042c183f51739003e0cf829b039e01f402e8081039a034c00781f28077004c01286690caa2e145b88b93170e31b407c803b04ca045c18181fa849b088c352416185360584044824d052a2dc411181b7054a0ed4144c061047201240a08289032a034c48980b90b9e0b8a1dac14519190a560448294849b0a6c1268b710446343c13742898ed619e40ca426f8d4a305a126c08902fa37c460a80470ce5069e6be8be882c305840d3814517c9069e0db8061054a0a6c0e7807d00ba02040698455034e084c1da819f01fa199c33281791b5e1a5c0e18db5040d069e03081b70102069c0cf81ab01c231d20d3c061036e0a9404080d308aa011414d81cf00fa017407e866702f236bc0e6820704ca02942958289032d05860b08445042e343c5e1416182c2069c126826f167219dc102426f876a020403082a5053601f413781bb08b618dc07d8c73038a36e434a445b96fa085c33b8c8e876b2d3433b8321842e3182137c29b00fa017406984551b72198a126c29b039e05e40f98d9904ca081c3578d6b1afa081610b8c16834f02040b08061054a0a6c0e7807d00ba069c3528c15039a06ec61582050cce19946d78697040e070c0e28265072e154c17282458bd60a62102c1bb1856033c22e845b184a0a642f58d050936148c3b141cd853601f402e80d308aa04bc1cb863a834f01140b082a50536073c03e805d02f207cc05180fd04ca0a1c0dd82071af619843528b391856116c126829882c3067c0d38c14825f0a6c0e7807d00ba198c3338d891b5e1afa07ec06100fa02046c780d3001f099422a8d5c800b016414d81cf00fa0174021800f01e203b407a8b8d17362e445c28233173e0d240be868104d209440e681c5000a35ec32a866108ea023a007c0590536010c07e8c4d171a30c40d18245176e003c6068161030a03de0a08bee801f09145db8c3103462d1414d81cf00fa0174190838117de00ec0c2812f01ee19d433d8d1b001e195c3358d7b1aa619943a9808f0232081413783cb095215b41f683b50e910e060a38c56848b30c40d1829b026205e40b0c39b0636070c34c86e5070104c614d81cf1b32363c61b8265042e081c18d80e881fb016414d81cf00fa0174021824504661a0c0988b0917362e441a4874d0d661a0412880fd04de07143588d7b1ace19843ab86ad02c104c614d8b710262343c6424131839e04c46d9867e8d07022414d81cf02fa37c45c88c69069209443578d6b1b4e050460a42859bd635ca122c0590536073c03e805d00860914119828517362e145c883491b6602043408251171207143588d7b00c6359c330816108aa14cc5d181b9054e034a142c68317b60a145df468380b2010c343814104661a0c63480450536073c60080f9054e1a4c3b082068d271abc358866d0d2e03940e18c85072e11e2343c683008a19cc6104683839e1d346d980f90cff19fc0a0828517ed19fe1428c148ce71a9424cc21300e9091602c829b039e08cc1228b9b17220d2412886b10dc63712122c29b039e09140bc829b039e363c13282070d5e35ac24c8c6902f63004321c141053912660bc8d8f04ca011403a81cf0536081c3578d89042611ee18d8d72853b35f4610424597b637c41a482510d5e35ac6d38141175d08ce0d4819f18d107ce0bc8d8f01422e44026817b170d02de153804280b70d240d4831b0eaa094202cc04318722da4648805b172a02dc5e3803301ae07cc152867318c6067c1198059053a03d464d840d00da1d04324864f04de09146f3869702ba05840e280fd0aa633da14ec19f01ae00cc5b4847b0c92192c3278de70cae1a5c04681c504ca09bc12282e502ba05843ab85eb01fa1c4c64d8553049d01660218c391922016c5ca80b7178e07cc631819f0ce6035c019805900f62dc463b849901ea326c14e806d0c92192c32786ed0cae1a5c047847503890a7606b803300b210242018c971932015c1db829d07c21954213808e8933010c61c805b172a02dc5e381f30ce6035c631819f0066)))) (q (q (ReplayFast.packedGroup 6 0x2f3c019806b0c9235a46be86b71835003e013800d17fa08846218b6b010203b4007819318ca00f46de806b18f200e41de8ca6807b067c324864f1ad21a5c6be81c51836018c0db83cd01c232b42a98cb0804f310c0bc800f011e2f3a007c00d17fa08846218b6b01da036c6cc80a1014631e41328287039600dc6de86490c9635a434d8d7d03ce306c18180ff088204aa006c22106f2310c15a80f9006a01ac324864b1bce195c335800d0076045c08c8307060a003c5e7808d04ea1ad46c18713069a05740b181ab094e093a007cc43044200d4035864b0cd6003401d8c790c9235a46be8c1b054a02040768283026631946bb839702ad0036110803500d6192c34d817903022f3c07680db1b32028463c826503963642003c009000a310c02c8043194a0a7c110831b001e06a415a8007179e00cc03586490c96379c6b0865703fe0034047808d02ba057c1a28cec800f0a7c110831b001e31e46cc817918ca0e6c6c381c3000e1a546c481fe801f072c6de8d5503fd0026002805900862e5c01380b7054a2e5c0788c4300122f3c007803d05c20b9c2e28291023601246218bcf011e02e40ca8912811f05f4632403d98862f3c15280f1072e31940cf817d03861a543368d6b1afa306c0db814105122ff401d8c78801f08e463c81551836003c01e81cb00f6017407c8309030200ec33486710cde18d434f865b075e07a4047857d084e329c02583e082ab08e463c803d039601ec02e80fb063e35f433a867b0c72354c1d782030b02160c65480fd88de0fd2004c00903ae2e5a004cc4301fa2e5c5b5867718f2020415280f1001204cc0aa800f03960a9407c804106120394338869f03ce09940abc5d505c90556632817b001d04be178830e80132e5c5b5867718f2072c60d80fb063e35f433a867b0cd6354c10185810b0632a400480e517fa046e0a38cae801302041528b9701e2018423780d318ca06ec0bd81f317fa0b4414385e1028e18b42dd800907ed03f65cb804501e2310c1cb82cd18ca07cc6c780a5033e070c2958695032e35ac6be81411835009e0218005172e016401380b7842e046a013c005194a010c5cb8c4300b203f45e7802718f208e40978043000a01646218ca5016e009c63c8239179e0c6c078839718ca05f46d18c1b02820a240ca813b121904be632817d0736368c48786c3183503f65cb8ca518860ea407e802708f231e2013c0270736319207ecb9701fa046e6878c7881fb2e5c022831b053e03c40e581ff0d461a9c3358d1b1b4e306c03a814105822ff40f9803b81f20392013c31b053e072c0ff86a71a361b446d3834118360c24007c14117f9001602c8043000a003c013803b176e08840198b4506f20a6c0e7806b0c9235846c68d7304a2081c1b482ef0da900ee11080ed004e2d0c01d80fd0c9236f40358c37007200d46cc8c4f0a6e2fba07ec0ed01020a946b08d73063e30c460681a5026611c462c403b81da0204152803b0c9236f40358073186e00c401c8283014a313c21f840d18a900ee14d807d00ba35843768d7308aa0c7c0998c0c804f009c0d5819f1b49009e110811b054a00ec05e80f5025e03f40e7829b004e094403e805d00d619243278d610dda2d3c34b8d79072e36ac10e81c317c6055c1fc8634825f0a6c222815500660874232806a8077073c14d8027040e0a940b0803b01fb00cc01a848480770a940e7829b004e081c09786491ac209443108161036e017403e86ed169e0e5c6bc864b0cd6195c1a580fd043a00ec1bf8bf681fb2efc07e848482c30a6c132812f0c92193c34b864b0cae017403e86ed088a0554019821d02fa0e5c0e2808f05ca11d4122412f80d601cc01c803317ba1114202840d17c22f945f183b709c6340208dc221054a0204076829b00ba01f408d86490dda115409981cf1b1a081c13282510686193c34b8d611ad235cc18b8155025e03f40d3412f854a0204076845502660134050817903860e5c1728395037604ba0aac6a9182904ce03181b701a504be0268d49032602940bc85c30c562d3459c8b7d038a03ec639411b844236f407682a500d601cc0188039006a046c0978d9905060294171852b0b8618ac30881f4825f020414d81cf00fa01741378c6100c606dc06981cd08aa05e433384df0141046e07682a5023636641418179014a14ac0978081081a04cc03181b7039a0dfa099c29b0d521d8a097cc03081a367208dc0ed01020a941378c6100c606dc06981cd08aa05e409782cd0141003e002800f0086016408d8c4d04422edc019806b0c92358423d411b989a046c0d18c3082373134618822101da0a6c0e7839b063635cc35186a71aa635ec34b8651040e070c035826502f200c405040f78c2a14fc319400f800a0164021800f01da03dc63482210d4a03f419340f784660a6c0e7834904a20884013400f800a0164110823300860164002829b039e01f402e800f004e09441a48bdb006601ac324864b0c9e1bb432b869708aa31a40be808f038a109c2a88475199617ac24e403b9bce00ea013c29b00fa01743578d7b1b0a3624330806b00e635e422a803900660fac2c08bdd1a0e2f82007c04300b20014007829b01ee2dbc0138c6901fa300402680a1014a064c153847681fb03e46bb803502f601ac324864b1ac219ac6b98331022d003e1cb800f1b42) (q (ReplayFast.packedGroup 6 0x36c47481c30c1e05842af85e70c55079e37e843503af11cc2af41cd857209da0e3c65f0db1070e03d807f0a5e14ec29f88dd11a212ac27f41bd8dfe06be35d8278834b036c474816100f601fc05c83f10a0a230c29784a30956234430a84ef09d2156c68484d082c301ec03f85190a4205820c5c2d50759058646e80b91185045e16a83aa81b7036c03d807f035623fc0c581170c5618443078601102a230c478837506ce0db40aa878d10b621fc39c8d210e3605ac05c88dc822f062c08b807b00fe01f40d7873b0e721b6c37e871b034a23741f88505017214bc2fc88c30c6614a41bc878d06aa0dc40b041af8356064a0c5c1ab11fe18743ab8705031506b63ab82ed1b060d4a0d5c5cd035323c42cb8902834f06a43158611034e20520d4c62b0c22180440a836706e6216c3f3825906b9069e1b3836d02c1069603f80790a3a22c421a847d1135046e176835281b701fc03c811b1206036c2e185bd0b8a1ce438288b111e223fc37e84370c3a0f5446187570fce0da41b7837706e6216c43f878d102a0bcc1c2812906ba0c4c0aec2ad03a6097208dc11b02ba058c45885bf032723fc0c5c15511e1058e03f8079023105760ae88f082c3216c1c2887e82bb1bfc35d86fd00f201f40aa88ff0b821f9c0ab874b04f218840ef81e510b6346440a41578b821f9c1b4836f06e6216c43f881505e60e142d9835c82ab01fc03e80dc8237178c08b807f00f21ce439886fd0236171c2df87e711fe18743a4836906de0dcc42d887f102a0bcc1c2863306ba0ab423885e0822f185c41e8605022e216c0aa807b00f20ce419a87b9102a0c3c18881ed021e047c3f3878d06ee06320aac2ef0c4201ec03e86890d1e360c3118339066e0d541b487b910fe0de43f38133859a0e9a08bc11710fe04c61c283a8823722c408cc4810869045e30b8337107903c603d807901d30dc4072c1c1031503861ea88f081b701fc03e85bd01b503762b485a881b716ac47f40b9894e141205bc6fb0d1502be2958d2901a602040cc40ad8a3a1452046c1c3057e0232050c421084a0ee468940918c2207e2047c5250339016e01c83ff00be37640364059836204140b840438b8e1142020c50b021500fe1ce81a31b0d00f625c85190a72143a013c1f503ee0bd4188400f81ba00fc2178090801b015426740098a5218aa003c3c307821832002c005000e00245cb80df18c900260038005015602b405780590086319400480e7195a03645e78b6b01aa0114050400998ca310c5b6805d17fa343c07c817b18f2072c020803b061219a43388de71ac218d434f8d4f02be12b410b81cb03fe08042b681e705de0da418d85fb0699001e002800701be30c4002800701ae037c5df8005000e038c06f80d5008600240268b4d014231c2004c005000e016400482210102038c06f80d518e20f346ad4009800a001c07180df00b2073c05580ad015e01740218c6917ee31c41a480f9006a094413486af02f236146c4863d1b320ebc630821900e235e41f4858118de11841fa4007800a01640218007171a00345a180d5008a002461880e701423152004c045011e00246268b430cee30dc5f78041015e03540d68265004d0026006800901aa30c40738c550262064c5a18047001d00365db80d9186100265f78c311a1e30dc18d839b0612085c2364007800a01640218007001200f402d82230282003201ec009007a2c1c02680d51722039c5cf80a1980a003e007862a807b013404781410079023e06a8498807b03540268d5b01ce0a646028231001f0a1c32e40098012016c15281cf015602b405780d500ba37c401e80f904d218841a58347044600340db8289001e03645e18041007619a46f38d610c6a057c6bc84ad0ada33ca007cbbf038e3182006c44501b2356a004c0d5010200245c880e7173e088c35283cd1711002606a80450932035405780810012003407383cd001d009e022875e801f011405780d5180e2dec33b85ad191500360228b4d17ee19dc2d68c608013073c05580af00ba356c07382991a1e09bc00486a517d200ec07c80410cd2358431a8d79075e16042c18d1c80131a940044007800a0164003800d004e023c007805b970a03645c84027801a001c02c81cf000a02bc0138b9b17220d2412880b70d61009e02680d5001e126435281411841003e0e780af069236cc12886b10dc6050460a8deb0736364a006c059039e00140578683001a2efc5ed81bd00b500360218059000a02bc00381791b3200345c98217001d00360e780af01aa07cc13282070d5e35ac32181cf040e1abc6c4868302f205040068284800f01640e78005015602bc06a8043000e009c05080b9180231a407c80e71996343c6428217008a073c02e8041035a03941328669014a358431a843f1af20ebc66385811a060ec466440b9839e0d243a6825101f21ac45fb80b78dc60e6c18d8d92814300f407c874d011f2f6c06c8c68807b2fdc06c8baa804f2e6c1978b86800f05e40038df11b32009c0bd8320804f085c5fc400d839e009c00681cf1b32363c13282070d5e35ac14e8da7040900365ed800d175d009e0e78b9b171200361a48da71b2e0942003c1cf001a001a007c1cf173600361a4831b01d20942004cc1502f62fa2003cc0102f631a2002c005008601640048007001a2ff46218221001e) (ReplayFast.packedGroup 6 0x10b423a836b0c42021c042862303ba11b436d8609069e16ec0ac88e088eb0fe41ee836b0c42188c36d834f02b220cc3ee82cd06721eba216c02301860fe409f83dd0c52021c042842d0b761824236c36b0c42188c36d834f02b220cc19a8311100d10b60408629010a0a3c1b58621085a20cc3e1884102b2111612382c0885b0dac31082ef085a11d43ee442d86d6188423a862103ba23821eec087010611b21cac59f0b2e1efa11cc1ed052100f61f380c3018a0e5411c801b0eea0dac310874b07ba1c6c38783e7025a030c06283950472006c3ba8827087e008c09f80870102020c0878143024a20c4222803d0a46111c4168159094e02e42168bb4888b20dc0e08c6a8473006c22280c3018a0e541f38023027e021c0418239088e11b625c85450a2d08e61b582ef02b20d3c36b870b066e08e421f442d885a132211cc08101062ed4617818517da050c092830110d904b60618023027e04b411c80c5072a139427086328473008c061812d027e1384272814300360f9c11c877508f20de4319423987ce04b40a183f90472188422ec36b02b20ea41bc86d487f30ba417782ed06221fc21efc33506721e7211cc023018604fc1fc8151911a167446d412d8186008c09f83f9025a11744198447066a0ce40a888070f5e0c5411c83ac87bb02041ef83dd17ea06045de43df8102020c1ef445d825a006c1f3845d08ee11b422243df87be30ba1a0c47b068201ac369865088f703140128083042608841068c3a88f30bbc310833506721dcc3b58611062a18ac0f6878b0ede0da40ee87930b2e16f43cb445d825a006c1f3845d08ef1dd4236c159039f020404181cf17e111763ad815106460cd43b9831508b7343c1d6432385de11da180c0810106129c26381cf986606145dc412d8186008c09f83f900360f9c310812d018a020403b8085004a020c0a0845b08ba0de41ca861508c211b423c84b1024a0c04306856508f60bbc19a87670ee6202c1b58159069e30cc5c78bb9188e0ce436b81bf006601ac366872f0c920c8c25684af039e18d223dc6210eea1fc41b581591b2911e608783ad0c4211e43ba883106d60fb223cc62105de11dc3c084a7098e1c3c3a5833906d21dac166876e88ef18841b5847582b21b52236c833075a0ce43d782db08cb238c2cb88da88c314fc2ae445d87521174092843e88bb030c011813f07f2111c087801b07ce188422e87751062209c1b58159094e1d2c346871b031214040e0852f0aba20da22ec4450c420dac19b83ed10d9111e223883288b7008c00986110c1e04aa223c33710e5111619b877a87f3021c04184b90a290d1e19a882a815f00cc0368da90b5d006e222802301860fe409f8d3107ce188406380c50036020404180af032a0664087811f0a3e0d1c41887f11066129c1b383ea868f1884043808505de0cd44028801100e129c26387070e1e19041a385650b7620721a3c621010e02140418411195e315c1a3874a888b020404186290331110e04080830a4a066221fc43f104e0cec3f8443f866e0cd43fb443390ee0dec41b442f8c8a1cfc2f243f98102020c0a1819487eb0ad42f243ed894e0fae699875c87d30a2426243e790b2167442443e190c6165c42c43df97da06145da43dd82f605f45d443cd85520764107422f881608bc2be8974846b08d46f142a38546074411a820e857b014405241dd848e0af20edc1db03ba18321e5c60d03ba0d8a1e1cce10a621c543928556878306cc1ac8170877b16742cb8ad8876b163c2c9858b15a90e7e25c8192873315a42bf438186fe034c041836286ff021415580d286ab147c0cd4351888602942e2849c8697015c01743458ae61864306434381320a3a197c1b1020a04fa153c467054d0a1e14380ed01490c9e1c182f906b90c86295809f03390c7e18f85a30b2e258218fc9650b3e2842152c52105490c6e0238074861f12942634307823e0c42182c12506210b8e29084d085c312e428842c18c461b6c1a842bf8b7a18aa15cc0ef09390a9e1df83f4854b158c2ae83ad0b220ea214ec3dd00320f9a14cc0ef01490a5621e83b907bd0a26387874a850b1bec21a426f8a3612cc269426983be0c5212cc2f306c509462fa84c4849b12cc26b41cd80f201f40e6424b85e60c4a122c13d0c3613b2101c2f1040508ce30d832a846333ac13c42238e92087639885a8842f0bc418942058e0a1ad2101c61b027a0caa0f4c6110c5506ae28f8192834f1c942aa419382d614420b0c0b9094e34cc38b415783da04ba070c7050ead036e0b0871b01b606ac47f861d0e95036e0b087190e62055c06d88e901c2237428c81610e321cc40c940e182c21c6439880e103d2080c0c9c1a70325080e0f481610e321cc40abc8f102aa055c47f40e182c21c6437d80db11d201fc03c85230a4222c446180e1086d07a60b0861f19e9070e03f807d0b5506a61628dd2834b17fc315416180f601fc0d284a302c2141446e41618352036c47481c3034a17342ea81610ed201dc25f81e90a26107c100c48f0abd07a630185d50bae18cc0d981e883e7175c2ea81e981a612542af41a583d2230c0d480db11d2070c0b0876900ee01fc03c81a511ba14440f98473091a1254247889b11620f3c21986f90e16349446886150c6606cc0ffc5d701a507ce06d88e902c2070c2af41e98352))) (q (ReplayFast.packedGroup 6 0x9da2ddc5bb115a171c2df87e311ea0dcc0e1c61d01c2070a2e7c53b11b116ee03c807d0b2e16ec2e785c30b7e241c3f685e182aa07941b981af0e75173e2dd807900fa22dc3e885bd03ca0dcc459820584f208140aa45bb8b8a171c45b45b785f20ca22d7c2b5075916b603f80790b5e207c2de85c310361ffc40781550e721bf42d684368b5f165c40745ad87a21fea171c4b305c51646014801503f10b9e30c82e7065900fe01a803e8aeb11ac15685b90bc115c630a84b90a8a13a22b6c54505c11596029812a8a730f541cc453793e22acc08a894c8a6b16842d18974876b0ed4568450b8966144227fc60d077612862ba802e83b3076425044fd8a4a137a277c52709ad0a5e25384c48397072c14b44e78eb2156206cc50d02e502360c280d90119139603c807f178d138e1238ce289bf17143154297842a0a5a26cc0210022183c1f144cf8c2233ea261c5c7013e114a257c0cb0042170c2de841e895b109c1f243b18a3a07a202dc3b100b512a638484c4893b019403182f1065912660328063070e0ada048c09105210a5e14b874e890b367c381447b878e183223cc4910abd05de0cc808f020205da23bc46b0b6e0f1c20f44758e921cc4281446d8e621c6222ec0a107dd11160318061029510fe2b4856b15c110e630d860c886714942af442f8c2e0e1c319442d8972143c15384ec882717d4261857e87bf0ddc1ef43f98c5206640cb804d01490f7e04587490df610e2199c5c7013e0a3a137c4f504dd0b3602880a88517030c4118081010a0f7c3f983f905160b3419943f987be0fe4061433386661e821fcc013004a07e41f6c2cd07590f7e061801b10c60f841ef87a087c3020404282cd03da0a2a1efc59b10b1030e06183df07c10f9e30e85cd10c10f7e06183df0ba221721efc58b10b10d0628f8198863b0a2418742e58bee141a128c523068105f61ea812d8e8a1c3c26240c381860204041817d025a09440be878b0b3a1df2096c12d05ca0c72191c52b089d0c7609683390ed60eb416d832285cb02040418199032a147c087811f066a0b92096c3690c4202040418775063a20c43a5870f0332065428f810f02590c76040808304a314a40cc41cf8eae1c1412385690a0d05f6061817d1076165c2c588430ba220fa0bec001010202140e7817d11ee173447e858f0bb223ca0bec3690c42191c0be41cf86d218840008081010a188c36d817d0b2e162c0e789090ba224020e7c5cd0bb224120bec2ef06d2091c0ee8353063a2eb40be8c1281871f0c06187d7039e1dbc19a87c10c420dac12887d307be1f943a5870f098a0f4c3e742518e961d74387872d07ce043c18a81df0fca0f54128857e87cf132c1ea87e48603146418043df810e020c25184a7015a1f720e7c08101060cd43e0811f0329030e3e1800107be020404180c30ede04840cd40c3818a1f740ac83df01861c741f387e109ea073c19a81250f810f9e06287dd1ac61f6419a84b109e21f0409284d2818703143ee815906d60bbc06380c301061b6c1a783e709ea13c43f087d90a9e14c418e8c1087cf020c18e8c0e87bf03143ee82ef0c4214a422e876e8683170c1a0401b8102021416a801a872f0e5c3db858b0f750e5e2ca859f11e50dee311868f03190d060438081091e113a180c087010614ec289429f810a0a7c180817d03022fca180c29f010202145d3817b17750b961b48621100a0fb440341bf894e131a096c4c7094e20ca062c0870106146c259851480bb14bc319401b8b8a0a3a002c24706a6141c39886d88003006c1f38023018604fc096800506f206fc000805d018a05641ee83a9088d03160618023027e0de406280bb0102021404186150c6613843ad82e51896311c5dc8c3304d60e743e5405d800a1d6c02e429f810202140418bb3185a06145f5405d80020f9c0618023027e006c0968005037e0dac1bc862107ba03dc2e885cd088e10cc0ac805d06f6221c440803d0f950846398850680bb021404187c3104e21040e08247185900060628025010204b43148085051e0844168820d0602178c13280c3004604fc1f3801b000a06fc1bc84d90c2a0f7431985cd088e139c27085eb02b20004420837b110d00061a080810106104c2088c3b1866314c5dc8c5b00ba0a7c0d180d900021d421a0c0870106315a173c6090b110846096800506f218a4042808105220a3c06280bb07520b9c0f6843e837f18a404080850eea0dec3bd8211037e0c8e3cb85a10ef906fe1b486210ba217343c78793007b15ac12380e10a0d0016096801b07ce008c061813f007a06fc3ba86290102021400282118ede0a3c16683390ed500163ba82ef0c4203140438085004a020c1b481dd0c461e4c36d85bb0ae20d3c2b2821119e600141ee84fd0f050c063148081010a0b5414741dd8c420da40ee41bf807a006c1f386210046030c09f836b07ba0fe40a08143075a06fc2e682db05aa0c8c0ac8301108211143e1430182b20dac177834f0dae1c2c1ef8301024a0ce43d543238c4220cc47087dd05de07720dfc3ad056a0f74216846506d618840ac81bf024a188c36d834f05de0bb43f841bf82b20e5c04080230026020c0958303064620dc6198b8f177206fc0198340885b0f741b586210a7e1584239842f10860c8c47143f98186008c09f83e7025a00f41ee862907f2) (q (ReplayFast.packedGroup 6 0x38430e84270156002c00180b300f601fc03c807d08d2107c210802d00320ee41df850d03f606f45d98c35187e31040528299050e03ac6228c3d17160fec113806f0c921bcc02f856b044506f6156825c82c716ec09980e1084e1722070c61d0b8a23ec070815482670dcc02080f18b7601fc03c80db0fc6055439c86fd086e0f443e640db8b7601fc03c85c5016f23ec0aa873901371bf421b83d11149010648385c50fd100462d685bb0c5201ec03f807d01b600442978041016e0fc446f80f102660dcc32385b30fd205ac29d859b0902066414080950136310c622846906a104ce07886fb0e521bfc34780db00f601fc29780b707e2237c099879103ce036c2dd842700f601e424087490cb60b8c58a83f901de2d1a099c0db0b7601ec03c818d021e0454463826f039903c606d807b00fe14bc05b83f111be18ec2dd40b781b616ec314807f00f21c6437d81630b61010600885ad0b7601fc03c807d0b82071c099861f00821f6c46c80b703ca0f5413c830b086d01062d68011038e04cc2ae85c10082036c2dd842700fe01e403e850d05c62db459180f1014e16cc0768359075502de0e385c100f201f43ed88d9117207940de80b686171aec37f42e381b616ec0b5853b0b66058c2cd41c78b82010429780db0c5201ec03f836706e6191c3e281c70dee1c4c1f887db02d60b8c3ea84b30a2a16d41c2836085c7036c1858636839b166c2408554838f036c31b85c10b7601fc03c8437016e070e1ea87d482671934078c6290b5a16ec03c807f086e036c0b1859b086a11cc23f80b70ac618e444440b780fe01e42dd843508e6036c0b1859b0c5213d42b1404181b616ec03f8079038e156c05b85c10082188c3a486bb0df607340e1404181b616ec0e3855b05c602dc2e080f10b3618a403f80790c3e15740998437079206d4020853b0b9e05cc1ea810109ae22e2099c6ff0d76073409940f182c61bfc34786bb01e207343b640b785c6156c06d81c70b761e442ee861f11be14ec05b45dd81b616ec314807f00f2188c3a4868f0df603c42d8c4350b3611cc2ee856285c7036c0e3852f0b7601ec03f80790b6217042fd865b0e921d5c37d871302c610dc1f8859b07920f5446f85dd05c6231a32dc5c100f601e403e861f0c42237c42f816b167e0a0458a45b18ab6036c0e385bb0b621fa40e686b90cbe1bf4331863b82c6079a2d8c55b01b6071c29785bb00f601fc03c85b1039a18dc31d87490eae1bec3898163086e0fc42cd83c907aa1f6c3ea84f505c518ee30f86210aba1f6c0b586508b63036c29785bb00f601fc35a86b90e261bf41f881630b3614ec2cb88d88abb01ec03f807d168a16d459f455b81b6071c29785bb00f601fc44285c10c761ad435c87130dfa0fc40b1887103cf14ec2cd41c786da199c2e08884802316b40f3855d0022071c1b683671089071e2ae801101b601ec03e855b110a21142e082ed0c76071c1a9455b81b616ec314807f00f216cc0b184350b3611cc2ad85dd0b8216c22d9c6ff0df61aec32d45b181b616ec314807f00f2058c21b84350b3611cc2ad84f50c7221343ea86610cbe07322aec5bb00fe01e42ae843508fe19922aec55d01b6191c03f807d0df61d242d885b316d918ee03c807d0f9218f443d455d81b616ec3c888850aba02de2cd8163016e03c22aec6290aba177606d85bb09ea18ec46340118b76109c314801102d61444289860b097e0d8c2da82b988d6107a008c0db0b76109c15c859b00221772333c36d06e61f22332c33b10cd18e61ea86388bbb036c15c859b0b7618a403d807f00f2237c442861f06da1d243a586fb0e3610d405c8473118e075e27a855a802318a40eb85c100ee01ec03f807900fa16c42d985dd0bb632b45e78c43053203bc0b2801101a50ae606d85e30b76109c2a8848102c61bec33185b30571198e46f88850c3e0db43a442b980fe01e403e85b10bb632b415c8bce87eb079443d41e78b5a036c2dd81e70b36058c37d86ff0d76196c37e874309020fd232dc6610cb6170442f46618c420d9c3a4465b8cb619761b383730f89196e3a486210ca11956302835c87eb0e141fa465180f201f442b863d0f890fd61fa83aa8c8f0dd41b987910b821db2321c37506e61db20f3c5ad0c52079c2ae463d83ca09e20f3c0db0b7613d40f3830b0c7118ee44f807f00f211fc1e784350df21c2c69284f311a518e603f8079112e11fc1e784350df21c2c69284f3119918de2fd87e2861716ec03f807907aa10dc37c86fb0e5a1c2c26584c50be2104c185874883cf16ec314807f00f201f446385c10faa22fc1b981e504f2079c35c45fb8b8223d22cdc5bb00fe01e403e88ed0b821f7c472837303ca09e435c86fd086e0f4444741c3886a11fc3e641338a761f6a06dc1c306ce0db41ba85a70bc616ec213807b00fe01e403e85c901b616a439c86fd0e36058c21b843508e604cc31b859b0bf621d44288505070a12ac3198615119518de3c4843311c917ee31483d50b361e1442888d7117a142e0b5850a8b3718a42af413386da01ec03f852f07e2173c2cd81328bef181469041338c6217dc43a81330f6117de29d887102661eb206dc07b00fe01f42fa856b0ad2036c42b887b0c260e1431985ab0e721bf438d81630a0a173e2e788e48bcf16ac30e80e0850b0a143a445e599d6) (ReplayFast.packedGroup 6 0x94e0b48167073a094c150837b06150e7613180d303a60b4c14943998dd60e8a1bdc05305250af61bd82bc847b299c11e8a52857b147415e437b810e105c1a8809f02ce084c00f81d303520a4a1a8c51d02d60af667f8510819b033415e430b84c6032401742e3942a165c50742bd8a3a06960d2851085730cd449542a986762a2a14cc11507d5036e19d80da850f24a41b889e683c3165c4f34163866e272a066c1630199064e19d888282c7105c043819303c2058c28e820104090a162c98aec85030cd452342238c3a088a137c1c109cd09860aa833d12f5097e2b485a90e6a1cb41cc83d304b7165c4a9424d867a243a11ec36d02a9089e48f837113a908664f08371124506be0d7837506da24fa0d7c92106e227620c4c1c1031105de0bb87f506e21dc20bbc37506da1de2066c177082e064c06681af03c2086424f421f866a289210dc337123508662f58293042b074c109c2ad04c5081631986130ae9033600b801504c603340b841e1817e02f4131802902e1073619a8a3e838727940dec337139d06ce4f3833713a106be0bb851d08a610641f141ad866a24ba0c9c51d06b202ca0bbc51d082e026404380b302c70aac1e081b3003a034a0aeca6902670d9c09941558c3a15a411141338c4206b2076c33b10f103861ba811506f5036e19a8a2881b31fd419b87ee81a32d4c2a98b808183258c19c89ce816f0cdc4df40b38c5617f431940b18a4a05da048c625012100161b480048157162c1de40a989e61182053c0e70e8d00ce01987408137147c0b1407f8a36142a03ec1b501b101ee29584c280f3147c1cf40778c420f9a020c0450d8100fe154825a802317142de85c3002200fc06080a7014a079c00c8422807f17142de85c30022108420f81e7003202a2008c0f101260292001c0030b7a004447d85ad0b7601e403f807d0b821fb41b981e504f2026c35c4003802216b4020800300f201fc05b85ba800700fc001807900fa01fc5e785c50b5a01dc0ae8bc280ef171403d807900fe2edc03e8bcf0bd206f4678400b8842107c25983b909ad000e235803f00fa01e431485ad0b76109c005801100ee000c037807f0842107c0f3802d00320ee41df865d03f62f2c5e68bc1015611cc21a86f70afa360c0d78856815701e403e80d117a101be235806b8842107c01683c503260982001c5ad002201dc32185ad0022010430e85bb00fe01e4035800308e60a12001c5ad007e00440058077016601e403e8bd50b76109c5e8806f0032107c2338bcd00062e0c024804717820c245d3406f807e16b400880770b76109c23580da800702ac0018403016201ba06dc07900fa2f442d6841f005a0ee41df81fb17962f345e080d187f6225c0f287cc816701e403e821303c207d45e040b1815601e403e86530dce1d1c5dd4093802e006412e80d1083d01ae2d6801100ee0ab42dd842704ba00b415c403f8b5a004400580e1007e03bc314855f01d603b405f804101b616ec213807f00f201f40358093016232c46568c650aa61f7c2f088e4816302fc02081d904ba097c0e98133016501ae055800300fe01f416680a9002e013c12e8cb118f2329c5cb8cad18ca078420484850e8d00fe02080db0b76109c052804d014e0af4314807b00fe00fc1b9865d0fc6058c0aa87db0e721c6c28280b90946135c3ea403f884e02940278045014e05e430e80ab000602c403f807900fa00fc6588c79172e0784632806b0c9e1a5c0e28553050900fe21380a5009a013c0228017014e076412e82ab054200fc0f081cc807f05e403f8c8117262fe463b8c85043e00fc630416382d6144a070c5ad0022002c02085bb084e18a40b180c101de108420f802d00320ee41e2851101c203c4054819109ae16b42dd84270152079c32e81fb038503862e280950f2a0dd407041638b76109c3148077057a029c05280170032013c0b18423083e034422f825d03ce19740e141e78c52078e0b581c78a22182c1b141c38b7618a403e81c7038631fc63d855f18be154c47283d51179070e0e18897079e22fa0e1c1e5038507860f181e10fc5071e03d807f00f201f421b8c3f0dee1bfc0b58d830d7606bc328407781b601062dd807f00f201f4020837300ed06be03d807d0235058e00c804d049a108a078c0bf01820974016841e801700442d685bb00fe01e403e81330016010403bc8f503ca09e435c86fd086e0f4444f400b8b5a0044099807900fa1874005807702c6077c31181af01e1058e03e807f18f201e45e785bb01c2109c0e380a9009a058a0e3c07f00fa01ec6218079179e06440b1c30917f901de00585ad0022058c09980e100fe01e40ec8077017e097412f801703a602cc16e80ed09ca2f0c10d81c6816701ec03f807901662edc5e181bd86b20812059c5bb084e01ec03f80eb015206f40c88359016501de2d68011026603840ec800b02c6079c2f4815d00f201fc5e1807b176e06d4272807717ae08540e3823d00c211c415680d2840b01fc03c8bdb17ae2efc1d5839d07ea1f220f3c1d90b76109c05380a5002e0114027804d04ba0aac15080b2837b30e461b81bd039b08f40e340b382f201fc03c807d016606f411e87b50f3208140e3c7b503ca1e620dec1bd1726087c64041bd842a08645cc40b398ee32545fd8c9318c62e54113803e801716b400885bb0266))))) (q (q (q (ReplayFast.packedGroup 6 0x22c08a83730c3a05bc20787490e96038432f86fb0d1a054c21a818f0a22071c0cf80e7078a090c0ec8093083e05a413b8279025611540e58ba484470f5439a87390e5a1bf429c8273086d070e0b683910a22180c31940ed877a088a059c335132101ae035851d034a02cc1de80ed03860cc42ae8926866314740d280b3077a103c26883310a160db41a8433192620cc44a044d1922a24741b78923043f103c1a841c380d603b40e1840f0166087c1e1c3bd01b5087e1de833b06ea0d4410f41c381660ef41e181c288eb0cdc4f243c38166118428e81a50ba2103c26842dd85960eb2164c2dd0592034a0d7c1d90b6d01ae076806b01660f0c0d783bd09ca11d451f8331151d11d620783510c3a1744207847515c91396076806b01660f0c0d7840f13fe0d444fe43c381da01ac05983bd078613942ad855d92660cc44a1455b881e02cc035855b0ba20db41a8861d08ea25522adc9410a17245c1b9835089cb01ac059840f122a249c491891d06de0d42035c51f03c6175403543c381660ef407684e50a1604541ba840f0ab62a244d283c31545156e08a8375081e156c2ae833113320f0e04583c28abb0cc451e455b86622932285c0ed09ca02cc1de840f0c3a0dd43a586fd06a2142c2ad808b086e0f3c53f83311465156e4cb83311345142e51d8331150d139605985d109ca14265078a130b1a27d2272c40f08c205e42e884d186a2086630e8a0d043211d62b58474899727ec4c3837706a1132619b89e08987260419b898285530dd41a882a8897b0f543a5875d02aa1bf4396843704da14e20f1c51f03c50f0e0f283d5078610dc18686fb0be61d2223dc3c508f5127e0f2830d0bf2131a23fc337130111861bb83711305108e045827885731cb429c42b3856a11cc2f742318c3216da051c08b0461013e02780a284c30a3c07785ee81db03b41de80b30437098411340ed877a02cc1fd82b301660ef4076821b0572247210dc2b301da0ef419d821a81db02cc1de85d101da0d0c23f849f0c3a0dd43a5870f022a118421183f8893f2784242c58b13c511fe1de85d106760cdc4e5858b139911e619e896e88c318743a582550e1e131c18784a3048a2a4a21dc59d13a9108e1ea84ca87f7036c0e143f9866a28721fac33912b50fc64eb833713810f9e19d893c82df13040b7851081670e1405986330a1217da1e3c379074d0f0e36486cb0e1e188c2f884c882c3162c0b043bf873e05540e143bd871a185c319439f941e05a450642898512132a1cec47d09cd0d6e1ea8d2486af16744fa4343877e119c20f42b38a3e06960b581a481db147404c81e30193026406480cb010e05dc1c885d501d905de32a863281db0acc1a140c98a3a105c04c8087081e0334059838f070a0d0c0bb80c906a203b440643518c3a15a423a434383520d0c06943218c2a183218fc5a50b2625f2185c36b123d0b3e2cb859d13ed0af62cb859d12a50a8604384d109a60ee46f24287850e274c1b289d4850f0db41b38a50840b29fc0c9c337146505ce06c833b066a2092064c19310310266064809902e5069e38a81a68133081404c42618676097e19a8a1e84ab0cec10f4253866a2882065c0210195093626584c50612104a113c9d904470cdc4e1416382c6278210ec0c113bd085619b89c6840b027c29580b306b20662065c0cb08490266064809902e711ac156817283630ba4194417384c600b42124161924a0dc44f14105865606c4082817282970cd451540f5866e2732060c3371391026606080c90486103c1028385029602640d7833b04a502660a5821d040a0e441c28243081e11ac3168425042a0f141e383b901320584313845301ea0a4c0ef85e706ea0db412f89408297087410283850486103c2f382870b42052a10ec205070a0e3406d82e2842b1094010837e82d315ac11140c188d603020aec4bd0c1902e625380b91a5a13120a5c22702aa27c2060c0c9010e109401080c102ba052c0d4415d819203040ae41618c1a0d5c319415d884a008412a80870236034c0a5c3910c6618141af411b892617ba066c3910165030606484250056006409583b9078e0f140668d1f0486103c0a9835b06b205cc05e81b1043a09fc168815d0182046c21d857700ea17f427684f70295046e12184530c4e183408d8161035e09820b0c11b04860cec0b0824c8237185c19d8a29067225c2060c3b9078e0f14207821508a6189c30686170c2a030408d816912160ce448d4253951e0554545416186ea04540aa8161152d08f63898722843b0d642f78215887602ca0b4c37102aa281c5048a0303820f0a08dc11b13b1057624780a0823727744f080b90ad2087438c40cd84ae35d408b40c9882e1474066809f06a206640b3811b0192027c10a830a8237021c20c84170a3a027c1a8819902d20af408d82a10525046e16784170a3a027c1a8819902ce094c0648dd501ea0c84229810f02360f240a98243081e0574099823c82bb16ac39a870b0995046e1e4815304860c7c1b3811b0dae1c2c265815c863f0cec52a42cf8a3a027c167819886170a4c23c8dd4859f0af41a880c9013e105c0b3820505560dfc13181d305260b3c18f42a183a6098c18580bf0541094e1a884170832021c129437b86ce046a129c0c9013e147419082530331032600f80c904c50a8602b849f00f5) (q (ReplayFast.packedGroup 6 0x1c4c12f40f18132185422f80f105fe0e1418c808302ca152c0d781bd105e34ac0d341bd866a165c4018d2b140103c6078861502de086a0d3c597148103c61c6821a8183090c283409982620264078833b0196117c04c80c101e3162c2cb8a9d0ba22a7a04cc0990676117c1138099019606f423f81a706de03c419b871b0fde271c4e2859708f6358c67081b307e2054c207837e834f0cec0b58189037a05ac0c4861d08fe05ac0c4836f066e27142cb84a503660fa40e583d507e1026604c822708be10ec26481a705730cd42ce8a1a834f0d443fa89e5137a276c4ee8569094a0aa4207841113ae14ac2e181a702a60dfa0d3c531034e118415c437f8c7e18042e1852b06c60d7c0b08391002e00b4693837f09160f8c224443b8196078204cc16b0312089c22f84cb039610ec1fc89a1134a26444cf84a50c3a15a404c43f983ca0dcc1fc80db052f187414b44cb82d606240f0c1e10297165c0a544c983120ef40b285d50a9d072e31f86010395089e22f84c901960cec11341cb82d6072a264c58b0b2e2a342e88a90898f0f541e98ab089770f5425d44bd82d60bfa25dc3d3155111ee30e847a839b07340aa447b882212f2236c48109cd0f2e1e58160855727544f0859913cd08463a485690421072e2958417078605841b1835f003e0aac1c881ca882f151c20b8512884b11ac23d8424886311b428142b98862097a14bc2b90eb902e62528a78802310441ea829701721c340a9873100220d8a257c3cf19a633442158bde81e3187407844618792351a198c1650661117e1798306888312ec30644358e1610d4263443f99ea097a21bc7130a0110d6087831088631c5c3858296883f128c28a42ff870a0bfa1fac4b904610f5e31a86f107ad0fce2538411079e11f426284310df61c3212fc4a70a01076619381d90c2e097a03cc54500f10f9e1b7875c87b70f6c19b83f487b7256419f89bc878b0cec19e833512cd0f0e041802502c10efe19a8834834f358c29881a6873f04a41884383931e0dbc4f24361810602040cd42ff86c2021417f43518c3e187454c42ff870a0bfc1568360866311c42a74319870a18ca175c61d148a28e4152c7570e26339a150c60b0c060e3419542738a62069c670425f870616da12ec3350676288a118c589043f11bc1f941d782a614120b7c2f902dd06be1c183270c3606ba0e5cd2701a506360a9818985f20e341af417785f20e341ae416d8c3e072a065c2f901270e3430b816e80d701ac2cb85a115a501ae579859d15b5000e03580030a3612cc288816d0c1e024c065817713ca0ef40de417781960f0a072c37303ca0392004c60f001105be0d7835c81eb03d44f1416186c60d7c155825c8197032c035c06b000603b630785c3088103963ae86c70e5a0c34118857e8197000c259851b0a2205b4065860f0127024c31540cd89ea0a92049c3850125032e076800301960cec066807f02ee087a066ca7f0b26174455040cb800601fc065891d066e0ef448d40cb81da000c03f80cd0966146c288840f01ca032c1a889e08197146c20780cb06a2282424781d6819718743a5868d0966146c288815302de183c043840f0312043c26b83db066e0d4440689f11396164c17c80cb1419039606681530c3a103c139874b0d1a1bf412f818d01ca0d440b0418d93ae06344c1427384e6107c0168021003213d4150427388be075a12fc98b13f206360458437031a08c61e4810f09ad05864fd808b131903b62e2800301bb146c6a240cb8c3213fa035c5d50841000e001806b01960ef412f833b019701ac4ec80ed00d7000c03583bd07f50266175817c8007000c06e8099046101ae00180cb00d609cc291855e819b118448a836f1239032e0b0800304e6026423580dd077a032c2078425005a0ee42eb825d019a09541a8817786da0dd41b98916819b170c67d852b02ee18040668381092603220b0c00304e602640b080dd870a05dc23585d701ba10920b0c00304e60c6404c85c30ba2032c043840f08d6109401683b90bae0d4412e81770722034c2498161019314ac69f40998b86000c06580870192026406685d503510c6630e83bd0ba2103c5048a07141a272c253856b0552280c30a8633070a1322154c53119c21c5c388872f06321372139c003046311ac210422387aa0f4c55742198af633ca0f3c3d507d1032629580c880d7117c03541cd82a6090c1b141cb894e0fa20e3c335132906b6104823081e30dbc3a540998192026419940dd805a0972035c48f0841000e207806b0c5217142e18003077a070c0378093070a03c406e81ad124103c60e689fe81bb0aa4113400380d618a42e883bd0386024c1c2800301b61422001c06b0b8a170c03786290386024c1c2800301ba03c41b985c3081e071c1f3861d097901be314806f03cd071e1de825481e30ef42e280e1867602ca06ec6290386024c1c285c3077a17442e2840f0986187407083f1097a0dbc111891d01ba090c0f340e1924627840f3836f04860efa049c5c3095e1714043817708d6175c07880d28023090c06e400382f2187403585d10b86004400185c50c52103c07083750eae1c140e38093087e140a0e3c375077a0d4419a899681c318742e885c30b8a03841bb81c7097a132a0e3c179073e090c0bb8385043103862e283bd09860e142f483a68127) (ReplayFast.packedGroup 6 0x30e06183c500360e561ca87b70b4623f21edc52f085d0f662088431049d08c60438081089e08c423983c909510f4e0438085010631941a48c3087970204042808317620d245dd43c584b20f8406143c3909e091c4704259810a020c12c416183da05821dfc5c719f504862af812086ff102c206840516ea0dfc5bc43858c220e141cfc9f1071f162c4f943858c2216742c98a0c851f184406541f58c2201240fc81d303ea18940208d0f051d0dfe02b835c86bf0cec4f6435d8c1e355a067c0cf0c4a118c68a40c78c4e17fc063817d0a9d0d4e176824706a506b61c681ac842b0da410a415d82ba00ba1a8c6150a9a18ca0f5c1b503d50d161c383a4814b18a41474045808a0292198c52909ad08ee104823a864709ac319417b82f62cec0c28b1282f706040bd8b16863302f4067849a860f0bbc1a742ff85e2014c188421d8a62155a0c6c457090504760c6802f023a0c420e6c2f1043a073217ec38707510bee4db859d134d04a60948d38856f077c097421b8c22086a12ac209056d03c62a280f081f300d407c817b01be057c12a806c85d70b440fd42c38b260b0c409405d86f20172173c4df00150b8e30b849c8587019c032806305cd0ae66c2806c82d7161c0b542b19a7207e2021c09f00850abe226862908950ab6204803900d9075602481d4855318841b2828885030b4c16180d284cf146413342758b8617ba0ffc5d503fd09c60f68d1884db0ea4135c38b0712034a133c53b0abd09760e0855684630204043845082fb020c043851482bb05f40ae40eb8c32082411840a581d6029212acd5f0c95094e30c85888467172c2e98262844f186c220421d83a203d210dc2f106890856123827483e7020c042836283d706ec1af41e183c2328c5ec826d190507860f0826704e22f4a0f0cbc504d631f20ecc60307e9073609e80f504660abc10741c785e210e20dec24704f1059e0b38510836725b419d895c835f0edc0c641a5930a0cec4ce415d8c3605720c6c2f505ee00ba0bec2fb02f903c625c80f082fb0bf4017416b8562083a070c47d0ab1036607080d882cb027c1914161823e0c52090c24509ed010e295804281e3147c28740e1867611e206cc95f067e277a065c3c507b502ce1f780a1082a345a008c0b30016004406585251a62048406c832f032d0366090814c8167002c27a80108137123424a838080df16742cf859712f10046098801105e60be41fd82270ad2187400882f905e61804174806f0c7e026c059833b0c3a15a405983f107aa03644c484a7025903661b7847b037902ce06c83f9016503664ee89d7094e05f204dc00b0c1603b2037c01105f20bcc037833b04a501be00882f905e60782008c0f1060e032c0b083fb01960c1c06d806f078603640de8011042a038404d800a82c70cec4df40d98196036c03783c3035e004400582b901370fc406c809a82c3032c0b0409b8b86175c04d4161860e086a078c3070b2e03c419d80cb036503c64f38335019628aa076c53b0355039621b875681b70e440b2835e8137123c04c854101a6025c22e40998a4a07ca049c38f055a0d7203fc4910912034a037c00b078614940b5853b06be05840e1809b034a0e3c00f806f1a52105c069400b826201fc00582f905e609540b1407f819601fc005825480ff024c00581eb02c5002e0c6809900fe18140e680db001601fc17c825c81b701fc179800b1016063417c8605043a0e1417f831901da05942a580f0801701fc0728099038e002c17c860501b6073669880ec801714a4305816b0015071e072807f05e60be44e78819103a18140e3833713ca0e1417f831901da05942a58d2b05c5071e4e7816b05fe11d2072c35100fe181407284bd01d9039604c85290ad2187403f82f905d2182c0e380e501c1071e03f82f905e6130c04c818d00fe0be417982a90379063603f860b02d6147c04c800b835614542a38121001503b617f83310631002e29484d7033610f4005407f86fe063403f839f03b20a0203fc0991a62063404c839f00fe0dfc0ec81c706e60cd45218a450956165c52480ed14720bac20881cc854b1874152439f86fe0634065825c870715cc250437f826202640c6839f01960872155c3d909ad07ae1cf8098831b06340988335067616740658a1a831b04c40f5861f060e0aac1c189e50e961c6c04c8d31066e273c0c68a0485570aac1a8cd3101310aae06581eb060e026426182a98c1e0aa44de89c506de14c42558cf90b2e0fc431f81b28553183c2b4861f066e276c25582a908220fc431f82aa83d704c40658099060e01fc0de41cb8a5e34da0c6c18d1ac501fe0b5835f0c1e12cc03f862f0795052e0f581ef005d03d630d8d40813304c404c845f01ea032c19b833b139503d64f0833501962892078c59701e234ac1df880881e3292419a8a0a8133026422f80f101ea0ea430a814b067618540b780b28297260c19b816f130103d61c2838d01c2130a078c09908be03c40e5814b067618540b7858b01ea1744129c5970365072e07883a8829718540e583350b1605bc0a585d1144d072e30a816f08be165c0d985d1090903c6078809908be01e41c2838d037a072c10ac33b06de05b41e980b683970e141c682b908be0e141c681cb03660e341c2858b0ba203d20e5c5e3055506f60d7833b042906be12989dc834f))) (q (ReplayFast.packedGroup 6 0x21403482d105aa1844048814e810b0b4400a82d700ea0212023c5fd0c02184402340ad8c222dfc06880d8812304dc065408585aa0b4400186110b222bfc00a802b0c1e0f8c581857d14fe0cfc4ba404b803a008c30085ff1a2a06e40da810c80070b4416b8003012202142f58b7516f21014585804b00e9021e1e682a3052102162f58013015a024400186270c1e0b5c16285c516162dd41bf829d010a0a44043844e8123102c1fe8003012217ac5bc4091800602b42f58b0a803300b400c809081c30c5c06540ad85a2000c16b8075002e17f4300861105aa17ac5bf816b028a011e19680ca8007101c16880030082011c042840d16050216028835c808f10042068b048007171423986270c02183c30882d105ae0b14023829d010a113c14885b909b20ee42358dd507c6005c0018262810f16e4300861100ce11bc1db835d01a603f400b8233000707ac00140478c4e184458f840d160607d403a8b5b008e2d2c116819d165e0c240c2890a810b189c307829d00ae113c1dc83e281070dc41374077821205c2012c37106ca24d200dc36f06e22462009c0ad0b3a006c3e7815100ee1104056801b0b3e187c0438013010a009404180e1060607941b981fb031e0e5c3d185cb0f7a15a40de83270f420bb41238c791bc230d20dec3350f3d063e05681510b3a21a400980250036038418181fb015a167422082db07c208ec1a340e182a202b42ce844101c2350c43440e182a202b42cf87a301c21e720a8c151015a1674226415184b2006c056859d088201dc30f83e10f9e21242e58369039e228200dc0ad0b3e1674220801b06761e9c11c87fc8037110400d83f4815b02b44088151067621f20a8c151015a20442208013004a006c16d81fb07c208ec1184151815a204419e87b6815b02b43db80e1067e21f2070c013004a0e5421d83ee815b11046a1844100ee21f407080ad04b2216411c87e506d2187c1788d3d0f1605642e6861711ee0ca4123837905810386070820907c1038643e80ad866e20ea03bc44b061e09640408085015a110407085c5047210e414883f903be01dc20a8365109e1ddc28f811f06c101de1cb85cb00ee1d74396833f0f6e1eac29c87bc81c30c3c12c844100ee02b41a0818f02a2038415a81bd05f61f2c3e3876f03c219143f086e9038209bc1d183cb08560f4a0dec341061e02b412c844100ee063c0a880e1056a06f4435877b011610dc2f241bd84b201dc3ab87491b06197c2e68211042a022c0de421584b21ddc3c98337042a0adc3ba421184b222d44258417042a338c0ef812f105906f612c80770b9a1d2432f827b03be09dc12c812f066e21041238822831f047c69e8355088d03861a080e1037a07840c783010f05078618087dc837b0c04439418f888203842e6830108820c3c12c80770e961a343a4865f0eae360c056884f1152022c0de818f021e0f0c67182791066077c10b41bd861e09642208081010a17341e183a1179103861878341010202140de81df01c21dec3b7833703c21dd421e82170ed6051c12040e1888202b4187825900ee0d043228725010202140708211115621dc1fd88530116091c5e483a11775084618780ad08820d0412c80770c8a1c940de81df01c21734040808504220704435829f086e022c5e481e10452051c12087a2842301dc27384730bde18a421888e10786084446d40e185f61f2c3f081c101c21f3a0dec0ad088217340de87eb0fae0bec14b87e4837b0c3c05684410682173412c80770e92197c0de842307e2139c23985ef0c5210c445d88a911b60a5c4704431810e020c0e58512884702b422085cd0efe1e043c982970f1506f645583fb10a61e1c04581bc87e30704435843708450d0618782fd07dd054612c84150eee0da43b740ad888202b40a8430f8102008c0098083061e0fc409583410861113619d87fc87c30f8444c859311e510c6218846487e3031440383f1018a1192225c0c502a10d56040808306a91106220859d0b4223f2220c8a70b2e2262118c335107502b604180870a3a144c29780ad0946031412885c30ba211042c9888b04622242220c8c5046223aa187c30f08ca0c3c218c80707e3236c2cf87af1a860cec439430f8102020c0ca83f1061e1e2c3b9859f0ed6350c225430f818a0fc41878431022a23042cf87ab1a860cec436430f87e20c3c218c8110b16174440b430f87e20c3c22088f70b960e5c6a1833b086111062ce84410b962282220c58b0b9a2402187c0c5061e23042ce888a861f18741ba874b0eba1c3c36383dd061e233c24f833b0fb2006c43743f1818a0204041819507e21104226859710221e2c47b8375022a18743a5870f07ba0c3c467444d8102020c0ca882112121e5c1ba81150c3a0f7418e88d488970cec3bd44419192165c46043f18bb20fc447e858f11e510c621885cb110d10f62d2877c853f10f43bd8437053d10f669c83ee886f09644238439086210dc2e58247110d10ee0fb812e8873006c11c87a30b3e21f221bc7e50f96167c6a1879a8473020404285c5047110c643e858b1101105e42582471169105612c837106ee0dac42383950f8d0fee47785cb11ce162c47543f9915e167c3d442eb8026009417581f887eb21f42ce886887330d941cc43f18b16165c48243e18b3a162c44e439580360f841ca43ef84b2) (q (ReplayFast.packedGroup 6 0xcec4f84107857a255a015c107005502060408514820b0d7c53c410189e2087a005c0a3001503e630380f881ff171c1d840fd8a4e0aaa07dc06103a903e625f81d881eb18440e340e78a92070a072c59d063d038e2c58ad681c315541278473081e003a06fc51f05cd00262e2800880170efc00540dd8ace15bc1eb40d98c2e062417c838d0209035e0ac80e481a30dc43ae40cf8a460802065c357141d031e16586310755015602a811c816b176c06940af86ee022c675827a815b0dac1f54045808a0522055c71b0e2a1d2c39281870aad029e1c3804a814716fc67d409d839a04ba04ac7490c4633cc39086cb08260c32048c24706f502362638ab907a22b72043c5e90c550216135835103fd019e03381ae810305c40ba81b50a1d01f64f889e907aa27aa03dc6130c6501ce666863280e310a469d406d8a420494269860b096a12dc0a5831280d3171406e4031806216842ce859315e1018e29e801680bf170c6744047824e011a02dc4b1096a03aa02ac2ff025d014e17881230625014617880f4809b171c149404b85e204bc69c83a70652014c11a404783e2092a01dc2ed06ea07941a982470c7a0604186403986ee028a01bc61f087d00d62e38164806713ec26d403181560ed2016c1db04c500ae0db813e80530eec1a5402383a208dc107401d812a067200cc617071a17340b740158c3a005200bc51f02cd005630f862114dd003e295844880070054001800f15f9005630882d105aa032c0078b5305a20c5c00b800f002a17f430085c5028a2ccc196832b005601045a48b2b0c4e0a440ce83c1167605ec6b28db70075005e16882d70635003e30882d105aa0384014801702920b541688003002e00a457c85eb16160a3c0078065002a17f430082d70b8a0cac00e80230032021a011c20b02d500762fe860100520b54168828f0656003c16a82d1051e17ac00e8065004500660d080e70c1e18440408019032205e457d8d651ad61a540e2837d0aa62c3a00bc2d105aa184406582d1001e007401485eb00ca17f430082d7065601d400b816b004700b40dd8471004500b6313860f0bfe0482015c049003d00a600e800f00060b4416282d504ca05141478143064a2bdc580839b034600a457f8d9b003e2bd4018808c80531844184822d12b500762f5800f00ca0074313856305a20b5c16a828f015a04ec09e8023018e033a00ec01d05a20b5c18d814c803f18440e881f8803b000c586400f801e0b5416880630c22032c09d85d50045003e16882d5008d000e001800f05a20b540254019809a04aa007c2d1058a0b5400780df01ae2d246cd8b16801f000c00785eb0c1e0b4416282d504ca00745b08b751b3609f402b8b25003212b4057401d801e17ac00a860f0c22099400e8029003e2d2c58f803302f206142b28b2e803f0b4413e80190c4e183c2e2826500ae0f94213844f003e02bc58b401f8c220b4402b81f903a2072400f860f04fa00641f28427002a09942f1802d0aca02bc58e8b1b16220a6c01a806d0c92194c6c686e7040e029c241802b0b4e2ca405a8b131a2e13e407c402d8c1e0b4400c83e5084e189c1328179033200cc58d802b0e06361411080728057178c0538483165211540da80228053183c3088b4916b62c640198179030a2cb402a812a803b003c307828316b6014414a800f05062d6c02880150c1e18442f18b5f003a01b401a8b2d0256027c14e401d88ae183c32986e70906109c14e400f8bd60b4416282d504ca178c1e480390052003c1418b61081201b46c286530e0600ac00e8b5e80570b44141806d0c92379c5b0827f16ae00543078611058a178c37a86e7014e2d94234802b005a01ec04e812b00fa2cb459e8d4f0c620d245ac402b89f214340158b3c805b10746858421005a0ebc5ae85cb041e116402f858316a900ae0cf860f0c2201b407c8649165a379c026812b02f2057c5b180fb02862cd2007c26505aa0b1416885eb005200e41e480150c4e183c30885c50bc6114c0078b251632102413e801900da194c37380a7165211c400e8b21083a13e42868b130332067c07c856516210076214818c801f005413280030072003c00e8b60801f00e4307861100da00cc3258179030a195c2b2800f166100a601c8b4916a2366c2048b17003b007400740238c220b5c2e281a91baa02041758290803b0ae432c401580460b1401482d10bfa180400e80ff05aa1844065832d041e160418b8101010a164401580150c1e178c2f5816b00b600dc115804b07c601a420480fc80d32d043678b3680b7183c59a8b3d16c22d746b284590806016c33e8b5b0dce362c691404b8c2208ac0d9402385a2007407f82d50c22032c18b8101010a164406f8b3316762d246b280370456346c001864f00e100760428069003a04d40a4401d8c220b4416a809105a218442c8808501a20b1400e802303520364071802b002a178c0258b6108aa17f430785ff07c62d6c20482ad0ca61b9c2418487085215445af84f708d2119c276404b8bfe021406882c5003a008c0d480d901c611542fe860f05ae17142f180370212000c025806d08de194c27686e71ba213da084c08505a20344162801d004606a406c802b002a183c1f1822f16e903f61ff8b7881c7038c06f8b5081b3007401185fd0c1e17fc39e8adf091a13dc09c84ec81a3) (ReplayFast.packedGroup 6 0xbbc26785bf03ba2b6a09fc9f1066a0bf4519413d85fa28cc1d482ef06f20fb409dc5d900dd046603a811906d20d9c1b58597136a0b3c08582bc814f185c053412f93260efc496411986d20d9c1b589af13e22534085c611077d01ae03a8095021601ac05f8365015a1d24398801f0ad2165c19b8a3706760b3c0ab89b5048e141a085c0ad14fe0d943a486230e621b6c00f8031066e28cc53f836502120196104861315a60bc40ab89af0652091c3188064820f0cec4f740cd8b2e28da05fc5971509022604480bf019903f617782fd145903362e88aab0b162ab205fc089019a02fc2e880fc82070bbc39740fd81fa167c2c58d4312ed03f65618ab30b9a2b4c07e81018ba22b4207ec4a70ad6104405683d90a0614bc39a842f0e5e0bbc51940bf811202fc07dcac301ab162c2e88ac4817f033404480d501e6174407780ad017d03ce2c585d1156903be2c58a8081ab033404480ad156629fc25383650b9a2b4c20882a50ba22b442b58dc302d1033604480cb94be02062c58080817700841d4838b05020eb2044c0bb011202c655c85971565022604a80ad006201d404480b1159202fc54280c3094e079a061c369018626d205fc4a707aa0d941f440b1812a00c403a85970113008430980ad158622645698893112e2b542538411011229fc05f82a50e921d5c67c815902b61cc46c1852f129a019421786330162091c12485df14660e2c24b8acb135e108419183390502120429980d51a9a32f2061c3ed003d02fe1b389f105fa28cc1b5894d06d226bc19c816112e9022656a8ac30822129c0568365054a1d243ae8cf902a6056437d870b0a5e25340588acb037e04640878089032902c62ef84330632126c07780b081772ac42cb8aaa816b0da41b2899c80570084015826c815b187405680b50176174456b40bb8c3a02b42c58ad2816b02b430e806a815f162c4d840ad8b9a02562ec803081172a0c19d80ca81031744530407594c6165c52f40678042078c0d582570279019603d837905ca0d3202bc61f19ed0086033806500ae00843d282db0102228a033c06500ea015c033407580ea1684040c597112901d601082db1146167401082db11f1019e2ce87b280cb0eb401040578672015c2d2882880c30dac06b40578932008202ac61f0eb9013604f804c808b08641f4402180420cdc02a82e300890156414859d107101160b98021008a0b0c19d8020808b0cec3fc402f8b8a07a2010c8650b3a21e200ac92d066a247a000c60f060a0c5400080150c16181430482f70042052c07d810100ca08fc2c482db006100860178621062a077c182860b025e005401080fd008a350c02a85970b4225345558057135d0156310810700aa26ec57180578b5e02ba02ac6210b3a26d45588039048e0ea41c4838b00d602d4015c2d90759009e02a800109e204941828d39062a009c015405580aa0b4c1d64055824a34e418a812f060a0004278822500570ea40158148802b049469c8d2f018500060928d39062a34bc00a80bb078a0004112814e802b049418a83050c16135402b80671a72015403083a90c121814305863109d200ac0a780150b1200c2038c36906d62462037cad303ba26ba030c0571a86062c0fb402f824a34e4697828b005e033427a8444805f049403a812f060a182c01784d70a36135427884ef066201846978081011601c40378a5e80e3187c2ce847d127229ac4cd827307be14c41bb80708117295c2ce8a648103296c2ce8a6c80eb34bc03a859d0b4a25aa03ac9690b3e297a017cd2f024a34e4017812f00ea25a419c8a1680eb34bc0928d39005e04bc03a859d143101d619c859d12d500be092831500ae01846978d3905160c1417b805500ea020442a802e810304941e4830505ee182c69780fd07722994022899b14be11f449c82cd01160f7c30f8b2714da133404040759a5e049418a80550b3a015c0fb806f8b2e350c5314045824a34e42948d31032e0674197804480c334bc52e859d14e1015617a830480930e4c1a84041822a0252019c95d067e2752014c33b1275009619a8a3680470cd4519401f80de14d456a85a512fd005602481d1046e007c03a8103017e008c00a86190176018409d82f1000e015200ac1d1009208dc0818075017e008c30c801f0b0a0544178860d0282116c150804900ea018405d82f10c3204fc0a18631017a34f4306810b19ca128c2e885d9084a00a400a8061009201d405d82f1028a34f40798d0f008234e408781470ac200940a6815d0b4229dc52880ad127500961578033002a0abc0af83eb004a0d941b884af126d057e0af8ab9057625ca0afc5a10b3a2b9a019c033183d057654d8a9f0a622a520a6c14d18ba294449d815914f5054602481d1046e07e20a6ccd90802337a0a0c237009207440818141056100ce65d8cb7198a32fc6618c4b085200ca0a2c22702b9050e30c82f1065504ae1b5812a827f183409ec4c1097e00ba09dc04903f10306060817682732a1419d89f6826b2a144a981c1159d04be0f68314807f00fc0fe8328820701d405f820c804f012401340298c1a0c4408180288257129c31083ea812b15a4144857d0129049e12f823d04b9048e2e889f281d30224074407780ee15e40b84121891e17ba02cc4b90a8a15b430a805909d5047621684e100b20b82086ca7f0213)))) (q (q (ReplayFast.packedGroup 6 0x17c030c0ad00c5017e05683690282269c4d989ab014e0f542b484a513260bbc096403d801e011401685cd002a00f402784f70a3e0a7405685c5005e18ac5bb822307aa01f42b48aa701fa0d9c2528cf2809f17340568abb15a6129402789af06d21d7402f8435018d017e174875b03b9013e44c85d5017500f6010851f0a760c0421980890c5617b424a848d04d60eaa016c045002a003c02f803d00c201ac039807b097218542a286330ba2175c02c86290c4e00b4040804d05a20a34052804f017a333403b82450686145a026c58b009902062c5859f12ed01ee056807300c71d74385858b0ba2018a03ac3d5097609744a2407386ca0dac49d4063955a0d6c55e4061815a29fc565894d0382018455d86150a8a18cc2e8837900b20e6431482b301050186252833b13e20d94056875d086a0cdc1788a32807b017c0228015001e14ec28c85cd0ba20164031802f00c200f2031c05f001e14ec28c80450ba2016408682870b9a0054056839f0eba0bb438580810ad233cc19d80b880b3185408e805880c3008429d85cd060201ec30b85d50c66175c1c980d3092a099a01ec0b5015a2b4c568803d135d017e00a800f00d601d4031807300be12e430a80ce80bf02d402f806080e7003c06184b90c2a1514078801708ee03d403940c380d6018c00a80b500ea02b43ae870b0102073c4d3835b1355018e007804500d6018c03a851f0b8a00bc31585ff0bfa030c067c54501e2005c1a180cb848a01ca061c29d09ee017c5bb407594fe0cdc5198d3d0211018e0358045002a003c29d830100ea022427e806300f6023601086170c660e4c04c406380420c0429d84b900c5022601083010a7617fc031c063013101ee05a807b015a1d743ab870b1b06022453a835b14f10226040824719c628b41ad8a2e81032abc1ad8abe80f7267419b899280eb01ac00a80ad14fe2b4c1b287571b060424007851f008a005469e802f1466138c4d7406b8b9a0112030c1a5015a1d741f482890e5a129420981e513d9017e1ea807d067629d202bc611057d01160308057002a003c056805f157201ac03a85451582129403d8081146e185c1c3801f0062011410481b081031294177804480f70da41b389b501fe27da03ac06b00be018400a800f085e28dc1778335006227dc2ec807b01fe2b6c1bc81dd136901ae02f8015001e02b4542836500ea14bc29d8acf00d628dc19d8d3713ee34f409a407580be005402b8061001e01ac51b8a8506ca147400f80310412176407c8adb0a1e103c19d815513ee091c0ab89b480d70cdc5424065816a03fc143406180c2017c55c406180c2015c00a80ad0b2e0234061875d05120fa4396870b021e104c12681df062a27da030c05700c2165c55c406180ae005405680bf06ca165c04682a907d21d7408785f50e5a0cdc2bf833b146e077c10b82ce80bf165c02bc01500ae29fc17e8a3305de007c01883ed07520de409d4057821202b41b287570e0a360c1b2801f0062176419b8065146500a629d80ce802b297c0408074801f022403580ad00c2003c52c8ab31352042c2e681cf156d003e03580fb011201ac0078061019600a402b84a700e2031c02f891f002a0cf41a282db1221015e053807101ba129c2e6805680bf173402f40dd80e2253417e8a3305de225c44984a7084e02b4095816d19e6044c08883b301ba0402063c9f1066a0cf4519897505b60d12014c08900d6003c2e184cf005227bc19a82fd146100a6044806b001e018406585c3099e050408184a7018e170c056874b02da1c6c39583c90b1600a419a80e901c214bc2e8842f1469031e12880c68207170c267813e818f008424785d50866150c063406180d6062c007405f815a015c1ed806080af02b43ae858b0ba228d456b85690205003e035800f008703cc559400f80d6050c0078043016a162c2e6804d815a17444d881cf15ad010e05a80ad135e174456885cd007a2b4a014c5c3099e048a007c00f028601ac044805700be0a1c014810680070efc001804d0666074c2e682128053129c05680430a56028414c80288087129c05680d513aa05b43ab83eb07921c4c0878115008624ea06ac33b0141010e04f80430336103c0eb405f80ae0354308811900be03be2e880ee80bf129c2e184cf015a05b41f583c9021e162c19b805f08e6027404180e98ba22b3204ec5d1129d017e05686230d1e1d5c38985c3099e017c0ac8505081e174415780e91599017e69c892c80af2b0c53f8acb0212170c267894d02b2049c29885d115760cdc51981570139003e0a1806b0112051402f810d00ae003c08340578a46123c0a3400f816a02b4253848f0b860fa41e4800f081e015c297843280bf184402f41458112148c035848f028600bc0a28035028f051c083c10714f5051e25380a10052056408a81bf0e0e1c4c280852f0abd02862c58122806b123c2e1809f006a11ac2e680a0828b01ac0448523005e04320a1c0cb00d505061b48367130904f61b3830a815714c405581bf1a6a1c1c0bf81a68157060c055825e82330d9405a836b077e24ea035c06b0161042e1b4836706d626a44f5810b128d01ae0358089023200c400f8075027a165c5648141059e0bf40124141894e02b417e83ed146e0ea44da83790282254c0ac83070dae1764081856915b505061bc82fd146e) (q (ReplayFast.packedGroup 6 0x2c0ac80910069009e00489af05da0d9c00580030c1e02b4294862b057e170c5698aab048e04cc0a985d115a205a42b5840f082233cc20f8ac280130bb41b3800b000602b403482d500122b0c4a681590eae360c1e3834e8037006c00bc027002e002a013c033004e035400540358b9a2b4a013c00b002e00cc00183370016049469c80258b16174451a401d8b2a2b42005c00b0006000400e89f7004a0bf4005401d8b2e0072000c1250002009a00ecad5001600744f88899066a0cf45198975070e10bc23883a505b20b1c2c7800f15a206e412a401d8016006e17e8a3300060ce44ba81250001002e00e800300660cdc19d80cd0c2e004c00f8031059e002c104812505e2086c1968217026e006a019c003040a04340928d388057177c015400b8c0e016a001c0030262002a006c37506ee2612005c00b00860032005c00b14fe03bc006402180420b22017c02100d900b60108382805300840ff401b8042052a008c0210595003e01080d28017002c006801b0022000c084800f005200f2007c079001e0cdc2c580350a5e058c0c485d102a600dc562400f86da0282005c003001a0044308802d0016170c315851d005e00cc007803d815a191439283370b1600d429780e904ba0272019c0030c22002c2e1862b0a3a00bc056826500660dc43228725066e162c01a852f04ba03a2019c6110b8618ac28e800b066e0364097402f95962534561803d0a5e049c0a98189032500b6008801b001a000c056802d006600bc007875d0c8a1d5c38587250e0a18442c58337006a14bc2a280750a5a05b426282bf158e28c42fa80c0806b17441de8a34805f008412c82f30c2218542eb85d50b8a00bc2968545097218cc1908391070211dc0d4851706b20982019c003015a2b2c4a683710382072c01e401b8006006c019801b001a000c016803480372aec0868003015a0bcc00d802d01a22532008c00d0022005e0778a7e8023000c00b801100670cec019858b016e06b44f940118022005c0068003008a00d601a82f3015a1d7400d858b009900d6007837104e2167c4884011802e00340018011009e000c0068443006a0044020833b13de01f40b6404f86da17441cf40118a4a015c0178010806b010401a85cd0021010601085250a76039c04c4017801a005c4a6837100820432023c4950ac1010600180ad05e601140208aba808b0084179853f01ee13cc2eb83910136158201ec3bd0325005e006852501522aec0848003015a0bcc017801b002d003600680b0805b117c001402986da0dc448f400d805a02fc0068003007a0cec4fb8337005228da01ec597005b29fc19d89f1001a000c19b8a3300530e34101401d817e29fa006c003001a011c00e804f0a3a00a401e80ad005a0bcc00d875d04b60dc453e80ab14f500a653f8abb159625340868ac303820bcc10e801b0e4d0076023800d00061464014803d001a000c0238519003a00a653f8abb129a0434561837105e6006c02a400d805200f40018047005201140064029808e000c0568a7f1576253408684a50051003600680470006013e027801d0079013e0568ad514fe2b2c4a68aab03820dc42364047808e000c22f802c808f000c53f833b08be27c2022c02d015a18441798d11001e01063ae801b894a10d2007c01b12760ddc4ce400d801a003c01e8003003b00b417984a5015a10d43ae80bf06e20af2006c021001e000c00e80410bfe189430081f301b6024c03f8563001a0044219809f01da02ca006c02100fe10cc2a080d30192025c047844f08360032020cd110146004201ec59715810076007801d005b165c09c401d8042000c30882f304b218ac06d80950b9200c42ef809301a6047c00e400f800602b453f8abb094a003c4a6810d00530bcc21a80d0801f1294001800f155602b419d89f10c220bcc6888435002f0f9c4d7400f8006129444c80ad067627c430882f30c5610d438b87350eba0dbc4d780470b822b4c0078ac30a76019a007cce702a60d8c1218cee8007000c55980f30089000e007802d0a3a0114001803d001e011401680030b9a14742e181e9002a00a400b4039870e045a014c029027a02b43ae87570e16162c01c4029827a02b44a48abf13da0bb40204017801e0114016851d0b8607a400a8003027a02b455d85370639000e0108017008a00b42e1800f0a3a33f40be85d5000603c404285d108320a9c2498097019215c4006819c8007003c016851d008a005c2e185cd000607a400a8029028202b43ae87570e16162c01c804d8ba22af201ccd250af600e2014c9f105da1d6c0374017801e00b428e8045002e00a401ec5450ba20162014c00f008a00b42e6801500ca00a402680ad01fe00f2014c00f008a00b400b8029002a01942e1851d015a29fc565894d15760434252808307d20fac19b84730792043c51984530bde366410b4017801e0054016804500ca170c26785cd021a013c25c86150a8a03c400b85d1054e032a027c0ad007b1d5c2c5808b0ad2041401cc0ad094a19041768122805b01140218021008a003c01680390c2a15141ee85d506460b7c1d6403980d600f40168045002a062c038806100e202b4555894d15762b4c4d784a5048e0fac01c810f04d214da01ec021005a0114007803d097215141ee85d5002e0b7201ec045005a173400a804f007a) (ReplayFast.packedGroup 4 0x133c004400f95ca17345778001001e2b841f98aeb01e2151425c82a70489002e005800d003a005c005800d0036255200bc00b004a000400385cd0c2e0054006859315de0cec5068157003229cc1b881c10c3a0e74041801715c211cc15a8274804b0bf4005800d0047006c550401d95da006e2c98000801f170c2eb801300921754010811b001d005e1b286211a6e01741cc4015801a0046072808101ca00744ba400d8ba2001e003800b8b3a0002003c0070b420002003c013003e00c430c820905fa2a9419d8a110c220bc40058051065a04dc0168253000e03aa005c1ef00a50026550833b1419001627a802e8007170c0904001802e04c400480170016000c05680010036185c2e683870072012c0118005001a1d5c3a4875d1b06197c3638015004a009c0628010804f27bc01d8ac6804b1f3c00889ac802b21240088a5a800b002c00b877d0022252a000c009002e002c05680150036173421785d10a5e00e400080a70282056406b85f50bf202bc00280e28003002c00b80390b9a02b40008141004624640e789508047002c1c380030c1e14a404383a6803700240058001004a174419a838e8003000c00080168013297c44c8017001602b400d89f106ce00244d78027129a1d5c6c180331586008c008c42f0baa152400883448067))) (q (ReplayFast.packedGroup 3 0x16742c9802315d22bbc00289550a4a023429785430a760084575800309562b8467c833b06de0e1426f89b8800b00042ce800d0b26002c00a82fd0026005c57280050011005e00682fd000216740118371000e17342c98aef0c3a003c574800b0c2e17541fb8015094a0cec50682f102ae00644dc8a73007e091c1f483cf07fa101c570848f1955003e005800700260124014853f09e6011a005c00d001600042ce82848017002c17e800d000216742c9800f02520022007c00d0002167400385cd0b262bbc30e82fd1542002c00a8ae5001e13dc57484a5002e0a7457083cf07e62ddc1f48aeb01be0d9453940178b86) (q (ReplayFast.packedGroup 1 0x164c2ce80050006004452583371a86008a002c0010b42167400180130ba2007c527833700562a92001c00f0016001c2ea85cd002a0bf400680130002) (ReplayFast.packedGroup 0 0x280310002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22291 : (runProg 6 (evenMask 217) (s22291,get4 s22291 0) p22291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h60 h64 h76 h80 h94 h100 h114 h119 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u124 := (R u60 Z3071 60)
  have u59 := (R u60 (R u52 (R u28 Z3080 28) 52) 60)
  have u44 := (R u60 (R u52 (R u28 Z3091 28) 52) 60)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4272,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,Z5379,Z940,Z940⟩,⟨(R u52 Z1824 52),Z7139,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4452,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z5593 u100 100),Z1112,Z1112⟩,⟨Z2044,Z7516,Z2044,Z2044⟩,Z3443⟩,⟨⟨(R u65 Z418 65),Z4696,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,Z5994,Z1282,Z1282⟩,(R Z2318 u46 46),Z3689⟩,⟨⟨Z657,Z5193,Z657,Z657⟩,⟨(R Z1578 u63 63),(R Z6690 u44 44),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2613,Z4084⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z978 28),Z5435,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1921,Z7259,Z1921,Z1921⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z294,(R Z4500 u100 100),Z294,Z294⟩,⟨(R u71 Z1158 71),(R Z5638 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),Z7637,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3498⟩,⟨⟨(R u76 Z479 76),Z4942,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1358,Z6078,Z1358,Z1358⟩,(R u126 Z2386 126),Z3756⟩,⟨⟨(R u7 Z710 7),Z5238,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1623 28),(R Z6870 u44 44),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u60 (R u52 Z2683 52) 60),Z4136⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4356,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5470,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1965,Z7336,Z1965,Z1965⟩,Z3323⟩,⟨⟨(R u71 Z322 71),(R Z4568 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1209,(R Z5677 u100 100),Z1209,Z1209⟩,⟨(R u121 Z2128 121),Z7720,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3547⟩,⟨⟨(R u76 Z574 76),(R Z4985 u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6262,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R u127 Z2435 127),Z3830⟩,⟨⟨Z774,Z5316,Z774,Z774⟩,⟨(R u65 Z1700 65),Z6947,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2807 126),Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4408,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,(R Z5527 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2010 71),(R Z7405 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3384⟩,⟨⟨(R u7 Z340 7),Z4636,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1229,(R Z5738 u114 114),Z1229,Z1229⟩,Z2222,Z3609⟩,⟨⟨Z623,(R Z5082 u114 114),Z623,Z623⟩,⟨(R (R Z1497 u94 94) u125 125),Z6382,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2505 u80 80) u128 128),Z3878⟩,⟨⟨Z875,(R Z5346 u114 114),Z875,Z875⟩,⟨(R (R Z1761 u100 100) u114 114),Z7016,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u119 Z2874 119),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4286,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,(R Z5397 u114 114),Z952,Z952⟩,⟨Z1831,(R Z7159 u44 44),Z1831,Z1831⟩,(R u121 Z2962 121)⟩,⟨⟨Z247,(R Z4475 u100 100),Z247,Z247⟩,⟨Z1121,Z5604,Z1121,Z1121⟩,⟨Z2058,Z7546,Z2058,Z2058⟩,Z3451⟩,⟨⟨(R u65 Z430 65),Z4712,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1302 28),Z6007,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2330,Z3708⟩,⟨⟨(R Z675 u46 46),Z5200,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u127 Z1588 127),Z6758,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2663 u116 116),(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4322 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z983 52),Z5439,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1925,(R Z7279 u44 44),Z1925,Z1925⟩,(R u126 Z3207 126)⟩,⟨⟨Z298,Z4524,Z298,Z298⟩,⟨(R u71 Z1167 71),(R Z5656 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z7667,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3505⟩,⟨⟨Z485,Z4949,Z485,Z485⟩,⟨(R Z1389 u92 92),Z6090,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u126 Z2393 126),Z3761⟩,⟨⟨(R u7 Z719 7),(R Z5248 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6892,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R (R Z2740 u54 54) u55 55),Z4148⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4376 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5491,Z1038,Z1038⟩,⟨Z1971,Z7347,Z1971,Z1971⟩,Z3351⟩,⟨⟨(R u71 Z328 71),Z4580,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1215,(R Z5684 u100 100),Z1215,Z1215⟩,⟨(R (R Z2161 u46 46) u58 58),Z7776,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3569⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z4993 u100 100),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1461,(R Z6294 u80 80),Z1461,Z1461⟩,(R u127 Z2443 127),Z3839⟩,⟨⟨Z811,Z5320,Z811,Z811⟩,⟨Z1712,Z6971,Z1712,Z1712⟩,(R Z2821 u114 114),Z4203⟩⟩,⟨⟨⟨Z141,(R Z4424 u100 100),Z141,Z141⟩,⟨Z1078,Z5547,Z1078,Z1078⟩,⟨(R u71 Z2018 71),(R Z7455 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3412⟩,⟨⟨(R u7 Z344 7),Z4655,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5802 u114 114),Z1235,Z1235⟩,Z2236,Z3615⟩,⟨⟨Z632,(R Z5103 u100 100),Z632,Z632⟩,⟨(R u62 Z1509 62),Z6427,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2512 57),Z3955⟩,⟨⟨Z888,(R Z5352 u100 100),Z888,Z888⟩,⟨Z1768,Z7047,Z1768,Z1768⟩,(R u119 Z2908 119),Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4292 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z5405 u114 114),Z969,Z969⟩,⟨Z1879,Z7185,Z1879,Z1879⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z270,(R Z4488 u100 100),Z270,Z270⟩,⟨(R Z1127 u94 94),Z5614,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2071,Z7572,Z2071,Z2071⟩,Z3469⟩,⟨⟨Z447,(R Z4909 u100 100),Z447,Z447⟩,⟨(R (R Z1337 u92 92) u94 94),Z6030,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2344 u125 125),Z3719⟩,⟨⟨Z683,Z5209,Z683,Z683⟩,⟨(R u127 Z1595 127),(R Z6787 u80 80),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u52 Z2672 52),Z4107⟩⟩,⟨⟨⟨Z35,Z4332,Z35,Z35⟩,⟨(R u28 Z987 28),(R Z5446 u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7301 u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R u7 Z308 7),Z4535,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5660 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u121 Z2112 121),Z7675,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3522⟩,⟨⟨(R Z515 u12 12),(R Z4960 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1395 28),Z6150,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2402,Z3780⟩,⟨⟨(R u71 Z742 71),(R Z5253 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R Z6917 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u119 Z2748 119),Z4163⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4395,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,(R Z5509 u100 100),Z1049,Z1049⟩,⟨Z1975,Z7377,Z1975,Z1975⟩,Z3357⟩,⟨⟨(R u71 Z332 71),Z4603,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1221,(R (R Z5693 u100 100) u114 114),Z1221,Z1221⟩,⟨Z2183,(R Z7804 u44 44),Z2183,Z2183⟩,Z3585⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4998 u100 100),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1471,(R Z6330 u80 80),Z1471,Z1471⟩,Z2454,Z3861⟩,⟨⟨(R u65 Z840 65),Z5324,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z6977,Z1724,Z1724⟩,(R u127 (R u119 Z2856 119) 127),Z4211⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4439,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1088,(R Z5566 u114 114),Z1088,Z1088⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z7474 u80 80),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3418⟩,⟨⟨(R u71 Z366 71),(R Z4675 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),(R Z5854 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u76 Z2272 76),Z3632⟩,⟨⟨Z646,Z5123,Z646,Z646⟩,⟨(R u62 Z1516 62),Z6579,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u121 Z2544 121),Z4058⟩,⟨⟨Z907,(R (R Z5357 u100 100) u114 114),Z907,Z907⟩,⟨Z1788,(R Z7064 u44 44),Z1788,Z1788⟩,(R u57 Z2943 57),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4298,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R Z5425 u114 114),Z973,Z973⟩,⟨Z1902,Z7221,Z1902,Z1902⟩,(R u121 Z3059 121)⟩,⟨⟨Z289,(R (R Z4492 u100 100) u114 114),Z289,Z289⟩,⟨(R u7 Z1137 7),Z5628,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u100 100),Z7612,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3473⟩,⟨⟨(R Z462 u12 12),(R Z4925 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1344 28),Z6046,(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u126 Z2377 126),Z3738⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5218,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u28 Z1611 28),Z6833,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u52 Z2678 52),Z4123⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4346 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,Z5457,Z1008,Z1008⟩,⟨(R (R Z1950 u46 46) u54 54),Z7326,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3319⟩,⟨⟨(R u7 Z317 7),Z4559,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R Z5669 u100 100),Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z7712,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3533⟩,⟨⟨(R u76 Z523 76),(R Z4973 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u60 (R u28 Z1403 28) 60),Z6210,(R u60 (R u28 Z1403 28) 60),(R u60 (R u28 Z1403 28) 60)⟩,Z2428,Z3808⟩,⟨⟨(R u71 Z749 71),(R Z5298 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z6928 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u119 Z2761 119),Z4171⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4400 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z5522 u100 100),Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z7385,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3375⟩,⟨⟨(R u7 Z336 7),(R Z4627 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1225,(R Z5699 u100 100),Z1225,Z1225⟩,⟨Z2189,(R Z7827 u44 44),Z2189,Z2189⟩,Z3594⟩,⟨⟨Z609,Z5073,Z609,Z609⟩,⟨Z1487,Z6366,Z1487,Z1487⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3874⟩,⟨⟨(R u65 Z849 65),Z5342,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,(R Z6988 u44 44),Z1743,Z1743⟩,(R u127 (R u119 Z2862 119) 127),Z4220⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4446 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u54 54),(R Z5589 u100 100),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2036,Z7506,Z2036,Z2036⟩,Z3427⟩,⟨⟨(R u1 Z392 1),(R Z4682 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z5962,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2295,Z3674⟩,⟨⟨Z652,(R Z5135 u100 100),Z652,Z652⟩,⟨Z1553,Z6634,Z1553,Z1553⟩,(R Z2556 u114 114),Z4070⟩,⟨⟨(R Z914 u114 114),Z5366,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1817,Z7089,Z1817,Z1817⟩,(R u57 Z2947 57),(R Z4266 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4274,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R Z5384 u114 114),Z941,Z941⟩,⟨Z1825,Z7146,Z1825,Z1825⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4454,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5594 u100 100),Z1114,Z1114⟩,⟨Z2053,(R Z7518 u44 44),Z2053,Z2053⟩,Z3445⟩,⟨⟨(R u65 Z422 65),Z4699,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5998,Z1288,Z1288⟩,(R Z2319 u46 46),Z3691⟩,⟨⟨Z658,Z5195,Z658,Z658⟩,⟨Z1580,Z6719,Z1580,Z1580⟩,(R u52 Z2623 52),Z4092⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4316,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u28 Z979 28) 52),Z5436,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨Z1922,Z7266,Z1922,Z1922⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z295,(R Z4502 u100 100),Z295,Z295⟩,⟨(R u71 Z1161 71),(R Z5639 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z7639 u44 44),Z2083,Z2083⟩,Z3500⟩,⟨⟨(R u76 Z480 76),(R Z4946 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1367 u59 59),Z6079,(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R u126 Z2388 126),Z3758⟩,⟨⟨(R u7 Z713 7),(R Z5241 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1630 u64 64),Z6871,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u60 (R u52 Z2684 52) 60),Z4140⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4360,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5474,Z1023,Z1023⟩,⟨Z1966,Z7337,Z1966,Z1966⟩,Z3326⟩,⟨⟨(R u71 Z324 71),Z4571,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R (R Z5681 u100 100) u114 114),Z1210,Z1210⟩,⟨Z2145,(R Z7723 u44 44),Z2145,Z2145⟩,Z3548⟩,⟨⟨(R u76 Z576 76),Z4987,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1447,Z6270,Z1447,Z1447⟩,(R u127 Z2437 127),Z3831⟩,⟨⟨(R Z779 u12 12),Z5317,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),Z6953,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2812 126),Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R Z5529 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2012 71),(R Z7417 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3385⟩,⟨⟨(R u7 Z341 7),Z4640,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1231,(R Z5740 u114 114),Z1231,Z1231⟩,Z2224,Z3610⟩,⟨⟨Z624,Z5084,Z624,Z624⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6386 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2506 u80 80) u128 128),Z3879⟩,⟨⟨Z879,Z5347,Z879,Z879⟩,⟨(R (R Z1762 u100 100) u114 114),Z7022,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2878,(R Z4231 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4288,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,Z5400,Z958,Z958⟩,⟨(R u52 Z1834 52),Z7160,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2963 121)⟩,⟨⟨Z267,(R Z4476 u100 100),Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z5611 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,Z7552,Z2059,Z2059⟩,Z3455⟩,⟨⟨(R u65 Z431 65),Z4905,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1305,Z6010,Z1305,Z1305⟩,Z2334,Z3710⟩,⟨⟨(R Z676 u46 46),Z5201,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u127 Z1589 127),Z6767,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u60 (R u52 Z2668 52) 60),(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4324 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z984 28),Z5440,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1928,Z7280,Z1928,Z1928⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z302 7),Z4528,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R (R Z5657 u100 100) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z7668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3517⟩,⟨⟨Z491,Z4953,Z491,Z491⟩,⟨(R Z1390 u92 92),(R Z6110 u80 80),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u126 Z2394 126),Z3762⟩,⟨⟨(R u7 Z720 7),(R Z5249 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6895,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R (R Z2741 u54 54) u55 55),Z4152⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5494 u114 114),Z1046,Z1046⟩,⟨Z1972,(R Z7349 u44 44),Z1972,Z1972⟩,Z3352⟩,⟨⟨(R u71 Z329 71),Z4595,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,(R (R Z5687 u100 100) u114 114),Z1217,Z1217⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7782,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3570⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4994 u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1464,(R Z6318 u80 80),Z1464,Z1464⟩,(R u127 Z2444 127),Z3840⟩,⟨⟨(R u1 Z814 1),(R Z5321 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,Z6974,Z1717,Z1717⟩,(R u119 Z2852 119),Z4204⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4428,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1079,(R Z5553 u114 114),Z1079,Z1079⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z7457 u44 44) u80 80),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3413⟩,⟨⟨(R u71 Z361 71),Z4656,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5823 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2238,Z3619⟩,⟨⟨Z635,(R Z5109 u114 114),Z635,Z635⟩,⟨(R u62 Z1510 62),Z6470,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u57 Z2518 57),Z4052⟩,⟨⟨Z892,(R Z5353 u100 100),Z892,Z892⟩,⟨Z1771,Z7056,Z1771,Z1771⟩,(R u119 Z2914 119),Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4294,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5408,Z970,Z970⟩,⟨Z1885,(R Z7190 u80 80),Z1885,Z1885⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z284,(R (R Z4489 u100 100) u114 114),Z284,Z284⟩,⟨(R Z1128 u94 94),(R Z5619 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2072,Z7582,Z2072,Z2072⟩,Z3470⟩,⟨⟨Z458,Z4917,Z458,Z458⟩,⟨(R Z1339 u94 94),Z6038,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2345 u125 125),Z3733⟩,⟨⟨Z696,(R Z5210 u100 100),Z696,Z696⟩,⟨(R u127 Z1598 127),Z6800,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u60 (R u52 Z2674 52) 60),Z4108⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4340,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 (R u28 Z990 28) 52),(R (R Z5448 u100 100) u114 114),(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R Z1946 u46 46),(R (R Z7303 u44 44) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z310 7),Z4539,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5666 u100 100) u114 114),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u121 Z2115 121),Z7699,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3524⟩,⟨⟨(R Z518 u12 12),Z4962,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1396 28),(R Z6174 u80 80),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2403,Z3801⟩,⟨⟨(R u71 Z745 71),(R Z5254 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1669 1),Z6920,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u119 Z2749 119),(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4396,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1050,Z5511,Z1050,Z1050⟩,⟨Z1976,(R Z7379 u44 44),Z1976,Z1976⟩,Z3359⟩,⟨⟨(R u71 Z333 71),Z4607,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R Z5694 u100 100) u114 114),Z1222,Z1222⟩,⟨Z2185,(R Z7808 u44 44),Z2185,Z2185⟩,Z3586⟩,⟨⟨Z599,(R Z4999 u100 100),Z599,Z599⟩,⟨Z1472,(R (R Z6334 u44 44) u80 80),Z1472,Z1472⟩,Z2463,Z3866⟩,⟨⟨(R u65 Z843 65),(R Z5328 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R Z6978 u44 44),Z1726,Z1726⟩,(R u119 Z2858 119),Z4212⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4440,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1093,(R Z5572 u114 114),Z1093,Z1093⟩,⟨Z2030,(R (R Z7475 u44 44) u80 80),Z2030,Z2030⟩,Z3422⟩,⟨⟨(R u71 Z367 71),(R Z4676 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R Z5857 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u76 Z2275 76),Z3642⟩,⟨⟨Z647,(R Z5128 u100 100),Z647,Z647⟩,⟨(R u62 Z1518 62),Z6606,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u121 Z2547 121),Z4060⟩,⟨⟨Z911,(R Z5358 u100 100),Z911,Z911⟩,⟨(R Z1813 u100 100),(R Z7070 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2944 57),Z4260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4299,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z974 52),(R Z5431 u100 100),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1903,Z7232,Z1903,Z1903⟩,(R u121 Z3060 121)⟩,⟨⟨Z290,(R Z4495 u100 100),Z290,Z290⟩,⟨(R u7 Z1141 7),Z5629,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),Z7618,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3489⟩,⟨⟨(R Z464 u12 12),Z4937,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1346 28),Z6050,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2380 126),Z3739⟩,⟨⟨(R Z703 u94 94),(R Z5229 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1612 28),Z6850,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u52 Z2679 52),Z4124⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4348 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5458 u114 114),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1952,(R Z7328 u44 44),Z1952,Z1952⟩,Z3320⟩,⟨⟨(R u71 Z318 71),Z4560,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,(R (R Z5674 u100 100) u114 114),Z1200,Z1200⟩,⟨(R u121 Z2123 121),(R Z7714 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3534⟩,⟨⟨(R u76 Z525 76),(R Z4979 u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u60 (R u28 Z1407 28) 60),(R Z6234 u80 80),(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩,(R u127 Z2430 127),Z3809⟩,⟨⟨(R u71 Z751 71),(R Z5300 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z6934 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2770 u125 125),Z4172⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4403,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R Z5524 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1986 7),(R Z7388 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3376⟩,⟨⟨(R u7 Z337 7),(R Z4628 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1226,(R Z5702 u100 100),Z1226,Z1226⟩,⟨Z2207,(R Z7833 u44 44),Z2207,Z2207⟩,Z3596⟩,⟨⟨Z615,Z5075,Z615,Z615⟩,⟨Z1490,Z6370,Z1490,Z1490⟩,(R Z2501 u128 128),Z3875⟩,⟨⟨(R u65 Z854 65),Z5343,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,Z7003,Z1756,Z1756⟩,(R u127 (R u119 Z2865 119) 127),Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4447 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u54 54),(R Z5590 u100 100),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2038,Z7507,Z2038,Z2038⟩,Z3428⟩,⟨⟨(R u1 Z398 1),(R Z4683 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5966,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2310,Z3675⟩,⟨⟨Z653,(R Z5151 u114 114),Z653,Z653⟩,⟨Z1554,Z6654,Z1554,Z1554⟩,(R u52 Z2563 52),Z4072⟩,⟨⟨(R Z915 u114 114),(R Z5367 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1819,Z7101,Z1819,Z1819⟩,(R (R (R u57 Z2948 57) u58 58) u59 59),(R Z4267 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4276,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z942,Z5386,Z942,Z942⟩,⟨(R u52 Z1828 52),Z7152,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4455,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5595 u100 100),Z1115,Z1115⟩,⟨Z2054,Z7533,Z2054,Z2054⟩,Z3446⟩,⟨⟨(R u65 Z424 65),Z4700,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1291 28),Z6002,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2320 u46 46),Z3696⟩,⟨⟨Z663,(R Z5196 u100 100),Z663,Z663⟩,⟨(R u127 Z1583 127),Z6725,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u119 Z2652 119),Z4095⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z981 28),(R Z5437 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1923,Z7272,Z1923,Z1923⟩,(R u126 Z3204 126)⟩,⟨⟨Z296,(R Z4503 u100 100),Z296,Z296⟩,⟨(R u71 Z1163 71),(R Z5640 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z7654,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3501⟩,⟨⟨(R u76 Z482 76),Z4947,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1384,Z6082,Z1384,Z1384⟩,(R u126 Z2390 126),Z3759⟩,⟨⟨(R u7 Z714 7),Z5243,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6888,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R u60 (R u52 Z2686 52) 60),(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4371,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,Z5481,Z1025,Z1025⟩,⟨Z1968,Z7338,Z1968,Z1968⟩,Z3331⟩,⟨⟨(R u71 Z325 71),Z4572,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1212,(R Z5682 u100 100),Z1212,Z1212⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7727 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3550⟩,⟨⟨(R u76 Z581 76),(R Z4991 u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1450,Z6271,Z1450,Z1450⟩,(R u127 Z2439 127),Z3833⟩,⟨⟨(R Z780 u12 12),Z5318,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z6955 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2813 126),Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5536 u114 114),Z1076,Z1076⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7428 u80 80),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R Z4651 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z5774 u114 114),Z1232,Z1232⟩,Z2225,Z3611⟩,⟨⟨Z628,Z5085,Z628,Z628⟩,⟨(R u62 Z1504 62),Z6390,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2507,Z3881⟩,⟨⟨Z882,Z5348,Z882,Z882⟩,⟨(R Z1763 u114 114),(R Z7023 u44 44),(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z4232 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4290 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R Z5403 u114 114),Z964,Z964⟩,⟨(R u52 Z1837 52),Z7182,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z268,(R Z4484 u100 100),Z268,Z268⟩,⟨(R Z1124 u94 94),Z5612,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2064,(R Z7553 u44 44),Z2064,Z2064⟩,Z3456⟩,⟨⟨Z436,Z4906,Z436,Z436⟩,⟨(R Z1313 u58 58),(R Z6014 u44 44),(R Z1313 u58 58),(R Z1313 u58 58)⟩,Z2336,Z3712⟩,⟨⟨(R Z677 u46 46),(R Z5202 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u127 Z1592 127),Z6773,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u52 Z2669 52),Z4103⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4328,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5443 u100 100),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨Z1931,(R Z7295 u80 80),Z1931,Z1931⟩,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨(R u7 Z304 7),(R Z4531 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5658 u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u57 Z2100 57),Z7673,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3519⟩,⟨⟨Z493,(R Z4954 u100 100),Z493,Z493⟩,⟨(R Z1391 u92 92),Z6114,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2396,Z3763⟩,⟨⟨(R u7 Z722 7),(R Z5250 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6905,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R (R Z2743 u54 54) u55 55),Z4159⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4383,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5495 u114 114),Z1047,Z1047⟩,⟨Z1973,Z7364,Z1973,Z1973⟩,Z3353⟩,⟨⟨(R u71 Z330 71),(R Z4599 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1219,(R Z5688 u100 100),Z1219,Z1219⟩,⟨Z2173,(R Z7783 u44 44),Z2173,Z2173⟩,Z3575⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R (R Z4996 u100 100) u114 114),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1469,(R Z6326 u80 80),Z1469,Z1469⟩,(R u127 Z2446 127),Z3841⟩,⟨⟨(R u1 Z817 1),Z5322,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,Z6975,Z1720,Z1720⟩,(R u127 (R u119 Z2853 119) 127),(R Z4207 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4432,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1082,(R Z5560 u114 114),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z7462 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3415⟩,⟨⟨(R u71 Z363 71),Z4659,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5838 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2241,Z3620⟩,⟨⟨Z641,(R Z5115 u100 100),Z641,Z641⟩,⟨(R u62 Z1513 62),Z6471,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R u57 Z2521 57),Z4055⟩,⟨⟨Z901,(R Z5354 u100 100),Z901,Z901⟩,⟨Z1777,Z7059,Z1777,Z1777⟩,Z2920,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z5412,Z971,Z971⟩,⟨Z1898,(R Z7196 u80 80),Z1898,Z1898⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z287,(R (R Z4490 u100 100) u114 114),Z287,Z287⟩,⟨(R u7 Z1132 7),Z5622,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2076,Z7599,Z2076,Z2076⟩,Z3471⟩,⟨⟨Z459,Z4921,Z459,Z459⟩,⟨(R (R Z1340 u92 92) u94 94),Z6039,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2346 u125 125),Z3735⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5215,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1600,Z6812,Z1600,Z1600⟩,(R u60 (R u52 Z2675 52) 60),Z4111⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4342,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z997,(R Z5449 u100 100),Z997,Z997⟩,⟨(R (R Z1948 u46 46) u54 54),Z7308,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3317⟩,⟨⟨(R u7 Z315 7),Z4540,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5667 u100 100),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z7706,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3527⟩,⟨⟨(R u76 Z520 76),(R Z4967 u100 100),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u60 (R u28 Z1398 28) 60),Z6178,(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,Z2406,Z3805⟩,⟨⟨(R u71 Z746 71),(R Z5255 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1680,Z6923,Z1680,Z1680⟩,Z2755,(R Z4167 u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4398 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,Z5517,Z1051,Z1051⟩,⟨Z1977,Z7383,Z1977,Z1977⟩,Z3372⟩,⟨⟨Z334,Z4612,Z334,Z334⟩,⟨Z1223,(R (R Z5695 u100 100) u114 114),Z1223,Z1223⟩,⟨Z2186,Z7818,Z2186,Z2186⟩,Z3589⟩,⟨⟨Z602,(R Z5042 u114 114),Z602,Z602⟩,⟨Z1473,Z6350,Z1473,Z1473⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3868⟩,⟨⟨(R u65 Z845 65),(R Z5340 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z6979,Z1729,Z1729⟩,(R u127 (R u119 Z2859 119) 127),Z4215⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4443,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1098 u54 54),(R Z5587 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2032,(R Z7476 u80 80),Z2032,Z2032⟩,Z3424⟩,⟨⟨(R u71 Z370 71),(R Z4679 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),Z5954,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u76 Z2281 76),Z3651⟩,⟨⟨Z650,(R (R Z5132 u100 100) u114 114),Z650,Z650⟩,⟨(R u62 Z1519 62),Z6610,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u121 Z2548 121),Z4064⟩,⟨⟨(R Z912 u114 114),(R Z5359 u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1814 u100 100),(R Z7073 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2945 57),Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z975 28),Z5432,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1919,Z7242,Z1919,Z1919⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z292,(R Z4496 u100 100),Z292,Z292⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,(R Z7619 u44 44),Z2080,Z2080⟩,Z3491⟩,⟨⟨(R u76 Z469 76),Z4939,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1347 28),Z6054,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2382 126),Z3741⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5235 u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1614,Z6863,Z1614,Z1614⟩,(R u60 (R u52 Z2680 52) 60),Z4128⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4351,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1019 u116 116),Z5460,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1957,Z7332,Z1957,Z1957⟩,Z3321⟩,⟨⟨(R u71 Z320 71),Z4563,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5675 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2125 121),Z7718,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3545⟩,⟨⟨(R u76 Z529 76),Z4980,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u60 (R u28 Z1409 28) 60),Z6238,(R u60 (R u28 Z1409 28) 60),(R u60 (R u28 Z1409 28) 60)⟩,Z2431,Z3823⟩,⟨⟨Z772,Z5314,Z772,Z772⟩,⟨(R u65 Z1695 65),(R Z6937 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2800 126),Z4176⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4404,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R Z5525 u100 100),Z1072,Z1072⟩,⟨(R u7 Z1995 7),(R Z7392 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3378⟩,⟨⟨(R u7 Z338 7),Z4631,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1227,Z5714,Z1227,Z1227⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z7837 u44 44),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,Z3606⟩,⟨⟨Z620,(R Z5076 u100 100),Z620,Z620⟩,⟨(R (R Z1495 u94 94) u125 125),Z6374,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2503 u80 80) u128 128),Z3876⟩,⟨⟨(R u65 Z856 65),Z5344,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7010,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u127 (R u119 Z2866 119) 127),Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4448 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R Z5591 u100 100),Z1103,Z1103⟩,⟨Z2041,(R Z7508 u44 44),Z2041,Z2041⟩,Z3430⟩,⟨⟨(R u1 Z405 1),(R Z4684 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),(R Z5970 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2313,Z3677⟩,⟨⟨Z654,(R Z5178 u114 114),Z654,Z654⟩,⟨Z1574,Z6662,Z1574,Z1574⟩,(R u52 Z2576 52),(R Z4076 u100 100)⟩,⟨⟨(R Z916 u114 114),(R Z5376 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u52 Z1821 52),Z7112,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z2949 121),(R Z4268 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4284,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5391 u114 114),Z943,Z943⟩,⟨(R u52 Z1830 52),Z7158,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4456,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5602 u114 114),Z1118,Z1118⟩,⟨Z2055,Z7540,Z2055,Z2055⟩,Z3447⟩,⟨⟨(R u65 Z427 65),Z4711,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1300 28),Z6006,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2321,Z3707⟩,⟨⟨Z664,Z5197,Z664,Z664⟩,⟨(R u127 Z1586 127),Z6742,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u119 Z2658 119),Z4096⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4320,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,Z5438,Z982,Z982⟩,⟨Z1924,Z7278,Z1924,Z1924⟩,(R u126 Z3205 126)⟩,⟨⟨Z297,(R Z4504 u100 100),Z297,Z297⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5654 u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2089 57),Z7661,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3503⟩,⟨⟨Z483,Z4948,Z483,Z483⟩,⟨(R Z1388 u92 92),(R Z6087 u44 44),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u126 Z2391 126),Z3760⟩,⟨⟨(R u7 Z716 7),(R Z5247 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6889,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2719,(R Z4144 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4372,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z5490,Z1032,Z1032⟩,⟨Z1969,(R Z7339 u44 44),Z1969,Z1969⟩,Z3341⟩,⟨⟨(R u71 Z326 71),Z4575,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1213,(R Z5683 u100 100),Z1213,Z1213⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7770,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3566⟩,⟨⟨(R u76 Z587 76),(R Z4992 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1455,Z6275,Z1455,Z1455⟩,(R u127 Z2441 127),Z3837⟩,⟨⟨(R Z783 u12 12),Z5319,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1704 65),Z6965,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2818 126),Z4200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4423 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5545 u114 114),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z7438 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388⟩,⟨⟨(R u7 Z343 7),(R Z4652 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1233,(R Z5776 u114 114),Z1233,Z1233⟩,Z2233,Z3613⟩,⟨⟨Z629,Z5089,Z629,Z629⟩,⟨(R u62 Z1507 62),Z6426,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u57 Z2509 57),Z3910⟩,⟨⟨Z885,Z5349,Z885,Z885⟩,⟨(R (R Z1764 u100 100) u114 114),Z7024,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u119 Z2907 119),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4291 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,(R Z5404 u114 114),Z966,Z966⟩,⟨Z1871,(R Z7184 u44 44),Z1871,Z1871⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z269,(R Z4487 u100 100),Z269,Z269⟩,⟨(R Z1126 u94 94),Z5613,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2070,Z7554,Z2070,Z2070⟩,Z3458⟩,⟨⟨Z440,Z4908,Z440,Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z6018,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2342 u125 125),Z3713⟩,⟨⟨(R Z678 u46 46),Z5204,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u127 Z1594 127),(R Z6775 u44 44),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u60 (R u52 Z2671 52) 60),Z4104⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4330,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z986 52),(R Z5445 u100 100),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1937,(R Z7298 u80 80),Z1937,Z1937⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z305 7),(R Z4532 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5659 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z7674 u44 44),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3521⟩,⟨⟨(R Z514 u12 12),Z4956,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1392 u92 92),Z6138,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2401,Z3778⟩,⟨⟨(R u7 Z723 7),(R (R Z5252 u100 100) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z6911,Z1659,Z1659⟩,(R Z2744 u54 54),Z4160⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4392,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1048,(R Z5496 u114 114),Z1048,Z1048⟩,⟨Z1974,Z7371,Z1974,Z1974⟩,Z3355⟩,⟨⟨(R u71 Z331 71),(R Z4600 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1220,(R Z5690 u100 100),Z1220,Z1220⟩,⟨Z2177,Z7803,Z2177,Z2177⟩,Z3583⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4997 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1470,(R Z6327 u80 80),Z1470,Z1470⟩,Z2449,Z3854⟩,⟨⟨(R u1 Z823 1),Z5323,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,Z6976,Z1723,Z1723⟩,(R u119 Z2854 119),(R Z4208 u100 100)⟩⟩,⟨⟨⟨Z164,Z4436,Z164,Z164⟩,⟨Z1084,Z5562,Z1084,Z1084⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z7468 u80 80),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z3417⟩,⟨⟨(R u71 Z364 71),Z4660,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1248 57),(R Z5853 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2269,Z3627⟩,⟨⟨Z644,Z5120,Z644,Z644⟩,⟨(R u62 Z1515 62),Z6578,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z2522 57),Z4056⟩,⟨⟨Z904,(R Z5355 u100 100),Z904,Z904⟩,⟨Z1787,Z7062,Z1787,Z1787⟩,(R (R Z2930 u116 116) u128 128),Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4296,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z972 28),(R Z5419 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1899,Z7209,Z1899,Z1899⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z288,(R (R Z4491 u100 100) u114 114),Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5626 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u100 100),Z7606,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3472⟩,⟨⟨(R Z461 u12 12),Z4924,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,(R Z6042 u80 80),Z1341,Z1341⟩,(R Z2347 u125 125),Z3737⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5216 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1606,Z6823,Z1606,Z1606⟩,(R u60 (R u52 Z2677 52) 60),Z4112⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4344,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5451 u100 100),Z999,Z999⟩,⟨(R (R Z1949 u46 46) u54 54),Z7314,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3318⟩,⟨⟨(R u7 Z316 7),Z4543,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,(R Z5668 u100 100),Z1193,Z1193⟩,⟨(R u121 Z2119 121),(R Z7708 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3531⟩,⟨⟨(R u76 Z522 76),Z4968,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u60 (R u28 Z1401 28) 60),Z6202,(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩,(R Z2425 u63 63),Z3806⟩,⟨⟨(R u71 Z748 71),(R Z5262 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z6926,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u119 Z2757 119),(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4399 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R Z5521 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z7384 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3373⟩,⟨⟨(R u7 Z335 7),Z4623,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1224,(R Z5698 u100 100),Z1224,Z1224⟩,⟨Z2187,(R Z7819 u44 44),Z2187,Z2187⟩,Z3593⟩,⟨⟨Z605,(R Z5044 u114 114),Z605,Z605⟩,⟨Z1484,Z6354,Z1484,Z1484⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3873⟩,⟨⟨(R u65 Z847 65),Z5341,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1735,Z6986,Z1735,Z1735⟩,(R u127 (R u119 Z2860 119) 127),Z4216⟩⟩,⟨⟨⟨Z194,Z4444,Z194,Z194⟩,⟨(R Z1100 u54 54),(R Z5588 u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2033,Z7495,Z2033,Z2033⟩,Z3425⟩,⟨⟨(R u1 Z389 1),(R Z4680 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z5958,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2289 u100 100) u124 124),Z3671⟩,⟨⟨Z651,(R Z5133 u100 100),Z651,Z651⟩,⟨(R u62 Z1520 62),(R Z6614 u44 44),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2551 121),Z4068⟩,⟨⟨(R Z913 u114 114),(R Z5360 u100 100),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1816 u100 100),(R Z7076 u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z2946 57),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4303,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z5433,Z976,Z976⟩,⟨Z1920,(R Z7244 u44 44),Z1920,Z1920⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z293,(R Z4499 u100 100),Z293,Z293⟩,⟨(R u7 Z1146 7),Z5635,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),Z7620,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3495⟩,⟨⟨(R u76 Z478 76),(R Z4940 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1349 28),Z6070,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2384 126),Z3750⟩,⟨⟨(R u7 Z707 7),Z5236,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1620,Z6869,Z1620,Z1620⟩,(R u60 (R u52 Z2681 52) 60),Z4132⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4352,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5469,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1963,Z7335,Z1963,Z1963⟩,Z3322⟩,⟨⟨(R u71 Z321 71),(R Z4567 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1207,(R Z5676 u100 100),Z1207,Z1207⟩,⟨(R u121 Z2126 121),(R Z7719 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3546⟩,⟨⟨Z545,Z4981,Z545,Z545⟩,⟨(R u60 (R u28 Z1412 28) 60),Z6247,(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩,(R u127 Z2433 127),Z3827⟩,⟨⟨Z773,(R Z5315 u100 100),Z773,Z773⟩,⟨(R u65 Z1698 65),(R Z6940 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2806 126),Z4180⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4407,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,(R (R Z5526 u100 100) u114 114),Z1073,Z1073⟩,⟨(R u71 Z2007 71),(R Z7399 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3382⟩,⟨⟨(R u7 Z339 7),Z4635,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1228,Z5717,Z1228,Z1228⟩,⟨Z2220,(R Z7843 u44 44),Z2220,Z2220⟩,Z3608⟩,⟨⟨Z621,Z5081,Z621,Z621⟩,⟨(R (R Z1496 u94 94) u125 125),Z6378,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2504 u80 80) u128 128),Z3877⟩,⟨⟨Z864,Z5345,Z864,Z864⟩,⟨(R Z1760 u100 100),(R Z7012 u44 44),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u127 (R u119 Z2868 119) 127),Z4227⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4451,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5592 u100 100) u114 114),Z1105,Z1105⟩,⟨Z2042,Z7509,Z2042,Z2042⟩,Z3441⟩,⟨⟨(R u65 Z415 65),Z4695,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5974,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2316 u46 46),Z3679⟩,⟨⟨Z655,(R Z5180 u114 114),Z655,Z655⟩,⟨(R Z1577 u63 63),(R Z6674 u44 44),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2585 u54 54) u58 58),Z4080⟩,⟨⟨Z938,Z5378,Z938,Z938⟩,⟨Z1822,Z7122,Z1822,Z1822⟩,(R u121 Z2952 121),Z4271⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22291 ok22291)
