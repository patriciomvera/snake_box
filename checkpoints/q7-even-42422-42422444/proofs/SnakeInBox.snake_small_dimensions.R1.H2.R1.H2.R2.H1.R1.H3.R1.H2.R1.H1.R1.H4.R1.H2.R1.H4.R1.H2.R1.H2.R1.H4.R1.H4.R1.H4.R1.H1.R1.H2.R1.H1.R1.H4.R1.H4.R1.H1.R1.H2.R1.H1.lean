import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s27184 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8264916056523206393896) (lf 286725) (lf 286725)) (node (lf 129205167038635) (lf 8412724206189379584058) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610110881991) (lf 8191327260602071187536) (lf 122610110881991) (lf 122610110881991)) (lf 3514795)) (node (node (lf 1220755) (lf 1053934679835361320) (lf 1220755) (lf 1220755)) (node (lf 6863008549520194945170) (lf 8634103163766457532500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 123710025162911) (lf 3490145)) (node (node (lf 120409073868947) (lf 1035922480349102124) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 8191237149027105013768) (lf 1613893) (lf 1613893)) (lf 9076843046387410583718) (lf 8633832914803465977880)) (node (node (lf 88255274378863047984037892) (lf 8855446060660679245876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448523) (lf 8781541979780278698016) (lf 14027448523) (lf 14027448523)) (lf 132507192058031) (lf 6346436651858344083484))) (node (node (node (lf 79791760605864921497911300) (lf 8633886966795087544360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119165653132) (lf 1026937269984591944) (lf 95119165653132) (lf 95119165653132)) (lf 53332287348761) (lf 3195173)) (node (node (lf 117108257235091) (lf 7527091331768779194412) (lf 117108257235091) (lf 117108257235091)) (node (lf 450613) (lf 8486529212276024311894) (lf 450613) (lf 450613)) (lf 15101321433) (lf 3309935)) (node (node (lf 86322065875085) (lf 7822257255745224917044) (lf 86322065875085) (lf 86322065875085)) (node (lf 14362984647) (lf 6493974566855176880140) (lf 14362984647) (lf 14362984647)) (lf 66527500738633) (lf 8486313005409049673752)) (node (node (lf 1368103) (lf 8633913996089433210934) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 8781623046772594769956) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074417) (lf 8264952078723155656732))) (node (node (node (lf 112711552868493) (lf 8633913988392851816488) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 1080990361923141704) (lf 16040452263) (lf 16040452263)) (lf 123709622509721) (lf 3350935)) (node (node (lf 12282224793) (lf 954857684640268332) (lf 12282224793) (lf 12282224793)) (node (lf 1531963) (lf 8486529217773582450784) (lf 1531963) (lf 1531963)) (lf 1053968771944571042) (lf 3539321)) (node (node (lf 14966841503) (lf 7822338320538517733428) (lf 14966841503) (lf 14966841503)) (node (lf 57730333810761) (lf 7969714097152671875092) (lf 57730333810761) (lf 57730333810761)) (lf 1925227) (lf 954846689523990552)) (node (node (lf 26940786663461) (lf 8412670160794827784246) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 8191327243009885143088) (lf 6107603027) (lf 6107603027)) (lf 2023603) (lf 963856087936204828))) (node (node (node (lf 1140957193) (lf 8412670153098246389800) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 1035940072535146572) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122060489244874) (lf 3539285)) (node (node (lf 14563877001) (lf 8265096202707324796972) (lf 14563877001) (lf 14563877001)) (node (lf 516151) (lf 8191075019440519381000) (lf 516151) (lf 516151)) (lf 127558718357668) (lf 1053941275965161483)) (node (node (lf 1008894837821472912) (lf 8043744285419708792884) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128657491869899) (lf 8191327230915257237530) (lf 128657491869899) (lf 128657491869899)) (lf 925797) (lf 8043744270026546003992)) (node (node (lf 97318121808009) (lf 1053942376416755766) (lf 97318121808009) (lf 97318121808009)) (node (lf 119311307530389) (lf 8191246189211708604484) (lf 119311307530389) (lf 119311307530389)) (lf 16577781943) (lf 8412724189696705167388)))) (node (node (node (node (lf 1327250) (lf 8855211866882985787432) (lf 1327250) (lf 1327250)) (node (lf 837765199746654370) (lf 8855464078357723643962) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14430134471) (lf 8781695132953935151192) (lf 14430134471) (lf 14430134471)) (lf 3178765)) (node (node (lf 1269907) (lf 7527082324569524437036) (lf 1269907) (lf 1269907)) (node (lf 3557072917) (lf 8855473099850629562452) (lf 3557072917) (lf 3557072917)) (lf 1008928926708973726) (lf 3457381)) (node (node (lf 981886983818403986) (lf 6863008549512073887796) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042054213) (lf 8560181037701221892104) (lf 55531042054213) (lf 55531042054213)) (lf 62129454243941) (lf 8043555118842196099096)) (node (node (lf 99517413499043) (lf 8855464075059188760628) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893198023) (lf 8560262115688654241824) (lf 13893198023) (lf 13893198023)) (lf 1080995317913796782) (lf 8855193845887406506012))) (node (node (node (lf 11275468937) (lf 819747495990444072) (lf 11275468937) (lf 11275468937)) (node (lf 3154468903) (lf 1026938369496236104) (lf 3154468903) (lf 3154468903)) (lf 53332287332425) (lf 3195179)) (node (node (lf 99516339658901) (lf 8486322023603420708908) (lf 99516339658901) (lf 99516339658901)) (node (lf 991287) (lf 1035945570093285462) (lf 991287) (lf 991287)) (lf 15101272225) (lf 3391859)) (node (node (lf 87971467575436) (lf 8633913994989921583156) (lf 87971467575436) (lf 87971467575436)) (node (lf 48933166964805) (lf 7969849200743446724620) (lf 48933166964805) (lf 48933166964805)) (lf 66528037642281) (lf 819738699897421848)) (node (node (lf 127004935774371) (lf 963870381587365942) (lf 127004935774371) (lf 127004935774371)) (node (lf 123709085573325) (lf 8191327237512327004198) (lf 123709085573325) (lf 123709085573325)) (lf 16175145137) (lf 8855247889082935050268))) (node (node (node (lf 112161729937549) (lf 1026913080728682536) (lf 112161729937549) (lf 112161729937549)) (node (lf 7583703085) (lf 131949449314376) (lf 7583703085) (lf 7583703085)) (lf 119311374647448) (lf 3162439)) (node (node (lf 14429905043) (lf 1026915279751938092) (lf 14429905043) (lf 14429905043)) (node (lf 1414164371814563866) (lf 1053965466160939104) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 7047258181) (lf 3359103)) (node (node (lf 6509830173) (lf 8486421107193269551156) (lf 6509830173) (lf 6509830173)) (node (lf 99135754527527676485877828) (lf 8191093040436098662420) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13355938164155175485482) (lf 1035911484024619032)) (node (node (lf 26940786663433) (lf 8412697182392592056374) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295916691) (lf 7305793463174249873470) (lf 14295916691) (lf 14295916691)) (lf 135255098540210) (lf 1053928081825792028))) (node (node (node (lf 5436219409) (lf 8412679160297501147176) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 8265105231896812109908) (lf 3959857203) (lf 3959857203)) (lf 1826911) (lf 3490135)) (node (node (lf 119307817394313) (lf 8043744281021662281772) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911309487) (lf 6494001586253917896712) (lf 105015911309487) (lf 105015911309487)) (lf 61029808136231) (lf 8043483061248158040088)) (node (node (lf 2886000675) (lf 8634040095779488186420) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 7231916398394055458848) (lf 114912724082885) (lf 114912724082885)) (lf 827437) (lf 8265123213309972791320)) (node (node (lf 792726454291169416) (lf 7896125300132025040954) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118761551708308) (lf 8560262135479863541828) (lf 118761551708308) (lf 118761551708308)) (lf 8121032793) (lf 1026906485001322524)))) (node (node (node (node (lf 4630585349) (lf 810740296735686696) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422562) (lf 1053944575440011322) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9076798002144061571270) (lf 3211535)) (node (node (lf 14161240211) (lf 8264952087519248678956) (lf 14161240211) (lf 14161240211)) (node (lf 99517749035156) (lf 1080980466855444564) (lf 99517749035156) (lf 99517749035156)) (lf 1843297) (lf 3457383)) (node (node (lf 18143888236557) (lf 7896026217641687826484) (lf 18143888236557) (lf 18143888236557)) (node (lf 14228750533) (lf 8191327221019652587528) (lf 14228750533) (lf 14228750533)) (lf 62129454243913) (lf 6862999526919656341528)) (node (node (lf 125905692598437) (lf 1035926878395613236) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040714439) (lf 7969786163542802956324) (lf 16040714439) (lf 16040714439)) (lf 1974385) (lf 7895981168451274506268))) (node (node (node (lf 614411) (lf 8043600163634562908200) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1053962166686400584) (lf 11879702699) (lf 11879702699)) (lf 48933972287513) (lf 3424565)) (node (node (lf 810733705035423890) (lf 837764093523214380) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 434201) (lf 8412724223781565628506) (lf 434201) (lf 434201)) (lf 6913040483) (lf 3539315)) (node (node (lf 1319071) (lf 954862082686779444) (lf 1319071) (lf 1319071)) (node (lf 44535120453641) (lf 8781623033578455236620) (lf 44535120453641) (lf 44535120453641)) (lf 132506789404901) (lf 8264961083723387158552)) (node (node (lf 100617059360931) (lf 1035927976699035702) (lf 100617059360931) (lf 100617059360931)) (node (lf 132505178579089) (lf 7969849217236121141290) (lf 132505178579089) (lf 132505178579089)) (lf 974931) (lf 8264961085922410414108))) (node (node (node (lf 1302673) (lf 7822338313941447966760) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 8043744298613848326220) (lf 132503030849709) (lf 132503030849709)) (lf 1558297154224275530) (lf 3195211)) (node (node (lf 117659959279768) (lf 94566053642284) (lf 117659959279768) (lf 117659959279768)) (node (lf 104466155454634) (lf 8855491123045232099428) (lf 104466155454634) (lf 104466155454634)) (lf 128108474425541) (lf 3473791)) (node (node (lf 123705863954589) (lf 7896161325630509187124) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291179273090748661770) (lf 8781587009179482718228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857656139978) (lf 8633995044390051610648)) (node (node (lf 3288670245) (lf 1008906380142968886) (lf 3288670245) (lf 3288670245)) (node (lf 981902380739747986) (lf 8781541996272953114686) (lf 981902380739747986) (lf 981902380739747986)) (lf 8121147479) (lf 8412670146501176623132))) (node (node (node (lf 14026940557) (lf 8412724196293774934056) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 963886876543598676) (lf 12550840499) (lf 12550840499)) (lf 6510338127) (lf 3473755)) (node (node (lf 87421711769747) (lf 8634058105779951190060) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844126878) (lf 8560081958509419560968) (lf 105015844126878) (lf 105015844126878)) (lf 131407277777123) (lf 6641584554839210524696)) (node (node (lf 15235063971) (lf 8412697181293080428596) (lf 15235063971) (lf 15235063971)) (node (lf 114362968260804) (lf 7305766425083811184672) (lf 114362968260804) (lf 114362968260804)) (lf 7584211051) (lf 1008889887468552216)) (node (node (lf 1044931881915941000) (lf 8634031091878768312378) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1761367) (lf 8560226107782356140102) (lf 1761367) (lf 1761367)) (lf 210014640652350) (lf 6641602578033813061672)))) (node (node (node (node (lf 581639) (lf 8043591156435308150824) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 112158239719496) (lf 95119232770189) (lf 95119232770189)) (lf 66526426882133) (lf 3440925)) (node (node (lf 46732801155093) (lf 8855247897879028072492) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388647) (lf 981902374564741206) (lf 12282388647) (lf 12282388647)) (lf 53332287299617) (lf 3391851)) (node (node (lf 1279039888305635340) (lf 8486322028001467220020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1630279) (lf 7010429357724455305228) (lf 1630279) (lf 1630279)) (lf 57731273269289) (lf 7896017195049270280216)) (node (node (lf 1026915284316102818) (lf 837769591081353270) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 62127843434569) (lf 8781541981979301953572) (lf 62127843434569) (lf 62127843434569)) (lf 7584161873) (lf 810733699665920028))) (node (node (node (lf 81000833945388945089052676) (lf 8633895973994342301736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1035953265466703944) (lf 11745452199) (lf 11745452199)) (lf 66526963769369) (lf 3440955)) (node (node (lf 954862087519273109) (lf 8486340038001930223660) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 335897) (lf 8855464095949909688410) (lf 335897) (lf 335897)) (lf 15369789603) (lf 3424633)) (node (node (lf 12819095707) (lf 1035926877187407924) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 6272613642368306118676) (lf 48933703852101) (lf 48933703852101)) (lf 131957033582820) (lf 819738703118647320)) (node (node (lf 1035927981128999074) (lf 8265060179407863906358) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1080987069898670224) (lf 8560145030894435418160) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 679987) (lf 8412553052910864777244))) (node (node (node (lf 1695903) (lf 8855355982071061905448) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 8634058123372137234508) (lf 132503030833297) (lf 132503030833297)) (lf 122610245066955) (lf 3391829)) (node (node (lf 10268876937) (lf 8633995055385167888428) (lf 10268876937) (lf 10268876937)) (node (lf 855786745484361882) (lf 1080990362460094566) (lf 855786745484361882) (lf 855786745484361882)) (lf 127558718603460) (lf 819754091852234759)) (node (node (lf 123705863905425) (lf 8486457135990288580660) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314800843) (lf 6493974574551758274586) (lf 129207314800843) (lf 129207314800843)) (lf 925803) (lf 8265096191712208519192)) (node (node (lf 7046766601) (lf 1026920778652483638) (lf 7046766601) (lf 7046766601)) (node (lf 1531272257522515988) (lf 8560262132181328658494) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 974903) (lf 8855401011470265925660))) (node (node (node (lf 11879587985) (lf 8855464068462118993960) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8412724220483030745172) (lf 12282388643) (lf 12282388643)) (lf 123710025195735) (lf 3342687)) (node (node (lf 120407060603027) (lf 1008900882584829996) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228259873) (lf 8560145008904202862600) (lf 4228259873) (lf 4228259873)) (lf 135805726941351) (lf 7895963151853741735960)) (node (node (lf 12013887651) (lf 981883682867068980) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 7969876233336327274528) (lf 5436465223) (lf 5436465223)) (lf 132507192090855) (lf 8855473066865280729112)) (node (node (lf 102816082665643) (lf 8634040099078023069754) (lf 102816082665643) (lf 102816082665643)) (node (lf 12618104422856315822150) (lf 8560289158177139441734) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 1966304) (lf 7527046293573482151976))))) (node (node (node (node (node (lf 548869) (lf 8412490009113151242280) (lf 548869) (lf 548869)) (node (lf 102816082649251) (lf 1008908579166224442) (lf 102816082649251) (lf 102816082649251)) (node (lf 135804653084887) (lf 8560262142076933308496) (lf 135804653084887) (lf 135804653084887)) (lf 3178761)) (node (node (lf 10403094675) (lf 1080956277599633448) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8855464092651374805076) (lf 1482805) (lf 1482805)) (lf 122610245099727) (lf 3514795)) (node (node (lf 837756402579759250) (lf 8855491092258906521644) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 46734143692867) (lf 7674737322161552801800) (lf 46734143692867) (lf 46734143692867)) (lf 9076870068535266164902) (lf 756688308335345688)) (node (node (lf 95119098552483) (lf 1008905280631341108) (lf 95119098552483) (lf 95119098552483)) (node (lf 14027448519) (lf 7969930276531855818784) (lf 14027448519) (lf 14027448519)) (lf 131407411994831) (lf 6641584557038233780252))) (node (node (node (lf 92919001391241) (lf 8855247895680004816936) (lf 92919001391241) (lf 92919001391241)) (node (lf 96768634421388) (lf 1053958868151468104) (lf 96768634421388) (lf 96768634421388)) (lf 66526426882121) (lf 3162407)) (node (node (lf 99516339626131) (lf 8043600165833586163756) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 8855464093750886432854) (lf 8120623157) (lf 8120623157)) (lf 123710025179297) (lf 3457393)) (node (node (lf 88521223348365) (lf 8264979113515059462196) (lf 88521223348365) (lf 88521223348365)) (node (lf 15436726471) (lf 7010483400919983849484) (lf 15436726471) (lf 15436726471)) (lf 66527500738601) (lf 8633886957998994522136)) (node (node (lf 88858040197222780681601030) (lf 837769594302578742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750363153) (lf 8560081975002093977638) (lf 53331750363153) (lf 53331750363153)) (lf 16175194321) (lf 8412526031313100505116))) (node (node (node (lf 112711552966797) (lf 837761897721184296) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 126451891093576) (lf 16040583343) (lf 16040583343)) (lf 123709622493337) (lf 3522881)) (node (node (lf 14429708441) (lf 963864884029227052) (lf 14429708441) (lf 14429708441)) (node (lf 34638576115739) (lf 8634103170363527299168) (lf 34638576115739) (lf 34638576115739)) (lf 1876069) (lf 3187075)) (node (node (lf 1318945) (lf 7896125296833490157620) (lf 1318945) (lf 1318945)) (node (lf 48933703852041) (lf 8191075026037589147668) (lf 48933703852041) (lf 48933703852041)) (lf 7449960547) (lf 963853888912949272)) (node (node (lf 2751782949) (lf 8634031089679745056822) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 8560262124484747264048) (lf 6107619411) (lf 6107619411)) (lf 1859795) (lf 981870486714122268))) (node (node (node (lf 5435957261) (lf 8634031081983163662376) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026295952) (lf 8855491109851092566092) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122060489244826) (lf 3359063)) (node (node (lf 88520954912905) (lf 8486457131592242069548) (lf 88520954912905) (lf 88520954912905)) (node (lf 516143) (lf 6125057697579801018376) (lf 516143) (lf 516143)) (lf 61029942616135) (lf 6641530511643681980440)) (node (node (lf 1008894837687255184) (lf 8265105214304626065460) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1679437) (lf 7969732118148251156512) (lf 1679437) (lf 1679437)) (lf 925773) (lf 8265105198911463276568)) (node (node (lf 128104984289445) (lf 1080963974181027894) (lf 128104984289445) (lf 128104984289445)) (node (lf 117112149942421) (lf 7969930296323065118788) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871) (lf 1008892086491807772)))) (node (node (node (node (lf 872488965) (lf 774711502937882664) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438178) (lf 1026922977675739194) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14967038151) (lf 8781695136252470034526) (lf 14967038151) (lf 14967038151)) (lf 3244301)) (node (node (lf 1466515) (lf 7822230229749414133804) (lf 1466515) (lf 1466515)) (node (lf 1387137825643986964) (lf 1035944470581657684) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1008928926708908190) (lf 3506533)) (node (node (lf 981886983952621714) (lf 819754093060210740) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 55531042086981) (lf 7969930263337716285448) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 8412490000317058220056)) (node (node (lf 125905692565667) (lf 1026919679140855860) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 8560289137286418513952) (lf 14966972619) (lf 14966972619)) (lf 1080995317913600174) (lf 756690507358601244))) (node (node (node (lf 11275534473) (lf 7527091329569755938856) (lf 11275534473) (lf 11275534473)) (node (lf 7449468971) (lf 1053959967663112264) (lf 7449468971) (lf 7449468971)) (lf 66526963769429) (lf 3309867)) (node (node (lf 117108525703317) (lf 8633895976193365557292) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120623145) (lf 8855491115348650704982) (lf 8120623145) (lf 8120623145)) (lf 15101206689) (lf 3424627)) (node (node (lf 86321998758028) (lf 8855274923874838855732) (lf 86321998758028) (lf 86321998758028)) (node (lf 40136939708425) (lf 7969885229540465754124) (lf 40136939708425) (lf 40136939708425)) (lf 62129453998121) (lf 7527091320773662916632)) (node (node (lf 100617059377319) (lf 981884780365283382) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178595533) (lf 8560262118987189125158) (lf 132505178595533) (lf 132505178595533)) (lf 16174948529) (lf 810733702887145500))) (node (node (node (lf 112161730035853) (lf 1035920280117641256) (lf 112161730035853) (lf 112161730035853)) (node (lf 7583703081) (lf 7896161338824648720460) (lf 7583703081) (lf 7583703081)) (lf 123159866687640) (lf 3293511)) (node (node (lf 14429905055) (lf 1035922479140896812) (lf 14429905055) (lf 14429905055)) (node (lf 1414162721943142426) (lf 1080987063925211232) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 7047258149) (lf 3383707)) (node (node (lf 6509830169) (lf 8633995059783214399540) (lf 6509830169) (lf 6509830169)) (node (lf 99135754527523827993837576) (lf 8191246162823429537812) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 131407411962059) (lf 1053925882802536472)) (node (node (lf 2751782921) (lf 8634058111277509328950) (lf 2751782921) (lf 2751782921)) (node (lf 14698602707) (lf 7969876249829001691198) (lf 14698602707) (lf 14698602707)) (lf 2023543) (lf 85769960620060))) (node (node (node (lf 9731940489) (lf 963862687287787560) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 8412679184486756958292) (lf 3959873587) (lf 3959873587)) (lf 53332690034775) (lf 3359067)) (node (node (lf 972865490711117960) (lf 8412679162496524402732) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911309471) (lf 8560036922513145774088) (lf 105015911309471) (lf 105015911309471)) (lf 108203214782563847118798918) (lf 8412417942723020161048)) (node (node (lf 11208532131) (lf 8855401024664405458996) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 7305703374689027883040) (lf 114912724082829) (lf 114912724082829)) (lf 630829) (lf 981868289704280088)) (node (node (lf 1044931881915957412) (lf 918836586618650682) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 972894631594852500) (lf 8781623064364780814404) (lf 972894631594852500) (lf 972894631594852500)) (lf 1693419988264484952) (lf 8855473069064303984668)))) (node (node (node (node (lf 1409392645) (lf 7527082322370501181480) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1080966173204283450) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3326223)) (node (node (lf 1220629) (lf 8412526040109193527340) (lf 1220629) (lf 1220629)) (node (lf 12148048020) (lf 8412697199984778100822) (lf 12148048020) (lf 12148048020)) (lf 53332690018385) (lf 3178857)) (node (node (lf 15944730714125) (lf 8043600170231632674868) (lf 15944730714125) (lf 15944730714125)) (node (lf 15302492357) (lf 8560262102494514708488) (lf 15302492357) (lf 15302492357)) (lf 62129454243881) (lf 810731500642664472)) (node (node (lf 125906229469349) (lf 8855491096656953032756) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040845519) (lf 8191147092427720228900) (lf 16040845519) (lf 16040845519)) (lf 7584211049) (lf 8043555121041219354652))) (node (node (node (lf 1155085) (lf 8264961092519480180776) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 119854821228616) (lf 11879702695) (lf 11879702695)) (lf 66526426865689) (lf 3522869)) (node (node (lf 954848893111279762) (lf 7527109346167288709164) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 991285) (lf 8486511200076538052698) (lf 991285) (lf 991285)) (lf 7181492323) (lf 3252619)) (node (node (lf 12819112095) (lf 963869282075738164) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745223) (lf 8560289126291302236172) (lf 57730333745223) (lf 57730333745223)) (lf 128108608659625) (lf 8412535036313332006936)) (node (node (lf 127005875298467) (lf 1053942375476953142) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069898670284) (lf 8560289142783976652842) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 974899) (lf 8633895967397272535068))) (node (node (node (lf 1433745) (lf 7896125290236420390952) (lf 1433745) (lf 1433745)) (node (lf 132503030849705) (lf 8486466156383682871372) (lf 132503030849705) (lf 132503030849705)) (lf 1558297154224275482) (lf 3293515)) (node (node (lf 117659959279762) (lf 7822338316140471222316) (lf 117659959279762) (lf 117659959279762)) (node (lf 104466155454618) (lf 1053967665184194660) (lf 104466155454618) (lf 104466155454618)) (lf 128108474425509) (lf 3506559)) (node (node (lf 88521223381137) (lf 8043735278220454035508) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410416455883) (lf 8191327227616722354196) (lf 120410416455883) (lf 120410416455883)) (lf 130857656139946) (lf 918817894920978456)) (node (node (lf 2751766537) (lf 8486529194683838267446) (lf 2751766537) (lf 2751766537)) (node (lf 46734814781461) (lf 7969903271426765963326) (lf 46734814781461) (lf 46734814781461)) (lf 8121147447) (lf 8634031075386093895708))) (node (node (node (lf 10805715081) (lf 8634085125178692206632) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 8412697198885266473044) (lf 12148170915) (lf 12148170915)) (lf 6510338079) (lf 3490139)) (node (node (lf 102815008792731) (lf 981879284820557868) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 7231979435594699227144) (lf 105015575691422) (lf 105015575691422)) (lf 135805726957799) (lf 6715371531134182948888)) (node (node (lf 11476983971) (lf 8486484157588052852788) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260748) (lf 7969849211738563002400) (lf 114362968260748) (lf 114362968260748)) (lf 7584211047) (lf 8486529178191163850776)) (node (node (lf 1400875) (lf 8855392020763685584954) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 8191327255104513048646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640521278) (lf 6715389554328785485864)))) (node (node (node (node (lf 40134926082057) (lf 8264952085320225423400) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 963886874261880904) (lf 97318390243469) (lf 97318390243469)) (lf 48934106603545) (lf 3473693)) (node (node (lf 46732801187861) (lf 810742498980167724) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292327) (lf 8412724221582542372950) (lf 12819292327) (lf 12819292327)) (lf 1585320401457315920) (lf 3441003)) (node (node (lf 1279038238836817932) (lf 8633895980591412068404) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 47833655337027) (lf 7969660049559096819724) (lf 47833655337027) (lf 47833655337027)) (lf 66528037642341) (lf 8043591147639215128600)) (node (node (lf 1026919682362613922) (lf 8043618185729653817398) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 53331750395977) (lf 8191291207615796346916) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488242360368) (lf 7527082315773431414812))) (node (node (node (lf 81000834017446539126980612) (lf 8855256902879259574312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 1053967664244621384) (lf 12819226795) (lf 12819226795)) (lf 66526426767385) (lf 3473723)) (node (node (lf 10671562899) (lf 8633913990591875072044) (lf 10671562899) (lf 10671562899)) (node (lf 991273) (lf 1026940569861783642) (lf 991273) (lf 991273)) (lf 15772475619) (lf 3449251)) (node (node (lf 14966579355) (lf 1053941275965325364) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 6493974571253223391252) (lf 57729796874309) (lf 57729796874309)) (lf 128108541542568) (lf 8412553050711841521688)) (node (node (lf 1035927981531660455) (lf 8855355989767643299894) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1080987069898653840) (lf 7969876242132420296752) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1666396739890462770) (lf 8855274910680699322396))) (node (node (node (lf 1695919) (lf 918826691014000680) (lf 1695919) (lf 1695919)) (node (lf 132503030800529) (lf 8634085144969901506636) (lf 132503030800529) (lf 132503030800529)) (lf 122610245066907) (lf 3424597)) (node (node (lf 14563877013) (lf 8855355984270085161004) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 1080992561483350122) (lf 1564735) (lf 1564735)) (lf 127558718603428) (lf 819754091852234763)) (node (node (lf 725166411895472272) (lf 8634031088580233429044) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 119860593524939) (lf 7010483408616565243930) (lf 119860593524939) (lf 119860593524939)) (lf 876645) (lf 8412670144302153367576)) (node (node (lf 97318121824421) (lf 8634112154473037873206) (lf 97318121824421) (lf 97318121824421)) (node (lf 1531270608053633044) (lf 8781695118660283990078) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 7986798679) (lf 963856090218020892))) (node (node (node (lf 14027071633) (lf 1026913082071089192) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 8634085149367948017748) (lf 12282388627) (lf 12282388627)) (lf 123710025195727) (lf 3375457)) (node (node (lf 120409073885339) (lf 8634103141776224976940) (lf 120409073885339) (lf 120409073885339)) (node (lf 401441) (lf 7305793433487435923464) (lf 401441) (lf 401441)) (lf 9076870068535266394310) (lf 8264898033328603856920)) (node (node (lf 15235113123) (lf 8412724202890844700724) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 8191237162221244547104) (lf 6376005711) (lf 6376005711)) (lf 132507192090831) (lf 1035911485232824344)) (node (node (lf 129204361732267) (lf 8855401027962940342330) (lf 129204361732267) (lf 129204361732267)) (node (lf 122610110882003) (lf 8781650087062056714310) (lf 122610110882003) (lf 122610110882003)) (lf 3187075) (lf 7822194198753371848744))))) (node (node (node (node (node (lf 548899) (lf 8486276985408123666472) (lf 548899) (lf 548899)) (node (lf 129205167055019) (lf 8486529196882861523002) (lf 129205167055019) (lf 129205167055019)) (node (lf 16577667287) (lf 8560289168072744091736) (lf 16577667287) (lf 16577667287)) (lf 3211529)) (node (node (lf 12013707411) (lf 6715425585324827770924) (lf 12013707411) (lf 12013707411)) (node (lf 3557187621) (lf 1026937271326900308) (lf 3557187621) (lf 3557187621)) (lf 122610245099679) (lf 3539297)) (node (node (lf 981871590655615122) (lf 1053936878858616876) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 46734412161093) (lf 7969885227341442498568) (lf 46734412161093) (lf 46734412161093)) (lf 9076870067985174806694) (lf 6641602569237720039448)) (node (node (lf 99517145063587) (lf 8486529193584326639668) (lf 99517145063587) (lf 99517145063587)) (node (lf 14966989007) (lf 8191291205416773091360) (lf 14966989007) (lf 14966989007)) (lf 131407411994799) (lf 8412471988117571960860))) (node (node (node (lf 92369178460297) (lf 810740299956912168) (lf 92369178460297) (lf 92369178460297)) (node (lf 1433647) (lf 116556286296136) (lf 1433647) (lf 1433647)) (lf 48934106505241) (lf 3211559)) (node (node (lf 117108525670547) (lf 8264961094718503436332) (lf 117108525670547) (lf 117108525670547)) (node (lf 450601) (lf 1026938370838528086) (lf 450601) (lf 450601)) (lf 15101321425) (lf 3482023)) (node (node (lf 720662262378037388) (lf 8412553066105004310580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15436792007) (lf 7969714092754625363980) (lf 15436792007) (lf 15436792007)) (lf 57731139051561) (lf 8855247886883911794712)) (node (node (lf 88859811084653856798556166) (lf 918834384642572342) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843385361) (lf 7305766428382346068006) (lf 62127843385361) (lf 62127843385361)) (lf 16175194289) (lf 8486313007608072929308))) (node (node (node (lf 94568470151309) (lf 954855485617012776) (lf 94568470151309) (lf 94568470151309)) (node (lf 1450033) (lf 1080992560946430024) (lf 1450033) (lf 1450033)) (lf 123159866687700) (lf 3547567)) (node (node (lf 14429905049) (lf 981879282807144492) (lf 14429905049) (lf 14429905049)) (node (lf 1414164371814629418) (lf 1026943868396666976) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 6778806341) (lf 3219847)) (node (node (lf 6509830175) (lf 8265060178308352278580) (lf 6509830175) (lf 6509830175)) (node (lf 57729796874249) (lf 8781370836397368541204) (lf 57729796874249) (lf 57729796874249)) (lf 7449960491) (lf 1008889885857742872)) (node (node (lf 22542605918217) (lf 954863184614424630) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430150867) (lf 8781623053369664536624) (lf 14430150867) (lf 14430150867)) (lf 1859763) (lf 1026906483658915868))) (node (node (node (lf 3288473609) (lf 954855488033030184) (lf 3288473609) (lf 3288473609)) (node (lf 1080961228892078224) (lf 1053954471044661324) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 122060489179290) (lf 3408215)) (node (node (lf 119307817394325) (lf 8634031084182186917932) (lf 119307817394325) (lf 119307817394325)) (node (lf 516127) (lf 6493992579054663139336) (lf 516127) (lf 516127)) (lf 61029942616103) (lf 6715317487938654404632)) (node (node (lf 1335331) (lf 8412679166894570913844) (lf 1335331) (lf 1335331)) (node (lf 5436448837) (lf 8191093047033168429088) (lf 5436448837) (lf 5436448837)) (lf 925741) (lf 8412679151501408124952)) (node (node (lf 128104447385737) (lf 1026922976333332538) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311307415701) (lf 8191291225207982391364) (lf 119311307415701) (lf 119311307415701)) (lf 135805122822326) (lf 8486529180390187106332)))) (node (node (node (node (lf 1409359877) (lf 6715425583125804515368) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064430763) (lf 1035930176930496570) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 16577716439) (lf 3293453)) (node (node (lf 1728659) (lf 7896017206044386557996) (lf 1728659) (lf 1728659)) (node (lf 12148162724) (lf 8855491114249139077204) (lf 12148162724) (lf 12148162724)) (lf 1008928926440472734) (lf 3359079)) (node (node (lf 1286173) (lf 7527091336166825705524) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 8191291192222633558024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731273498697) (lf 774702706844860440)) (node (node (lf 125906229436579) (lf 8634112153373526245428) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714443) (lf 8781650066171335786528) (lf 16040714443) (lf 16040714443)) (lf 1080995317645164718) (lf 6641602571436743295004))) (node (node (node (lf 106507) (lf 7822239234749645635624) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 117655797940296) (lf 7449468967) (lf 7449468967)) (lf 53332287332377) (lf 3178801)) (node (node (lf 117110136316053) (lf 8855256905078282829868) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120623129) (lf 1053959968602800214) (lf 8120623129) (lf 8120623129)) (lf 1013431976446263456) (lf 3473779)) (node (node (lf 87971467526284) (lf 837768494790950964) (lf 87971467526284) (lf 87971467526284)) (node (lf 48933703852103) (lf 8191246158425383026700) (lf 48933703852103) (lf 48933703852103)) (lf 66527500509225) (lf 7822239225953552613400)) (node (node (lf 127005338443943) (lf 1008906378532159542) (lf 127005338443943) (lf 127005338443943)) (node (lf 132506252353741) (lf 8781623047872106397734) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367650955440) (lf 6863008536317934354460))) (node (node (node (lf 385041) (lf 1080956277062434856) (lf 385041) (lf 385041)) (node (lf 91882494582086001678942224) (lf 8634031101774372962380) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 123159866671256) (lf 3424585)) (node (node (lf 100066162573458) (lf 1053936877918814252) (lf 100066162573458) (lf 100066162573458)) (node (lf 105015911276699) (lf 8855473108646722584676) (lf 105015911276699) (lf 105015911276699)) (lf 6778560549) (lf 3408255)) (node (node (lf 6509830161) (lf 8855355988668131672116) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 7969930269934786052116) (lf 1663051) (lf 1663051)) (lf 131407411962027) (lf 1080947480969412632)) (node (node (lf 7046766631) (lf 981884782378696758) (lf 7046766631) (lf 7046766631)) (node (lf 14430134419) (lf 7969885257028256448574) (lf 14430134419) (lf 14430134419)) (lf 991351) (lf 918820093944234012))) (node (node (node (lf 10805715085) (lf 8634058103580927934504) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 8634040113371674230868) (lf 3959840803) (lf 3959840803)) (lf 6510338139) (lf 3391835)) (node (node (lf 1269787) (lf 963864886311043116) (lf 1269787) (lf 1269787)) (node (lf 105015844192430) (lf 7969786148149640167432) (lf 105015844192430) (lf 105015844192430)) (lf 108203214755541699262988326) (lf 702645112806801432)) (node (node (lf 11476967587) (lf 963869284357554228) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 7969786161343779700768) (lf 112713566560397) (lf 112713566560397)) (lf 1957999) (lf 8412724187497681911832)) (node (node (lf 1044928033423917192) (lf 8043735281518988918842) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 117112082825364) (lf 7969930297422576746566) (lf 117112082825364) (lf 117112082825364)) (lf 7449862207) (lf 1053928082765594652)))) (node (node (node (node (lf 73735) (lf 7822230227550390878248) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 963882476215304264) (lf 97318390292645) (lf 97318390292645)) (lf 53332287348821) (lf 3375389)) (node (node (lf 29139004497941) (lf 8486313016404165951532) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 8486484176279750525014) (lf 1499191) (lf 1499191)) (lf 53332690018337) (lf 3211625)) (node (node (lf 18143888187405) (lf 8264961099116549947444) (lf 18143888187405) (lf 18143888187405)) (node (lf 15302557893) (lf 8781623031379431981064) (lf 15302557893) (lf 15302557893)) (lf 66527500755017) (lf 7527082313574408159256)) (node (node (lf 125906229502117) (lf 1053941276905127988) (lf 125906229502117) (lf 125906229502117)) (node (lf 8781650092566125297862) (lf 7969849213937586257956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7584211025) (lf 774704905868115996))) (node (node (node (lf 42334217805837) (lf 8412535045109425029160) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 1026943867054456904) (lf 12819243183) (lf 12819243183)) (lf 66526963769417) (lf 3359035)) (node (node (lf 954862087250813074) (lf 7896044227642150830124) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120606761) (lf 1008926171352268890) (lf 8120606761) (lf 8120606761)) (lf 15504023779) (lf 3375481)) (node (node (lf 14966595743) (lf 1008905279020531764) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 7010456383720266088468) (lf 48933166964745) (lf 48933166964745)) (lf 132506789404841) (lf 8633895965198249279512)) (node (node (lf 819750800968704162) (lf 1080963973643829302) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1008921229322190992) (lf 7969849220534656024624) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 811091) (lf 8855256896282189807644))) (node (node (node (lf 1695889) (lf 8412634124301227360296) (lf 1695889) (lf 1695889)) (node (lf 97318390276241) (lf 8634040108973627719756) (lf 97318390276241) (lf 97318390276241)) (lf 1558297154224209946) (lf 3244369)) (node (node (lf 1253401) (lf 8043699245025388494892) (lf 1253401) (lf 1253401)) (node (lf 104466155389082) (lf 1080989262948466788) (lf 104466155389082) (lf 104466155389082)) (lf 125909316706469) (lf 3539327)) (node (node (lf 123705863938201) (lf 8265096207105371308084) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206509478091) (lf 8781623037976501747732) (lf 129206509478091) (lf 129206509478091)) (lf 130857655943338) (lf 7896161310237346398232)) (node (node (lf 3288670217) (lf 8634103147273783115830) (lf 3288670217) (lf 3288670217)) (node (lf 48933972254741) (lf 7969930293024530235454) (lf 48933972254741) (lf 48933972254741)) (lf 974951) (lf 8855392004271011168284))) (node (node (node (lf 11879456905) (lf 1008898683561574440) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 8634058127770183745620) (lf 12148170899) (lf 12148170899)) (lf 6376087639) (lf 3539291)) (node (node (lf 120407194837147) (lf 8412724198492798189612) (lf 120407194837147) (lf 120407194837147)) (node (lf 516145) (lf 7305766411889671651336) (lf 516145) (lf 516145)) (lf 131407277777063) (lf 756688305114120216)) (node (node (lf 12013854883) (lf 8634058110177997701172) (lf 12013854883) (lf 12013854883)) (node (lf 112713499443340) (lf 8191210140623480274976) (lf 112713499443340) (lf 112713499443340)) (lf 7449960551) (lf 8855464059666025971736)) (node (node (lf 90068884478223274941366282) (lf 954865383637680186) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856315822162) (lf 8560262136579375169606) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 210014103650366) (lf 6862963506918730334248)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8412526037910170271784) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96768634470564) (lf 981901273039798344) (lf 96768634470564) (lf 96768634470564)) (lf 53332287348809) (lf 3490077)) (node (node (lf 86321931657363) (lf 6863008545114027376684) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577454263) (lf 8486511197877514797142) (lf 16577454263) (lf 16577454263)) (lf 1585320401457315872) (lf 3457387)) (node (node (lf 1279039888305586188) (lf 8855256909476329340980) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 56630687899719) (lf 7010456379322219577356) (lf 56630687899719) (lf 56630687899719)) (lf 62129454227529) (lf 8264952076524132401176)) (node (node (lf 1026919682631049378) (lf 8264979114614571089974) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62127843418185) (lf 8191327236412815376420) (lf 62127843418185) (lf 62127843418185)) (lf 16175194345) (lf 7896017197248293535772))) (node (node (node (lf 95118293082253) (lf 819747499211669544) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 1080989262411497544) (lf 16040452267) (lf 16040452267)) (lf 123709622509781) (lf 3506491)) (node (node (lf 12282175635) (lf 837764096744439852) (lf 12282175635) (lf 12282175635)) (node (lf 991257) (lf 1053962167626055770) (lf 991257) (lf 991257)) (lf 15504007331) (lf 3473785)) (node (node (lf 1564831) (lf 1080962874132201524) (lf 1564831) (lf 1564831)) (node (lf 44535120437257) (lf 7010483405318030360596) (lf 44535120437257) (lf 44535120437257)) (lf 131957033582760) (lf 837753101628162072)) (node (node (lf 1035927981531652258) (lf 918834387595395126) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 7969885249331675054128) (lf 1728595) (lf 1728595)) (lf 2023651) (lf 837755300651417628))) (node (node (node (lf 113261375897744) (lf 7896161319033439420456) (lf 113261375897744) (lf 113261375897744)) (node (lf 797232803100295312) (lf 1008918474770874444) (lf 797232803100295312) (lf 797232803100295312)) (lf 122610245001371) (lf 3473749)) (node (node (lf 10805780617) (lf 918828890037256236) (lf 10805780617) (lf 10805780617)) (node (lf 4228341815) (lf 6493974564656153624584) (lf 4228341815) (lf 4228341815)) (lf 1044961022799544484) (lf 918833285130780679)) (node (node (lf 1008894837821505688) (lf 8855392017465150701620) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 128656686547147) (lf 7969714100451206758426) (lf 128656686547147) (lf 128656686547147)) (lf 876621) (lf 8634031073187070640152)) (node (node (lf 97318121824393) (lf 1035927977907241014) (lf 97318121824393) (lf 97318121824393)) (node (lf 1531272257522401300) (lf 7674737355146901635140) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 7986667575) (lf 8412697168098940895260))) (node (node (node (lf 14027202705) (lf 8855473075661373751336) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1008922872817385556) (lf 12550824099) (lf 12550824099)) (lf 123710025195679) (lf 3408225)) (node (node (lf 120407194820755) (lf 8855464070661142249516) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926021586976) (lf 7674728314962298044424) (lf 175926021586976) (lf 175926021586976)) (lf 9076870068535266394278) (lf 8412471985918548705304)) (node (node (lf 8338730055520019054755) (lf 8486511179185817124916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 7969885240535582031904) (lf 7449747535) (lf 7449747535)) (lf 132507192090799) (lf 1053925883742339096)) (node (node (lf 102815948431523) (lf 963872582892437562) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311441748167) (lf 8781695123058330501190) (lf 119311441748167) (lf 119311441748167)) (lf 3318163) (lf 7895981175048344272936))))) (node (node (node (node (node (lf 1335443) (lf 8633850937998068514856) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 8634103149472806371386) (lf 129205167022243) (lf 129205167022243)) (node (lf 14967038163) (lf 8781650096957661364312) (lf 14967038163) (lf 14967038163)) (lf 3227913)) (node (node (lf 14161191059) (lf 810742495758942252) (lf 14161191059) (lf 14161191059)) (node (lf 3557187605) (lf 8634112170965712289876) (lf 3557187605) (lf 3557187605)) (lf 1008928926708973774) (lf 3391845)) (node (node (lf 981886983952629915) (lf 1080958476622889004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 55530505183301) (lf 8191246156226359771144) (lf 55530505183301) (lf 55530505183301)) (lf 1908841) (lf 6715389545532692463640)) (node (node (lf 125905424130211) (lf 8634103146174271488052) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040730831) (lf 8191327234213792120864) (lf 16040730831) (lf 16040730831)) (lf 1080995317913796814) (lf 8633832917002489233436))) (node (node (node (lf 10201727113) (lf 6863008542915004121128) (lf 10201727113) (lf 10201727113)) (node (lf 7449485359) (lf 1008923970718318664) (lf 7449485359) (lf 7449485359)) (lf 66526426882073) (lf 3309863)) (node (node (lf 117110136283283) (lf 8412535047308448284716) (lf 117110136283283) (lf 117110136283283)) (node (lf 450585) (lf 8634112172065223917654) (lf 450585) (lf 450585)) (lf 15101272273) (lf 3359091)) (node (node (lf 87971467575444) (lf 8486340042399976734772) (lf 87971467575444) (lf 87971467575444)) (node (lf 44535120453701) (lf 7674701295563557027852) (lf 44535120453701) (lf 44535120453701)) (lf 66528037642313) (lf 810731503863889944)) (node (node (lf 100616656707747) (lf 954863182198407222) (lf 100616656707747) (lf 100616656707747)) (node (lf 101553901283135817486237712) (lf 8560145025396877279270) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16175145169) (lf 8633886960198017777692))) (node (node (node (lf 112160656195725) (lf 963862685005971496) (lf 112160656195725) (lf 112160656195725)) (node (lf 3288703017) (lf 128650914381896) (lf 3288703017) (lf 3288703017)) (lf 1008925627905638552) (lf 3195205)) (node (node (lf 12282224787) (lf 1008900880974020652) (lf 12282224787) (lf 12282224787)) (node (lf 1414164371814629402) (lf 1035951067651424352) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 6778806309) (lf 3416479)) (node (node (lf 2214830105) (lf 8412634130898297126964) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745161) (lf 7305649324896429572116) (lf 57730333745161) (lf 57730333745161)) (lf 61030076604459) (lf 1026904284635660312)) (node (node (lf 3288670247) (lf 963870383869182006) (lf 3288670247) (lf 3288670247)) (node (lf 14698586323) (lf 8560289146082511536176) (lf 14698586323) (lf 14698586323)) (lf 1728691) (lf 1035913683047874588))) (node (node (node (lf 3288604689) (lf 8265105207707556298792) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 1080976068808933452) (lf 1466419) (lf 1466419)) (lf 120410617757850) (lf 3424599)) (node (node (lf 119307280490633) (lf 954857687056285740) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341815) (lf 8191093033839028895752) (lf 4228341815) (lf 4228341815)) (lf 57731273252903) (lf 7895909108658213191704)) (node (node (lf 2617548835) (lf 8486466143189543338036) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 7969741125347505913888) (lf 44535388872717) (lf 44535388872717)) (lf 827469) (lf 963853891194765336)) (node (node (lf 128104984289417) (lf 102262635036730) (lf 128104984289417) (lf 128104984289417)) (node (lf 118761551708356) (lf 8191327254005001420868) (lf 118761551708356) (lf 118761551708356)) (lf 8121147497) (lf 8855464061865049227292)))) (node (node (node (node (lf 2483101701) (lf 6862999535715749363752) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578930204834) (lf 8855491099955487916090) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 16577650887) (lf 3162383)) (node (node (lf 12013756563) (lf 8043591158634331406380) (lf 12013756563) (lf 12013756563)) (node (lf 12148162708) (lf 1053958869091172436) (lf 12148162708) (lf 12148162708)) (lf 1004422578034032798) (lf 3424615)) (node (node (lf 18143888236565) (lf 7822239241346715402292) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377247941) (lf 8560226073697495678984) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642343) (lf 6715425574329711493144)) (node (node (lf 99517413531813) (lf 8855473082258443518004) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966972615) (lf 6494001601647080685604) (lf 14966972615) (lf 14966972615)) (lf 1076488969238724782) (lf 6715389547731715719196))) (node (node (node (lf 352267) (lf 7896026211044618059816) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1026940568519524424) (lf 7449600047) (lf 7449600047)) (lf 66526426865737) (lf 3391797)) (node (node (lf 117110136348821) (lf 819749698234925100) (lf 117110136348821) (lf 117110136348821)) (node (lf 434217) (lf 1080981566367072342) (lf 434217) (lf 434217)) (lf 1859683) (lf 3506547)) (node (node (lf 10805829787) (lf 918833285130944564) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874311) (lf 8191327223218675843084) (lf 57729796874311) (lf 57729796874311)) (lf 108807456308923179341512744) (lf 7896026202248525037592)) (node (node (lf 127005875314855) (lf 1026920777310076982) (lf 127005875314855) (lf 127005875314855)) (node (lf 123709085556881) (lf 8560289140584953397286) (lf 123709085556881) (lf 123709085556881)) (lf 974947) (lf 819740898920677404))) (node (node (node (lf 81605370723245044590002182) (lf 92367030386728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318524526761) (lf 954875279242330188) (lf 97318524526761) (lf 97318524526761)) (lf 1794139) (lf 3457353)) (node (node (lf 117658348617874) (lf 1080958476085690412) (lf 117658348617874) (lf 117658348617874)) (node (lf 105015911211163) (lf 1035953266674679908) (lf 105015911211163) (lf 105015911211163)) (lf 13134550210374361710628) (lf 3441023)) (node (node (lf 88521357631641) (lf 918833288083767348) (lf 88521357631641) (lf 88521357631641)) (node (lf 58829979623499) (lf 8191291198819703324692) (lf 58829979623499) (lf 58829979623499)) (lf 131407411765419) (lf 83570937364504)) (node (node (lf 57727112241161) (lf 8412724203990356328502) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698569875) (lf 8560181067388035842110) (lf 14698569875) (lf 14698569875)) (lf 8121147495) (lf 8043735265026314502172))) (node (node (node (lf 11879456909) (lf 981877085797302312) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 8855401042256591503444) (lf 12282405043) (lf 12282405043)) (lf 6510338135) (lf 3440987)) (node (node (lf 50031738724379) (lf 8486484153190006341676) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844192414) (lf 8191147077034557440008) (lf 105015844192414) (lf 105015844192414)) (lf 108203214782563847118569510) (lf 6346436649659320827928)) (node (node (lf 12013838499) (lf 8265123228703135580212) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 8191147090228696973344) (lf 114912724033677) (lf 114912724033677)) (lf 62129856929895) (lf 8634085116382599184408)) (node (node (lf 1044931881915957384) (lf 8412670162993851039802) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 118761551593620) (lf 8191291226307494019142) (lf 118761551593620) (lf 118761551593620)) (lf 210014640652382) (lf 1080949680529866780)))) (node (node (node (node (lf 319495) (lf 7896017203845363302440) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1035940071326974024) (lf 97318390292621) (lf 97318390292621)) (lf 48934106603593) (lf 3391773)) (node (node (lf 46731190542357) (lf 8633886968994110799916) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292339) (lf 8634058128869695373398) (lf 12819292339) (lf 12819292339)) (lf 53332689952801) (lf 3228009)) (node (node (lf 1279039888305635348) (lf 8412535051706494795828) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125358554316997) (lf 8560289124092278980616) (lf 125358554316997) (lf 125358554316997)) (lf 66527500754985) (lf 7822230218754297856024)) (node (node (lf 810742502202319010) (lf 1080962874669400116) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1712209) (lf 8191246171619522560036) (lf 1712209) (lf 1712209)) (lf 62129856716849) (lf 6715425576528734748700))) (node (node (node (lf 80999653353768227677749252) (lf 8486322021404397453352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 123153356161096) (lf 16040468655) (lf 16040468655)) (lf 53332287234073) (lf 3391803)) (node (node (lf 954862087519248530) (lf 8264979109117012951084) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8120606745) (lf 8634103167064992415834) (lf 8120606745) (lf 8120606745)) (lf 15772459235) (lf 3408249)) (node (node (lf 1302683) (lf 1026919677798449204) (lf 1302683) (lf 1302683)) (node (lf 57729259986953) (lf 7969687075554907602964) (lf 57729259986953) (lf 57729259986953)) (lf 132506789388457) (lf 8855256894083166552088)) (node (node (lf 1035923583082487970) (lf 100063611781174) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1080978823360118928) (lf 8191210149419573297200) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 811059) (lf 819740902141902876))) (node (node (node (lf 1433759) (lf 8633995053186144632872) (lf 1433759) (lf 1433759)) (node (lf 132503030833321) (lf 963882478497087564) (lf 132503030833321) (lf 132503030833321)) (lf 1558295504352788506) (lf 3375445)) (node (node (lf 10805780629) (lf 8265060173910305767468) (lf 10805780629) (lf 10805780629)) (node (lf 102816283967642) (lf 1053968764695822438) (lf 102816283967642) (lf 102816283967642)) (lf 128108474179749) (lf 810742494416699399)) (node (node (lf 123705863938193) (lf 8412670159695316156468) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314784459) (lf 8781650059574266019860) (lf 129207314784459) (lf 129207314784459)) (lf 129207784521898) (lf 8043735262827291246616)) (node (node (lf 7046832169) (lf 8855464076158700388406) (lf 7046832169) (lf 7046832169)) (node (lf 1531272257522516036) (lf 8191327250706466537534) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 974935) (lf 954848890963263516))) (node (node (node (lf 14026940553) (lf 8486529186987256873000) (lf 14026940553) (lf 14026940553)) (node (lf 12550856883) (lf 981901275053113428) (lf 12550856883) (lf 12550856883)) (lf 105784551419033653416149022) (lf 3318163)) (node (node (lf 102814874558611) (lf 8634085127377715462188) (lf 102814874558611) (lf 102814874558611)) (node (lf 516129) (lf 7969849198544423469064) (lf 516129) (lf 516129)) (lf 131407143526567) (lf 7822176175558769311768)) (node (node (lf 15235080355) (lf 8855419039062914973748) (lf 15235080355) (lf 15235080355)) (node (lf 114362968211596) (lf 7674728328156437577760) (lf 114362968211596) (lf 114362968211596)) (lf 110620845065368920025317422) (lf 1026904285978066968)) (node (node (lf 96218878664867) (lf 8412679170193105797178) (lf 96218878664867) (lf 96218878664867)) (node (lf 12618104419557713788998) (lf 8781623065464292442182) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1974497) (lf 774711499716657192)))) (node (node (node (node (lf 79791760533807327459983364) (lf 8486313014205142695976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768634470540) (lf 1008922871206674504) (lf 96768634470540) (lf 96768634470540)) (lf 66526963769431) (lf 3522845)) (node (node (lf 99516071190675) (lf 819749695013699628) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161190) (lf 1008923972329013334) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1585320401054597152) (lf 3506539)) (node (node (lf 88521223397517) (lf 819754096281436212) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217785703672605851654) (lf 7969687071156861091852) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129454227497) (lf 8412526029114077249560)) (node (node (lf 1026919682631073957) (lf 8486340043499488362550) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 62128917192781) (lf 8560262117887677497380) (lf 62128917192781) (lf 62128917192781)) (lf 132507192074449) (lf 8043591149838238384156))) (node (node (node (lf 112710479126669) (lf 8264979106917989695528) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 125352379449416) (lf 12819226791) (lf 12819226791)) (lf 119311441764505) (lf 3522875)) (node (node (lf 14429659283) (lf 918828887084433452) (lf 14429659283) (lf 14429659283)) (node (lf 8120508441) (lf 1080983765390327898) (lf 8120508441) (lf 8120508441)) (lf 15772442787) (lf 3506553)) (node (node (lf 1826975) (lf 98964100153396) (lf 1826975) (lf 1826975)) (node (lf 48933166948361) (lf 7674566191972782178324) (lf 48933166948361) (lf 48933166948361)) (lf 131957033566376) (lf 918817891968155672)) (node (node (lf 1384489) (lf 8265096208204882935862) (lf 1384489) (lf 1384489)) (node (lf 5839167571) (lf 8781541988576371720240) (lf 5839167571) (lf 5839167571)) (lf 2023635) (lf 954848888547246108))) (node (node (node (lf 1187857) (lf 8265096200508301541416) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328744) (lf 1026932873280389196) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120410684874907) (lf 3490133)) (node (node (lf 14563942553) (lf 8043735273822407524396) (lf 14563942553) (lf 14563942553)) (node (lf 516155) (lf 7969714090555602108424) (lf 516155) (lf 516155)) (lf 125909249589412) (lf 1053941275965161479)) (node (node (lf 1008894837821505680) (lf 954862085102796852) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128657491853515) (lf 8191093043734633545754) (lf 128657491853515) (lf 128657491853515)) (lf 876589) (lf 954846691940007960)) (node (node (lf 128104447402121) (lf 8855491097756464660534) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311307530437) (lf 7969885260326791331908) (lf 119311307530437) (lf 119311307530437)) (lf 16577781975) (lf 981870488727535644))) (node (node (node (lf 7674638256168252833928) (lf 1035920281325846568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824083) (lf 8486529211176512684116) (lf 12550824083) (lf 12550824083)) (lf 123710025162959) (lf 3440993)) (node (node (lf 120409073901723) (lf 1026915281094344748) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 7969876220142187741192) (lf 4765294659) (lf 4765294659)) (lf 8781695141208057757862) (lf 8486258962213521129496)) (node (node (lf 1351717) (lf 8634085131775761973300) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 8191246169420499304480) (lf 7449731147) (lf 7449731147)) (lf 132507192058063) (lf 1080947481506611224)) (node (node (lf 129204227498147) (lf 981886981401952314) (lf 129204227498147) (lf 129204227498147)) (node (lf 14564384979) (lf 8191327257303536304202) (lf 14564384979) (lf 14564384979)) (lf 3482023) (lf 8043555127638289121320))))))
set_option maxRecDepth 524288 in
private def p27184 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3506339866d0da619f46a0849c9a8f11b422a4d458782350e337865b07b135062e682f70be534fe11d82f09a7b063c6814d3b8972002269cc397093534de21583d907ae024c1808d35825a0ddc0a18397093d34ce1e3846099a309446684d3182ae054402e4d2f815e0a42696c09b023534ae30786149a5308042a94d27896e136a692c20105a1348e1008d2184e20b4268fc269059534760b6820a9a3702bc1494d1982920462356c3c108ad180e34886ac802b0c7c30180149a2f12ec2a84d158906344e1e584609a2304dc044810283cf01d40f34d0f879611e42304d0d833e0664139828e9a17040c083809108c1342625f80089a0f0e1c2c64d05878a0f9a656c13305e1005e1e08450801f059c0078cad002d340e137828c86cf04f4178403980160cf41b3801f0c1600e2680c13f019933fe25b84d899fb016c1da4cfb85e233e6179827705ad30f60a08c3c816702cc05c8085051933de2bd805c99eb01d40134cf38102034a678c3930d8d0a5e14e82970b9130f61218c3c99df12ec2804ce5870a12321a0c00b00c20d02365c269058916ee31f85ba8d8f090c2c646c581461aee0c280088d6731440cb46b18aae12dc25f819c8d5731140ce46a787220c8a352c13d00b91a8612182f08d2f001c045828f0339183633486ae8bf701ac014435180e20dbc0244341806e18340fa403b81ae00ea199c24305e500ee0918ce4805b00b401d4019803217ea0d1c507066500861a18340802b0054010401d802a007200fc015003d005e00b81a283eb00bc0fa431f80320c7a01bc02d006d00c60188350834b005c0d24039805a00e2347c6bb0d551a0e35d868e8ccf1aec333464d8d76193230bc6c70c2d191635986968c871914321463f8c8a18fa319c6450c65187e322861e8d031a0c34046738d0619ca334c6830cd1197e341865e8c3b1a0c30e469d8d4a1a72348c6a50d21193e352864e8d131a94344468d8d961a9a33cc6cb0d19190632086788cef19dc35046478d8a191a310c6c50c4116ee35885ba8d5f1abc2dd46ad8d5a16ea353c6a70b7532ae00b8caa99db01ac0134ceb8262035c6574ce982aa17e2673c4b70aad3396036815a99c7122c2468ce18796119a474c46f11d1337e09d85fc99bb020c0044cdb911e0acc4794cd98262017266bc16b0331335611e858e8bfb01f41c2805c807717f401d47ad85c21eb20f3c1e70051180e3248602995708a465546518d8a1942669c23100b9334612c805c999f08cc02e461387620172027c613009d181e30386548a8f151c40346a98d8e1aa42dd482785be209a007c015038a003c00e4ccd8336332e0b6821e8bfb17f40274cc98432331e0b681968c231844027460b8c0e182a662c3c308d6114a661c23505e1330636686378d8e18da315c0750051183631586770c1932fe037821b04b932f6037821b008932e6217893a804b014401246018c02197a653c233194d32c61dd849c8d931b34336c6c70cd91ae635d86b88d8719a434186d28cb31b1c32c464b835e0a7a31ac2b3142118b62eb846f0be518a613582e7058d189e36586c91935037606e802a8c4b23cc23a88ec8c4707d40278cb10c51181e35986068c1f1b2c31a424d8c5a0932304c6250d8a18a22fec60f0d8618222fdc6230c4e17ec2fe86030c9632e40104cbb8702017265cc003063d32de2ba8894995b32b43114cb58d86188a659c16d04211926361864899631b143084caf81020332656c6c30c051a663638698995705a40d14ca98112042a316c04f0c5a1b0c3074ca782d606d2351c16b036d17fe2ff86a2994b17342f88c21984217aa651c39706e10bbe0c9828c85db0bbc02b82ec98b310d41d0852718b105de0ba81770b91180630086be994300fc1bb4c9f8b9e14542f54c9d81de045a64dc5cd0be518be363862e993302a46494c9780f6057a64ac5db063a0fca649c26f051d32460a082f100b61232647c27900113236640849c99170acc4494c89988a0022643c5d90be53216138828e9907126c640c6590d8e19f263fc15318fb02ac0934c7b878a10fc63cc0ab07d131de1388c75815a0a3a639c41d063a2fda355c6ab0b7531c630c865b8d76196a335c66b0d961852637c6730d0618f2636c65718d71b2c3354c698cd61b2c35a4c6780f20972632c3f30cae198e365866298c70b4c16a827d041518c635d863098c300fc0ab812898bf08e41054c5d861e0dc262dc35706e131662f58c5789360eee35c86bb0cfd0ece1d980550775315620b8c53877e0f5a628c16f02da0b5a627c2d305ae05b4626c23b0415312e1c4836098930204058433386662c2c1978b0486670d04587833316052c262fb853e86830d041968b0880e701cc0718026988f09c41464c4582de05c42e44c4387120c8a620c389064130fe1c58360987b0e4c02e4c3b810e0f420b1c081016505760b1805102b930e602b815e83c301d40f08028986f027c61ac189001130ce11b858c8913064c2704487891201642434c3180ee00a2617c36907020d6a616c383064130ae0c68008985308f41064c2782e60822612c6b70d0f1b1c3434c23869e115a610c6b5183f1b2c3644c1d8122041260dc3c9001130660c881951045305e13582dd058930560b982390379304e2358c1187861142607c41d07360d22606c2a9057620ea1a4c31d0691) (q (ReplayFast.packedGroup 6 0x2a042b08a8c98e3026c72c8c7107b939660a481169caf29ac20e8a209cab05245c64e5381363942371c14b0dc539460a4849f1b1a045a59ec1730472084259dcb3b05ea2cf2727c09b02922d02726c429085610545164e4b932a3926154891a9c8f247415489969c8b24cc4b38bab12d92d6e5ad85489c8725ec2ad897e9c8338dc6884c738aea31ca71fc2e70c5238f666085f09c7704e402e4e3992ae156c4ad4e3782022de60fe8008969b2d045a6849716a52dde08080088e1f1c9c154870e968715d44c74b3f85661fa224cc2b30fd9125656d856115a5124e11e858a87ab104c24a849309322de41ea8b42892b2cfc5f2849516ed38d66a989289c67262c2ad89949c6310ac20a896c9c5f0aec4104e2d932a2084155891a9c5710a4215893e969f1ae46eb4b3f87aa2d3c24a8b3e9c53242c154893e9c4f10ac21687269c4b38944c38559131138962b0855b1325388e097815e8aef0dfc2bb469781021a5a601c5d51805382611c8e089bff0af46ff4db78a1636da251c135094500e60318038863f04ec18f4e2182820cca22dc13b08b5309e11c8c269c3f03ec2324e1d81f636d623185c705ad36461c9823d00b933ce07d852e996b09dc14f4ca78bae17ba62fcded19d53086003819a96bb02046b1831483b709c416940d183b6329a00cc0d119e603aa000c00100312c961c9814109151c4615e82b30e212c4e0878b2516b92c3e03e80790959188628e86208e2714742888527159d1a562f084b509f5144e289850f0a52212a289c84f0a26290a349c089001107162878748834707140d1434585660af43894021838a2c3c0108b12838b07141a246558fca2a8453f8ac1130a192604d8d9c8c8b188451f852910911886295852710f51426284851d0a36290a00eca3f1b6a28e2005c00b0039116e048845a8b1301ac023458782da0662297c3c708c5132e09d8d90874f1724098c4bd001101862e68c210bdd00de0b98c5e803b018401b801c807704c401d431f87161174245400d801a019400e41a5827a0bca0c0c16b0379059e2c3805b0b110136100821c80070de42cc84e70996059c29786950d2619143108649196a195418f81a5000601340c0856b074d386e1938b0c9c330f041eb4b1f8d6e0f0432c83d6822b0f442e4410f822a043c58f4e1789b238562e183ec9b8b113422583c507d9300e2b984ea97e318042f541c5866a0cc419b8c02801f08b40e2800e970b37142754347970a0cc45bf4345868e0d0c1a28bf4868f2fb41a38bf09adb12d426d4503896a137a27fc5030b7a13fa323c3c51ad918162e685ee861b0d5c2a8401f80860dda00ac289099d0016258860c8003001400080148023004400f830d0c8e1812709c3bf1929384627384e9181536a66d4867a9c1f085412e4e0d832a35fe6bf828c9c1712d4280460d8bb6183464a4e0982e6372412b820a803300640d24e078b86171c0be4e05811e02140934e03842209dc1694e018dda0acc371467780aa014c2c7465386da0d6a22dc45b021505de0bb81b48aef00c42bb86770ca534561a98d149bff0ae415888248e6f0af439b4dfd825204b4041810a8a970e342a5835c9bf70acc4b54df99bf237ec37580990fa137ee04a809b0eb537e638f87a3012e255a08cc4530cd604626fbc5cf0bd537d61e28df38bc617226d8c1331b6137c61ab83749bdf12dc0fd85529bdb178c2084deb86aa0dca6f4c275014e0a426f3c46d08a13796021821e9bc7110c6bd4de18cc60fd26efcc1f0be13776357865f07ad376e2b685f09bb31adc6ebc5cd0bd537562e2828c9ba70c541ba4dd1887a358a6e7c50709b537361e083d89b970b9c6e546338c661982278c4f10b91372e2348c8696b71a7431d4b1d896a172258ccb1d16322cf40898b22963b2c745ad4b3588da114a58ecb35022a2c7258cc10f02222c62592c1131649372611c8173036d371e119816b03b606da6e2c5af0b6a0fca6e1c60f058937060bc817b0b9136fe2e4817b05ad36f6609841f08d636ee336867d0939128e251848c96f32de4249849916f52de65f3849716f136e62ea85f0974708c410a8af182da0822575caeb15e2072c5d14aeb83ae071c0ea8aea9b6f148428d8a409b6b143c28a850b1479189e31386b4975714546048bab09d22fd26d9c3cb1a95182e36484528c0f181c1d340378c1600da6d8c23b00b936be2f085c884cb010410f40d3826e0224069425f84ca014c12f4dad84ee0b426d5c043025936a660f85ee9b4f0efc20a83d89b3b0efc6ce4da588de368e3168da1893a367e34086d29b3b105431683d91b37196c3674d9985c2321a6cbc0a9051d365629185ea9b270f2c2314d918106040a6c7c2db0c59363630b867c9b1719bc33383f49b1308ec1794d87878e0f9a6c2c0430445360e03880489b030db41884d7f8b8a137a6bec46d093935ee1e383e89af30d5c6874d7781f609c416b4d758b6a0f5a6b9c3c707d935c613882909a6b010c69a4d6f832a0a4a6b4c5cd096e0d5c2308d690aa135b618783ec9ad70f141f54d698ada11a42f74d678b86359618884d89ac70f141f44d6184de0a426afc0fb1abb0d5c2334d5b861e137a6acc195188d355e10082d69aab12dc2a84d5385be0b226a8c35708c11b1613786c50519353e32c846f1a9b19f424d4d4b81f6118a6a4cd3b09b1) (ReplayFast.packedGroup 6 0x19ac16d82cf05e60324222810f1306258c4be893508322eaa087ce2b14f239140d1846f1b3a1e640878b868f3b0c0471c8b7b0cd60bcc064879c96f725d44bf8995078210ac5b2cde70f4331b41eb41198ab624da008c1fd03f2312c1a683630b5a141c2fb815f1d720ddc01980090232130c29885370bf634b43d0866b05b60bcc0648445002239dc54ec2b3144a2a2c6398a708023004417fc2b305fd1f7e23a8a9c85ff28dc55a8a9f158e105c23a80678aea301a008ce4d002211b42378a9516f61f7a008cbe717e62f046008b8716220bfc1938067029600423efc7df0c922a623d0c27f0f420b4c5b28e688f430b6c17980c90f412d960768b649a5b111c696895312aa257c4ac893108da395e2ba8df9886a0182696c66b05b60bcc064844514f2206e40d8ae18576260a53cce2b0f4a24fc4b68c7313211e962e685eb194a1adc2ba866d12ce304c4b9466b84fe022416946558aea0182223c9750f4e25fc49d846d02920d1e1a38ae0823309fc019850703f2111c29a811905a60b6c17980c90cd61e842ad86551d322a1453c8e5716f51e8674a8e688cd738e433587a11c9a39b43d587a516f715d4652466b92ea1e9c4bf8987127611b40a4830916f5046607681190cd639a45b2c4991a5a185463586ad0dc70acc55e444784fe08640fc8ebb05a60bcc37180811d6a156c73580bd0192111c6fc8eaf1ce11b8e3718b648f3b39b475846e3817a03243ce87a11cda1b8a75dc03301da04643358eb49d730db465983149d6f124c1b04cd99d6e07e466c4eb787620dda5b2c9750f4e25fc4c3846d02922d942668b7a9b7b0a844e3479d9d6e1e743d0ce6d0f411e7675b8e6d0f3e1eac6de879c9d6f25d44bf89951b7a25a275ac2af05662202759c98b05762072758c7ab0f070aec3c14eaf87aa2d32756c4d91d57169c1bb4e9f98d2327a740cc6b0cf539b62ad897112f6262c4b28aab829236f2539c2bb103519ae2ad8aab14f21f443358a7295572aac6968b3e9557185463586ad14f70acc55d466b9a3219ac6a3411994f638e42ad89710f4604644bd4a7b92b625d43d3897f02330f040a4846d023127ce2ad897a89270d4c2498043155603e407a89f3008629ec111823119a634c45878dab01b602d24f9c9f30bf1390e2ad8a0a97e310ac1ee4aab825604a423183cf155601e4669814f01692d6e71789949557088c53dc16d001127ce021835313e629ea431c2af10c529ee021812b0252118c0438009016a053c2a149f381f203d42a180088f930acc505454382da3344111449386a607cc72084631b260ef42df85c3079e3a9459e85430f92124c72f8a7b06a6124c59e81f3069a0c84282855913e629bc54482690bae12cc543ce810a9129ee4f88a8d05be1b2c31f86d51cf63a4c54349218ab225723e4c7c912422fc4736492183e627c453682df0d9618fc36a862d0fb317dc53d47c99242256c4a882df1c7200240b684db0a0e14c4498895912be15d42118ca48b6f0c7427545439c823a9423183cf0b8616fc1de8d9303e61f242db8aab1d0e130c004816d0ab21f642eb89fb04d20b7c36586390c7e1a3c36a85430be127ee1598a128a9312cc2ba85488fb31f6416f89fa95572fc41a985f70ab639c45558b3d03e610542378b5b1c86026c7498aa69c870acc6ce8dc385be282a5adc5d70ada33542ce85ef0a021b3c18c866707e52aae1598aa4954f1ee416f8aaa93ef27dc55082df0aea2a9a2dbcb3d06a607cc1a68b5b0926389400485b71b4705b426f45b786020c842828559125625ac4c7893d05be15d42db8c5496b717dc5ad8bf1801205b426f83690f6b0db43da4b5b8ab6390c49287a312ca2806237841505be05246d147d993f61f6455186cb0136137c31c83010cb60f6a2ddca010b762b02555c7b90b761f92553c9f715421b2c2598b5a8b7709a436584b30bb616ea493c30918a916de32e86570d3a183c2a485b709660b1449349f986020e5c1bb47c99c823a9459e8463079e170c2df83bd1b260d4c0f98bf11d3e124c004816d1d12137c26d83010a0e0c8428289f90c6a0b7c3658dc30c72026c32d8c550f9127e655589f9155a28ac55382df085e15cc6524ea98cbe1afc6eb4e9f8bee3a7c31a82df0d9618fc36a862d1ce93a4e19085049b870acc1ed8a110cae09a46e14bf1879e170c1de89290f4e25a42eb8e9312fe17dc00489951c4a05b420c84df09b60c042838bf107ad3a9e32b8c1f1cf53a4e4b4841512d211bc16f81491b423a4a752c4631d470f3c5bc4e658ab63992750c417148d3a7e1598aac9d3b0a844ec4e9b8542278274cce711d2f0acc3f4864915493a5673a82b30fda19245564e938c5a25a2748c6d10be13a3e15489169d1b0acc5484e8b8a66098a744c2b3092939f673e8995032238ba743c55b0ab23a161598ad49d071fbc04d8a909d031a3c34d4e7f8576208a73ec92912b638d44c982df0c7218fc35c86d51cf6263425a84db0a0e24ec4ca842f1bad39ee2b98db89cf304bc02e4e77856629f273ac2b3159139ce2ad8e7185662b12273c4e700c139be7348e6d8ab639ae1598a849cd30acc5474e6790c20ad45424e658ab22b52731c55b147d3986214842b148d397e4ae855912b51ed63da8cb3174639762d484da9967088c26b85ac8f6b169411e8cb304450aae15587b49cb7))) (q (q (ReplayFast.packedGroup 6 0x2482503c4d7044527ee15489d6925703b409449219256045c0fe85f912421564158877e93e30aa44ea492b92560acc08b492b822e07f42fc877d124305546d58913813a00223bec2b10ef91fbe522856114751fae249800303fa1a7a3ecc55b15751f56021834d0faa18ec73a47d587820d34564846d1bce19bc339866d0cb61b4c33e8d9913c21eec3e9c49d07b2050c0498daa8f7710b420a877d018a2ab23dcc4d909be064429e47b58bb20b842f847a992be1e76154890e8f130aa44894671829e0172281c1530169045e0fe81f9189607cc1a681170d3e31a43c48e090ce224842ac85028f13010c1a6897512b6264c1e082ab1c121e2400f83a9075e12ac02e80f302511e26180893b085e149c75483d68d3f010c2fb869e8f0b007c38fc38106c10aae4ba82ab12b51a7e1b0800900aa016407b812b025202740b046358d6e1afc32c86811a6d045e021834d1c72045c31a855b1c4a262c31d85f712f518f615e871e8c770f0410a866f0cda196c33e8d368c6b045c712834d0bee0aae4ca897f16f610ac10a8b67060219b4049867d1a69045e4ba855b12e1000e24980030caa2cf462581f3069a045c3c286350f3a1a7c5fd863b0ab21f543dd83c104d21f243f584b50a6614143f787890bc20aaa31dc5590a0e27ec0778d1f0c7218ec31e86b90d3a19cc356845715220ef41e18dd70a9229bc2098a890bbe104234fc55b0ab22a0c3f3869f14111e762ac82b3157d18d62498003022e1e7424c8785189607cc1a687a917f6141c31a80ef1a3e18e431e86b90ce61ab422b8a8d077a16c41e18a6d0d3617ac151841317051ea63d480ef1a3e18f433986ad1cb51ea65078561140d1e7624986e3022d1e1632a8b3d189607cc1a687b50f3a156c53d878513de1f440778d1f0c761a742a48a7f09fe14d473347858f6a1e741a681f30ab629ec32a8b3d18960f043d487b904d21f243f284ff0a6a1e1415a87e88f9312cc2ea8a868f530d340f9855b0d3e1f223cec1f3069a1b8c3ce89f10fa603bc68f863d0ce6351c3ec479d8dc607cc24c834d0c6a1a7e07786ad18de347a32ac38d06c1045e0018493022e1ed472f84930006045c3da8bfb167a312c0f9834d1c121ea43ce86710d3e195425a853309be05b4108823d0a0a17842ac8c0c8f3b1ea4494897501de39f232ac3010f3a32e42ac83c1125624f4077842f0ca932e62ac89968f6b2474108817b02da0d8426f83ab0f692fee16589258422247602d83608d3f15644c7892b0a9203bc34f86730d5919c62ac8976859705ec0b684da822f2cf40f9834d1c72045c2ad892512e21e8c07786ad0ce219d434e863f0a920b241658629130a0b6c13389170bc20a7a08bc92912ea1e9c08b80ef0cea18fc71a4117925225d43d380ef0d59000e001891d022e3a34159869b8ab22a3a08bc91d0006124c69682b303f231a40fe8c4b03e60d3434d8559157a1fb41e0809b022e0f6432b8c1f18d61ab422880ed08ea2ab45a18e7b15ae12d42ef84fb0a663ad25a1c2db05c2380c4f04117822e2b5c25a8a470862105c3be8aad0bbe13ec28280c50a6606d208bc41301360f042ea857305423ad44f08191022e03b470182db0be21b3432c866d07b61144180847509be2ab42e185bd0821045e35686750ce6187c369811705ee39ea016c2e300591a6e625834d15b62afc34d8ad9055e0a844418e9513c51a6e2ea85750a921a6c34e82db1d211a6e1e084b30baa152434d869f0d1e19cc1338b430d592476001891d1cbd1ea63d485590f4d24761a68003092634b470481f918d2312c5fd85591239306629385ea923b07cc4bb8503878232e415d82a91832247473b86b70cb21a641eb85490602140c4c74e779bae141c34a898f193e24f265cc42f12792fee1a68e0903f231a4625899312ea2fec2e085bd197239dc16d8e8905760aa44c6882112363a5629986949cef0b4c15d80ed10421ab40c8866f09b61ae42838dd697f707f40fc8c4b17f639dc16d82bb10423a244c684b50a6613ea744c5730a1e329273bc2a91236380c738c1371cab02240824e4585c2246a5fdc41917f625a41e680089c13265c2ac89949a8716e41ec49198552246248ac2a9122934b60018b5198e615647438b5098e73a247124c69871a162a5fdc413083210444b44b839bda270a5b3c215078210ac6a14b578ab62cfa5a8c55b13112d1616d8b4381da0b4a555c4291a8a085250ec475143929e62ea85730bdd287618e8bfa8f8f0b8448547c3855e1e1a3d0cb4516ae125c5a8479d8ab21ea2335c5711685000e24980031d6d111e20f843514350bfe157887a842b0f046f341cf8782379c2158c691bad068e1eb83f3064e126a087c46d0aea3952033c00904fe00461e685c880070e341d5805900aa17dc0088257042a07e4625834d02be2de408784470f3a00a42d484db0b8616f425a8e0900ce11140108003143e287450d87bf15562892001c067088a000c17f4067882202fc22640038cd60bcc06484451c9a008400181490f861f1c2368066800700845b18b8316fa2d9c5c48adf039e000a010c1a300411e762ad8e6b1ce209fc04482d305b60bcc0648e968cab1e84356444784ae3ad2087c15f042e0ddc12b821503f21e7401485a9088e136c25a8e09021e254c4aa895f102a2564498846d086a14b432a410f83f2) (ReplayFast.packedGroup 6 0x27421b2c5f706ca16ec3f7861d0cc3206c2d8c2b31c450d965438d370b761fbc30e85b106ca1f0c3d343658cc2265453282a113c209dc3dd82d701da31c41b28e528cc30acc69b8ea48b6316ec69b87ef0b6218743308aa70f55198630e82b30f0516c62dd87ef150e16c230ec257032208722d8c3890c3a3b242ae82a1137a09dc2d882d70826105422f8ded14ad16c604d827705ae0b44122845f05b6198436a864907b2295c2d885e30be217240628575056212d43bd4ec98aba253a30ec2b30aba1872122c61f0c86052416b82d101da0b6c68c82fd0066091410f461d88560aa4486827705ae0b4407682db0c3a1b4c31682bd1d9118760a4861d0d02396424e809708de3b2638a80c512853b1e56482b312fd3b1673e8ad29d8715742ad8a5e9d830acc72f49178552156c48b4ebf9cd2256a75ec2a113793aee154890c9d733ac475bc2b30aba293a758c55d12813abe6f680c508993a9615d8821032214dc2c4c25703e216241114ea3855e216a74cc4b50a62136a74bc2bb10253a5629886949d230f3c08084629d0f0e041ae4e6f88de32346d347ef9cde2a1c74387ee9d1b10642178a2a9d0f156c1598e7d8ace29923f7ce6f150e1fbc159855d14bd39de290893a9cdf2a1c7374e73930e148c4104e6f9cbe39b64c3856712950e261c4835c9cbf15742ad89469cab207c41085751b7134de07d84631d4636d2543c0031c3a0f561ea8a871a6d390e15089c49c470abc43a4e098542273269bc0031a6e33e416b4d95904a3536152891e9a6f0f5472a4d2d8b5232f42704d1f85a233e613e8b5784fe00225a8c10519f12cfe097813305a92ce613b82eb05a12a9e157878a93ef0b444f9c13902090f5600183531b6a040407f83d50f433344004818b04390f562fb83d50f4239ba3eec25703350dae1b585ab043d1e8600183531b6a03fc2fb83d5020233443ec8009043a087c029818302de02dc1b58e2305a2090c75a8e7316ae026c3d0854502922ce21eac0031b6a0d4c3ee83d50c33156c4ab43d580060d4c6da87dd13e6000c1a98db5020203fc4fb82d10fba03b466887d9043e014c12180b700660db41b58e230b5a0f5428386191a32156c3d146198c321ae46eb8e3293ef09f400447dd92fe26544ad89870f4e1734215899501da040407f8cd1043a087c0198d19001218640c186b91b2a20823ecccd104ca01723e4c091001116ee71b8ea482330da41c083e7078e0d82002c5f70009045e35b866d182501f61c083b8800b045c08c807d0dd6104c1a680051c120acc2ad8e430fb21fa456280ef167d124e07081e885bb14b428a8876800b01f43758d1f022e046432a8b3d1896001427f85351d6900162098e5f05662b245088ad3155a2af456b846f04d20f0c002411980fa1bac08b8925078a00242028dc0822f2d44249807d0dd62a1c32a8b3d189607cc1a68119077a16fc2e185c7183614141b081f700aa0bc42fb815f053e34b408b8e090ab627dc2dd8aa705ba10d469b87dc822f045c72182690ab61f245674d2d9a3e0acc6968d4c8b77156c4e782e10b7538262ad8e08823301f4375892518960f9c1b4836d06c2002402a816d0446095c2d480290042046472f855b0fc30acc51f449380fa1bac4928c4b078a358c2088ded07ce1f8405885df01b20da41b6816d1cda14e401084929cdb088c2d480210232397c2ad8e67935e0aa451f4e5f8566291a375c07d03fa1bac0218e411a6a1e12720cc1b07d238d6052800899b3010c0fe8c1b03f21f8469a801f07020ec402e80f319b204a269ac3e5001203dc09546eb83fa34d43754e038aea287269acc1b061e380c1f64cb983fa306c18783ed07ce07e471a8b439cb6112a375cb430dd617dc65c4c7388ea1142375c1fd18361baa634c51b0a4224f25a1cc7303fa306c2fb8b4295270d841c083768fc30f9c5ae80088dd701f40fc81fd18d22d0c3758e3516f209fc1b082d300b20bcc05e844a8edb0ac43bb46eb87d20d84004805500b20284720815f0ab6397c73386eb0fc22a6c558876d08ea051c5c346eb8fba34d40a581490dd51f763ee8a93029211bc5c34e679cce28d421d876c9ccf10d421c87469cbf2b143f48abb147e1ddc2368149086e2e1a704ce6d0f452d0e03e8c6903fa07e41a68d1f1c12104c1598b429cb702840044e4184fe03241b082d31c7301641794e35801209fc06481a505a52d0e3f68abd159205245a1846d093a19f433d866d183e379c2d885f29c130fa4701c081001135363f68abd159234de0a48d3588da2e1a696ca47159210745564d1f932a25fc3d38975130e17342368149023210d429083bb893a0eec2f54cb99d0e3892634c1fd0d252e0e02a8360967f2cfc1598b8297f711bc5494b839576351c23681491b752dee0fe830f19ba0fb23f7c2b315a5150e543810480fb0f1c1a9846316e2010c07c80f5001205b40fb85430446017403c807d1b56007c1f28b0f0bf1124e24987ee8233046449d4027804e07ba5b8c3c71c82118a546c2b31d39124e2ad855914790b7615489ae822f24b43d5893f130626444b6891f02920c7416e8b708007124c0018043022e2a1c492810b025604a406b80b4951308c41084925800e2492543c05906c12a0e11d8a7b82720bc2507c66d1a99248615788828fd70aec40a41178006124c08b87eb0566)) (q (ReplayFast.packedGroup 6 0x12e40c384da805b03fc71b87a0802700b403182b30abe000c187811b078e0fb404983e7082633cc23180ed16e21e340098886823712d429884d88027157c36b8363112a32dc64f86b70026185c448811b075a00cc1bb4b7180060f1c679846306a603fc7488b710f4100b6016800319e61574159879a805b0acc0164c57831607f4110402d80060f1c67984630bee0e2403180ed00592d1674c86dd831600222c4cd191cb200cc04983ed06ba0e041c68009196612e40c58e5c805b15742af8d37128a00b421a892e805b1b74154890d168a004c6eb85070576204c0c88588802717340a486b70d6a1afc30b8c1f0d02346472c86050be2127c009802c968b15b42ba8e9512911f661588e0080c7156c03142ff854222ba031c2ff00c63b5a1bdc5df0b91018e15987d8805b0dec239806300591f6644982ff8fb22d141a98003078e118c07f8e9119e60014719855b19a2002410e818305fd1f665a28003078e118c07f8cf3000a0acc3ec491784ee0ba416847d986a6245c13b82d105d21f625a2cec11d851a3e1c685ac8c3317841d3410f88da19bc3678d47168a326a001c10f00062a3c08780030566256a1eac68f0415000e08783d50c323adc159800316ff157c47346559896195434a4b6785e60b4230cc55b0c311eee62b8dd68dc7016c02c800905e609fc168463b84ae088a30cc10f1cd60f5608783d51d62000c2af888a87ab043c30c4365877e2a62155cebb129d045e08b85ea821f17dc1ea810f06ca0aac6258ecf06be0d841d5838d0d2a016c1a68ee70dc60f045bf863b15922b5c10a846d0baa19bc339865b0da636642f989e105b609dc3dd82d107ae082c180868f8972368a31dce750b9a0f041a68215039e2d9c31d866f0a0e0a1c1b6868f095e13625bfc69516fd3ba62b488968dc71b8c4ba47d59d6a2d6a155c36506be0d941a683d5021e3b9c15587d50dc53b9e24c87a69b5b2b4c638c2b3130d1f4e214830907ad0f562fb83d48d330af438d43d586ca1f4c1ea8c4b06c20e341af83ab0d2a0d3434c8c711b5a3b962af88f89b5b085423686730da61a7c2af890098e3157c4794699869a0acc638426789660f0433686990d521ab413385489a830b6c6d64c7198e23a7c10a846d1a8219cc4c886d30d3d3a7e2af88909a8310ac10a846d1a81397e17b849c98e3157c4474b8d8aba297234fc5750baa17ba1eac7d306ca0d7c001c3d506ca1a7c001804303160882539c1af18e11f4e3e9889305663b623e9c7d314e60acc1ea80031bca095c2ad82fe97170abc4374a7385663b0a3e9c365069a397c1ea8a7312f2260c1e0821508da19bc336865b0cfa38ac3e94a7386ca0d341ea80030086379412b8aab0c7629ca555c2bb1031043e1b2810f1dca2aac7734b7f92ea26544bf898d127638ac74f821495570d7c1b083ab071a312c34a805900aa04341a685f702be2dfc04d82b3157a2b245558a4696ff25d444b899512fe26340a4846d169e2dfc5c584e317193b9e0878ee51d9f3b6c7674ee5821a0d941ea835e84cf07cc133410f821a3b9c1ea836518963b94774836100aa01641d5838d0d2a17dc0af855f120223e408788f29dd33b940868ee707aa3b62772c2b31dc92ce613b82d716720412773c36506bd099e076826705ad2d460828b509dcb04341b2835f07aa0434625855f1126223c1b0805500b20eac1c686950bee32dc448815f029211b45c64b5196a20b52771c46f0bdd39a615987b69c5f1af434884ea963b12cc2ba85b686cb2c741b28e2f1cd13b4669d84da9cd32c741b2888b0abe256a717ce690abe0acc4734e23886a24c20d1c6810cd2197c2eb81a2963b38bc1b28e231da23b7c58e82b30fda3b862af879483470efc23781a29c5f3b4458e83651c4638bc76fce9106a603ec70e84630b86171c62782d309be0db409485031b6138be3c6855f0f4d2c762fb8b1c969f14dc2af8e2e963b3b7c1b28b4f1da22c7447c8edd8abe2b2258ec09b06ca0a847708edd082610a472689b704ee2c7276ec1490abe39bc4f08aad04ee3b72770c14901362344457842904ee3b5458e8e6f11d93b7e1b28b4f1136157c4ca4edd9daa2c725a7c2b3169d37b62e284d8969f3b441b28b4f0abe25fc72581491dba25fc76a893b085626346218c9f0d7e1a0424e846f12d20f2c6f64edd896a3a642f082771db92c761e58ded0bc62c746214edd989e117c2e44b4f9da2388c1b28891085605241548885169e0e5c1b485a7093e221c26c867f096a1ae464f8894969f0d94448842b021a3a4476a8edd02ba03144438c41111a11bc24e8bf3180219fc1978b4e9dbb04345c380b708de2d344468097018a1c1276ac44d018a1112281c03f0252140c0954ed186ca3b4476a8edb85662b4c2b489049a87350c1454ed586ca3b5476cc55b1daf157c47f4ed586ca3b4e1598ed191263b3e44b8569130d3b364b480c50e453b2e2ba89909d7f096c129805c9d7315d44be48938ab6157c44947cd8aba1f32711c3651c461fbc752c2b3150d388e1b28e230566394e2ae855f11b91a562988e9909fe16b434a80d09c8710642158a9a9c470d9469bc55f0aba2222638c5e119692a1e482856b14c9206e26f84d90a6e065a3f7c8970f8715ac4a5479d8622137a3c1c7831c86257a3c1c2b30f390d961b28ebf150e0d9475c45bb8542) (ReplayFast.packedGroup 6 0xb4a568c439083e10d43a14a9399f20024543c0f71899298e53184270876289a531c74508461d8a24bcb7317aa125c5eb42f996c60be45c84a5585660a8415887389457049c095806d02c12856055812b18fe0122481c2af107923ee5498374821f043c1e380fb08ce33cc1c588db07da191c24683e708061d4471a48db861e0d723a8c27d09721722087c10f061e1d2e15988d885b30b642ae855f0ab2236a1a3c71f068e1734236849b093a052c3a587510ad60e6c46647518ea231ec52a474b87860fd239fc41f087210d450a8c7b0e7d0d1e21c8435068e31ec3a5410f821e0acc47d822d845a157c2ac890691f7195446cce53150d1e962af855911591e162f081af096a14cc27e471f91e215ac52c464b8bc2192a375c5c3097238d41f646e388ea329a342c2b30b750e4628084fd07220c8232acc5d0caa169c6f64655861e31742d384d909c2170c2de8c4f01ee3222087c10f07160c7c245864780ae0504631410f8506043a30fc46f083e018230dcc45032d04662e1811888af03b422b4589878631ca2a1c3c116c9126620a8e6e86d7313c26f4341801209f41d342d985b2158c2b288d885b3298c2b58902845b2b6c2b2890482cb05942b2856111f5059656885691205046618783ed0b8a12e466e8c4c821f00142fc40638a0e1362002c5f70009004e5f28bef06562c32002c02d06be00b4009800300c600144ba899512fe261c2b488970dd611b40b281190c36043a0b2c0030026225c1b58995021a010c6f2801f0442169412c85a904ae150c739802902ca05ac5998baf17662c5c605822d068100160318013000600b416c849902320acc002861b07da2ce474d449985b2010c001802d00c6004c62582b3157a2b24569846d0dd60dac110821f003e16942d482570a862204523816b0a4a13fc5d78bf91c222b5a16cc06300263b6a073cc1f1b1d018e0098003005a1c7c18780e7132a25fc031801f0dd60464087c3ed16723922031c97508da1c7c32a898d132a0d340318d19123a09f41de83c5021e25a41a3893b0cce3252073c02d0e3e000c18783770026039c00f8d2d02322d441f6821d16721b8a08cc2d903fa306a073c30f00c6346425c84d90a6e3ad2016c5f7005a004c073899512fe39b4009800319e61e9c1e3846301da3a443f785890c3e1a1408c8435127504660a482a9093a0af448d846f1d99039e009800319e600b474880e705663b12073c35d001201540238c571d4903962d48222805b04640098003078e33cc23183531d2200b4072836d01ce3b3a1a3c41f086a28aa073c0ff19a238dc10f40e58006004c6798e91078e118c1a98119005a3b1c1f683e7001202c421f80e701ca310424c87a7127625a40a4846f068d126607f8edb19a238dc10e81831d6900b6187802d02360ddc022805300de163c32385ac8233000c1e38463002633cc1b483ed01260464209839701da3b1c24c8e510f4d126672884988ed7094c0f446478a6e3ad44ca8b4f112d00ce2368bfa802717dc009803306bd0476158876a8067191c00987a51306000c5b886eb00661e14719403386d625e423687ab05b2186c0a483e707da0ddc2098093006612746c6811c96e3191c5b887a58006191c0098c4b0f4a33643c28d3518360d840fe80550756379400f82570b520f7c01480211cc534d63d28cd90026191c2ad8d349b4702ac2254d3580061e14021834d15762b1423686eb06d6088400f854304fa311462882d10b9603b416d85f30d92351a66cc7a50006191c0098cd90ab6004c0018361071a0eac1e286471a6a195476b4d358026191c625855f11e624044768e0311a1336648e8ed8997311b46cc491d8e3e346413e891c971b178425e85c8923b0c3c48e83ed06ee048416b47a58ab6004c32380030f4a1bac16c861b07da2ce474e861b07da2ce41b583771a5a0874371c18b0dc52dee23a846d153d186e187861a96a3000c5bd8cb88f4b000c323801300c63b5a323c0130c8e0d7a390c2bd0e41191e00182b300263364003836100b6016432381fd16a21e146f282570ab63aca323c01319b2000c15985f7171a224c1b083ab04fa0d341878655123a12e41bb8e9f05ae0b4426c855f02420b6c28388870c8e10d43d247a18b8616fc3d04cd98006004c2fb8d351836368c02187851c82150c1bb83ed06d602ac66c844a9b47000c0098d3505661bac2ad8c1b1b46186c1f68b391d1d368e60d830f07da2ce4371c6e306c1350615d8816967309dc59c808305ad34d600182b300262e3468c8892989b0b5c62682d29a330c3c48e8d1906c209dc3714d19861e247465bc2d7196703dc0044b8d80060acc009806311252d1629b84d893e70e6c24d42d98b8e0f2416c89f305ad2a6e0558e168f0b0c3c3c2491d923a0f523e6c2771be91e860d985048a8734d472042d98b8e0f242a182d88d3b11d454d461b86da0d8410f822100b6016412b8c2116a115262e282d080c70c3c38f837706c20154022401380060f1c23180ed1d2233cc03180130f4217dc72987cd171a2d141a685890c36185434e8c1f0aba29842ba85490f6a36e40f98d4113792dc62af889a8f43000c1e3846306a6004c0318e91005a33cc770830f078e0fb42fb809307ce104c23180ed1d2233cc7728e590292187c342849d0abe02c421f846f11d91b5e29b84e0875b)))) (q (q (q (ReplayFast.packedGroup 6 0x31525fdc093051d2fe6182839b08522fbe6418e1889bb19bc32d8e1880f701ec26e49c394ea32e44e14be585ae362416944dd989e0c4426e4baf87160d725b2c3cb072129362368a0f941e379a469c3c1069e10a41828b648e971d2c2b5855d11c91d2e526855f11a500b63a5802d0fdd0dae076830100f60daa3f7cd370fdd1d2e016874a96c70f042294b35824e04ac036804895c331b447b4a5b80f6313c26d48d5896a36ba38fc71f0aba157c46a48f787822cd246bc8f70aba157c46b48f794b615ac47b4a9394b20c14518445588aa103a481c42b085e10cc3a2486385520aec40647a98972061c26f4455885a10c451b420393a210a44db402d840600b403d84db189e171c2e0886280f7171425c8c4c805b080c01682d304fa2a4a016c203005a01ec2e085e305ae08ec0d2407b85b617e429b8531005a01ec268850704060c040878863077a171c1e68455018a206c5b887a907ae195c32f8c1f0d7e39546eb8d4c90c733e42e44455816a04ca101c5f901f603cc07b820308aa0c7c245805b070a0e4c0048ed106e616b40c38cbe88ab00b42fc807b04062cfc07980fb0602043c001890316c611542e085bd0bc60b4426d82f306660b6c11a8a930b5a061c1b78baf10c6206c71687a90782157c66d49038bf2043c001802d00f6080c59f80f306020ef42df85c30b8e136c16882db12062a4c0c3816b15c20dcc1d583b10b46017427e82e910c62ebe40d8b7196e224fc4c1842912bd2dc65b88e2b1c452dc649a842f12a92d464df842f1359218e1b9839710c52b86090811f06de17ec0758409153b0084534c345127e0ac43a7490387fe00b2431c863012604b40a1881b0f520f5c32b8659183e19f472a849f15c1218e40d87a907b6195c60f8e550576353240dc2b30e7f0a844814203805a17e403d84d1040633e4203840d0b91103e3b8874f08521d7a1a3c2af0e05080e2fc8537005a01ec2d3810f00060dcc01f859d09ae1344079873f068e11542e082d11526080c207891c8e7f17ec08f81210b8e0ffc0758a9308121cfa387ca550e1d1cfe07b80f3019a00fc0798395123a06c4534434781e60b342e485e305e6016c11f8a69152501ee03d873f05ae171413e881a80f7043c07d80f300f6122c18f838506e101ee07b800306e2169c6a4402d821e0d1c5a880fb0c8e12341c2835306e62dc423383cf0012171c16b82cb0bf214dc2fd805b18c616a428385bf071e0e4c2e180370a0a111c1de82db060211a4016809300f62a74313895f1b3a25b203dc447088a16c4431807b07ba196433e849b05660bec1578aed177a0cc44274b71870a0d4c1b84b519dbe387a016c10f088e0d1c07d81270256050c01683011b02387c2338469026a0ef42df85c30b8e338c16b8c4d05a60e3c1c9803705960b6c28285070bf214dc4318a9d0c4e36944b646278c4e375a54ec97f13063ae40304863888e11142d8807b191a0f5a03dca9d10c500b61a380fb024e0d1c07d85f900f6053c0168e1f06e20eac671402d805a289e1c5848c923b00fc6c0836f072a0172223ca271c9a111c48e4b3f85962a4a534c17d04060172513ca69144e2d42534ca6914fa108c50f4a27883210bc5134751864213fa1a3c347021e17e467c8a93000e12e41e885c90bca3a640698c4e868f0d1c0878a93000e02d413b813301e6001c06743d586e600fc02e4347890e043c2fc8003068e111459f8c3b04ee2a4c3a88b7104ee169c26883730b9204841ea4b3f84ee2a4c00384b907a2172413b8b3f16e30b2c5adc29d05a12cfe2d3853706e617ec075811f07ab0a74586407b80f6058402b83d5167d01ee03d8ca096a328dc20b8a9e923b29c420e8a24868f121c1a385f88e7f0f541018a92868f043c00183710b4e0aae26c811989722a4a087cb330232043c1e38cf301f6119c1c588da821f17e40878119061e2d441a383c518f624745b182ab0e7e2ecc21a84370e4d1cfe39f894e855724741558b5b17652d8e74c85df188a2a4a5adc2ab073623645ad849b0cfe1ae464f872096b711b43c4434799f20d1a5a8c277068e0f142f184558ea22a4a1a3c10f02320c3c2438b630caa2ebc22a80ed189a0b5c50a8c4f0596112c74c85070b3a14dc5ad83471d96301a22acbaf0caa2dc45d9839b16a225844b4834f08a92ece2b5888696a32d442b5888e975f2ebc21a841d12d92ebe49f8b91883e24ca5b8cd3712952d8e4a2855d12fd2d46662846b141d2d3e39382a7123d115624d8e8108a92ce61f38da307d9046608c83c719e603ec1f384670c8e0e2c24684030ea233e46264b3384e21bae057828e8cab11bc2368960823317e40878119078a0fb40578c7b0caa247437584d90a0e14dc1e283ed015e1f341f384131b2a0d1e6eb86bf0d021ad43318d37068d247638e89828cab247432a471d857a1c7258bcb170e3a109c4b14b178872107c38c4a1d828604b2099ca2b05a604cc09347c98f92149c29488108f93208c296893c8f87264c293893a823317e408c844b07ce170c2e383c909be313c07980ce8233121c08c811b021e02ac1f783ed08260ef42e185c709b2137c62783250a0e16740768c770f8626544bc896d1d9624fc50e89908f87375c35b866d0f9234dc3e147c9912e2224611888e8233195408c80051ab609c40c680af189e1f241f64b0d99f2) (ReplayFast.packedGroup 6 0xd9c14f4c338a26213452085171491168606f812682af12dc2ab838d0b42136c0c581570afa30cc1ad85a5043e00f4004805d01f20f3c09f8462986716946f2415782ae17e22d0c4b70aae0e34650821d0b4230ca650c15709ae328408d85f8994312dc2ab838d194216742c64ca182ae15f42fc4c7f85be39ea0abc4b70aae0e3463685f7186606440c5815718fe0e341ad8c73001203e423184a11c82359263fc4b70aae0e342fb8c3318da06440ab818b18fe0d6c6988009194203e401e81289943017407a847d191b0024641c3cf08c531fe25b8557071a17dc61981910b0a14f20abc0431bca0d5c11b826300a2055c6fe4c338442136c10e803d046e3a2c6194c73879e002239fc8630e7d31b625b82010aa631b407d8db505aa090c0a08cfa98db31b425b820118e3154c2ab838d06b51cfe39f8d9498db12dc10085530086379411082370b4a06440c5826300f2317600480f70251218e159886298af0acc44344318566223220dcc5d18ae10c420d8a2c94db30fc1b94755885e10ec3aa4a239d1a288c2118a6c98c3177c27e4c5d94e21d7c2128a2498af1d3c20b876698473404208470f857a1c3a605c0fb08cd0006198800097f717545544b7f9bfe1c9a5b1c05300a20bca5a7ceb513292cfe59f89969667143456c4ab78a42148c28d884c950308d41794a5b85520acc48d490b8566242a4e0c16511eb17dc00d48938bc213f2323c2b312b916de35d828c86170c2c323456f8ade16da3b7c2b112bd1c7e2eb8ae10bdd1c2e2eb85d9138d182e2eb84750786182c2f7470980aa123a375c01b01f6318402e835308f6387a323c3091431120e1e083c314e1043e1d783a900b9006e0878483003623d2241c01b021e1bac6d68b330036043c3758ad31502191c38589d50e3e09dc38484828e17006c08786eb15a62a04449801b021e1bac56987090e15191e00d810f0dd62b4c54086470e3f2adc38f8c708c8f191c13b86eb021e006c569876f18e1191e00d810f0dd62b4c54089d50c8e224e55b871f0e15191e375810f0036275456986470b8e1dbc385c2a3130d1bae52d810f00362d3c3758a5b021e006c2af82bd0e160acc64c88928dd7296c087801b152e1bac00d810f14b62a5c00d810f14b61dbc15489c09393390c20f8a6a9383270438f89c8969f09dc1388a9785663a3a52dc10f00363b5a087ca97021e09dc52d855b04e2392259fc51d127d23961588770821f296c15988e50ab625fc52d82bd021d2bbe4b1842312692b8636183f4874f177c1d34ac38b72114a472ca9711c923f663d895a91cb23942ad8ee88a070af4382448391fa03ec1e58db305a6119c242848305d20d74281805c952f0acc52d4a559bc21ad2447c569111d23c652a8b4e823b04744bc48e58dd6296c472876f0e3e156c2b488f095270aa44184a87855220b253ac2f3048608fc27f4a5b803629665268ed715a529362b4855b120928c623688f70d92321a4bdc2b312f51e2615989568b7716ec4c1459785661e22126cebd129d089e704897880d301a42cb8227049923962b4855b11c9285e33186b4939711ac4e54319863213ea4e5cd8b08a523d6561855f11e9270e2eb83c308ea182c2f948fd800e2a1a477cda10be523a613f8c4c82cb05942ac855f0ab623f2471cda90939237e23688e88ec311b42378760917f36fc626464781f6352c2338647144d228e21483091c311dbe07d8c5689bb13745b145dd8bba0fd2016c0550919006e00d802c8ebb157c3f8474b975e119a00dc01b0e1303ec62e465b9b3a23b219dc43714490aae02c83b484cf0aec4154119869a328a087cd970edd01ee6ef86568037006c2fc802d00f62b2459f8537057621ca03dc01b005a17e47728b3f0a6e157c15d8800803700b4087801b00f629d45118a8f08da10d459f85cd0a0e17ac35a86bf183e1a044e1849d1932052c3ae407b803600b4087807b0abe237a03dc5f9021e11b45bf8b3f0a0e14c42af88c11cae238a00dc07b0bf200b400d8119157a2cfc29b82bb10d904661e08e610bf209c4236871f148e241408c8b3f0a6214dc2d385a915ae22042ea824704ce386432b8c1f18d617cc32d88f684cf14dc23683011d560dc426f85fb069a313c526831f067a2bba00dc02d00f617e4133810f0abe23144798b3f0852141c29885370b3a375c47787ff0d6a15d460f87b51146326422687090056006c58a426788da1c7c2af88d108520aac29885a71202175434f86cd0cb2099c19d8e188e3f11b41e0827108560dac33786cf11ee326c32dc0ed05b6076a1b5c65b142d0cee1a6830106e10aae214827114b603b447b866f0cb6386418082aa80f7235c087874b00f6141c016827106761c7c730846d06d61adc6eb8a4717f2299219dc71f00f600b42838271067610a41b586b71bae23621b5c3c10cb219b41eb836b11ed0cee2ae855f117d01ee087874b021e00b4138807b01da359c19d8e6115c22af452c8a3115260e6c60582a902322a5c6f989ca95c30f045708271142f2fec1ec433b8e3e043c016827100f60b6407683c108da23dc33786730cda1ae432d86d30cfa1a7c50b842918460f5c24d83010676046c6eb8a60942f359c2ae8a19142e0aa446a89a498c7024c6494c5d84e2315e6278c46967f2cfc13882d701ee30ac6234c2388da2fe2605c4291a9e)) (q (ReplayFast.packedGroup 6 0xc3c02d87450bee2014460c405102a22e661588b781460a3a402c3230bf6201401088b39daa1cfa1fdc3fb08063112402c887056623423a2c5a902f110462f1801082f3075c1a881790b5a10446c0836d071a152c32984db0e8a02bc61580f916691d16024805300a20bc42fd819702d61d140e682b30fe11d164688901101622f428c82df143d10460bc81d706a217dc2d6856d0bf61044459867700920c3c45a818d0e8a07343fa88010ff6202c3fb880505be10ac28a8ca4916b375426d48b3896e155c16588b0882317ec22a873f0cee0124187841109b6065c0b581cd0fe20acc40548b18aae15f4104481589b6171425c82910ec7028c004458f918e10ac4604455896e155c66384da88230d4418085fb0b8612bc2de84b9096e1a9c004858f08c23b542088021088e230c44388c1118a22c42eb83c308a9163e2c7839301f235220bcc1d70602134426b81791b020db4024805300a201540368d1b05e2236c329873f15f237d42fb83c70a0e123423180ed02420fa42ce84130aa607cc3b18dd716de23b423788f88ec71adc35e86370c9e354c45888b9116e22d460788b282f3135c0bc85479a062edc40b440584e609d4004417982f22ee426b84d103ae237c6ad85f70a0e1674330873f15f20d442fd84050a8e0c9422284470ec611bc54c88ec8ec730045888bf30ec60cc43fb454795f2178c2e483cd001205f40d8840901962472202c73f08d234d422284471922101440a8ba1178a07444054405880a0b7c5ca8bd315ee2ec40e985469a6b178c20385c895f309e457c48df89a2075c024805300a2015403682f10bee1cfc3308311191e30246538cd911bd329e024805107ca0f7c59a808908c2042a604c0c91811323e245848d19c603e4604cc8f1be9237e46f8b6e9177234447c842911cd101645c857511750ffe20283ff0b9111561348ddc82f32ee426b84d103ae17ec01b820f041a05e4029805700b6089411e804906460dbc6ad85f7051a1cfc33084550b7e178c2468445088e118446f8000977316746aa415782ae154a0ebc1d709aa135c0c58195008617dc39f8bb906222ffc2258e4097ff02f40044b75890e0f1c5ba4bd998122f642f68c0497732ee41e28d6697731cfc2f18d8d00112be613d8008943f2ee457c81c9174d1d1612081b688731d143a08439143d1d16219842b0e892dd6243846701ea12341c983850b59163e1c98ce300ae163a164c11f024203aa0ebc043194e0b246c088db06be016c02c838b078e346c17884630bee03b408f812101f20fa400484b909b616a410e81f31b82172c5ba844b0bc6075a5bacc7b0cc22dbc2378a9913fa2aa4556857516e92a661598d40859317dc1bf82c9153209445ff8e41097239725ffc3e50896075c2f185a909b617145ff4cd9878e119c0908d7a9533329c0218da1007a087454c8c078596301c2d64a99994e08741bf82c9007a134454c805703ee0584720800907ca112c7028df503ad2a66283821d1b9208440bc828d14d20d1c39f8661056610d46fa8455064a112c2df83e90242119c24386550e4234d45f984e9175111561b3829e881f11bc54c433b88aa103c19d8a7c980f33f410842c985920874128837f015616a426d85c50b7a2ffe25c81b71942075a164cca7008636840f98bff00b6084416583110bee02ac63d85a7173a0c941ca8469090e0f1c2338dc101da172c164880f10860abc496480f85660aec40742c985be17cc66082c897ff00f42fd837f01562ffc1f4844306fe02ac2fd803d17fe0fa463d8c0708c2075c06f812701120304085436784760d9a603c4871b5212325ffc0ab18360f7c0fb805d029e03aa5cecde9052209cc004437f80860c420e0ca110aea2832032c46d08de19541598a988003301c5ce8bc117fe2fcc5d48b1118020dfc27481c100ca0002653cda1096e35542a98def0bee36040ff8ca7001239046f48dad19b2112c7028df50e7d36b66f480bd0e7d329e6c0803d0ca60f1c02e8e4101ea0f9465384629b5303d40a781269b4336846d185a50439368e11e82110b3a0b2a6d0c4b70b3a136a078c07f025203c402e4d9581e202740a781249b1f178c1e68d8d84f617226c5c3c308ea32524cdc5f1133617ba418c83108da20ca5fcc2b316e1125e4a7898312be25e449f849717f1353e15d82b3103e14544084d4d825a04ac0a7810a8b632dc41598b711a0216c41578429109d352609f848a93371ed416f899d08da266a69bc04306e51cbe39484230e5d2ede054829296ff171c14f4b7585be38f41644b6d96e20acc1508203840627125a6c5d513b9125e4bc847512d90e761ce834885f3125c5a682f916de0a2432a476985ea0bdc5b64763973a07445e042c585be0b123b0c7610ed211d43b14b6f96de0bd417d8b7496df2edc17b8b6e902f1bcc69648158566018415d88150832205a1a3cb7f1bfe0d1a378cdff05761bc269acca505be1c42696cd2d054a0a9c3814d2d8e720ae441e46f3857a0aa415d86f29a3321ac157896c9a032194157895e99f70b8416f89a295d703d423341d985be0b1466085f483af0a4c39f41cd95d607640eb81cd15d133ce04280870b91337666c81288e1717343854cd980aa01640b04cbf8052054c0154135826a1232338c1530ce132e613d808d11a9329e09a812699472f6417a8bc29943) (ReplayFast.packedGroup 6 0x171c1474123823e000409182c90bee1cfc13b85a1123a137a2d0c2771992062c16b812107bf306c1f641238bee048a17cc29f027a033a091c11f0002046c330812309be170c25b83ed01560be2091c00119920f7c330811f0002046c17c80ab02450be65348347086a2b42091c11f00020fb41f783c5078e0f2422581230b41070625b8156824704dc085411f838217dc17c8271023e311c1478121031a1c0208fc2710246047c09981db05ae32640a78d888d4b2d4421a86a4969b104461547018ec6049a17cc1c10bee000408d82c918da2dd4283873f0b620be426f8b4d0b7a12e46e48cb505b6002405e8701068d0be639f82770b621984283804304320b5c16880fb05b60dfc38085cd018a0be25bac4d909c2171425c8219196d2d362d4821c966b17cc6438b4c859317dc164801a838317dc0e0470980a21c22531c55f0e3d27b643f82af13211c7e40582af1135196e2eb8bfa838300040e0865b0b61070600081c10cb722dc6bf43df896e154c2ce84d880db01b464941c180020704164c4b709be136466489ec83831cfc1ef8001023617ec32d84df0b862b4406281c10bf60b2232dc73f07be000408d85fb032e2be400384b914c62cd46f981c1888a19841d383471a020d9432d82df0e8a27f40e0871e966b1cfc1e880c515a1298e0cb816b000e1cfc2fd8a63188a178c164c44505922b461d3834685930b24231813f827e29de513846694c71cfc33085bf07960a7c22282db027a033c32dc3a71a022d3c32d809314c603ac0a18da494c7157c476465b8abe196a458c4b71aaa155c0b688b0943f1fcc2af88388e030aec15e8ca50dfe15d438049ed8b3a154a1efc5f7000238341ef84b70972010c000811b0cc20024241837f05662dc41d34483879e03e43a589ec86cb120c1b249ed88c6203e07c800887fb120c1b28a7687bf000426f821902ae065408d85b100860e9c5a783df055e3b221efc55d10b50e9e159880f057620842ba881e86ff34045a7837f055e253c49f88d312f10dfe437884f11a6216a000c37f061e00042fb83a70036012425b805100aa33e44f6835b0aae0f7c10380af1a3630ac1fe8e4093db03ec1e3846317ca37d424643a786fe00041d3819504e234ba1d3c00106fe17dc1d3818b11bf33e446f43a7874e00041bf85f709b6171448ec4b911bf002472080a507f90e9e000837f0bee135c2d4821d03fa39041d388b987ca00241fec0f7024e037c099437f9b0200042fb837f003612dc6aa83fd04e2167445c84da8d4b269c4d6842b136d0ff600085f706fe006c6c083df9aaa167422a43a784ee1cfa119c84f10ca10a443a4179909e21d41cd885a800317dc000406d814630aa000c001096a14c474c806d02f20d441d3830f0092014402a806f1c8216b4003818d0af2236c66c810b166a0f8c11943a780023a6445b806d02f20d4400085311d32065c0b7816b062200fc1d3825d0b5a15fc39f85e10d4a0a7a1d3ce9902d612d4298805b0b021a54630832082f3000474c818b1c820dfa036c0010a623a64036830f07ca0f7c1fe83510092014402a806f0b5a15e446d8b35074e05e40cb43a7800e05bc08583a716ea34ca1fec06d07be000425a8e99032a08ce39f821b8bc22be42e4406d800212d42988e99088a177c036821b00de09742c0823309f901b600084450bbe12d4298844d1d3201b40ca818d19320d442d68581036a14041fe88c1880a1722036c001088a177c25a85311d320dfc0cb800702d632241fe8500800317dc00088c100d922de0c688b3880a22dc00444d185be26620bcc405051d01b6000817904260d442fd84d1061e012402a806f064616b42b68677096e115426d8653032e05bc0368d7b004202ac534406d8426012402a865302c201bc036841307ca2cd422e873f0cc237d446f880f9a9e203c16f8ca48e8b280c23789fc89a300040bc821306a217ec268806f04ba015c02d8237046608d419188b300421cfc3a28447091a2f646a788c5927e0abc42744d182f2084c00083510bf616b4353873f09a2065c0b581cd1daa0084427854785662042268c73f0d4e17ec26d84b91daa2ffc54e40018b52135c2a385f709a205e410980011b020db4024805511b6194c39f83c7042601240b0806d00aa01442838af91bea172424685cb08c603b40908d7b0b3a104c2a981f30cc2231446fcb6f08de3462462c5eb0d6e18dc6a9880e8003000439f482785c2209a461c20f11623552000c4d102f2084c000830f0092014402a806d02c22be46478df51a6619846538e41000e042c50a8347056619545b741b195a2298a000c179042600046138ce709a2141c18086610362111c3f5855f169d2016157886a8fd7375c35b8659053a0f5c1df8a98853b0acc3f541b195f20c4418085e3082234d42e480091a26032c0628409077a06c448e8a69068e15b421a8dd7194a018435b865905390d9e16f89f4853b11b41eb82df13d9000626b84d100022be41b3817d00120a7411242f98bd61ad460f862d1531089604685c882c3014c02882f08003135c268817904260d442fd8ed5062200fc3a28325088e198457c829f0b7e2ee4000817d001202f40408089018e119c0b0848705f10006106805700b6089411e848d0002118403247458bc62be414f41d785661fba0bcc1d706a205e4037804904ba))) (q (q (ReplayFast.packedGroup 6 0x3e42338d81025501b609180010a6e12dc0368133861e1362036c001024601cc29b83ad096e136426d88b11b020da41aa81330012365402e867104b601b2099c2530afa16b2039c123000214dc00d84b709b20c3c2698a69089a13e413b8537096e136418783ad068e002417482eb01ee10440998125064a01cc6aa857b0b460f52039cd8106d21e74039802089a7006c09180010a6e12dc26c83ad068e33e4004809d01ee0b5c0958127007e0db46d8857b1aa9128e05f80088247000429b83ad0246064412b861d09c2136c11184b7007a17dc18888df1b46301a091c5f70245125e25a81258bc206bc1c8406b80d60122091c4d30002125c29b83ad096e136c091812511be22c40048359172a2ee4063848c824b125c00081230a6e12dc26d83ad09f2390446f8009015631ec4588bb901f20d64251848d024a014402441238a6e12dc26d83ad11be048a378c769176a0bec5b946a58126287232dc685122916c618884e08b430b3c5b744f98e1e23c224bc49709a7075c46c4497800214dc01c437f834e05f2101c0c105e107262e6865a82af13e42e440e582820bc206fc5e10a0101b6011807e80cb008c0f740038d4a080a000c00100da000c0ca8c47032a0392001c0030002037c0e780ab00ca04ac09683ed029e0f1c1e4810a80cb01b4001800100ca002c00480a5011204aa06fc00300da00040e780ab025604b407b815701be0fba0abc06501e3002c00440658b52281a005c4b90316136a001c06d0e7e000c74c818b19720022001c5f7000201b40e7800b0e7e03c4001821f05962ffa001c1cf0016000c078800100da019412881570442078441088b882af0b2c10840f1800201b42d4822309a6135c756406582ae125c11140038016073c39f806d000217dc636800306e60eac2d5821f044605b40fc867118b9000e001838b063e04a40a780c50919002e0e780d50e7e01b41098001021a1c0410f82231b9205b407885f70b62019410881c900a6015c02d823b047a169c26b8029018a1114246800a80cb01946aa859d00710196380806d0002087c0fd84b7039e17dc39f822302da04343788d65018a169c26b80650ce2244c0964065888a16c433081cf01aa01541ac802900ca1682078c06d00021c0410f81cf0e7e17dc63681f9018a16c446280f11ace302c1bf829d08aa0aec1598d4f194e1faa078c00100da073c380821f0bee31b40fc88c5044605b42d3859d01e1120e159865481e3073c39f80c5064a120c0788cbf068e0b3c09440f1839e002433880f089070e540048483090d231637880028e031cfc036800104a21c040728dc70b520c4426c85c50b7a3282410c1cf0e7e310c06284450b5616a440cc02110271154462470180da17dc63686610b52359c3808c0b06fe0aec159829d08aa206441088d3102522e62d58372825f04bc085479d825a02d6094808301691c065d780028d1f03e404e812a82af062c25b815703f63ab45d184d700121a3c6ca86138756184a378c38b063e19c4094440f96f6103c55a468f9a6e16b4347854f19a91ace1d58dea892f12dc72e41c997460844029805b047a072201cc4b71ac9002e01c800a83930ed42d640e58442039426d82cb096e0d0201cc5a117b217b45948bd500722bda005cbc5162a2eb459881c900150d1e00480f716190d06110822304a20842036c06d192201b40008341061e125c1f680ab039f073c1a34497861e170c756434191721c7c2b58364839f0acc378406d839e0d0403681cf0d660d0674c84b50a621cfc380891d032e17840d9829f0a0213f41c880cb081216041a082f0839f073c3ce806d80da125c696479d839e1ace24b86f300db01b468144979b2e2edc13a8c2a839f073c2fb85b088ab0aec2a341cf8bee073a1b2cea3129d073e0008661039e34041b2845514c62d3a22ac455069a0d5c1d383c108da150c4fc8a0e874f2e2c4bc4365839e0d9446c437f86fe19821b2c1cf1a021cfc00084b716a21c7c1b2879d172a111418883a7055e091c49f894f060a2eea1d3c56b10b50d9633081cf1a020d1c39f86b3142a03b4062849706ca196c157886f139621aa0e7c001117232dc1d3829d0cc211541a683571a9e0aec15981cf103132de45c829d0cc21cfc000801b04ee1154621835506ae122c65b83bd077e3abc54c4cb78c6a353c6eb4a1581f61aca45cc2bb05661fc42b588128b3f11e46c944558b3e11523cec4b70246136c2ce8d55142a1e72359c01b096e22e435984de9173006c45c8310996b02ac6f14ca7860a204a648c8b71a35323e2bc8552991316cc2f941239162047c1ad816d0245285608f835b00b6016410480070216285466e48b9917233e408f80fb05ad22e61038cf911723902008c5df0021320e6138bd297b32f645e54c618cee16b2245c48b063e30060a082d297f703dc051812a8d1f0eac3474beb85c20b7c44e4be785be0b1a5cacaf91729167e6aa859f06e52f665f385ed17d52d962df8b6497a713fc6308c40977303e46414ba1846208325cac3cb1be51d46630875084bb016c12e4b75846208dc2a94b51896e16a46b242ab80a20aaa588c137019d097602a825c95a305b4107491d82de065a380c007032d16865978b1117ce00e460042c9896e1e72091c05b0411047e25b85530aae15ec1ad40018002047c09180af07da) (ReplayFast.packedGroup 6 0x1f5450a898d0ae639ec17a859a943728540c8898d09be12bc6014755864a2fd23a1cb0517d91d0604d83dc8c47391c15082b313c515c62b88ad90aea2b6a2b8c5710ae62b5a045c08b0501186629b8cbe8867155c2a8823d0b19109e21384230ea9109e30c84270866286a30cc74108321d0a017c02f0c4513ce1e38dd1087a11e42cf8d0f010613cc2568ceb1a22317c13b86191885308e0408c2299e3081c0be4ccd84d20a2a650c13905e52d361378b4c978b0f2c6a84b8599ae340a592c4151b4916be25785af1bb6154a295cde30b863572278c9691252123e16f862c833f33340cf440b9a12155a203c243028204a417880fb164a101c2fb8cf0880f090c0a0812905e203ec7108393091e03dc5c28579001206cc2f1827704860e4c205852b080e13c25c2c243028204a417880fb164a0e4c2fb8ca0841712dc6f184f71be205b410c820a89eb13d45e246798bb6198c33c8b849c13326c702c6cd158718dc3368ac3058d380e0818109027611826ffc0071da20c52043c087001137f6211831d1c5e327a6ddc26f0c312cce0ca8b9c8cb7020c08245bb8cb616ea471c46d11c52b3624e8e8108a11c4e2368dbb08a5194e2ab8221071a194a00ec01d0e262ccc290851515992cce3898b3315a937ce4db82a1127d2cce26187131665352e27183f299ef12fc6f1497184020882447c88f12e1302e2bc8a06956715f467b4953880a0a423e7c0c900111e7e04c87cf012a254a04cc09701321e7a54aca9508de2aca582c327067a2c125a8c53716a1273e1e28cb8914b10fc6b1473184ee289a177c09d1b550afe15485e10b82302c1468d970e620afc419818f114a0bbc2b489ce9817178432d4a279a96302c6008a269bdf05042464ded8402155a6f4c009097e081c6f1c3570aad082e022805300e2316c1054de186e20dd46efc071008936de2e285bd053d28560c88ab48a13020c50a401d803a36dc2848a4897c7059c2c6838d0aad2c2e1aa8d1695ff0db402449038462383a27bc4b709bd022613d808905360b4a0abc4f702ad1e8613c87a117190a666e08210811b0a642e4808d18360f423acc16b001113ce1b48e8689e313cc2784439807a04b2193c32715fe0cc45f14327864e0cac585433b867610e4481843b086a1d626a4c2bd0ee51c5638a82b1057a253a4f7c2571a91267e16f89ee83770b8416f899e830306ec0c081f08e2b1d4c15987149bab0acc40e4dc981fe076a594c5791651371e16b813905a136fe16f82e11339134617084d09b6b03bc3054d9b9b36386218bcd65062d36c61e2837a9b5f064c55a4b13877e10641ec4529962614a25acc5c10b8a13ea590c1af03dd044e590811316b136b60c78bb69b470c3c70a8d5a9b43119c5ec8460842f085c11a8e3b05ad36566c48d8d83fa347a6c4c00902022c3223dc35308f611826c0c4b7040209fc6948ce705ae0e34080835a9aff08040268d6d844201bc0234d678972062c6ad4d49831e087266cccd9188d14162828c410aa11b1e1c686c6984b3094267480585662012667cccf09f9350602082229a6b0dbc0234d2f8566258a677c7d701321eaa129c253035607ba423c42f108d337625d855299b30804103819899ab09541114cc9807a088a265c3c707d2119c2658460998f07f416b4cc5832a35b265fc19109b532e618783e6996f363c0044ca786ae387a600c13b180115be288856e8c0b11b43024ae18bae2b842f94c8f88860fba632cc53077e31925bfc4bb191d2d062bc8d16966f16fc5bf4b1b847a084243bc5371a4d162e0d781ea8a57162c677858c8a532c6c59b81111681147628e85290a5621e428788768a57142c28d887c8a53145c291852915991476295884f10f61474441452b8a562924292c52515a914ae29585129943090c2c54c87896e321a648ccf30161321e5ba85fc98df37041044c5d82720b3c6854c2787160d6a464c5650ac223221dbc05100b20eda603c26b058d2f6609d810297af13540ce423982e608e40da4b1181122c425eac46f0dcf052c0a486e6956b12d455a4bc5848206ea5ddc2a9056624325dac0ad0525065e0d98196975b1014004809f051d2dce1df84191d520f625a8c193075a0a445a7c09f00112cc60578c928c07170c3a5846289d7180c2754b29897613f258ac1f30d951b4634886d0956b14cc26d4a9b8326340a532cc1503d5298e637845294571a4c5864a1d93ba0a844c84a15824204120bdc20d041205ec2a84a0f896e154a503c4bb1a5127e61a685509397153c1ae491d81de331248ac269058d139e27484e6922710d46588c9e91e309a434648d38cb2314a462cd2904021522410c04306e91e7624d8d9f0be51da60c7828c8e6b02b42694701857a1cd231dc53709b5134e22183e88823063c62343d5829212721a3c34715b6158c53243478ab21574533412388da321a036c553184e1412000c0010a6e01b4039c193116901b6000812300da010c0c8863a80db17dc0008537075a01b41ea800909f202040638a2a80db048c000853700da0c3c54d406d8002048c29b83ad00e613642e1806d00122ee407c8467017e02ec1a9848c80e7000429b83ad001202741a3806d800214dc1d6800900da01cc2518445088e02f424382ed0822103c67d8bd688230acc15488850abe246a1eac0010a6e0eb43494347879e)) (q (ReplayFast.packedGroup 6 0x28fa687c3131aba04046f44cef856624da675c2b3005d32c621f8d7a94ab00f458d43f187e22952097c12f02590d0602182211b0a094412c8dab025639e41d58d3706aa0e2c1a98ca9068235c40024ca9800e07f40974c9d80f208c413148938366224a153cc9d0e9e0a9c4db4c9d85520af43944c9b85060acc6f9456f896615ba644c195116931be1df8ddc98d30b845924ae582922c920e3c1c715c930ee18685c31aa130b620c8c52984f081c16b4b038402355c16a85c504ee05041998d28956f11bc1dd496f8aa2155c11e8c6e90f32d041a68c128d8b0c3c70b416b897205ac26d46558d8a324a1b2c6df06c9191620786218566149632a8b0312dd147e28f8ab70c8a28f429688788a3f147c52485251105147e31086450a3e213a145c74101360a2a089c1131631204615d8810811b2fb404647098e1212b222cc459184d305607789c298070aa43f9424b848e092c483482f905e0aa4152886a905f20bc15d89c697db31cc2e4483597da276415d883497db0aa4152887a97bf106421588668493220c124880a804b03640408025019d2f7625b8bd7928e10ca1f1c3e318752e366f6838d1a511ee60c88ab5096e1ee203fc02302b201fa5b2cb3f0c7b0acc31e4b3f8efe0ac44cb4b3b856624f2114c2b312f907d60c8887682d305a411481f4966b12fc0ff85529637080410f4b05831e0a4a089c2f705b60bd40898b3a93970e344e54b0388ea258a57ec4bf1cb5231e217842b118d2bee47f8a638ac2241a210c2ed19f22f921f8c3f1036228dc210874e905b20cc41e842b105929560d88767145a10dc54f4a51808a0dca50dc04311f5285e50b8a5f0ad623fa50bc5690ace23721bfc1ff097e0dfa4ebc1ff02f9270665c85c31ab5183620e83c308d618324cac56d0619264e2ea846d0be5246e48d86b6931b396c452498788d20f52494c2df125125fe57c8009097e37d24bac46d125125a661785508fc319d4339863f0da61f824adc5590aba25324a5c559005d185616f80ef193a185460f860f0fc11cf60fd85548e231c4439e49478b0a345a49dca63180d24a60778e088f5b39a43cb479f85be1eb23abc18300111c6e3cf875701361c6a48dc6591b99025648d8cef012e02544af491b8ebe1bb404d87268e7b24b4158873c91cb23944c148fd85be1f866448be68fb331a459f47c38ac225323d3c921132d1e7615989468a5314a43a1ce010fb20af43d5472590f61c8e157898a8dbf0acc74b45b98b7236622cdc08f1b4111e623c859a8d73275c2ad89de849b2eec1264241849e095402e41bd982a06f41208a0e8c67064436b428b8c660a2a31ec2bd0e4918467428988893b12742ccc2b30c7916563f0893689e3396469582df122912763bb82b11315122e2e285c10b8e370459e8b1b09f911de1e1847507e511c6173862c885b17441e1846b0bd6285c1f9442788de0e6c52841a3882e068a20dc5d71dc50df62e18b648687130c4e0433981b231220b8c17117ad04de09b8ca880e301c469a432d8716122a13dcc9b1669089613d822480d30df40344327884e106a16ec279171909b629082dc845731046168372844f165c113414d86da0c4a0a2c45d187d04fe09f8327066a0cb41948afc827f04fc0a2833f06722c0a0a2cbdd06862bea09fc74317bd00c605688a4805f00c44bf8995005e11bc23b40e78002166a017c995027e17a42cc802f006225fc24e814501ce19ea0a2c3f1132a00bc018897f093a19fc33d82a90d72307c48d861109e104fe4ca803112fe05144b4841f08de04fa0a2c42d132904fe4ca802f006225fc6588dd6805f2654018897f02961c8c3e188fd127600bc2ca8626805f26543e188fd1276375c35b8637027e00c44bf879d130e05243d38145029a1b7c238846d12ea0f2c6d984630ad224a407682df17ce354c652826d045600ba49dc79d130e39dc4ca48fd92d224ec018897f08de1e744c387c3132a148444bc2f70c4d046624d811908a11e76018897f02921e9c3ce800113251f0e018897f02921e9c0a58723132a107c21588fd12d11e762c880310bf11b860498e588bff11bc3ce45b99b3e0f522cdcd111b250b1e236879c827f11a42e6803112fe16642cd8e4b0b320fc42ff85f30d9e199c398813f006216641f884870bfe17cc36986810dc224a436786670d9a18dc07682c70b720fd209fc031027e121a398c3bd07e91b86018897f07aa1e9c13b8731003603ec328c3cf0c832de416b45ff85b60bdc16f8e45125217fc33f86b90c2326543ea8a73131a327c49d45ff806212744bf459b883a24ea2ccc477132916560628e4488ef25a4216c42d0e460aa4062891a885b0af44ca43a5829610b424e4399836605f2181c0ab01d50b9652a85ea85c7110c63c404f98820dc2018c5f7132600c42b1894a8063166c3ea85f71c4a264c2b28897142a26342cc859506c626542e684910dbe1b8449d85ff07320e944ad842f18323a2403086b70d7a0b6c1728e4505be0b8c32c866d0d2224a4308804f04ee194432082d301da1f0c23b8e190d5a0c0c01847c3942a2634629831d0602286a2cdc7c30b36256a3e1c7d50bff17dc4ca87c31276264c2b288971c4a173450a8191131a356c2b985c3095e32e46fe843d12d1166e2fb89950f8624ec4c98565112e38942e6842f18321af435a85ff183e) (ReplayFast.packedGroup 6 0x1bd637a85170a5a1d2237ac6f50a2a1bfa33bc0dd03b6141c33b86e1875a1f3a33bc1db0192151c61581ce8a8f141c768451f81ba076c283844d08960c3c26c84d5819234ea06ec1db0a0e037414bc3ad17fd03760ed86e1011a0314192851f088e111400085070e76135405e80c11856002405b82cb031605ac2a38c31005203740f085ad0cee378c1e882970de1151e222850701d630e46338613039a00842a3409f813e30aa39dc507017a3b42370c1db0a0e185e26c80bd1a75148e23783d48a3f141c1fac30f0d8a13641d2c4b91cb50dae21f89ce811b0dac0ed84b50bc2141c1c88af9036602321bec05500b2057a1b5c1db1d322be425a850711aa363c3ac87c083b70df42fb88cb06d61dcc1d281db0a3e232c63b851519dd0e9628f8515119637d42f485230a3e173c28a88cb145211bc4f28a050f89076e46581db06d7147c28a8a3483b7076c465875b1196147c29189c903b60dac3b2859904ee26121b5c76508de0efc2cc826f06d619fc36783a5091e1cea0edc9371196148c4e4851f0b9e0fd453581db19321e220edc46f0fa205241ea88ef0cfa0acc16d861712ae076c64280ed0dc10fd628f8515119637d413b851f0b9e232c159899f08de26143d183d50cfe199c1fa499f8a3e14544658a28930b0efc23785cf190a024c7048da70d9e195c20d86631a9524de46585231392232c28f85230566173c49b899f12ae29ac64c846f14721f4249bc51f0a2a232c4c28c99126d281616f8a38930b147c28a88cb130a0b7c3e28ae51451261628f8515119627923f2c02d14a11dce28f8515119638323adc2bd0eb5148e28f88cb018a1454706451f9196147c3b98a050a460acc4c28c47030a2eb46a447739196147c15e87730fca388c4d547e59196147c56082bd0ee60b7c53f82b3130a32643f28149164a03145504aa39b820872390c2b30e41259e15989669473052447748cb8a3e142c2908523056624e469e856911951a7634e8ab08a47147c136c26d0a4609b451c884882f705ec2aa4a3d983617223b0c761056e1492016c051005928ee60d821a91a7234c36643f5877e0fd2517c85d083e217a510c1fd04391f6617482eb00b91dd613780cf01020a3a28fc7d90eea28bc1be857f0642147c51d85071442037a517c7750a3e28bc51dc1b3175928be2f0850709fa288625e8bac9413108c21d86f8903b306c40e4929897a24a24c4c48d0276119a494c5c3103b396c1f4481198e611823f3c31506e11aae51484191441147e28f86aa8fb3147c06286aa8eeb147c15d82b31022148440e46ab85760af437e85210de9147e3ba80c50d56031428f47c18b86102406f451f835e1784283851e8eeb06bc2f085070eea147c355477985ba0022355ca690a42166234bc3c70d55147e1378697053e058409e8cc3004d0c0e0aa830286fb147c159837d186e1f623bac0bd0a0e38f23a3c0830211195615b87788b270acc4c0437d8b260df428f80c50caa1dd22c9c52706fa031428f8747186e38521bec01d0b260df43ba851f0cab0adc61b8988814f029c004437d8b26178455186550fce147c51e81af08460df455c847515c224a413b8a0886fb164c28f81af0a0e0df46dd8e048b270074293859314511d9615e87648b27149c32a851f0f8a395472b8a2f08ea164c49480ed13ca09dc3e08d571475395e0d7850706fa149c2ca8dbb817a36ea2c9c5930c152b8623a83c3053e0b6c5704e4b8b8613f232ac51f1c9619547024e4b8a3e19547254e558a4e3832729c0a507bd39460bf8d8492cb0acc4b24e4d85661e8a34bcc471a7a09dc34b85b69c97149c6774c379926020461b4e3d82620492702c2b3131136b623788ee986f1aec68149b384de324c4d6cc37051926ae159898493530c5400f4087810e0dea4d3c2711aae03dc70742a798ee0a9a4d2c2e7024611b40778e0493331ebc4db8a3f1be60a94427856911a225d62028768905315a446847af855238f41538e671be636b426889990f5e0aec4148975015a2c147234975935a25d44d581490b9a269c0018b2511de26a423489a5079635442ad89b29c7b17dc71e4e49887a34126d6cdad1ccd26962b389a49b5b0aa41538df3057620a46d68e478ad2227a6bcc043025113ce6bc84f29c8b08e45e9412f9c42010c0974e3d9c7a390e73382a90ac226d271eca3f1c7715845244e0182aa04dc09348c985760aa441447c19c02232451e47bf8f821efa71ac4750c4d38ce2c1858500b938be6e0820e9c5b0c4c1ef4e2b889635ea51cc51714711d3615b874c9c4702b46494e0d857a1d1a51dce0d0ab228ea5dacbb51c2306245d64c3980a630e26f9ce111be5056e02a805902b504be6bd83e9079204bc0954e2186260fba61ac043025603dc61a8d709c2f07cc6f24d4d8086353267ac1ed19ea07aa425c5c31d25148e291850b1095385615b89368f831f2c20c87c09c230acc7144e0f9a1234a2706c55b0ac22912704c3bf08320daa700c5690ac2233a6facc9919dd37a668584649bb702a46d5445780862084095834d08ad36ce2b4855b119901b625d806c9b4b010c1104d93808604aa69ac4b706ae155c1038c7306ae12dc2ab82071a57102c6c44d179aba03fc1ab8c5b0762184c55982050aa9102e6ae810106ae0b3c2054549840215246f64ce38726338a185ca250616))))) (q (q (q (ReplayFast.packedGroup 6 0x18c46441ad84da019415481ac84db022c03281f500c6141c1458c8904d90a2e4f7818f04ae29920fac28b03ea022c28380730116019428382ad0dea0a9e45a818d17590a2e28a806500c6276c2af88a883eb1454290806500c60aa44e941ad80c626bc28589b082af0aa441b407184ae18cc0c880710445022e3b2851500ca018c043c2b3123101960ab808b010e018c0328507198a0a9c3d7408b82ae019403181ad1c86021c46482a7011506d61e48c2a835b021c0d68e990eba055e032876482270aa439b408b896a141c0c98b9d080a029c0d4817d18521ecc106406580ca149c29680630a0e022c0898a15198a1512089c5070116021c25a813300ca149c03182a9020f22b42b589ba81a709cc053408b8a420194293806313f5019603280630a0e0a2c03286ff0a0e122c32a40658bee17a42f380871d321d7403280630e1d01962f380870a0e12d40998e9900c6022c67c8db100ca064c0c68113064206d406985811a3901962f384b5010e141c09987870bce12d4043808b0a0e33e40998e990a5a018c08387170176019402d8d1d16cd0196283808719f23a6438b83ad183602ec25a8db10266018c0da858102ae019402e41b5864212d428387510d2a00dc1558a751a3d022e2f380870a0e12d40998e990a5a018c04581930552041a089c05b0afe09740da85ad070613fa083c7f30ad620aa045c2a90bce018c17680010a0e021c25a8133009614b404587c5075a0e1472d838f022601641be810716322fac2b58bba8227018c2f380010a0e021c25a8133071e0e142e681130ada16ec4cd8d9f03e9044e04385070642121c25a813306be018c176800100963a643a8869501a2094c1558d0b02250e3e1598796870b046c1e3848d0afe1f242308385071e1a523e4c3891d0e1a523e2c2b31019123646d848c8117018c25a8e990bbe0f146d88c4501151d760c6874d880a029c147448d878e1184233813b0919179e031852105521d32043c0870eba06b403185e703262322043c75d010e06b4031852d0a4e179c0c982a910751d763b2808700c6149c31146778cee29142af88ce8cef15642b288cc8bcf19dc0d6454590760a8c3e44087835a018c2838087051728546628862810f06b474c808700c61e0c0c988c90a5a2a1a043c5e90bee021a069cd21189e04e453a408780c606b474c828b031a12d42a28271190a313c04380d28a8b018c0d68e990516064c464852d0bce046c18082ed15a21d74222882f185a195c60f88270f822ec4316854510e51f0641385f08ebb06b40318e990516064c464852d0eba287a3d9c05b0ea10a2e14581ad1d32018c2838863075a1ecc0698b57189d1ece25a87a38bbe019a145c5e9035a000474c817f02360c0403182a905151e1e15187ee85171e1c145478f98e603f4233428b934200bc14587b28f0f157c44e88850f1e0a2e134828a8ebb06b42ef8e99000212d43ae818d080a2fb43d1887310821e1c4d2886c8f471e8c2af8781100226943ff47a38abe1fd23aec2a30eba00ba0d6c063035a390c290852713f51dce211842f14d506b60d687730552018c3a647738a4236ca3b2c0631be51d6e12b8749844633b40f841ad8e9206b40318507106a122e0c7841113de122c14641ad80c614843d784111191009e02981ad004d1d6615e87328e9b229c2af89d48e93018c6f986ff8a42018c54b44fd826213f232ac0630a4220d2035c06b0259019675f80648a1f256c01742b78ce204b20edc4b5072107161e48716811b0b8c59c406383b6018c15981c5011a143c2938748811b076c046806305660adc0e2c06303b6141c25a812503b6018c37f81c50caa149c287806303b61d2654d89388cab076c031808d038a1bfc15bc2b70a2a2a6c49e42b79536263a0e2c2b703b6018c37f86550a4e03140e2465580c6076c04680c50dfe195428a874c8e77349c06e87168dff12d46c786fe8e2f061c00446ff8a0e145e1d680088a27306c2444063811a018c28944d98972029a0dbc4d90d8a02040678057027a06da289c6ff0a26213428b8a408dff14b4293851510f91bc65ef8a2e80c7141c0ed8063011a331415987c880c71bc413786ff03b612d42f08d03031a2fb446a806307c6324a378c6ff03b612d42f085070de2065c1c846ff83b61bfc25a8b4d1a051bfe37881db0bc2141c37f81971c151bfe0ed84b50812086a031c1db096a018a378c1db0cef12d46e74529896a28ea148c2b3052102362fb808c8a3f029c59944899cb6134a213cab30b59037625b8d8e80e301c406e4291857a1c5a04bc0970e3104465978b6102222e1a0dbc4b9036e36da06ec04700de3182063c9430ad62232046c1db018e03740468507075a09bc0c984890522029c18841f582920f5424f8d7d084d023604680c701ba076c28381f5056624bc28f8cbf1765147e25b855d005d07d60ed8515056625242b5855d112a07d401740dd811a1cec06e8e23011a353a246c48d06ba34ca14dcbaf0009094e1558c9683bb011c10f40dd811a1cec0ed80bd1a76031c0ed85071ac9031e046867703b6141c3a483ad00120c9400080dd0a3e05740d88b11018e02040ee819304a633b429442538a0e094c3098a9c83bb076c28383ad0012031c1928cf50dfe06ac14d8613153a0774378474981ba023439dc2bd0de91bfe2a380811ac1) (q (ReplayFast.packedGroup 6 0xd5402e49498166336249cc2a5136d24de50189f5082a27f248cc2a513b923ee059811291d33b0c76248e1855220aa46dc8e10df11d3614684f583121d320dcc1b909ea05aa42cc8db101215ac42c48e188321bda46ecc1b09a51ec626985c30f6122a645488dd0ac6241a46dc5650ac61fe2467c10f06e523361008728892b399424a48cb8ab62a3a463ca7b195a04a2185ca7115160c745124305860a0c2a0b1c26f02c522ee5548a8b082a2b1a45bc50d158d22d60ff8306915b0d6c2aa48ab917a1e5407788f2915315ac2b28a66914f23ec6ef804517060dc244fc5a306e5118e559855281cb29ec07284628b1b10cc2c6838714a122761c98432867f0cfc2db46298c52305c0f980ed0a55224e7618e7c90fb03e4684487388d215b461d480d85a2371c17947df98861a9c2a8433f800e368219ac7df15f50ca619a832910190cd65e48af3066a2f2a194c33f06522bd2436cd110fe91f9667287e480fb01f41ba432b85ea0bdc56e8b6b06562da21bec05b1c7102ce1be80b289cb1b4473d44e389ca138c5d2483990721dcc56a458d80a601542c64261846e09822a7c54f041d215e20b8a84908315c40b38539003a2f6a3b9c5610ace299a183cd6d04390c161838305150916de2ab87730aa10c16182830914bd0c1e1838309149d02ce2db80b29073158c2b08a5e86472acc3b842939a76137a069c3230d4e310c02d817a816702cc06941858a6a2dfc25d8b410af2320a069c40502c502ce05981850e99014602b805104c102ce14980d30165203657b832b1799034e14680d305251ffe1e18acc87170e2c2aa47f594ee118a3efc5650ad22b523e8c2ad031222ca381c70306450d3e1a788808f93310c3538d548f8b0d6c21947b3897636c23d8c53d09b51c0e02c8cae8df71ec438184350df51ec621d843710e90ee601f83b88f4b15e45a08e4516fd01b62bc806c8deb12e426f44f5847213d450743f18dea0fc2212ca0908491bd60d886f48f2f2f8c2a947879602386c5834773847a08223b8cd090aa51da610c82d683ab288c5568ea1151d072e0ea81d303962e3a212c703084a21aa384caaf08ea2afa37ac6f5086e10743b346f58ee2109454f434f90b60d3c437416382c60a3a0facd3b181101260248d830e11064e05586f4804f0aa40fa80270ee61da415d848b107222ac0c9856513bd1dce15481f513aa1dcc15481f50ed20aec4ba88388eeb174455b47738ad222aa3b4c1f514b50e966d183a51ab507d6013876903ea122c15482bb0abe1e940c987f283eb0aa40fa87690ab625d441a476985521da42af85590c461d7404547698ab62a5a0dac0ad036918d61df863488af373470c809308ad13ce2798e488873054c21c4765887e34123aec73f142a06443acc2570c3a14dc532475199a2332402e474b800217e239bc1551bb51cce399842f08462542399c933083224c2397c55f113101c650a853700e116c629b85b08bcf179c4a8841f12a91aae3b986aa8e5b359c395cc1b197113660c4895283272d440c985c50c7506d618781b509b11ca616b8dc70cb51c3e12b875714411c066158ed08deb05546d584431c4117a61e3874b0a5d009e2f4802705520af437a872d085e1ca237ac2a9057a009c20987010dea273c2ae872a8e030aa439b46f585520af439780268917065415641138b1e044a013c0270de510466c28c9d1b490e0e1108a8904450a2e61f8004831f15743fc41479b46356c0528d3a8227346c0578d0c804f0aa438081130bee063c154806502ba009c387814709160a2c0c984d9089a1e9429b8b8885170e0c013c0270225063e154828b0f4a1bd4154870f0b1e104415e818f0e66159c395428b8e1e0a2c29b819310290a2e1548027057a1c1c2b48732804f0aa4387802705161cda37ac2a90e1e1bd439bc55b0eb1044e2ac8112851714dc14546e5913e15944da448b8abe157445041478916051c37246ff983607f470346f58326346a372c55f0e0d13666ad84d91b451aee18e842c8a3f002c28f46b9815e30d2181c443060511de2eb8476885b107c216469d897a224a329c6530aa519de28a8dfc8cab021c50e427384e622ea2b7c5db0add163e45b82ac89171ec40a586e484e7163c463843511c1009e0138d3d04e6285424582a90d71122e2b0855913e109ce29a848a849f010466a418f831e2c143b48273049e02ca108c22304220882127cda51b0a0846127821082cb093c0f540279b5e0e0c0b2867704de17840d7829f027a195429a82f11986009a33bc26f0bc206bc14f813d0cee311c6b08cc301b207a233bc0bd0d751956623877501921aea2f4c2a90e0116de20285b6863315b418c41a9835217a222bc30108ad16de5d680070b6d06d60da83ec8bd307f40be43218642306a2f3c42b0832258a190c1fd0641151609c8332806700cc34e44ff81fe13fc23285c7180113fe07f8466891b09c44d68c84830306040f7438f952a11b43ef4389820231321c2c10111d10e0e15481f486fb0ab40c288b2864306a4703426d89fe0e2413642ad880a0a32136c4610b7e392a0fac1f5114e156c45541f58abe15a44ea41ad988e06b46508c4e835b09c46238d1d05a1022e159888480e7157c42b40658a0e01940458073003a3224039867700ca01cc00e808b0a0e32240fa4073811606b4283807304da) (ReplayFast.packedGroup 6 0x34dc1aa80b502a21b0205ac043016a36aa36cc1ff1b491b0669882410d6307ec6f24643833a05b4358403f86e615442ab803f1b2117b607b82d689b3170c68480f91ab9132e44e855088e7060c7298756870f357c2e1847282f7016c1aa817b06aa0e1c1b8447386ae0c3465380fb09fe338a034c0690a421f1403480650a16148428d84c30c4619545bf87af040201a429082a91c8d0bf61ab84ca80d30aa4034802709860bf439480b30de611cc26c8569176a266a26cc7a1057620c4413862688e70bf405985f708e50bf615480690b2e0bf42dd846d0b9a0eec21a890a8777225c1dd42fd8ac217dc311419981de23da034c6e9098601a417e802710c6311c4a4840b19ee066217ec0b30dd2009c034840b011501a603482fd016611ce2b08c0c85fb1b5c034c6e9004e20b403488630de62ed439e8985105e2dcc04984d9175901a615480270dd20d5c5a080b30caa12c441685f70b7606fc10984c300d21e0c0138357168219542fb873d1a661ebc33b81d708d2085c2f6862680d310ac6eb86bf0d821a0432182b30f5a0f5448486db0db2052423982df093e329403482fc905b0aa404580b30ad2266a3d0c2bb1059022e154856901151e7e65288730c4d17b63cf8dbf0bda052448944e9979e13a45d3406f8c520c3431f856d0f410136100804d12e233e468f837d00dd217625888f090ab33e4692473d86ae0f2c68a8ce11aa204ec42a837300820174559873c90ab168c39e86129097080440648159a1e345a204c88711160c2420447f995661552302c5610c091fbe22580b107d118162b4889880e718140398de688170d5c6f685490b86102a3f5c201140e161440647c5816623223e1c94916fd099e15482668f730c244d64729990a252413887288f6b0d346f347b196e621823d0c6d50f691e6e45a80088f0b075c159879b128a250c3bac1490ee91c761598941125e18044a1471b9236375a38cc4bb04351ba615d88e10166159c12646df85b6231236bc5610c4519de15982a91221191625d87a48c030c2437c45ff8ad2159c44444bd8986224a0d4c4bd0351023663d808c841b12f4106455d832a205221dc6330f7106de18781b6835309f40d4439d80b62f7216cc5d70bfd085e2e8867680df01bc10b42938ace1f0a052c0a51a1109860518952841f08046948dc71c661e5a085c43513e501c63fc885480930ab40248e9900e2275414982d9096a042c4f2852882170f1c10d40759d3214cc10781af0f0a07b403a826080e30ab40248e99156a2172024c2ad00e200041ce80710526042c4ea843b0e960004024443b95f2000469384b70a7a157428985f8876f0acc38e4293862213dc1568293039e1b5c16c42938622275405e82928217042c3a5807082170ab42fb83928093059c0aa8c7b196a02ac171844307920c941af812d0092237463e87b10216069c37f410b8216015c1db813b13a501ce2b689f880e30ab4039807105b101ce1568073039e21dc1cec7150ac618f204cc42308760acc38c4073813217e404c82ad05b201cc28989d515f2349c04c853d055a12dc2ae83938566201a04cc2ad00e20264156807313aa03142fb82c9134221dc1c981d70cc217ac35a8c1f1532191431682f707750e4e1e3839c83af0acc1c9409981320ab4038409981322752038c07103ad173e18e8b2a8b63361c5a18d728abb069c4eb450f834e33c21cec0c110d9026669380bd001216741038a0e80e70ab404c82d9055a0264039807180e21f542ae86de85b30acc28740cb818a073a04cc2ad00e635fc27b830113421ba404c82c90e6617ac06586bd0c9e1ccc2e782b3126225744a0839d12b1032e16485eb0d6e1ad460f865918a60acc2d8896a81331ba427b830100e635fc4ea82ad134203742fc80cb018a0b6414884130b9a17ac30080988dd313dc18089d5055a268443b81cf018a1e822e7ca6f0ac6292a2d8c56314a631fc4f4459f928a148c3cd42d989ee12dc6bf80dd018a032c0adc7c502b611fc256838712d1032e2cf80cb020502661ee8e1901321c6c37442c98ba2173c4b3407385920b6415682c90b6201ca3d0c7330fd51bc615d86f08b1717dc29e44099116314c44641f5819207d21ccc32506be0e5215ac1fd1475083e299858a841b09e41cc40378bc200dc107820d185238bc02d87a10812212a039c7ef056a01ca450cd63019202c242ec807056a2162083c8a1020d201e40388990ad62532422c84508462172450c5650ac62282429c301181d201e2b185651111063e3fe856b10a501ce039818f100d01ce2b5807287272bbc21a8b9080b30d5c1868ded08660e4c02c8de88ca70804329473385661cca4f2c1ff166a339c2c1835a93ab0ab439f8027055a21dc4ea48518c321cfa3fdc7fb0ad621424efc56518ad16361ab858d0619276e04d888c93ab188c2b18bba93a712b41ca8d30939333a409649bb83660e644dbcb371363030469f49ad885e38623fcc5670ad21fe2470c56711c126862838d2700c9267e42d856b10152156401856b10a901b6620806c93370aec3f946f988463aa461646f78dee2c4c37c493b85ce03bc49d498585762a1a37ec1890ec5182615d86fc849707fc329424984960922172c5d105c905a6655860902d11a9e62186a70aa925d621f8d6a92b71e2c42d80351015141625d850492af))) (q (q (ReplayFast.packedGroup 6 0x4642b48c56823319b417a82f1023215a4235888c85e3258c178897c85eb25844b982f18a4a3252092c535024a02f4098423b812e08ec172c2b30576208c2b287f08477025c2fc80ab088605541718303196a20741f785c3004638040968aff0686081c2ab4037817a00240988af9041a192c060823b068600da11dc20d0476143c17841b18a6a2ca2038c097036202cc03842dd8cd600ba035c155015601ac181407189860aec03841b1812e0acc2ff4097812e340c0c488b30362025c68184f502c506c64d98096835717ec014807706ed025e16e81b10bc606ac0e7809705ea06bc17242f583560edc1a28435039e025c03187210962327c35b868705ea0a441848561099e18f40bf875a85eb06ac1a28721076e10d464f86b70d0e159c38a84b1039e018c1c785610c7a095c6c2817f05ea133a1c7c1ab068a1c841db81cf012e1d0c1c7863d04ae1d240d881ab068a1c841db8435193e1adc3438063039e2284258817f099e0c046e280810ead0e3e21a8c9f0d7e1a041d08149093d0c860d3818303d50bd6180847285cb0c8431a41b183620b762fb81ab0c6906c60d581cf012e06c42f081af064217e20d8c1ab03620edc0e7809700c61c842588df70d6e1a1c32c844b068a159c38a82e5052218d41848257124e133c72882dc85cb0edc39081b1068a159c38a844b039e0c945fa831d0ac218f412b889705bb05743738b8883630acc58b41ab812e018c26181ab05ea0b940d8844108aa0b7414e842f061214ea0d8c2e505ea06ac03182dd036222d417a80630cc206ac1728455086a0b7414e8dd9061210d434386590ac21f4c1ee85b5099e0a2473f42dd878a0b744c642e5871e17dc17a81ab1532018c330841f08de01842b682e510e60a72172c063077e0b921c7c2f5153206ac04b80630bf2115444e85e1088624a41c881b310390bd604b81ab035e0bd42f083219652224a17ac0c50bf206ac0d785e10b0a1f120efc1af017a1d5c19081ec835703140d585f7059206ac04b806303be2a6422a84230bd61adc32c8293063a0bd414e830918590bd6221875485270acc15d881e83bf018c14987331bae1adc32c81df05ea15844938dfa85eb1584323407f875e010412a807e852706ac2898af903060dfc44941df8ac22cea0d5c0c503bd05960d5816483bf018c0ef86611532107c16485eb0d6a307c44c841b0ada2cd45ff41df812e018c0ef82f505260e3c44982571bca010c3748b1b03f6231c2228ca2871f077c244429385ea077c37482c900c617ac14980430ac218ba17ac89303be1ba404b806309860bd4222838f06ae102c2138b9f099a14ee18a8be8884f060c18a87570f1e31cc1b887f519ca342a1c7c0630dd2025c243862118090bd63748dd70d7e1a042b382b30b3e250a0efc1df05ea17e412b84390156025c1c78dab1bca053c0fd8613084d0e3e17a85f901560e3a1f6c3131ae50e3e261838f04ae025c26181eb034e38b21c7c1831c590bd644980630f0a17e412b809705ea0f1c6ae83571aa2102c70180fd005a339421342f58bf2095c04b82f510da07aa17ac48700c6075c6eb86b5183e1adc34385f904ae0b2404b817f0306306c72d83ed0602133c258838f178e0bd42f94097812e14ec2618b088a77231429d88e104de0a3464986fd02c5238629d874d84de1d32462c9b30a77025c0e780c50a7522d622a8661053a2fe41848dd70ab61adc3ea86870cb212ec2bc830d0f721f4c5f885b5099e0a24555453b812e018c29d845515322276300829c8a77025c031853b153219840eb846f00c215b4439c8731133156c3ea487389762cd451d453b8986025c29d46a181821a820d8c56706c9025e0d885f7012e02cc06286348f4307fc00441b1812e03142fc82570362088c67681e9034e1f3a0d8c09703061f3a04bc0970bee02cc4398634812f21cc0d880970f4202cc0318a6911320a44184889d0a6a095c16487211b0a17ac258817f1849227605986349133112c2fc8257112f36140c18e4091131d842fc85a713511d8602180ab139220b41a044e78a6a17e2190c0bd09ce0c843bc44e7815603840974439815610e20efc0b3112506862ce8b351c5902667198504812f02cc43980970a6a18d204bc4c30a7217dc3d080b310e61c8425882c914d202643a1806302ba112c1db85eb0d6e1af435f86590d221a040d084e705220c244938741012e0f720d0c1a103be13b418e86e715be0cc424f44e788960c943908a690132224c273840b05f9139e3b0848717e6139c5d447a1816621cc3d045858182224c2c1c5050b0a160c087805d0482010403f48739112225c29a8872912f22240d785e10a0a160c416889703d20304120489780460304719488990da02f405984c30a722224449c55b19d5222612b875703d2008c060888795661c7659a80088913018c2b3871c8353110c0d785e1017a24a43ab8489110e080c13b81a91479221e02d82431d2512260d7864b166e09e4244487d878e1de2439c0b309860acc712486d834e2ffa416c0bd0ead1e162b387848c6b158431e462f856626044b5863512b911ee23d805c87a719643178687099e350c14383d30d511f1605982928f43159c38a46e98566179a36dc00704f2069c17c429385660a4a0cfc0431b0a1f440cf46c1870e0d5c1e38aeb12de21f43fa41518166) (ReplayFast.packedGroup 6 0x541df85d7063a19941fb412f8bf2003c006825b0646111c0978a2d0276314a097c00f001a17e412d83230986111c12b802303be12c4059850d0ab6159c0b08a5712da2ab400a81c90cfa08ec3ed874107aa197432f8469081e1a246a883bd025d08ee2238445111214ea0efc447158e290c55481a318a61b4c32c867d03bd008e29a8b21017a008c11d857f0b02030402e432394fa28945388447088a130c23785d705122a2c286831d0ab6159c5478a4f060e1f5c0a4832191de0b6c1b3831384ee3492183c043111208ac5fa42898362232a12dc5f904b6003c52681b1051215a447c4289851220a42b4816111d90a262b48900836317840d781b084b700340f7c00f0ad2239a0f4c3d30cfa1b3409c417b9be205ec1dc8c5a83bf2aa445d813882fb307c09c4165877e176c6ee41618852175418e846f18c904ee32b8659183e19f409cc46f1cbe18b2097c4cf050a1aba071c429077e11bc64a4037930638c44af400d801a17dc00681710886207406281a70306130c0c980b3035214e40f680970672134a006c00d0bf2038c050803704ae02cc0048183034e0ce40f441119b820c1a071c00d0bf2038c05e81098e1e0022071c00f0bf204240628037016604442ad802f1cea291c3f68aad157a038c5084111801a095c6bd886d105a124a084c00d020b2be402f8bfe81c7052420e83c301de1c4a05dc8550402355c58d8139008205343fc40978306069c37f83a280bf060c1bf400d801e130c52c800d001e00dc062813b081e2bf402f8e5b04ee02cc261850f0c860d342b4879511f2234447688f3029210743ff405f801a028409d812f02e2003c01b80b303be00240d3805f07462cdc0b6816101820c8a02fc0a100122bf402f80db07cd017e0d380b30e8e0314207848709860f94144816d0c86154c1b685a50b3a07bc07185690f2a23e446888ed083a0442006c00f0986296401b813b021209dc00685c30792306c060850f020a3142006c12f02e204240078165018a04ec04b8277064a003c20784870166130c2e48313001a06740b68b5a801b09dc2c8836301aa06fc2878b971692002405d817d00be008c12d83b115ce2e4c5cd800d06620de430343138166003c2b484c7113623e446888ed11e62404142860c82fb118c559820512ae1542084c13b001e00dc05981df0212170c60d83a3034e05b459b86a10aa5042657c80c507d205f42de85cb082602f40048109051205b42a9856d0ad21e5447c88f30292238a144c40f090e2d7c2b488aa83bf15a43ca889b11f223cc45e80ef051213c209dc12f001e031409d8a4d03430f1c57e802c82770f1c0b8812f001e031426180e10b7a2964016cd51061a378c6ae802d02763642070cd7b01661a5c43680e103da16a40f44171801e130c19a4165898617840d785f90a6a2ca452c412f8986003c50b40e9930625b4247892c81cb0f1c3fa4037806e1d8401b80e5030602ac1ef84c30625039601b80ab18f6003c26180e5090e103c0b885f904ae08740978165064207c460d8c7901d2049c0d082570b41068653d8b6e825f095c10e80ab18f6068409780c103f2169c2ce83990ea104be055812f167a124a0b8c4c309ce077a092c96d138625e2072c0ab09860fb201bc0370156130c0078a1718f615a447680b3149a0cd444d88f911a204942378325120212c418e80e5090e23cc5a582870c1903966b983c702e20e4201bc0ab0986003c50b8c7b0ad223b4059803701ca234444d88f9064a240447984b10c1a0c741428287168d0ebe45b8a3681cb130c03880e514c50e8e0d389b71c0d05f604b85c881cb02ac57c80bd0012069c63d8125078e35ec07285bd072205f45d0849287230c346ae8d510af615f407a802d00b9039605583c71af631ec36085c90982069c14f80e501c21daa181cd5106ae132a04bc4bf17fd003e00783030166025c15e82bb0ad21bba1c7c2bd05761bda1a5c08105f10d262fb863c868b0f146ae80f912fd0c0e007809705660af42b48704847717840d7853509f904660598b84801f031400740158d0e19641eb83dd0b6a0052007c00f012e046411d85610ad202cc15d85f710110bd615d88450832211a178c779026226ea11dc5cd193202cc04b80630de217ac35f86810ad20aec3fe88010a461e0208cce23001d0236159888b0aca191a007c00f012e018c3998dd70d6e1964399856905661022038c3870685003e04685f702322a642e8806308aa108c2f5800f00e2025c261866105e20a4c18e842d04760acc447423b8d7e1a041e3855b0ad208ea178c1190cc22a642e880630bd61adc336808d012e0bc42ad85690faa21e466d42f1817a21f208cc08d0bee046404b80630ad2315c1788cdb0566225444886bb11190bc62b4855b02320b2403181d70bd61afc340800f00e2025c1e3823b856600bc448878d130e354208cc08d012e130c2f081af0a6a2ca4769408d812e0acc302400f812e003c046406d80da2d02046c2b3057615a43f8400f80e208ec04b8063052a04942fb81d7059217ac35b868701560acc0078569111a315c448889509620c74267842d060235cc66d400f856617dc0eb82c90bd61afc34086b50cc61af4348864f0d6e03540468569098e223462b8891112a0d2418e8217074613b4007834a811b0acc2fb81d701560c040468d73077a)) (q (ReplayFast.packedGroup 6 0x37321b5c30f06d6046c43580dd10fd0d2e20e80c510d50cee19d834b052e17e21bcc5d511dd0a5e29b829686c7396c362434b801a2aec1a5841d06890d2e006830515aa29640d88acf068a03766c5866901b90d160628aa486770c140068b3f03be1db41a28413086e0cec0e2856b0ea50d16006876d0a6e0eb4000811d08da077c2b5855f0e2a07bc1a2844d012a02e400480c9090e2d4a1a2c1c5061e112c3d4800e86730e940244323878e186a190c30f0f52396c1ef430785661a6203ac533092d01b62f084b500da01d2182c5910bf107164e081c519710b162b682b1896e0c32112c42901c5058667f80e50621038e2ea846f0346038c36986670be619fc72f4125817a1c5a072c4b71a4e00b41e7871681bb1b4c333867f027101b61128716801f0374004400d81ca00344d9816100d9003603685f7001a003c2b08124848b156c440406d81ca01b44d980e500da340c0c48c93048a1d8c0b180e4848b03943a6806c83d30ae43a941d383a6202a036c1e9018a03940f48c99001e17e403682b1190a024c2b48244856315a43ca88f911da239c50088bc80db32642618c770562178403642b18ad21e5447c88ed117a0b7c0a481c908de23bc20e88d0848b23e447681d111cd08ee43a886503a221aa0f4c00d001e07a42b481d283d315a440541d385721c32092c88305721dfa074c5e106950396074800f03d203942fb800f001a158449040e98bee0396072823b001a074c00780e9048a09dc06288991aae349407680fb05b60492122c1d3018a003c072800d125a0b7c074823b0cc217e40e984c30ace253c0218245060a2262122c96d12be07443528b2481d3003400780e50476074c3d580e904ee0314330896d11320804692824505b61b54316425585be11b40cc80ef0fc103a6007800d0cc2039407480c503a503a649682df0f5605244b680e90bae11bc59286cd11de257c336855b0ace104c48e802f129e0bf44bc40e581ca003444c40e58562003411d81d3001e039413b8d571a4a03b407d82db1716270c062880481cb074c06282b1001a19842fc81d3001e20142eb82af1086095413482df0d9a18dc48a82c501da07cc5bf887f09621aa41df83c310ca21bc0558da901c90c1602180ab087204b41a0814f1842221a158c00d04761984158889904ee003c0068aa703a6031469282db0402201431682eb848a1b52158c00d1132003c0068aa7047619842fc82b10ace0d9417588050e7a0abc421886510de052404d846d0c290bae157884310ca0b7c32442b1801a074c330856706ca0314007800d154e2014157846f0bae210c12a814905be1b34477866d0826247417e886e8477003c11d85691135095624788428477003c0068569055e202a036c06d14b1083e473809b0f29074e00681ce803f007c69b8301069a150a0e8cd9d05ee126202bc2f90d46015c06741cb84de340c64980a319ae0be20e3c49f17aa126a03ec07d0765070e0e181cb038e2b8a0e1c1d10386074c574414b84ee095c58d8d251aae080401e82eb0176118a097c2771a4a355c17480bb041e095452a40bb81ee3422052c0ef12f101ee0e485f280bf09e402f407195f22fb200ac05506aa0ea4528400d801e003403880b30bee0052038c00f001a01ec03880a504ee02cc11d80b302e2096c47285690ace077c38a8d571a4a102c07682db023a264c36488f6814b003c059800d0476003c006807b00e20294059825b016617544728a69002a159c38a856903be1cf40a5811c814b02cc12d817111ca0a240978a6880e3029413b85f9001e02cc00680710f9a159c38a823b01660f1426184bf102a15a446f81df04ae233405d83de80e30034059800f11ca0a24237807b04b617e40528a6907e2112c158831d0ace001c36d870f0e2a0c942df8bf30fde01c424340a5801e02cc006823b0bf20034059800f00f6096c53485670e2a175405288e5060a04742b4814b88da02cc38882df0be61b34369863715861a040778743060e052c21b8d7c860f02cc393870d0d96095c70b4305878a35741a28d1085630a2412d8a69063a112c1f888e51c8205743a1832502922df2052c00f0166003403d88e5051211bc12d8a6907e2112c2b3831d0e2a0c942ad8bf303de0294243428992da0ac43b340a5878e38ac17e80a50059096e3bd82b1132101ee00680b3001e01ec0d8823b8ab607be3be802e83bf1c34158889a82e31dbc3af407b8166003400780158ac22cfa006c0150bee0054261807b02e20034007877300fe077c087c277040234946e382e90fb2043c1aa87e683bf130c24a407b802a17dc03d4165882e059203dc00f1c7601ec0ef800f0166031418481ef077e175c62a85610cae265c509885d15b107be2b08aae83bf003400781de80f700542fb800f00f638ea0f4c561132d01ee00784c3092a003c00681df061206bc06285e10a0a15b42b08a13155e0b7c62a85d700f5077e2b08a9082e300540b0c5f702e104ee4cb8565113504be18481608047234c20d4015818a0034059800f088e00540118309127e28dc51685d70992133426281e8804700342fc80150986003c18281ef14fa28945388447088a11bc2eb80231516143418e83070fae156c0a48321151d008e006800f05110056007800d0bf2096c191844704ae008c05981df025e260c51b83af153e) (ReplayFast.packedGroup 6 0x2d9403683250ae6051c193844900ea059c5fb831d011a0a2203ac151095602d2036c02d002a01b41938a69142a01ac5b2851100ea0254046c55919d501d650a806b16ca15cc0c884b708760164180865300ea375c1838b1f052101d63a182890e2236d408e406d802a06446248da280d71c8412d402d801a127200ac15d018a00b42fb801480a30acc555401580a20b9401685f700a20e4c0d08075002a0574028806b03b633ac2ac813880d70144016815d03420054035873300c6375c35a866300ea0acc03685651bf62cec4bb8d8b131d01b662b8cdb111a362c44a406b80f601aa00ac051072606840ae805100c600b403a81a3011a1ccc6eb86b50cc600546fd82b30272263c0b089771b162cea00acdd70d6e19b42b2855919d612dc00a81610866336c1a683c10e361144036847513b5068e22181c4834301440068e050aca322a0cbc5d10846306435a8663063a0fda0aec051005a0d2402885650566140a03dc0ab061e323a028c051005a1c7c2fb85650f4d01b63c984750f2101460ae8051018a0682028c15d032e01b409d81a1034600b40cb81c7155e292456c8a910bae0c741df841703be0554454822d064a01443848c6507e60c043348cff09ee1b4c0f281e3065601ea028c32503b6059c2b88b8105f60bdc5df8bd100a208d43758cc283bf2abc5488417077e2b6474183d9115208b432b81610cc61c2470941c7838e159448041c7838e159447641c78aca23444738417063a07d4454857311a2144418e88e7082e071c0aa832503b6077a0faccdb0c4a11dc3618a7883bf15cc18e8167120a2e042b782f709c9076e25b83571bc60c0c265839d1c3e082457883a2838f239c1df820f07b208b432b81610c4a19e20d1c02d0bee00b40cb81a10886071445441a1967e15940ef4033801a00ca0cbc02d0bee0cd20aec5f7005902562248095064e02e40ae4161896e16320aec57102ce2d52092c8830aca202a016c125005a204a092c15d024a00b4159893482bb04940b08197034205740168c570abe33aa0d0c161032e049401681a100c600040eb89330eea1e620d0c2b30249065e092802d13be2cea0b0c125005a00346774125824a00b4534800d052e28fa092c02d11a21594524403385b629cc6e1402d806619840068033005a25ec1828593068a04920aec5370e750496182802d0066164c006897b0a6e018c0eb815d064a34bc092844517ea0c741144125824a00b4006803312f60c142c98537076e0fd446b4125801a00cc016897b060a164c43b8125076d03961598e7e80670394065803281cb00cc07283450bf104e667582b30e5d0396019802d001a03142cc40e186ae3682019c02d086a018c2fc803301c205742e685eb0d6a198c54c8293063a11bc1fc40e1806600b400680dd85763752019c5f9005a10d403180330a6e17342f586b50d7e307c06e844501c2058421a80e519d6157c21840e58d0204e2070c435090e120c60240dd8bf200cc0168063086a17342f586bf0d0214dc1d680010012037405e87150736071a06ec3f508960712019c02d086a018c00685cd0bd61afc019878903462592019c02d00c610d42e685eb0d7e1a0400680330f3a042c237856b11d500ce006802d0bf200cc2cc8ed3078e0382019c02d00c610d42e6800d00660eea016c02d060a2b2c06e8661001a2b1447c8537075a32dc25b8edc81bb00b41828acb001a2b140ae80dd0cc223e40068ac50a6e157c2b58ac901ca29720aec5e10a620b140cb40dd805a2a7c1828acb158e0c743308487081e00345628001064a239406e8445088e2fca06ec537075a1f8c47c83630096297401a8b2c805b03740ae81f5060a265c01681bf019500b644d800d131600043d581bf12da10742eb846f032e264428c819907aa1f5433f84b70cce1cc4016856b06c9065e2f085311d32065c0ed41998bae1a7c3688b1c81bb05740df8199034200040fa80dd01962dc44bc846d0f56226c0df8487088a157c12381490faa2f045c384b716ea319a06ec0cb12f200043d5896d083a175c0a480dd11c626442b685310d3a14a20fac2af02b90686006872302b905c604d817083330c140ae81bf0f4d05c66a2819882bb0c14006817102ba262c41289970a6e226c0fa836b034107d644d856b129e03940d0c55f005d0576182800d02ba220c43d80010342032c3c58865013608ea0d0c305110605c4006887b0002202c2b5885b061e082c2af87d482bb05c40d081f502ba0d141a5437f8a6e145a1b5c4b717290d2e0ae8305018a2cfa162c1af03b505760d08305058a00042228447052e057219dcc290a9a153c46142c5955e22a454881a30da6106c162822c83eb05c40d081f506750d1629b86e0867705c40d0833b11520a5c0ef856b0e290cee18787a90b61068600681a1150a1db41a281d1050e0efc2eb81a30da61abc20d84af142e265452c41a1801a0c1456a876d018a0f1c50b8a5901c300b40d085bd01c105c6182833b104a226c4cb8979001a262c0b88437052e1c9a0b8c00d131600043d581490a6e35f433e865902e2257c2af8e19005e0c0467f4171801a262c29b83ad1836002457c80c9001a262c4b680dd11aa26420aec17102ba1d0c05c8e4e86770c14006833b1106202c43d886f00021e2c0e7834b08da0f542b5867d10b619641b588650136)))) (q (q (q (ReplayFast.packedGroup 6 0x159456a405190d21ec443d404f90060aec47f4033801609bc63a801581660034009c01310f60ae43bb4013857a1822007cea707b5002e03a80c5006601d400780150026003402f800100fe037400580c1011212d42f081550086043c094804f04ee03ec08a404f82aa01b408780df00a1002e007803300ea003402f801500260004409808d0a7a002c30b80950131004e03a80c5006617dc009800d00ea003c02f80970029004e00a801300ea003c05a800d00be02f4027805180d60022027c4d717fe07f4106401380ea003c05a807f0182003402f856306ca013c00980bd016e03ac2fd802900ee032c1bb4013801e00cc409807f016a03742b18365001a017c25a80150bc201c403581ab00a211d425384a106e231040094071801a01d400780df00bd0146038805081bf12d426b8af9043626ec5ff404f80ea00cc0ac800f102602d4006805f005212a405e84ab0196013c09f40cb89ae2be41788bfe818300340198075001e017c25a85e1002a144c0c582790366083415a89b1053d02d603a80c5016a17dc01940b5801e01d405a8099011a204c06e800d00be14f430b80958602105c04a40b5801a00cc03a800f00be00542fb800b8a7a002c2894095877e0c742ed811c80db0bbc0784033801e032c0078033016a0374330809500da026406085e1023614c425a830108de175c011831918c9030600780dd10260254036808d0132038c330406d806602d400a806d1d3212d40c58a3a80db003c019808d012a204c330801500da001c0c58d670a8e030206eca991a3103061b280491a3211bc4f981990cfe1f54326885309ed02d600780cb002a00cc03682790316001c06085e10366083405a82f8818301b400a80330016003c29e40b5853e07f40fb820281330a74680405180a20e9a04bc0bd01e10256409866103ae107468c408d852627b2044c56306c901fe07287a680db2ffc03a401380da004a03ac00f039d01b63c38331067a2f82035c4b90316137a02fc0dd0e4900ce007800d01ba003c0068724803b3114088400f802a003c00e803309aa1862016c02d1af9003e00a801d00be00cc062800f011a18f202fc0150066007400780c500d900ce00e800d018a1272007c05f001d00b66408dcc803b00742fb802d00c6005400e8257006606443198537044601241278d8503e20c3c399844519da03045e1815f05f62e22019c02d001a01d4031806b0ba2107c2f586bf0d0205f435a402d803a17dc00a801d04ae00b40c886190a6e187443b84b903d62cf40448008805b00740068015158a2a9424e85d708de00b40d78535036200cc05e859515a61074761813111de0b6406f8149072e310469b87e8805b003400a8aa5093a2b3c51f800d158a11bc2eb841d044a2a1401688e914be0e6c16c82db0626370a016c00d158a1d843f4814907aa23bc33d82db1b86307c42a869f15a5007600a801d03222854016807f00920e9404a87330592025c67585591bf5025e0318dd70d6e19640468b3b0c8e314c58983bf0602137c25786a9050e0b7410b898e812b00b4082801480ff00b400a85f9003a28540c8807f132e026404b8ad915b612cc5578a91149215c40b383bf063a176c05a84e1064a141c04a40b5863a0c04192815d02c9025e21d8301142a2abc5248a91082e2b6418e85db18ca11a43848097062102560ae84ea80ff025405a8015003a28540c8807f0ab22ab203fc1670ae2072409c84df09c212bc192850700fe054434d831d077e2e642758285129504e60e48301027215640ea415d850a2e6209cc07f027205462ac8ad682730c7434d83bf023b314c32b866307ed043e0aa82ee812b005400e843b060212dc05a8a1503220254538896d1552158c52b810f023a27f463f82df0d9a18dc32c86cb07b607cc04d81c10fb5025600a801d032210ec05a8a15037e0a5404a85630272286420b8a4e827305446938507060212dc087811d027105465218417151504e62a082130272105c49f89e718fe0b7c36686370cb21b2c1ed81f3013607043df41398ae60724185895f13ea0d9c63f86cd0d9e18dc34186cb02d213ba04ac015003a064405a8a150ac604e450c8a4f14c20efc04a89eb025e35fa09cca15039210ec18084b70322043c08e813914862a2c4c88a0d18aa0b7c13486570d1a307c3078b150b5d04e60c884b708760474180813918a6195c60f8a7908d211d404b8a33012a27fa09cca25012a27d208ec40b0ca5043e1de830307f902d600e85f9005a005404cc09903460d1a04cc05f0a25025e02f8c731aa101fe2ac8a46803b007400686111072158c3ce401d812e00b400a85f902aa36ac04e8093008608ac006859500ea064c05a807f003a17840d781310182140404c8507092a2dcc3c44097801a00b400a85f900ea01fc04b810f023a12540318e4d0f122dcc04d8e24823b00542f081af0182160a087c00d0b2a01d400e80b58d56215a00ec00d0c2202d42b980750b2a0c7400e8539002a04740878167064a2ff208ec00d023a1e241df8196823b2a1450583bf0129025e01680150bf206a400a802d0bf2110c40e8183034e14e40f6809701b2134a05ac9ab159d025618e85d718fe1b3c33383f680eb2594552406b92f62b12016c02d00d501b65b2855903dd01ae38a856316c900b62fc802d002a28540c88a6900d6) (ReplayFast.packedGroup 6 0x16b42a5838d06ba15e403b800b012a0f1c297808f118210342f2408f801a01542d6854b012a00044e5838d06ba15e403b800b09b6347c2b685f710a214bc23483c7016a023c2fa86d30d0202f42fa86d30d0216ec126810b0ad6315a05ec007009611a403a85bb049a02844c683e9026a104c58c89f30f9502d626881bb1b7e33ec28a8df8812b003402a85ad0a96359203bc00b001a01542d6854b09b6117c03b85f7063e272c68f838d06ba15e407385e4811f1c5c39f40558bee023c18f845f00aa025425a821b01a202d42bc8bd2816b0d741c6826c812b025402a808f0bee0c7c05a8bb90e2e1b7412e803906b902d60478d11012a015404785f7063e3a4461580390009025602a808f08be17dc18f800d017a33e474880ff1a7630ac00487170b9200140b6862b0d4e02d404a80db1031025665880948183002c43140bd80aa2e8c2d28a0f06ba02f40c3818b04b902f6349808e816f002c39f405589b6012469384b906ba01540008d89008e0e0c46c408f816e136c04780b7896e180a047c5a5011d02d60678b950199023e5868ba3141e17a46b2400d8bee3a1c67f8381096e349c1ad8317078e003429780770b820aac000808f000e05b41688102811f3a1c25b8cff07020d6c18b800d0d2614ba03bc5c9188a023c004400d870217dc1da807719fe349c1c0835b096e02d42fb8ce5172a003418b8c8708b202dc20183fb00ce100446080bd018232fc39f40c18a0200340c08322817b12dc0bb81bd0c32061205bc38119fe0d6c25b83171af6168c25b85530596029c72d8074816b0e041ad847d055502be16f88428147002c40b4099815e02ac03a40638986026403285f700c62dfc29087af040e237a04cc073001615e45a080a3016a02640c282570b5a0e0405b8d8506d211ca05bc5f701660ed421c8074813302d405984bb014602645a0834d0af217dc03a8c7b1882375c27d8b590d6e16fc15f866d144e165c6098676816b12ec3d280a38a6a218c3798bb5022502665bf8413013214d4720886302da346a04cc413097615e45a08b7f1c8205cc5e9409580161792046cc1f132501d600584f880e7002c013407180161952035c16d033a02cc2c34051883e045a011c071115e008c69a808c804701c403a89d100d6278c02883571682277404a89d90562339c19d8073000e008c070409580e215a4457408d8ad22762038c06b13c601443db807513a20d5c5a089dd08161cf467d89c7029211bc1bc8b2508260bf44e24051821a01ac4f1800100a201c4457407580ea01ae2c8806b012900fe01f838680d701ac0464095812a278a011c3c7079627144e3846f082a106c01186d306021a0469c8c5a80b301642c640978ac2278a04ac56113b102362b288ae811312ec29887a480db355c2e28dec80a31edc021806d033e22e42d285f7069a0d5c4e889cd00a211b44e38c110ce61b4c247862d0dbe268a036c7b7008602cc12b891f163637944d181f319f61b2c2fb80510c7e27444e386d5091d014602189d10e7a273423680890166095c48f8d85163637940bf89a319f607cc0fd806d04d218e431f805103b218c436a856d199a09ec5858093056d022641e819f0b4a2cd40448da50fa2066a044cb3504022e8c1a08763055e247a038c56900e101460288d2c807f0d5c6af8ca709fe170c252803e80ff339c1ce8af080f3164424885f880eb17dc4f140738ada15d415889e080e300044ec406b8b22122c39f805f13c21644035406d922a1b2c07781f31bca1eda035c55913c5017e50a84b71bc60c341ab805903f6341c69b4057815605540964051816613e2027c0ab191d00d635b86b50cda307c039403386ae082c1c3882102f500ae0598239101a08fc6904025901a08d4690401590921584426401380f2098a006c05319f9002e0058013001a340c0c687ce8027003406280150015003601585e1001a12d4005826f004a3a6408d818d17da23541f1828e801b0094005800d0166004c02f8093015a01aa012c02b001609bc019805f004a23545a784b504de063462389ba8067002c137802b00be03a401281b3014e163c0b140258066002c4d9800d001602cc019805f015a024c028825f0a7e04640124033801600cc681802b1926178405986fd039500ce005805f02c600ac005826f01d206cc053402b8056002c059803319322cc401a82bb057a236a01acd03193202cc1378c930146015c03185cb01262cc403f85ea8057002c0198c99002a0004005803319322cc4193800b016600cc64c8015009e2cc4124825f089200ac29e8aed17860c9461983371779009601281cc8067002c019804f00ea017c04980b3011200d403185cd05ea01b42f586b70cb22c4c15d818e80db0aec3fd40358066002c036805f0166013c03a8089013e012c193844903a60c94038803503d10226005803300da017c0c680a680ff1adc32c838e80eb002c019805f00da063403a8b4f02c501d605980ad0e5606dc2c5844a806b0ae43a787670ef61bb418e8035165501c6427887f10d6256c21285ce809f06546814033801602cc019805f0126013c035c5f700d501b6681800a80a321ec031805080d7003403582bb154a2a140e88ac480d721a443881d110c1017e649800a809f002c00a804f1366002a027c00b016614740068033009e324c04980510576)) (q (ReplayFast.packedGroup 6 0x63c2798e49087a2d74738819d00160f14004818105da33ec42085df188a04fa0cecd090f42155a0ccc19900ea02b40cdc09f0ace056205ac0b5127d0666452807482b3032c0ac898a832f02d43e3418f98f601d20b7c00b078a177c6d8828102de2a8a0c5cc45097e092a052c0a5125906266658222830712fc0ff8c708303002467c8cc682fb2d8c0ee417b8f16052443a4177929604c200dcd8d003505ce24a8347003208b205cc70302e602e203dc72d00f60c3c6c388a682e70f1461140158b2211bc2eb82df029223bc20e801482db3554176800c82d3002c41d82a91105059e00587ac819b033414d40518ba201420b2c00b04cd058e0058984810f002c0434161801620ba0afc00b17750576005868482b3002c546415380161bca0a8c00b1035053e0058226828f002c5b64145801630320a1c7d90625047e32c866d023d050600585ba81df0944077406b82620a0c059806b110504660058118827f37041104119827e046441f413f8166248c150899c82330a944ce410982aa01d207fcd5b00910336022828a8193033448f409f8016093204ec0d1109d01ae1528022808b0114035809f0bee02741ab81191a2e13fc1e587e4808b00ac035809f0bee03fa015c06b013e17dc04e800b1bc20d5c0648009005630ac37a402b8056169c0228376805700ac022c271008a014c0d6402b804e09c401580b306ee0ec42d580290166073408440ff813a03fc6f04139806201d2035c06b078e0c3c40a809f0153002c09c406b815201ac04f80c906fe0c52054c0a9040e31cc695406b80d60c5209cc02714b10326003838480d701ac04f8d3519f203246ff83891da1032667c809f1a6a313c08080c881ff17dc04f8139000901ae04f85f7013a169c07f8a5100a6002c05b80dd188e135c03540ff8bee027c04e83570272001462384d701fd04e61ab8353028a04e41e5848506ae051467c88bf0bc62f9209ccdef161904661ab80a9040e204207fc00b02322962064c701016d02a62958cf716ed027e09c809f09fe04fc668821d019204043ab8139013e03fc02084ff027e017448b873f013e13fc09f80c919a20404054413f813e016c27f800b05e6365209cc09f1c6e0322084c24510f5032623385c70ca1027e1a9809f0192095c66881411b9202da064c0c9013e11740848c51001104265bc821c8193027c1a9845d000e09fc6c48c010bee10840648dee813f027c70f846508c2171c6ca8c5d02120944005880c821311947488109015202da07fc4ff06e622e40778612813f3a44205800506a6027c07f8cd10153365400482cf0312087204fc40b000a09c47488640812f064450a800b0eb1008e00580d50e72247c01189d9080a0a3c04f828c8047002c48f80d50e7215a44578023091a268a011c00b012e002c09c800b01521edc5da89c5004617dc4e840238016095401189cc8153002c0548d97190a09d409f8d4d0047008c2ad89e0827f002c09cc567137904de0548d0d176d035606a807481bf008c4e6407581be01d209ac2df0f3d00d61e080348263002c311412b89b20c3208fc3c108ad04764818024823301a441a4117801626fc15082a512aa02cc42f411580a608dc66741139312121a088c27f1aae0112081cc5f095900de2f3803681af035c38e40f981f6080408840f580161e0c059898481e3010c5fd80090312040c6d240d781f20f3c6ae409d870e006a03ece83132d006606b807d1b5635e404186dd00fa36ac6bc808302263614118807d1af236ac0418ed1028e03c404e804301f603d414c83cb08be079c467844500160062078c00100fa36ac6bc80830b7e16f406b80f11b0a3b44118811501ea045c1a982410a7a086c245873e822f34dc66f8460822b035c03e8d791b56020c089c00903fa04da078c07d1b5635e404186dc81af01f46d58d7901061b746d2409d8dba1b64004407d8e9601f402184ab038237ac0fd8d3080fb010c08a814f02a6027403e837301ae04ac078818b03221b7407b80f90226249402d8de50002004a078c04302560dcc6d28d850682334c2088353195232cc10840d781ae045204ec0a91add01f604e800b00f9027608a8001008603c404e89c880fb04540aa8001072e054c0a781430086045c6d28d85028e08c42fe8cbb00fa0c0403b85bb0f062db424f867d0cb2315470c80c51a26089a08bc04309ae1b743478a1a822b000403a80b3032a1042089c80f06c10256636809482232c0c70e410f98421694707410584e203dc5fd876904c1040e0fe82070685039e005865501ce02cc43f40ef83f2087a075c4b706ae0f2c69a833e81d3366c09140e780162462072c84b1a4a090c4d340e3801620d2070c84f001624e206fc0b301450376138880c804b09c401240db8166034600588c8819f002c3c140cd8f6e026c4e240cb80162a5a062c00b0cee36f44b640bd889e121a00ac01500ef01dc05ac00b193501de0058e28802b002c00a8077016a15844d740b58916002c3728015854a01dc00a80b30aca122c3fb4015854a02cc00a4095896e102c1008d291bda347c67c86c71aae371c3f58c1d0e3101de00580771369023e25b8c6d040213dc3298de31afd01de03b82a1127901de059884d00160a944da40559cb635ca006c00d00aa0d7c1ad8d27071a047c2d682cb14562e8a02ac00d00aa) (ReplayFast.packedGroup 6 0x402482b3005e33fc1808dd7055212dc2fb8141121e221401a86f90ad6043c48880eb121901262a080268067009c00680330262158c02b4033806600a401d8049034601d2024c03b009e00a400680b5009210bc07a40498b9a17ac35b8659009204c415982a90aca2212024c05f021e10ec1808e1901e900ce01d804f0052003405a805100a6174c1518075028210d42f586b70d6a196460f804906423164236846f021e00cc6b48301077a0f2c1eb89508093003402982a3007600a40248191100d014e0288029007602d40298413086a02740e285631371014e014803b00aa014c024405580aa00ec02884b7009e003405a814101ea0e846eb80350f761ad4087846f183e35a41e580c480ab014401d84b70052035407f819100aa0c842b2870680ab00a401d84b701fe014e0c8810680a30034098404f801a02d429381310076019400689a1016a14540148087007f061c0c884b7168215e40c280090f46310409180d680530304006c03b016a02cc2458073055a063401f802302a6173402780f5085e17ac35a8c1f00a202242fb800d09ae015417688270f82034c2b68a0f15e2014c01483290946111202ac03b055a02cc0a9818d169e3212028c0b3028a008c01d848b0aca300a027c0b302a6008c01f803b055a06342458c1b18ee06d441388590166054c05682ad031a01cc00684d700aa0fac4ba810f082638d40b0403f80e602cc01d80b50a0e14b4293800d02d100ee065803f007602cc028403b816600ec03480750e6e04da01fc075009e02d4065808b01261484034802701ea0acc154842f01321c6c087803f026a2422045c03b00d205540458dab0133159c0af4057813e02cc0b2404f819601a404c80cb007601a4013807508860b8c02b8155009e064c2e1814d06a2049c2ab88dd095a081c22d40cb819602cc071415782d606f20a7c47d01fa3232091ccf91d2204046c48c01084103c610082d1101a0df412188ac81a303c4068411b8ada15cc08d410f829e048c059810e8247002c05980231525043e011886e814702cc691820116c6043c0ee4085897e001c103827d0146378c4fb40478166002c41e827105ae03b469082db004a20345b1821f0486048c02385f7134e35dc43a886f069e0212091c00b004a02cc41e8d2105b609c42fb80451bca21d4437878b05d6048a090c27105ae371c6b8821d044209640908509008a011a099cd9700e904ae005804a81770c2405a401f88da007a01ec03d062609dc3ec8d5701762e32068c20101a1045e12886b081b702ac15b40b5801637cc06d80b4801b122c00580b30c8a0032070c15b191205ba05ac0b50166038206fc15b1911028e13e8c26813b10bc0954017802e3044537406f81be2782030c0b7009717dc059883d05c20184000815b013a05ec405811710de028c17688430abe220425b806f02f2256c0258b2704a62c8a051c15b0056028a08bc0b30f160b8443a846d134a0604421823318ee1bea051c0b3133d018605982a70145003601185f7013a003421a84230df610bc4338031022d00360058157013a002c01384b70fbe06e4030856d1756283c2a8813302da003410281a48267002c01384b7055a06342fb8133175a1132030c5f7013a0aa43f98837106615ac28a84351056018465288310056209a0c4c51f02dd0606073887502f60de20b7c00b0eb90016022832d0009056e245815a82c709646a0415b8a6e02da09fc4e309d104ae21a8116823f02cc067411d838a17dc29b83f50895046e66e80e6822b3844156410f85da2d8c08e4023854a0abc15d802282170c2406741038bb238fa072c5f7068d035e08d8c2f0d29034600c8de51b4a095c087401f823e007c33e8d38811f064404740b981ae0d5c44f40a781f604140c040859a8e1b2409140778402152403685450aa901c61e483c703060022033c0b30261018e13880e4807700ec03380cf00ee148403180c50016019c03b80270076033c0a0842b0ac204c42b485671bae057c35b86590f72053c3cf873d008a2faa033c03b0166058c033842f01a1019e005806900ea2edc0bf803b0166058c06885210612375c35b86870cb235d426740638a42180201dc00b00d200ec47d84f51a3501462b381648077002c034807518f6009c2a08141018a00ec20f846f0c3e375c313856d0d7e1a040cb810b02be0144095814e80a3107c6eb86bf0d0211bc08586b50cc6187c313822f0b9a11dc0288d8b18b20c6c2bb403b801601a4285851b00e2018c0984021831e10f47248dd10042273c2fb803b096e01746c080850142004423c815a80bb1b743cd403b8042002c21e89cf0bee009c1a340218bee063c0cc84f31ba2392421e83c5007605341b4802114da312c08140218332063c2798dd11c92002c1e280210bbe12ec3d9818b19e6019c2028280804339240cc803b06d2053421e818f09e6374400583c5188614e408184810cb62c0c4cc8021014e01d44c6818903c2092a01dc1991ba210f40c7800b027e010401d847f0902017408a8bd7128e029e2de84bf15fa029c05c41158016063c0cc84f31ba204fc01d84810cb610f42108b0d08fe010402e802719f6210408a892900e904562ef8dd1078a33cc460816f04822c2408a403b833239241b7843d1ba200ec256413f8016392421e813f16ba0674013413f8332))) (q (q (ReplayFast.packedGroup 6 0x383c3cb84070e322c3c1f083ff01b501de1998e0e8037006c024403f800a17dc00d803f1a4a065a01fc005003600fa012c005021204a4002801b004a00fe138803e804b006c00282d704320a3401f40058216006c01481a9000a025410082d5004a17e2002c01b000a042c03b820105aa00940d240778216006c0d64005800a17e200fc0dd003d00160768005022205b403b82e11462270c08241118036159c014410b800a17e200dcc6d003504160bc818f0315006e0b981b711e900160128855003600140828008800b009442a801b021604445ab800482230064087c3151041042e01288550d72054a081c8c119210406089805481fb022c1f440fb81a216dc06b8055000e2f6207cc02300c1032e2bd80cb1aa903c6011812a816b0cbc05a40ef863a02d206ec4290169036e22783d081af119c08740d186ae043a065c359021d02fe07e810e814b0404087409581f6043a043c3cf021d01fe1e5810e80f7110c03d406d816605a202fc8b100fd016e02d8bd680b30b8c03a4037896a178404340219ace144c03a4015808a043402f8059026204ec2b18561030200a425b8095002a008401b814080b3017c0228059019615a42b58029030217dc0a080d700da16e405f406d816a05042098b71083a273c0c6405980da06042b3805880db17dc02f80450282035c00581591b321b3431b806302be18a40104063804a215202fc02f00be05da022c0c100da018c022802e80c701b42ad806280db04c409d85630ac2060400c8028808b030405280290ad2159c06581810bee045c068804300da05040af86b3021e035c022815501b601d2022c043003e0f0471380450ce224aa052c0010181018e00080288043043c010813102be17dc06e814080bf157c2ad80cb00b305bc014402182be113c2c885630ac205dc09d81810052005400c81410182029416f8c15031a00840aa80590d5a0d346aa856d020602fa02cc2df0cea19cc31f86d31aa62f9c0f985b3023617c2022c4530cea19cc31f86d311f900de1ab8059128e011200ac13b02621584014809502be006406084b7006e0054087818d06ae017c02c8c7319c2166c03140d788d211b4237810f178a063201bc0bf0ab200bc248844f0bb2035c636801902be06040c182e7073e0b1c20980ef1c8200da077c5d901ae00640c0839f0ab200bc636815f05ce0b1c248818f16e1035e06080d7134a057a06ec9a5017d035e06b8559005d035e2c88561005202542b18180817f002c0ac40a78506033a051c09b093101de005818680c70f2c1bd40578542059a023c0b301ad011602f8057001100e60a48164806715a4013c00d0195009601280270366056c0c44027804a06e401981630072009c03b80e100520344042804501de2c6c06e87dc808b02141b6800907be020c088403984b20992019c00b037200942fb8b63006602dc6238063014500ce12b861d03ba00a40cc804701f2159c0bc8771021e05b42b68032804b009402280a70336056c01c40a7804a01140dd404784fe17b2012c045037209c4090819500520094053800b01e206d2012c1b9008a002c012817c808b06e40228023008d01160dc80450052187405b4045816a011408781b90bee02fc0178b7f01ce1434258810b019e058c0bf84cf0d16197c451814082c7058c013804c837705bc0d641b981c200a410081b4836f056c2ae816e836b156c01741b3809200ba0d8c2a10245054e01780bf82de01262ad8028805f002c0a98023054202fc059802e801b00340244047801a011a08dc00d023504ae006812a80970034025406f801a01ba030c00d00c1039600680e4835f00343a240c9801a03220bdc00d02f5029600680a482e700340b9406b801a01aa03ec00d00f9039e00680e6815f00340574125801a049209dc00d027506b600688e88357003449b41a9801a12f20d3c00d1151069600688388347003450b41a1801a33ea0cfc00d068d06760068b7a832f003424a4193801a2aba0c8c00d13f90636006896c831700345274187801a26f20c0c00d129d05e60068a5682db003452e416b801a1e2a0b2c00d0f29057e006892c82b3003448f4155801a257a0a9c00d13c1053e00689c4829b003443a414b801a239a0a2c00d120d050e00688f8826f00345654135801a2742097c00d1179049e0068a12824700344d14107801a27d207fc00d115d03d600689e281d700343de40e3801a210a06bc00d10b5035600688ec81a7003443540cb801a226a063c00d1015030600687aa817f003444040b9801a1eda04ec00d152102660068131027615940244093859e2a0a045c3c7021d021e13b85c880e7052c097406d808602e2015c02b0e5101a62348067978a043a006c00b001901961928c411681009e60582010286009c35383550af60eac1ca405f83fe33da02bc35718e6053c467804108f50156230810e80a7159c04f405180ce05a2027c283007f00a42b0803e8093002c17f403f8bee04c201dccc1180d00d620b80b480670f0c20d860b0d9a03b433687b500d900a607180b302b1009e1898201028630f41c5400d801a02d401985f7004e10d40a04027804e0acc01d80330bee00340148097006a050429b807507ea0ce402780b519fe1c5c180803f1bae1af4327808700ae303c05f80c6806b00a401d8033012e14dc027800d016a) (ReplayFast.packedGroup 6 0x740148283009e031400981410c5a1b3431b8567122a027c07685691b26009a002c01100520024009800500650026000801d0022031400582c1034200340048c1500ad003600582c103420044014800f0002022c03a84d3014200b40088029001a014a007c001003a03140a0862d0d9a18dc2b38015013e2454076800e8023000400e800b0e1601d401180b318ee02b40b080e3015e004404580fd0e6a104c0bd8dad02990046000801d01a630540b5400f8002022c06b800d81a206d2004c3c302be03040ac84751275000600780010046000c03580e10052159c02340038046000c2b580468007008c01f80c68003005c00a800900060b0400581a100220004014855b005e05040678147001a02ec02b874102e2192432b806f018a307c6e58066802f002408a8074801300440018017000200a42ad802f0ad2052c1398143017600245a080e70962175400c801b18de377406a83bd00ce035c23480ed00160b045f580ff007609ea00dc26b007900662ea83c108da38646ee84dd0cae0b0c0464009869a150c0684003802e17dc00080290ad200240a58273025e050c05d800301aa0efc629846f0cae002c33185dd01fd00260058008801b007c02180d11ba5002600281070232037400080290176156c01781a1024603a40688009021e03aa004c005020e046406e8123000200a405d81a101d2156c017800900d216e2004c0050322175c0838119035606bc0a488ef014612640d08c6300290006000801700360a0c0b7400180160004001801b0012009400c802f0abe0032012c0010006005c17681a1003600242fb8023004a00ac25b87c901ce018431d8537023e22c40ab813f069a36e4366866d042a0572015c18501110096017855f0049006e00b80150166002c018801a804b052c097814304aa059200dc01501be02cc017855f0035006625b802a801300643a585f700120a0c04c40098b1e0052000c009005e157c0088025000205bc01340018002002c06f80ff029603540a1803918d10096004800f004a049c007802f0abe00140a24025801e0024008802f0abe05140c9848b001e05cc09b809d00fa369c32b800b183e11c407a4017801e01aa008c00f0bee01aa004c00f096e0044020809d03260efc004804509be11d400b856d0dc61b343368451069a0dd41b8802500bd005e0078011008202740c9800908ea175c25b8551069a005c33786730cce1b4c2f982db05be366409380f504ee0b4c024803701ce03bc01a84768093024406d4045801e0044020809d03260024180803518a6195c6358045069a1622022c00f0082064c180809d006a314c32b8c1f002200246aa856d0dc5002625b80d1008a35542ab80350602175c2b68c530cae307c2f785f108d201540438009040e0b7c093404581a2355425b8557047a137c024837515e200960128dde808312dc2fb8447088a01040598537168a0dfc08f830100ca0504026804b008901362fb80d10196021c080404b833a02f45f780b5180901160ce80bd17e501060058031811203e2008c4b70022056c26d819502dd0046007848b0261003e03c8591001e004404c85610b1e00a2008c56100520064022400f8aca003c0068010805701fc07d40118b2200ac00a400f8ac200a4007848b0029003e008800f02b900461418050801f15840148011050615640178591014e00c41e0800b02a2015c0d08a150876026c0738301001d00c625b80d100b635542ab81ff0062002404380bf00aa233c0208d908063035c0438008805b380c06b401382be002c0d84005802200a40da8063001600b45b180050022004c1008029006207740428cf90012355c0418c850dad00c60188005002632f40264031805a004c58d813d150100b642a8013832e00460088d5900290046141816f050601b4017855900ed000e01280310bee002c02580ff000615ac0c34003803a0044141800b0062012c06480b9026a052405b8013029e0dfc00183cd005a01bc0528541019a035a009c01301fd012e1508010806300c403b8010809303441b84031802215940064011802a0044015c0b300460492008c01504e200c401580110f8500ae0188015005612dc6238b4d0046012a015c031002a00ac0d14031805e005413880310092004674c84b5002230aa018c01501e202a200ec075011e007421f8d63006202843ab80b6803b007404080750eca2294014808f131a06d40ff8afd04420db42ab408f8272007401980288103066400ec01d087e01d200ecd6300ea028400e8717015a02da00ec01d011e0c3c146809518f6024c040809700ba067a04bc08f061e024c0d340958102063c0584093810234ec31d801d051a02da00ec00b0102002469d8175012632bc06c801d1d32136c2d4863b0386018200ec3c5011e0c3c00580810012170469d8093195e31ec00e81a6812717041e280c3031e040a047c76500e901de141813080db023c05b40518ac6027a022c023008a011e023809e808b008c08685670ac600a4022800100d901162b380290ac615ac02280b70262025c006402580ee002c012856501ea0a940284077800201ce0098025800a009401fc0b3004d00f600580fe804b001400dc023018d004e2b48028800b00142fb802501e6025407b803f01260b3400d802f00ee0ba401e80731636004c131812d1a12)) (q (ReplayFast.packedGroup 2 0x34002807100b100160068001000a000c005800900ea144c003805c801b0004002800300420022005c0050012000400580e50013000c00280e10bf1000e0048002801701ec03a4003800a0004001801d0132047405b4009802223ec0004005800a002400a840502650026000800500ea02ac039800b0342) (ReplayFast.packedGroup 0 0x2400180010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27184 : (runProg 6 (evenMask 217) (s27184,get4 s27184 0) p27184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h66 h69 h75 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s27184 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5066,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1058,Z5566,Z1058,Z1058⟩,⟨Z2220,Z7843,Z2220,Z2220⟩,Z3337⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5188 u124 124),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1282,Z5775,Z1282,Z1282⟩,Z2434,Z3762⟩,⟨⟨Z644,(R Z5305 u124 124),Z644,Z644⟩,⟨Z1712,Z6860,Z1712,Z1712⟩,Z2663,Z4764⟩,⟨⟨Z887,Z5400,Z887,Z887⟩,⟨(R u71 Z2007 71),Z7473,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2858,Z4904⟩⟩,⟨⟨⟨Z164,Z5084,Z164,Z164⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5666 u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2249,Z3489⟩,⟨⟨Z470,Z5211,Z470,Z470⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5802,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u128 Z2486 128),Z3824⟩,⟨⟨Z683,Z5330,Z683,Z683⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z6935,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,Z2680,Z4794⟩,⟨⟨Z917,Z5427,Z917,Z917⟩,⟨Z2047,Z7563,Z2047,Z2047⟩,Z2911,Z4945⟩⟩,⟨⟨⟨Z289,Z5111,Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z5699 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2275,Z3613⟩,⟨⟨(R u75 Z525 75),(R Z5248 u100 100),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨Z1447,Z5838,Z1447,Z1447⟩,(R Z2556 u97 97),Z3864⟩,⟨⟨(R u71 Z751 71),Z5363,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1835,Z7078,Z1835,Z1835⟩,Z2719,(R Z4839 u100 100)⟩,⟨⟨Z971,Z5467,Z971,Z971⟩,⟨(R u57 Z2089 57),Z7727,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2957 121),(R Z4993 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5151,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u96 96),(R Z5745 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2342 u110 110) u125 125),Z3715⟩,⟨⟨(R u75 Z581 75),Z5270,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6790,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R (R Z2612 u118 118) u122 122),Z4299⟩,⟨⟨(R Z809 u96 96),Z5382,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7392,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u62 (R u54 Z2783 54) 62),Z4868⟩,⟨⟨Z1008,(R Z5504 u124 124),Z1008,Z1008⟩,⟨Z2166,Z7800,Z2166,Z2166⟩,(R u121 Z3059 121),Z5036⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z5070,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R Z1070 u69 69),Z5574,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u75 Z2230 75),Z7851,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3372⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5197,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u28 Z1302 28),Z5780,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2450 u127 127),Z3780⟩,⟨⟨(R Z650 u69 69),Z5313,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1726,Z6867,Z1726,Z1726⟩,Z2667,Z4776⟩,⟨⟨Z895,Z5405,Z895,Z895⟩,⟨(R u71 Z2016 71),Z7484,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2873 u127 127),Z4918⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R Z5090 u100 100),(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R u7 Z1141 7),(R Z5674 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2253,Z3519⟩,⟨⟨Z478,Z5217,Z478,Z478⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5809 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u128 Z2499 128),Z3835⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5336,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1820,Z7005,Z1820,Z1820⟩,Z2684,(R Z4801 u100 100)⟩,⟨⟨Z947,(R Z5445 u100 100),Z947,Z947⟩,⟨Z2058,Z7627,Z2058,Z2058⟩,(R u128 Z2922 128),Z4949⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5132 u100 100),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1197 32),(R (R Z5705 u100 100) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2292 u100 100) u124 124),Z3642⟩,⟨⟨(R u75 Z535 75),(R Z5252 u100 100),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5848 u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u54 Z2572 54),Z3880⟩,⟨⟨(R u32 Z774 32),Z5368,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1839,Z7092,Z1839,Z1839⟩,(R Z2745 u61 61),(R Z4844 u100 100)⟩,⟨⟨Z976,Z5482,Z976,Z976⟩,⟨(R u121 Z2119 121),Z7769,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5159,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),Z5754,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2401,Z3722⟩,⟨⟨Z590,Z5277,Z590,Z590⟩,⟨Z1590,Z6807,Z1590,Z1590⟩,Z2632,Z4743⟩,⟨⟨(R u1 Z823 1),Z5386,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z7436,Z1951,Z1951⟩,(R u62 (R u54 Z2790 54) 62),Z4876⟩,⟨⟨(R Z1017 u92 92),Z5533,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7813,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u28 Z3091 28),(R Z5045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5076 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u69 69),(R Z5582 u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2236,Z3384⟩,⟨⟨(R u65 Z431 65),Z5201,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5786 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2454,Z3789⟩,⟨⟨Z654,Z5318,Z654,Z654⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6878,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z2672,Z4785⟩,⟨⟨Z903,(R Z5410 u124 124),Z903,Z903⟩,⟨(R u71 Z2022 71),Z7518,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2878,Z4928⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5094,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5683 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2257,Z3566⟩,⟨⟨(R Z487 u66 66),(R Z5223 u100 100),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5817,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u57 Z2509 57),Z3841⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5353 u100 100),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1825,Z7033,Z1825,Z1825⟩,Z2693,Z4806⟩,⟨⟨Z954,(R Z5449 u100 100),Z954,Z954⟩,⟨Z2072,Z7656,Z2072,Z2072⟩,(R u57 Z2940 57),Z4959⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5138,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,Z5717,Z1212,Z1212⟩,(R (R Z2316 u46 46) u61 61),Z3663⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z5256 u100 100) u124 124),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5857,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2589,Z3884⟩,⟨⟨Z788,Z5373,Z788,Z788⟩,⟨Z1894,Z7166,Z1894,Z1894⟩,(R (R Z2766 u118 118) u125 125),Z4855⟩,⟨⟨(R u28 Z981 28),(R Z5492 u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2131 u97 97),Z7781,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u57 Z3021 57),Z5015⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5172,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),(R Z5759 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u63 Z2409 63),Z3738⟩,⟨⟨Z626,Z5288,Z626,Z626⟩,⟨(R (R Z1603 u96 96) u127 127),Z6837,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2640,Z4752⟩,⟨⟨(R u65 Z847 65),Z5391,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7454,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u63 Z2827 63),(R Z4887 u124 124)⟩,⟨⟨(R Z1022 u92 92),Z5547,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2189,Z7825,Z2189,Z2189⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5057⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5661 u100 100) u124 124),Z1108,Z1108⟩,Z2245,Z3454⟩,⟨⟨Z456,Z5205,Z456,Z456⟩,⟨(R u75 Z1381 75),(R Z5794 u124 124),(R u75 Z1381 75),(R u75 Z1381 75)⟩,Z2472,Z3803⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5322,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1765,Z6892,Z1765,Z1765⟩,Z2676,Z4790⟩,⟨⟨(R Z913 u66 66),(R Z5419 u100 100),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z2036,Z7551,Z2036,Z2036⟩,(R u54 Z2890 54),(R Z4940 u100 100)⟩⟩,⟨⟨⟨Z269,Z5098,Z269,Z269⟩,⟨(R u71 Z1167 71),(R Z5693 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2261,Z3593⟩,⟨⟨(R Z492 u66 66),Z5230,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5825,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u121 Z2542 121),Z3860⟩,⟨⟨(R u71 Z745 71),(R Z5358 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,Z7070,Z1829,Z1829⟩,(R (R Z2713 u100 100) u124 124),(R Z4811 u124 124)⟩,⟨⟨(R Z967 u67 67),Z5457,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R Z2081 u100 100),Z7703,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2947 57),Z4973⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5145,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5728,Z1224,Z1224⟩,Z2332,Z3708⟩,⟨⟨(R u75 Z574 75),Z5264,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1499 u125 125),(R Z5866 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2607 u118 118) u122 122),Z4253⟩,⟨⟨Z802,Z5377,Z802,Z802⟩,⟨Z1911,Z7296,Z1911,Z1911⟩,(R u62 (R u54 Z2774 54) 62),Z4861⟩,⟨⟨(R u28 Z990 28),(R Z5497 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7792,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u63 (R u57 Z3031 57) 63),Z5026⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5180,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5768,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2428,Z3757⟩,⟨⟨Z632,(R Z5296 u124 124),Z632,Z632⟩,⟨(R u32 Z1614 32),Z6854,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2657,Z4759⟩,⟨⟨(R u65 Z854 65),(R Z5395 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z7464,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2852,Z4895⟩,⟨⟨Z1051,Z5555,Z1051,Z1051⟩,⟨(R Z2214 u11 11),Z7830,(R Z2214 u11 11),(R Z2214 u11 11)⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z5062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5067,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1060,(R Z5570 u124 124),Z1060,Z1060⟩,⟨Z2221,Z7844,Z2221,Z2221⟩,Z3351⟩,⟨⟨(R u65 Z418 65),(R Z5190 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5776,Z1288,Z1288⟩,Z2438,Z3763⟩,⟨⟨(R Z646 u69 69),Z5307,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1714,Z6864,Z1714,Z1714⟩,Z2664,(R Z4766 u124 124)⟩,⟨⟨Z891,(R Z5401 u124 124),Z891,Z891⟩,⟨(R u71 Z2010 71),Z7479,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2863,Z4905⟩⟩,⟨⟨⟨Z184,Z5085,Z184,Z184⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5668 u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,Z2250,Z3498⟩,⟨⟨Z472,Z5214,Z472,Z472⟩,⟨(R u28 Z1398 28),Z5804,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2487,Z3829⟩,⟨⟨Z689,Z5333,Z689,Z689⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z6937,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,Z2681,Z4795⟩,⟨⟨Z938,(R Z5429 u124 124),Z938,Z938⟩,⟨Z2048,Z7586,Z2048,Z2048⟩,(R u128 Z2912 128),Z4946⟩⟩,⟨⟨⟨Z293,(R Z5113 u124 124),Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R Z5700 u100 100) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2281,Z3619⟩,⟨⟨(R u75 Z526 75),(R Z5249 u100 100),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1459,Z5839,Z1459,Z1459⟩,Z2560,Z3866⟩,⟨⟨Z758,Z5364,Z758,Z758⟩,⟨Z1836,Z7079,Z1836,Z1836⟩,(R u54 Z2720 54),(R Z4840 u100 100)⟩,⟨⟨(R u28 Z972 28),Z5469,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u57 Z2095 57),Z7728,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2961 121),(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5153,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1233 u96 96),Z5747,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R (R Z2344 u110 110) u125 125),Z3716⟩,⟨⟨Z583,Z5272,Z583,Z583⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6793,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2619,Z4735⟩,⟨⟨(R Z810 u96 96),Z5383,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1924,Z7407,Z1924,Z1924⟩,(R u62 (R u54 Z2786 54) 62),Z4869⟩,⟨⟨Z1009,(R Z5506 u124 124),Z1009,Z1009⟩,⟨Z2171,Z7808,Z2171,Z2171⟩,(R u121 Z3060 121),(R Z5040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5071 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u69 69),(R Z5575 u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u75 Z2233 75),Z7852,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3375⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z5198,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5781 u124 124),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R Z2451 u127 127),Z3782⟩,⟨⟨(R Z651 u69 69),(R Z5315 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1729,Z6874,Z1729,Z1729⟩,Z2668,Z4778⟩,⟨⟨Z897,(R Z5406 u124 124),Z897,Z897⟩,⟨(R u71 Z2018 71),Z7486,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2875 u127 127),(R Z4919 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z5091,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u7 Z1145 7),(R Z5676 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2254,Z3524⟩,⟨⟨Z479,Z5218,Z479,Z479⟩,⟨(R u28 Z1403 28),Z5811,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u128 Z2500 128),Z3837⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5337,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1822,Z7018,Z1822,Z1822⟩,Z2685,Z4802⟩,⟨⟨Z948,(R Z5446 u100 100),Z948,Z948⟩,⟨Z2059,Z7628,Z2059,Z2059⟩,(R u128 Z2924 128),(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z5133 u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1200 32),Z5708,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2293 u100 100) u124 124),Z3649⟩,⟨⟨(R u75 Z538 75),(R Z5253 u100 100),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5850 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u54 Z2573 54),Z3881⟩,⟨⟨(R u32 Z777 32),Z5369,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1842,Z7155,Z1842,Z1842⟩,Z2757,(R Z4845 u100 100)⟩,⟨⟨(R u28 Z978 28),Z5484,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u121 Z2121 121),Z7772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3018,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5163 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5755,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2402,Z3733⟩,⟨⟨(R Z598 u92 92),Z5279,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1591,Z6816,Z1591,Z1591⟩,Z2634,Z4745⟩,⟨⟨(R u65 Z840 65),Z5387,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,Z7437,Z1954,Z1954⟩,(R u62 (R u54 Z2792 54) 62),(R Z4881 u124 124)⟩,⟨⟨(R Z1018 u92 92),(R Z5540 u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2186 u122 122),Z7814,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3092 u58 58) u64 64),Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5077,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5584 u124 124),Z1076,Z1076⟩,Z2242,Z3390⟩,⟨⟨Z440,Z5202,Z440,Z440⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5790,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2459,Z3793⟩,⟨⟨Z657,Z5319,Z657,Z657⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z6879,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,Z2673,(R Z4787 u100 100)⟩,⟨⟨Z905,Z5412,Z905,Z905⟩,⟨(R u71 Z2023 71),Z7519,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u54 Z2879 54),Z4929⟩⟩,⟨⟨⟨Z247,Z5095,Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R Z5685 u100 100) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2258,Z3570⟩,⟨⟨(R Z488 u66 66),Z5224,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5818,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u57 Z2518 57),Z3854⟩,⟨⟨(R u71 Z739 71),(R Z5354 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1826,Z7034,Z1826,Z1826⟩,Z2696,Z4807⟩,⟨⟨Z958,(R Z5450 u100 100),Z958,Z958⟩,⟨(R Z2077 u100 100),Z7685,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2941 57),Z4962⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5139,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1215,Z5720,Z1215,Z1215⟩,(R (R Z2318 u46 46) u61 61),Z3668⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z5258,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5858 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2590,Z3885⟩,⟨⟨Z795,Z5374,Z795,Z795⟩,⟨Z1899,Z7167,Z1899,Z1899⟩,(R (R Z2767 u118 118) u125 125),(R Z4857 u124 124)⟩,⟨⟨(R u28 Z984 28),Z5494,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2145,Z7783,Z2145,Z2145⟩,(R u57 Z3022 57),Z5017⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5174,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),Z5762,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u63 Z2411 63),Z3739⟩,⟨⟨Z628,(R Z5290 u124 124),Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),Z6848,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2644,Z4753⟩,⟨⟨(R u65 Z849 65),Z5392,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7457,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u63 Z2830 63),Z4889⟩,⟨⟨Z1023,Z5548,Z1023,Z1023⟩,⟨Z2210,Z7827,Z2210,Z2210⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5058⟩⟩⟩,⟨⟨⟨⟨Z161,Z5081,Z161,Z161⟩,⟨Z1114,(R Z5663 u100 100),Z1114,Z1114⟩,Z2246,Z3455⟩,⟨⟨Z459,(R Z5206 u124 124),Z459,Z459⟩,⟨(R u75 Z1384 75),Z5796,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R (R Z2475 u46 46) u64 64),Z3805⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5323,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1767,Z6897,Z1767,Z1767⟩,Z2677,Z4791⟩,⟨⟨(R Z914 u66 66),Z5423,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z2041,Z7558,Z2041,Z2041⟩,(R Z2903 u64 64),Z4941⟩⟩,⟨⟨⟨Z270,Z5099,Z270,Z270⟩,⟨(R u71 Z1169 71),(R Z5694 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2262,Z3594⟩,⟨⟨(R u75 Z520 75),Z5231,(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5826 u124 124),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u121 Z2544 121),Z3861⟩,⟨⟨(R u71 Z746 71),(R Z5359 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,Z7071,Z1830,Z1830⟩,(R (R Z2716 u100 100) u124 124),Z4820⟩,⟨⟨(R Z968 u67 67),Z5461,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R Z2082 u100 100),Z7708,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4976⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5146 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1227,Z5734,Z1227,Z1227⟩,Z2334,Z3710⟩,⟨⟨(R u75 Z576 75),Z5265,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1553,(R Z5869 u124 124),Z1553,Z1553⟩,(R (R Z2608 u118 118) u122 122),Z4255⟩,⟨⟨(R Z805 u96 96),Z5378,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7298,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u62 (R u54 Z2777 54) 62),Z4862⟩,⟨⟨Z997,Z5499,Z997,Z997⟩,⟨(R (R Z2161 u46 46) u58 58),Z7796,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3032 57),(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R u71 Z369 71),(R Z5181 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),Z5770,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2429,Z3758⟩,⟨⟨Z635,Z5299,Z635,Z635⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6856,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2660,Z4761⟩,⟨⟨(R u65 Z856 65),Z5397,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),Z7465,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2854,(R Z4896 u124 124)⟩,⟨⟨Z1053,Z5556,Z1053,Z1053⟩,⟨Z2216,Z7831,Z2216,Z2216⟩,Z3318,Z5063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5068,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1064,Z5572,Z1064,Z1064⟩,⟨(R u75 Z2225 75),Z7849,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3352⟩,⟨⟨(R u65 Z421 65),Z5193,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1290 28),(R Z5777 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2440,Z3764⟩,⟨⟨(R Z647 u69 69),(R Z5308 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1723,Z6865,Z1723,Z1723⟩,Z2665,Z4768⟩,⟨⟨Z892,Z5403,Z892,Z892⟩,⟨(R u71 Z2012 71),Z7480,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2864,Z4915⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z5086 u124 124),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1129,(R (R Z5670 u100 100) u124 124),Z1129,Z1129⟩,Z2251,Z3500⟩,⟨⟨Z473,Z5215,Z473,Z473⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5805 u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u128 Z2488 128),Z3830⟩,⟨⟨(R Z699 u94 94),Z5334,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z6942,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,Z2682,Z4796⟩,⟨⟨Z940,(R Z5443 u100 100),Z940,Z940⟩,⟨Z2049,Z7598,Z2049,Z2049⟩,(R u128 Z2913 128),Z4947⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z5128 u100 100),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1182,(R Z5702 u100 100),Z1182,Z1182⟩,(R (R Z2289 u100 100) u124 124),Z3620⟩,⟨⟨(R u75 Z529 75),(R Z5250 u100 100),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5841 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u54 Z2566 54),Z3868⟩,⟨⟨(R u32 Z768 32),Z5366,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1837,Z7081,Z1837,Z1837⟩,(R u54 Z2723 54),(R Z4842 u100 100)⟩,⟨⟨Z973,(R Z5471 u124 124),Z973,Z973⟩,⟨(R u121 Z2112 121),Z7729,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2962 121),(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5155 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1234 u96 96),(R Z5748 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2345 u110 110) u125 125),Z3718⟩,⟨⟨Z585,Z5273,Z585,Z585⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6795,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2620,Z4736⟩,⟨⟨Z811,Z5384,Z811,Z811⟩,⟨(R u54 Z1936 54),Z7408,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u62 (R u54 Z2787 54) 62),Z4870⟩,⟨⟨Z1012,(R Z5526 u100 100),Z1012,Z1012⟩,⟨Z2177,Z7809,Z2177,Z2177⟩,(R (R Z3069 u124 124) u127 127),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5073,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u69 69),(R Z5579 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u75 Z2234 75),Z3378⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5199,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5783,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R Z2452 u127 127),Z3784⟩,⟨⟨Z652,Z5316,Z652,Z652⟩,⟨Z1735,Z6875,Z1735,Z1735⟩,Z2669,(R Z4782 u124 124)⟩,⟨⟨Z899,Z5408,Z899,Z899⟩,⟨(R u71 Z2019 71),Z7487,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2876 u127 127),Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5092,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5678 u100 100) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2255,Z3545⟩,⟨⟨Z482,Z5219,Z482,Z482⟩,⟨(R u28 Z1404 28),(R Z5812 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R Z2502 u110 110),Z3839⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5338 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1823,Z7019,Z1823,Z1823⟩,Z2686,Z4803⟩,⟨⟨Z950,(R Z5447 u100 100),Z950,Z950⟩,⟨Z2070,Z7629,Z2070,Z2070⟩,(R Z2927 u118 118),Z4952⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5135 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1205,Z5713,Z1205,Z1205⟩,(R (R Z2294 u100 100) u124 124),Z3654⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5254 u100 100),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1485,Z5854,Z1485,Z1485⟩,(R u54 Z2579 54),Z3882⟩,⟨⟨(R u32 Z778 32),Z5370,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1871,Z7163,Z1871,Z1871⟩,Z2758,(R Z4846 u100 100)⟩,⟨⟨(R u28 Z979 28),(R Z5486 u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u121 Z2125 121),Z7778,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 (R u57 Z3019 57) 63),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5168,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1253 57),Z5757,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u63 Z2404 63),Z3735⟩,⟨⟨Z599,(R Z5283 u124 124),Z599,Z599⟩,⟨(R (R Z1601 u96 96) u127 127),Z6835,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2637,(R Z4749 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5388 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z7440,Z1957,Z1957⟩,Z2825,Z4883⟩,⟨⟨(R Z1020 u92 92),Z5543,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7823,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u63 Z3231 63),(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5078,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5654 u100 100),Z1103,Z1103⟩,Z2243,Z3451⟩,⟨⟨Z452,Z5203,Z452,Z452⟩,⟨Z1341,Z5791,Z1341,Z1341⟩,Z2461,Z3794⟩,⟨⟨Z663,Z5320,Z663,Z663⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6880,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,Z2674,Z4788⟩,⟨⟨Z908,(R Z5413 u124 124),Z908,Z908⟩,⟨Z2024,Z7535,Z2024,Z2024⟩,(R u54 Z2881 54),(R Z4935 u124 124)⟩⟩,⟨⟨⟨Z267,Z5096,Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5687 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2259,Z3589⟩,⟨⟨(R Z490 u66 66),Z5226,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u28 Z1409 28),(R Z5821 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u121 Z2535 121),Z3858⟩,⟨⟨(R u71 Z740 71),(R Z5356 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,Z7059,Z1827,Z1827⟩,Z2699,Z4809⟩,⟨⟨(R Z964 u67 67),(R Z5451 u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z2078 u100 100),Z7701,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2945 57),Z4963⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5142,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1220,Z5721,Z1220,Z1220⟩,(R (R Z2319 u46 46) u61 61),Z3691⟩,⟨⟨Z546,Z5260,Z546,Z546⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5860 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2596,Z3886⟩,⟨⟨Z797,Z5375,Z797,Z797⟩,⟨Z1900,Z7169,Z1900,Z1900⟩,(R (R Z2769 u118 118) u125 125),Z4859⟩,⟨⟨(R u28 Z987 28),Z5495,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2151,Z7787,Z2151,Z2151⟩,(R u63 (R u57 Z3029 57) 63),Z5018⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5176 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5764,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u63 Z2413 63),Z3741⟩,⟨⟨Z629,Z5292,Z629,Z629⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6849,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2646,(R Z4756 u100 100)⟩,⟨⟨(R u65 Z851 65),Z5393,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7458,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 Z2836 63),Z4891⟩,⟨⟨Z1046,(R Z5549 u124 124),Z1046,Z1046⟩,⟨(R Z2212 u11 11),Z7828,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5059⟩⟩⟩,⟨⟨⟨⟨Z162,Z5082,Z162,Z162⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5664 u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2247,Z3456⟩,⟨⟨Z467,Z5208,Z467,Z467⟩,⟨(R u75 Z1386 75),Z5797,(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R (R Z2477 u46 46) u64 64),Z3806⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5324,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1773,Z6923,Z1773,Z1773⟩,Z2678,Z4792⟩,⟨⟨(R Z915 u66 66),Z5424,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z2042,Z7561,Z2042,Z2042⟩,(R u128 Z2909 128),Z4943⟩⟩,⟨⟨⟨Z287,(R Z5100 u124 124),Z287,Z287⟩,⟨(R u71 Z1171 71),(R Z5695 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2269,Z3595⟩,⟨⟨(R u75 Z522 75),(R Z5233 u124 124),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5833 u124 124),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u121 Z2548 121),Z3862⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5360 u100 100),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1831,Z7073,Z1831,Z1831⟩,(R (R Z2717 u100 100) u124 124),(R Z4824 u124 124)⟩,⟨⟨(R Z969 u67 67),(R Z5462 u124 124),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2083,Z7714,Z2083,Z2083⟩,(R u121 Z2955 121),(R Z4977 u124 124)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5148,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1229 u96 96),(R Z5736 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2336,Z3712⟩,⟨⟨(R u75 Z577 75),(R Z5266 u124 124),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u32 Z1554 32),Z6782,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2610 u122 122),Z4269⟩,⟨⟨(R Z807 u96 96),Z5379,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7303,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u62 (R u54 Z2780 54) 62),Z4864⟩,⟨⟨Z1002,(R Z5501 u124 124),Z1002,Z1002⟩,⟨(R (R Z2162 u46 46) u58 58),Z7798,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3034 57),Z5030⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5184,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R Z5772 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2431,Z3759⟩,⟨⟨Z638,Z5300,Z638,Z638⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6858,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2661,Z4762⟩,⟨⟨Z859,Z5398,Z859,Z859⟩,⟨(R u7 Z1987 7),Z7470,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855,(R Z4899 u124 124)⟩,⟨⟨Z1054,(R Z5557 u124 124),Z1054,Z1054⟩,⟨Z2217,Z7832,Z2217,Z2217⟩,Z3326,Z5064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z5069,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,Z5573,Z1067,Z1067⟩,⟨(R u75 Z2228 75),Z7850,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3353⟩,⟨⟨(R u65 Z422 65),(R Z5196 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1291 28),Z5779,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2448 u127 127),Z3776⟩,⟨⟨(R Z649 u69 69),(R Z5310 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1724,Z6866,Z1724,Z1724⟩,Z2666,Z4769⟩,⟨⟨Z894,Z5404,Z894,Z894⟩,⟨(R u71 Z2013 71),Z7483,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2872 u127 127),Z4917⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z5088,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R u7 Z1139 7),(R Z5673 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2252,Z3505⟩,⟨⟨Z476,Z5216,Z476,Z476⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5807,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u128 Z2497 128),Z3833⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5335,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1819,Z7004,Z1819,Z1819⟩,Z2683,(R Z4797 u124 124)⟩,⟨⟨Z945,(R Z5444 u100 100),Z945,Z945⟩,⟨Z2053,Z7603,Z2053,Z2053⟩,(R u128 Z2921 128),Z4948⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z5129 u100 100),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1193 32),(R (R Z5703 u100 100) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R Z2291 u124 124),Z3633⟩,⟨⟨(R u75 Z531 75),(R Z5251 u100 100),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5845 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u54 Z2567 54),Z3875⟩,⟨⟨(R u32 Z770 32),Z5367,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1838,Z7088,Z1838,Z1838⟩,Z2735,(R Z4843 u100 100)⟩,⟨⟨(R u28 Z975 28),(R Z5479 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2115 121),Z7730,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2963 121),(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5158,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z5750 u124 124),Z1235,Z1235⟩,(R (R Z2346 u110 110) u125 125),Z3719⟩,⟨⟨Z587,(R Z5275 u124 124),Z587,Z587⟩,⟨(R u63 Z1566 63),Z6803,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2623,Z4742⟩,⟨⟨(R u1 Z814 1),Z5385,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z7419,Z1937,Z1937⟩,(R u62 (R u54 Z2789 54) 62),(R Z4874 u124 124)⟩,⟨⟨Z1015,(R (R Z5530 u100 100) u124 124),Z1015,Z1015⟩,⟨(R (R Z2183 u110 110) u122 122),Z7812,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u28 Z3080 28),Z5044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5074,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u69 69),Z5581,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u75 Z2235 75),Z3382⟩,⟨⟨(R u65 Z430 65),Z5200,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5784 u124 124),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2453 u127 127),Z3787⟩,⟨⟨Z653,Z5317,Z653,Z653⟩,⟨Z1755,Z6876,Z1755,Z1755⟩,Z2671,Z4784⟩,⟨⟨Z901,Z5409,Z901,Z901⟩,⟨(R u71 Z2021 71),Z7490,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2877 u127 127),Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5093,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5681 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2256,Z3564⟩,⟨⟨Z485,(R Z5220 u124 124),Z485,Z485⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5814 u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2507,Z3840⟩,⟨⟨(R u71 Z733 71),(R Z5352 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1824,Z7031,Z1824,Z1824⟩,Z2689,Z4804⟩,⟨⟨Z952,(R Z5448 u100 100),Z952,Z952⟩,⟨Z2071,Z7630,Z2071,Z2071⟩,(R u57 Z2939 57),(R Z4954 u100 100)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5136 u100 100) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1209,(R Z5715 u124 124),Z1209,Z1209⟩,Z2295,Z3656⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z5255 u100 100),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1487,(R Z5855 u124 124),Z1487,Z1487⟩,(R Z2584 u58 58),Z3883⟩,⟨⟨Z785,(R Z5371 u124 124),Z785,Z785⟩,⟨Z1879,Z7164,Z1879,Z1879⟩,Z2761,(R (R Z4847 u100 100) u124 124)⟩,⟨⟨Z980,Z5488,Z980,Z980⟩,⟨(R u121 Z2128 121),Z7780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3020 57),Z5013⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5170 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5758,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u63 Z2407 63),Z3737⟩,⟨⟨Z609,Z5287,Z609,Z609⟩,⟨(R (R Z1602 u96 96) u127 127),Z6836,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2638,Z4751⟩,⟨⟨(R u65 Z845 65),Z5390,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,Z7441,Z1963,Z1963⟩,Z2826,Z4885⟩,⟨⟨(R Z1021 u92 92),Z5545,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7824,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5054 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z5658 u100 100),Z1105,Z1105⟩,Z2244,Z3452⟩,⟨⟨Z453,Z5204,Z453,Z453⟩,⟨(R u75 Z1379 75),Z5792,(R u75 Z1379 75),(R u75 Z1379 75)⟩,Z2463,Z3795⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5321,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6881,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2675,Z4789⟩,⟨⟨(R Z911 u66 66),(R Z5415 u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z2030,Z7549,Z2030,Z2030⟩,Z2888,Z4937⟩⟩,⟨⟨⟨Z268,Z5097,Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5691 u100 100) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2260,Z3591⟩,⟨⟨(R Z491 u66 66),Z5228,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u28 Z1410 28),Z5824,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u121 Z2538 121),Z3859⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5357 u100 100),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1828,Z7064,Z1828,Z1828⟩,Z2705,Z4810⟩,⟨⟨(R Z966 u67 67),(R (R Z5452 u100 100) u124 124),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z2079 u100 100),Z7702,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2946 57),(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5144,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1221,(R Z5723 u124 124),Z1221,Z1221⟩,(R (R Z2320 u46 46) u61 61),Z3707⟩,⟨⟨(R u75 Z573 75),Z5261,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5864 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2602,Z4189⟩,⟨⟨Z799,Z5376,Z799,Z799⟩,⟨Z1905,Z7171,Z1905,Z1905⟩,(R (R Z2770 u118 118) u125 125),Z4860⟩,⟨⟨(R u28 Z988 28),Z5496,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7791,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u63 (R u57 Z3030 57) 63),(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5178,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1274 121),(R Z5766 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2423,Z3756⟩,⟨⟨Z631,Z5294,Z631,Z631⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6852,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2652,Z4758⟩,⟨⟨(R u65 Z853 65),Z5394,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7463,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2848,(R Z4892 u124 124)⟩,⟨⟨Z1050,Z5553,Z1050,Z1050⟩,⟨(R Z2213 u11 11),Z7829,(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R u128 (R u126 Z3304 126) 128),(R Z5061 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z163,Z5083,Z163,Z163⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5665 u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2248,Z3458⟩,⟨⟨Z469,(R Z5210 u100 100),Z469,Z469⟩,⟨(R Z1389 u92 92),(R Z5800 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R Z2480 u46 46) u64 64),Z3808⟩,⟨⟨Z680,(R Z5325 u124 124),Z680,Z680⟩,⟨Z1788,Z6928,Z1788,Z1788⟩,Z2679,Z4793⟩,⟨⟨(R Z916 u66 66),Z5426,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z2044,Z7562,Z2044,Z2044⟩,Z2910,Z4944⟩⟩,⟨⟨⟨Z288,Z5108,Z288,Z288⟩,⟨(R u71 Z1172 71),(R (R Z5696 u100 100) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2272,Z3596⟩,⟨⟨(R u75 Z523 75),(R Z5247 u100 100),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u28 Z1414 28),(R Z5835 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u121 Z2551 121),Z3863⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5361 u100 100) u124 124),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1833,Z7077,Z1833,Z1833⟩,(R (R Z2718 u100 100) u124 124),(R Z4838 u100 100)⟩,⟨⟨Z970,Z5466,Z970,Z970⟩,⟨(R u57 Z2086 57),Z7717,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2956 121),(R Z4992 u100 100)⟩⟩,⟨⟨⟨Z334,Z5150,Z334,Z334⟩,⟨(R Z1230 u96 96),(R Z5741 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2339,Z3713⟩,⟨⟨(R u75 Z579 75),Z5269,(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6789,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R Z2611 u118 118) u122 122),Z4297⟩,⟨⟨(R Z808 u96 96),(R Z5380 u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7317,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4866 u124 124)⟩,⟨⟨Z1006,Z5503,Z1006,Z1006⟩,⟨Z2164,Z7799,Z2164,Z2164⟩,(R u121 Z3058 121),(R Z5034 u124 124)⟩⟩,⟨⟨⟨Z386,(R Z5185 u124 124),Z386,Z386⟩,⟨(R u121 Z1280 121),Z5774,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2432,Z3760⟩,⟨⟨Z641,(R Z5301 u124 124),Z641,Z641⟩,⟨(R u1 Z1663 1),Z6859,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2662,Z4763⟩,⟨⟨Z864,Z5399,Z864,Z864⟩,⟨(R u7 Z1993 7),Z7471,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2857,(R Z4901 u124 124)⟩,⟨⟨Z1056,(R Z5564 u124 124),Z1056,Z1056⟩,⟨(R u75 Z2219 75),Z7837,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3335,Z5065⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27184 ok27184)
