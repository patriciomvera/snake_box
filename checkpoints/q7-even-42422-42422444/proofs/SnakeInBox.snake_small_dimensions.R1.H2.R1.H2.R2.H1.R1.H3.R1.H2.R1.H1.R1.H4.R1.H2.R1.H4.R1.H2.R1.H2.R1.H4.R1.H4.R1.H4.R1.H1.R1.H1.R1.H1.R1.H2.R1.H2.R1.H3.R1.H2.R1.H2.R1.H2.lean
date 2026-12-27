import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s39439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567060045864) (lf 57349) (lf 57349)) (node (lf 3422871587) (lf 100064014286888) (lf 3422871587) (lf 3422871587)) (node (lf 46734412161093) (lf 9150566955237920948296) (lf 46734412161093) (lf 46734412161093)) (node (lf 1949866) (lf 738672808166719510) (lf 1949866) (lf 1949866))) (node (node (lf 79791760605869320014209030) (lf 900819990092513334) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1351106279510458380) (lf 8043645201829859950636) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 675614713043927048) (lf 120410416455883) (lf 120410416455883)) (node (lf 3195139) (lf 891809487940616224) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 116557561708628) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 981896874993221684) (lf 12550856883) (lf 12550856883)) (node (lf 1745107) (lf 8781587002582412951560) (lf 1745107) (lf 1745107)) (node (lf 3244331) (lf 7231979452087373643814) (lf 3244331) (lf 3244331))) (node (node (lf 10330573011789929414664) (lf 8043618169236979400728) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 846779546229620890) (lf 8043645209526441345082) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701915) (lf 7674737324360576057356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244383) (lf 936856486981271620) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335429) (lf 126453166161960) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 954873077803057192) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295801989) (lf 8486511192379956658252) (lf 14295801989) (lf 14295801989)) (node (lf 24696717360) (lf 7231979443291280621590) (lf 24696717360) (lf 24696717360))) (node (node (lf 1400971) (lf 954865381221548043) (lf 1400971) (lf 1400971)) (node (lf 846773498580074636) (lf 9150503889449974857772) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 891787497707929608) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178765) (lf 107758045659168) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 126452293746699) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 123153758814260) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295908548) (lf 7674512144379207122956) (lf 14295908548) (lf 14295908548)) (node (lf 3424567) (lf 7453277332776530870314) (lf 3424567) (lf 3424567))) (node (node (lf 12550660251) (lf 9150485864056349065240) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 8265096210403906191418) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 101165002129428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359091) (lf 7305793463174249873470) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 981879282806915083) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1035947767908483112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 8486511200076538052698) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712130791) (lf 765696601867157530) (lf 16712130791) (lf 16712130791))) (node (node (lf 647185) (lf 981890281211904064) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 864791188308672564) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 765686709349597192) (lf 7449731143) (lf 7449731143)) (node (lf 3326229) (lf 792723700276658212) (lf 3326229) (lf 3326229))) (node (node (lf 10268876933) (lf 83571339755544) (lf 10268876933) (lf 10268876933)) (node (lf 7010591510958326464662) (lf 8486367065097252634678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568218308758) (lf 76971719786508) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3547567) (lf 936849889374634032) (lf 3547567) (lf 3547567))) (node (node (lf 12617678988) (lf 1008889887871205400) (lf 12617678988) (lf 12617678988)) (node (lf 864796144030826654) (lf 8486403099391829803072) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1900708) (lf 1044931880505704468) (lf 1900708) (lf 1900708)) (node (lf 3473791) (lf 1044957172494745668) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221798021) (lf 119855827861556) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 7084369473998944649260) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035271) (lf 630578720528236552) (lf 128107132035271) (lf 128107132035271)) (node (lf 140754200477880) (lf 1044943975536443418) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1302663) (lf 1035937874518523976) (lf 1302663) (lf 1302663)) (node (lf 4362477609) (lf 900825483422728244) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 7305766411889671651336) (lf 6510223437) (lf 6510223437)) (node (lf 3277089) (lf 828755801064947750) (lf 3277089) (lf 3277089))) (node (node (lf 100615985488019) (lf 954846689523826712) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 8043735279319965663286) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 7010555458514021908492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195211) (lf 8781541988576371720240) (lf 3195211) (lf 3195211))) (node (node (lf 14966579351) (lf 102258474123304) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231151800) (lf 9150566950839874437184) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805726941383) (lf 7674755343157132083220) (lf 135805726941383) (lf 135805726941383)) (node (lf 837753102903230488) (lf 130857453863000) (lf 837753102903230488) (lf 837753102903230488))))) (node (node (node (node (lf 548869) (lf 102258474024971) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 954865381221548072) (lf 11476983971) (lf 11476983971)) (node (lf 13490495683) (lf 1008916276150272072) (lf 13490495683) (lf 13490495683)) (node (lf 8523735143) (lf 7305676347593705472022) (lf 8523735143) (lf 8523735143))) (node (node (lf 684626317392527492) (lf 1008906381149601846) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 103915728511147) (lf 864785694911365164) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 7010438362724686807048) (lf 13893198019) (lf 13893198019)) (node (lf 3318163) (lf 104465953177632) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 119855828156506) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 112158642372660) (lf 12550824083) (lf 12550824083)) (node (lf 1794259) (lf 5534689831825006821388) (lf 1794259) (lf 1794259)) (node (lf 3375405) (lf 1044939578295173158) (lf 3375405) (lf 3375405))) (node (node (lf 101715094446217) (lf 837753102030815256) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548475) (lf 7822320309438543102010) (lf 1548475) (lf 1548475)) (node (lf 12913288357382577569822) (lf 8191291194421656813580) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490145) (lf 108863999901766) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 9060728872) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 109959619084328) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027628456416746422278) (lf 1035940072937799756) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1666396739890462770) (lf 1044939577221431318) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887797105876965343236) (lf 1035930175722176523) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 114362968260748) (lf 6493992579054663139336) (lf 114362968260748) (lf 114362968260748)) (node (lf 3293453) (lf 127557308121120) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 774702701744554008) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 7379535399074901999670) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 8781316788803793485836) (lf 14967005383) (lf 14967005383)) (node (lf 3440955) (lf 127555698245674) (lf 3440955) (lf 3440955))) (node (node (lf 14698373275) (lf 9150503878454858579992) (lf 14698373275) (lf 14698373275)) (node (lf 96114251522628260181950494) (lf 8265123232001670463546) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510288929) (lf 81369766297620) (lf 6510288929) (lf 6510288929)) (node (lf 3424633) (lf 891817185730150462) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630618117) (lf 1035922479140667403) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 1035947769519194202) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781943) (lf 6272640667264605274138) (lf 16577781943) (lf 16577781943))) (node (node (lf 385055) (lf 1035933476472012864) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 981884780365135924) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 7305703361494888349704) (lf 14966989007) (lf 14966989007)) (node (lf 3277079) (lf 101166076330020) (lf 3277079) (lf 3277079))) (node (node (lf 954846693886673028) (lf 7379472332187444281368) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 7822320307239519846454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865737) (lf 7305649320498383061004) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260741) (lf 7231979457584931782704) (lf 3260741) (lf 3260741))) (node (node (lf 4228128799) (lf 94561490010152) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 8043699256020504772672) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 7231979442191768993812) (lf 1892455) (lf 1892455)) (node (lf 105562176487435) (lf 127556637098054) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 319495) (lf 123154362794036) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 8264961094718503436332) (lf 11745452195) (lf 11745452195)) (node (lf 114912455598217) (lf 6051198663690790535176) (lf 114912455598217) (lf 114912455598217)) (node (lf 2097340) (lf 127553684307994) (lf 2097340) (lf 2097340))) (node (node (lf 1695903) (lf 109959619084295) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 1008911876090232884) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573325) (lf 7453367386077380771848) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162407) (lf 792724799788285990) (lf 3162407) (lf 3162407))) (node (node (lf 6715326495144419672198) (lf 1116976278525083672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371814563866) (lf 954863185017077814) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122060489244826) (lf 8191147079233580695564) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211601) (lf 127555160703024) (lf 3211601) (lf 3211601))) (node (node (lf 35736342700049) (lf 116553870114856) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996358) (lf 127553281654804) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 900803497418096664)))) (node (node (node (node (lf 548875) (lf 109960491499560) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 102263037575208) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 8265096220299510841420) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503584176538181550126) (lf 792716003695263766) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 900803498022609030) (lf 1116992772206690358) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511141) (lf 8265042159511796252716) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 675614716802023432) (lf 1679437) (lf 1679437)) (node (lf 3547567) (lf 12348751904) (lf 3547567) (lf 3547567))) (node (node (lf 936845489248239752) (lf 1035951066443415563) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1387137825643986964) (lf 1117009263874179124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 6124985642184786214924) (lf 14698569875) (lf 14698569875)) (node (lf 3244337) (lf 7674737338654227218470) (lf 3244337) (lf 3244337))) (node (node (lf 828746454143238280) (lf 8043645190834743672856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564735) (lf 9150485882748046737466) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1044957168736649228) (lf 15101321375) (lf 15101321375)) (node (lf 3285391) (lf 111063023157322) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 837764092583575563) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1117004865827602472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 9150566961834990714964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16510501042) (lf 891795195497594902) (lf 16510501042) (lf 16510501042))) (node (node (lf 13758505101) (lf 102263037575179) (lf 13758505101) (lf 13758505101)) (node (lf 7449468971) (lf 981879285223211052) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 738665111585325064) (lf 5436465227) (lf 5436465227)) (node (lf 3244303) (lf 130849266401312) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 864774695634141208) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8264979114614571089974) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966907031) (lf 675616915825278988) (lf 14966907031) (lf 14966907031)) (node (lf 3244351) (lf 7674737340853250474026) (lf 3244351) (lf 3244351))) (node (node (lf 10403094669) (lf 8486457120597125791768) (lf 10403094669) (lf 10403094669)) (node (lf 106115691372719) (lf 9150593969139103825978) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490641) (lf 828753600833699860) (lf 141302345490641) (lf 141302345490641)) (node (lf 3539321) (lf 999903577189843006) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 100059182432267) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508168) (lf 900814488306352172) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48933166948361) (lf 1117015861346893920) (lf 48933166948361) (lf 48933166948361)) (node (lf 25233924214) (lf 7674611231267590848538) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187979) (lf 105561572507659) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 900822184887795764) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 8781442887394336833544) (lf 16040714443) (lf 16040714443)) (node (lf 3162395) (lf 7674701308757696561188) (lf 3162395) (lf 3162395))) (node (node (lf 10256524826167014998022) (lf 8486276976612030644248) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136901614297241) (lf 9150485880549023481910) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287234073) (lf 7305658327697637818380) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227975) (lf 855780692129726512) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 900814488306286632) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 918839885556187200) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219110) (lf 1044939577087213588) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 83571943735320) (lf 127556905533514) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 1368199) (lf 136348502523956) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 7379535393577343860780) (lf 1417261) (lf 1417261)) (node (lf 936859236700815496) (lf 7010429355525432049672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1720444884563640382) (lf 101166210138144) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1140957193) (lf 1117004865827602443) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 918844280247222324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 7453376393276635529224) (lf 123709085524113) (lf 123709085524113)) (node (lf 3309863) (lf 882806693175001126) (lf 3309863) (lf 3309863))) (node (node (lf 48929945346069) (lf 7379517368183718068248) (lf 48929945346069) (lf 48929945346069)) (node (lf 105016045559963) (lf 981884782781349942) (lf 105016045559963) (lf 105016045559963)) (node (lf 794715) (lf 127555697999884) (lf 794715) (lf 794715)) (node (lf 3391829) (lf 882809992917844030) (lf 3391829) (lf 3391829))) (node (node (lf 10625756967207516225560) (lf 8456142888) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13356277955) (lf 8043699260418551283784) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 792716001010778134) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008889885857349639)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 1035933474257109032) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490495621) (lf 8265123241897275113548) (lf 13490495621) (lf 13490495621)) (node (lf 7449747505) (lf 891813891356016662) (lf 7449747505) (lf 7449747505))) (node (node (lf 352267) (lf 864793387331960843) (lf 352267) (lf 352267)) (node (lf 846773498580123812) (lf 7822338316140471222316) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5167996941) (lf 792708304429383688) (lf 5167996941) (lf 5167996941)) (node (lf 3227913) (lf 909831583300042784) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 123153758814219) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1117012562409111604) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 7010429357724455305228) (lf 48933972254741) (lf 48933972254741)) (node (lf 3424565) (lf 936839987864404006) (lf 3424565) (lf 3424565))) (node (node (lf 50031738740763) (lf 7822320290746845429784) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 8265060181606887161914) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 828744804740546580) (lf 1843297) (lf 1843297)) (node (lf 3441009) (lf 15570763864) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7158066364012550996100) (lf 900814492802809900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1035944469373550632) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893165251) (lf 1008922873220038740) (lf 13893165251) (lf 13893165251)) (node (lf 8121147447) (lf 936831191771381782) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 954868679756480519) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 9150620983040286703660) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 7305658325498614562824) (lf 5302214727) (lf 5302214727)) (node (lf 3178773) (lf 7305658340891777351716) (lf 3178773) (lf 3178773))) (node (node (lf 10182981044251920580612) (lf 981868287690604568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 7527136373262611120182) (lf 105015642742935) (lf 105015642742935)) (node (lf 122059885166742) (lf 7453178237092054122508) (lf 122059885166742) (lf 122059885166742)) (node (lf 3408193) (lf 855785096081817648) (lf 3408193) (lf 3408193))) (node (node (lf 10335977612) (lf 9150566928849641881624) (lf 10335977612) (lf 10335977612)) (node (lf 7084410014100092207262) (lf 1116994970625966138) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589668560) (lf 1044928581970771988) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359103) (lf 1044946177378304068) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 112155286732811) (lf 11074117765) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 1008900880973856812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12101460473106039078920) (lf 6272523563778688778248) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136905775456441) (lf 909828290133966874) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1695889) (lf 954873081225707592) (lf 1695889) (lf 1695889)) (node (lf 35737416605737) (lf 1008908577555300404) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 936849886690279432) (lf 1712209) (lf 1712209)) (node (lf 3326235) (lf 891802892078989348) (lf 3326235) (lf 3326235))) (node (node (lf 100615582834835) (lf 837753097467363352) (lf 100615582834835) (lf 100615582834835)) (node (lf 1116998273120780440) (lf 8265060179407863906358) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12691792317210304249880) (lf 7453250294686092181516) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3408201) (lf 7674737344151785357360) (lf 3408201) (lf 3408201))) (node (node (lf 10671579287) (lf 1035922479140667432) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 9150539929242110165056) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 7674737328758622568468) (lf 131407277777063) (lf 131407277777063)) (node (lf 774702701744422923) (lf 1044957173300052048) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 40134926082057) (lf 837769595309211702) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 9150422824656682041388) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 7674512142180183867400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248821441) (lf 91265370996768) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214731785) (lf 1117009264881107028) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1035937872303685684) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 909801897425715208) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3457321) (lf 101166210547750) (lf 3457321) (lf 3457321))) (node (node (lf 18143619751945) (lf 7084387477402337886232) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 1116992771602710582) (lf 102816351084699) (lf 102816351084699)) (node (lf 794701) (lf 7674701295563557027852) (lf 794701) (lf 794701)) (node (lf 3342681) (lf 104465953390654) (lf 3342681) (lf 3342681))) (node (node (lf 1335331) (lf 918834384642424872) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 918844283602698312) (lf 14161600707) (lf 14161600707)) (node (lf 16712016073) (lf 936831191234117654) (lf 16712016073) (lf 16712016073)) (lf 1116976279532273688))))) (node (node (node (node (node (lf 90117) (lf 3489988619) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 864793387331960872) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 981894678385999944) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1654954) (lf 828753600967917590) (lf 1654954) (lf 1654954))) (node (node (lf 84122371432581) (lf 900819990360948790) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351104630041640972) (lf 8265006130714777223212) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893214411) (lf 6051207670890045292552) (lf 13893214411) (lf 13893214411)) (node (lf 3227907) (lf 936845484885409824) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 1035947767908483083) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1008918473160097844) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 127552476348424) (lf 14698586323) (lf 14698586323)) (node (lf 3260715) (lf 7305766428382346068006) (lf 3260715) (lf 3260715))) (node (node (lf 84122774184073) (lf 8264979098121896673304) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 8265006138411358617658) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12913153249393756454942) (lf 8191246158425383026700) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277151) (lf 107764488273988) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597573) (lf 136348502523944) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 981894675969933352) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 9150593979034708475980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974931) (lf 7305766419586253045782) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 981886979388424203) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8043735273822407524396) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 936823494652723208) (lf 114912724033677) (lf 114912724033677)) (node (lf 3195149) (lf 108857557303328) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 126453166358630) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1117019159478976564) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295908500) (lf 666609716570521612) (lf 14295908500) (lf 14295908500)) (node (lf 3522871) (lf 792726998811541546) (lf 3522871) (lf 3522871))) (node (node (lf 14698143899) (lf 900803496814116888) (lf 14698143899) (lf 14698143899)) (node (lf 69823216705591) (lf 8486457139288823463994) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 855765297221861396) (lf 53332690018337) (lf 53332690018337)) (node (lf 3252619) (lf 7674728344649111994430) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 981879286095626284) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1117012562409111592) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 9150593986731289870426) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040055) (lf 909811792090497050) (lf 2040055) (lf 2040055))) (node (node (lf 253963) (lf 1008911876090232839) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 900819985864507444) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 828759097586614280) (lf 7449862223) (lf 7449862223)) (node (lf 3162391) (lf 855785095276511268) (lf 3162391) (lf 3162391))) (node (node (lf 14295441557) (lf 6715389545532692463640) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925158) (lf 9150449851752004452406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 127552744325132) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178821) (lf 101166881636400) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 9150620972045170425880) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 9150485886046581620800) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15570862244) (lf 855785094202769428) (lf 15570862244) (lf 15570862244)) (node (lf 3539327) (lf 1044946177512521798) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 119852807651339) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 7379517379178834346028) (lf 11611234467) (lf 11611234467)) (node (lf 114912455614601) (lf 5534689829625983565832) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905708339384) (lf 936833390794637338) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1433735) (lf 1035937872303685643) (lf 1433735) (lf 1433735)) (node (lf 4362477585) (lf 918839882200645684) (lf 4362477585) (lf 4362477585)) (node (lf 6510223433) (lf 855758701897170952) (lf 6510223433) (lf 6510223433)) (node (lf 3326241) (lf 828759099599880230) (lf 3326241) (lf 3326241))) (node (node (lf 10671546515) (lf 981868287690702872) (lf 10671546515) (lf 10671546515)) (node (lf 34638576050203) (lf 8265096208204882935862) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 7305703363693911605260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244363) (lf 936845485422542896) (lf 3244363) (lf 3244363))) (node (node (lf 14966841503) (lf 105557411659816) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231151792) (lf 981890280339488832) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805726941351) (lf 936830092259754004) (lf 135805726941351) (lf 135805726941351)) (lf 864774695634010119)))) (node (node (node (node (lf 155655) (lf 105562176487464) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 981886979388424232) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1035937873914544200) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927727) (lf 1044928582104989718) (lf 7449927727) (lf 7449927727))) (node (node (lf 7379382255801213173892) (lf 1008906378532012043) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 7527172396562072010796) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698537163) (lf 7231799291609604079624) (lf 14698537163) (lf 14698537163)) (node (lf 3350935) (lf 108863999754272) (lf 3350935) (lf 3350935))) (node (node (lf 11879456905) (lf 119855223881739) (lf 11879456905) (lf 11879456905)) (node (lf 837769598262853778) (lf 981901273039798324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728707) (lf 5682263784414951669772) (lf 1728707) (lf 1728707)) (node (lf 3391789) (lf 7305793449980110340134) (lf 3391789) (lf 3391789))) (node (node (lf 828746454143238280) (lf 7379562404179991855128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 8043681238323460374586) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 999876089399148556) (lf 15101321435) (lf 15101321435)) (node (lf 3514795) (lf 999907981276201030) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 8456044555) (lf 1597575) (lf 1597575)) (node (lf 30239724199971) (lf 954875276826345512) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 1117004866230616140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 7305793441184017317910) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017446539126980612) (lf 1116994971229945914) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 954857687458938924) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 828752500516749320) (lf 112713499443340) (lf 112713499443340)) (node (lf 3326221) (lf 1071971067906097184) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 83566373699608) (lf 12013756563) (lf 12013756563)) (node (lf 135802505339063) (lf 7527109351664846848054) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005335) (lf 6272568601973985820684) (lf 14967005335) (lf 14967005335)) (node (lf 3473723) (lf 7453340383171314171946) (lf 3473723) (lf 3473723))) (node (node (lf 120409073901723) (lf 918817895323631640) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405495) (lf 9150566947541339553850) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510223393) (lf 127553281196052) (lf 6510223393) (lf 6510223393)) (node (lf 3449251) (lf 1044943977952362558) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 1116987273641295883) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 123153758814248) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166964745) (lf 1117012562812010586) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023607) (lf 828753601236353050) (lf 2023607) (lf 2023607))) (node (node (lf 647199) (lf 1116998269764829248) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 1008906378532012084) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 7674638242969750470664) (lf 16040730831) (lf 16040730831)) (node (lf 3293463) (lf 127555698196516) (lf 3293463) (lf 3293463))) (node (node (lf 1237015) (lf 7822194189957278826520) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 8043681236124437119030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 738667310608580620) (lf 48933972287513) (lf 48933972287513)) (node (lf 3342661) (lf 7305766433879904206896) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 819749693805658152) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 8265060184905422045248) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 7305766418486741418004) (lf 56631493189671) (lf 56631493189671)) (node (lf 126452897726475) (lf 1071984267951456326) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 581639) (lf 123154631229492) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 9150404810258172526636) (lf 12550791339) (lf 12550791339)) (node (lf 128106595131529) (lf 6124985639985762959368) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826975096895) (lf 8781650062872800903194) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1695919) (lf 109960223506504) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 1035933474257109044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 7674728314962298044424) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211559) (lf 1044931881713664038) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 83571339853848) (lf 1253401) (lf 1253401)) (node (lf 1414162721943142426) (lf 8265123229802647207990) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122060489179290) (lf 855785093665898508) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244369) (lf 1071953475720118320) (lf 3244369) (lf 3244369))) (node (node (lf 53330676293657) (lf 119852807651368) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 1035933475868033088) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996326) (lf 1071938082557329428) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 918817895927611416)))) (node (node (node (node (lf 286739) (lf 116553870016523) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 900825483422728232) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758963909) (lf 8486457149184428113996) (lf 13758963909) (lf 13758963909)) (node (lf 16040911055) (lf 1044931880639922198) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 1116992771199516683) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 8486403088396713525292) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 1044917586049024008) (lf 44535388921925) (lf 44535388921925)) (node (lf 3383707) (lf 122058139484192) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 1204243) (lf 1204243)) (node (lf 169328347742228) (lf 116556688949300) (lf 169328347742228) (lf 169328347742228)) (node (lf 1744981) (lf 6272559594774731063308) (lf 1744981) (lf 1744981)) (node (lf 3309873) (lf 891803991590617126) (lf 3309873) (lf 3309873))) (node (node (lf 101165338640520) (lf 8486367048604578218008) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738356244535) (lf 900822188511789114) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070927) (lf 8781650055176219508748) (lf 14967070927) (lf 14967070927)) (node (lf 3342703) (lf 114361558040656) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335443) (lf 864785695515344940) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 112158642372648) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512067) (lf 981901275455766612) (lf 13490512067) (lf 13490512067)) (node (lf 2023543) (lf 8191246163922941165590) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 900825483422728199) (lf 11610988677) (lf 11610988677)) (node (lf 4228243495) (lf 8486511174787770613804) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 6494001586253917896712) (lf 5436465223) (lf 5436465223)) (node (lf 3260687) (lf 127558247759904) (lf 3260687) (lf 3260687))) (node (node (lf 46730922074131) (lf 900803493189976088) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841255) (lf 8486340043499488362550) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716375) (lf 1044917586317459468) (lf 16577716375) (lf 16577716375)) (node (lf 3309887) (lf 1044943976610185258) (lf 3309887) (lf 3309887))) (node (node (lf 12684845205) (lf 9150539907251877609496) (lf 12684845205) (lf 12684845205)) (node (lf 106115691372703) (lf 1008908579568877626) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668560) (lf 7010510426915794632724) (lf 140752589668560) (lf 140752589668560)) (node (lf 3187075) (lf 127556100227134) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 102258474123275) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732491784) (lf 918828887084269612) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 48933703852041) (lf 1117019159881777254) (lf 48933703852041) (lf 48933703852041)) (node (lf 206716307161176) (lf 8191120065332397817882) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187975) (lf 918844280247222279) (lf 1187975) (lf 1187975)) (node (lf 35737416622121) (lf 918836583665713204) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 855785093397463048) (lf 14966972615) (lf 14966972615)) (node (lf 3195163) (lf 855774095059959844) (lf 3195163) (lf 3195163))) (node (node (lf 10256632912558071889926) (lf 9150359763266782461976) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136902151184537) (lf 900819989488533558) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526963769369) (lf 8191102043237306908684) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260743) (lf 1044939578966261808) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 954857684640038952) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 8043735284817523802176) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012120989734) (lf 7305793440084505690132) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 83565568262155) (lf 999913472794493008) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 1630343) (lf 136347495333899) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 7822257251347178405932) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 7231790284410349322248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1720444884563509310) (lf 855775192826560544) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 2214731789) (lf 2214731789)) (node (lf 105564995960976) (lf 954873077803057204) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322191048) (lf 7674737322161552801800) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326247) (lf 891813892429758502) (lf 3326247) (lf 3326247))) (node (node (lf 18143619768329) (lf 7822239225953552613400) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 8486511180285328752694) (lf 105015911276715) (lf 105015911276715)) (node (lf 745557) (lf 7231979437793722482700) (lf 745557) (lf 745557)) (node (lf 3178841) (lf 891817192172601406) (lf 3178841) (lf 3178841))) (node (node (lf 10625756967207516225552) (lf 837769590141796392) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 8265060189303468556360) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 101165136347158) (lf 16712016103) (lf 16712016103)) (lf 1008889888475185176)))) (node (node (node (node (lf 1106053) (lf 123151745089547) (lf 1106053) (lf 1106053)) (node (lf 10773132748219717271556) (lf 1116998268757737512) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14295867589) (lf 8486484170782192386124) (lf 14295867589) (lf 14295867589)) (node (lf 24696963152) (lf 936849887629803542) (lf 24696963152) (lf 24696963152))) (node (node (lf 614411) (lf 900822189115768890) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 8043699245025388494892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 101164196823048) (lf 44535388872717) (lf 44535388872717)) (node (lf 3260681) (lf 104459510726688) (lf 3260681) (lf 3260681))) (node (node (lf 5570256915) (lf 1117019160485757030) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578662) (lf 119855223881780) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704818709) (lf 7231790286609372577804) (lf 5704818709) (lf 5704818709)) (node (lf 3473717) (lf 999890383050309670) (lf 3473717) (lf 3473717))) (node (node (lf 10404224882845061103626) (lf 8043681219631762702360) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 9150503897146556252218) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338137) (lf 7010438369321756573716) (lf 6510338137) (lf 6510338137)) (node (lf 3457393) (lf 130854232637528) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 918828887084204043) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1117009263874179112) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503777987) (lf 9150621005030519259220) (lf 15503777987) (lf 15503777987)) (node (lf 8523800679) (lf 1044949472826228758) (lf 8523800679) (lf 8523800679))) (node (node (lf 139275) (lf 954868683179196480) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 1035922480751755308) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 7674593206973476683784) (lf 6375989323) (lf 6375989323)) (node (lf 3195157) (lf 747687704002871332) (lf 3195157) (lf 3195157))) (node (node (lf 10268876947) (lf 1008889885857480728) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830104726) (lf 693631314334793740) (lf 135254830104726) (lf 135254830104726)) (node (lf 3440961) (lf 882806693846089776) (lf 3440961) (lf 3440961))) (node (node (lf 12617728148) (lf 981868290106933272) (lf 12617728148) (lf 12617728148)) (node (lf 864796144299327662) (lf 7527172407557188288576) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 17181712592) (lf 828759098391920660) (lf 17181712592) (lf 17181712592)) (node (lf 3383707) (lf 936856480538820676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 116557292929076) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702001000833034) (lf 1035922479140732972) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912455614661) (lf 828739306377019400) (lf 114912455614661) (lf 114912455614661)) (node (lf 141303956185273) (lf 936849887898239002) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302667) (lf 1008916274136809479) (lf 1302667) (lf 1302667)) (node (lf 3288703017) (lf 1035930175722176564) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 101164197281800) (lf 5436465229) (lf 5436465229)) (node (lf 3178785) (lf 1044943976207532068) (lf 3178785) (lf 3178785))) (node (node (lf 10268893331) (lf 864774695634239512) (lf 10268893331) (lf 10268893331)) (node (lf 136351858475160) (lf 8486421108292781178934) (lf 136351858475160) (lf 136351858475160)) (node (lf 1794139) (lf 765688908372852748) (lf 1794139) (lf 1794139)) (node (lf 3457353) (lf 891809489148756016) (lf 3457353) (lf 3457353))) (node (node (lf 12819095707) (lf 1116987273641295912) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171377) (lf 954868682575216704) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288199) (lf 891794095985967124) (lf 135805324288199) (lf 135805324288199)) (node (lf 83572212269080) (lf 8781650092559614853200) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 79790579942186610048679940) (lf 837769590141796363) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068262641749675245580) (lf 837764097147093036) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175202411205714526218) (lf 666607517547266056) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 141303889002688) (lf 127554489204768) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3288473609) (lf 1117009263874179083) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 1117002666804314164) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322158224) (lf 1044946173351772168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3522857) (lf 999900283486847014) (lf 3522857) (lf 3522857))) (node (node (lf 48930482233365) (lf 7379535382582227583000) (lf 48930482233365) (lf 48930482233365)) (node (lf 855787295844221098) (lf 7379562422871689527354) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 696397) (lf 855760900920426508) (lf 696397) (lf 696397)) (node (lf 3342685) (lf 127556101013566) (lf 3342685) (lf 3342685))) (node (node (lf 2617548835) (lf 954863182198259752) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 8265096218100487585864) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 82469277925398) (lf 136355080093896) (lf 136355080093896)) (lf 1116976279800709144))))) (node (node (node (node (node (lf 155653) (lf 100064618266664) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 900822184887795752) (lf 11476967587) (lf 11476967587)) (node (lf 11953832472922519257092) (lf 8486511190180933402696) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15973564586) (lf 7305658333195195957270) (lf 15973564586) (lf 15973564586))) (node (node (lf 110510650499205) (lf 954863185621057590) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351106279510409228) (lf 8486367059599694495788) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758980291) (lf 6493929528659879837704) (lf 13758980291) (lf 13758980291)) (node (lf 3252619) (lf 96762929217568) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 1117012562409111563) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1035940071326974004) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 1071931485487562760) (lf 14295916739) (lf 14295916739)) (node (lf 3309867) (lf 7674701309857208188966) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462613) (lf 8486340027006813945880) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559227) (lf 8486367067296275890234) (lf 12953559227) (lf 12953559227)) (node (lf 105785658228184424664121374) (lf 1044943974596919308) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3318163) (lf 127556503666756) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 136347495235595) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 1008916274136809512) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 1008918475173527628) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 7674701301061115166742) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 1008908580172857402) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 8265096202707324796972) (lf 3288719403) (lf 3288719403)) (node (lf 114362968260804) (lf 74772696530952) (lf 114362968260804) (lf 114362968260804)) (node (lf 3244301) (lf 127556636950560) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 136348502573176) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 126452293746740) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112082825364) (lf 8191020978444014092300) (lf 117112082825364) (lf 117112082825364)) (node (lf 3359035) (lf 909828291207708714) (lf 3359035) (lf 3359035))) (node (node (lf 12550627475) (lf 8043699234030272217112) (lf 12550627475) (lf 12550627475)) (node (lf 96111964126363120197550110) (lf 9150539925943575281722) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 891794094777696276) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375481) (lf 882809986475393086) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409392645) (lf 1008900883591462956) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 119855223881768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1008926171754922074) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130743) (lf 936833390257373210) (lf 16712130743) (lf 16712130743))) (node (node (lf 385035) (lf 1008911878707740736) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 918834384642424884) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 7010555456314998652936) (lf 14027448523) (lf 14027448523)) (node (lf 3211543) (lf 891813892295540772) (lf 3211543) (lf 3211543))) (node (node (lf 117108257235077) (lf 6862963498122637312024) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 864791192469504054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769429) (lf 1071933684510359564) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195205) (lf 127555698294832) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 1035911485635477528) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 900825487046672448) (lf 1581121) (lf 1581121)) (node (lf 1605796) (lf 891813891221798932) (lf 1605796) (lf 1605796)) (node (lf 83571943604235) (lf 936857580050448454) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 73735) (lf 119856096297012) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 7822239236948668891180) (lf 12550774955) (lf 12550774955)) (node (lf 128106595147913) (lf 5682263782215928414216) (lf 128106595147913) (lf 128106595147913)) (node (lf 140754200363192) (lf 8191291202118238208026) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1695879) (lf 1117002667811340360) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 954868679756480564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553310987325458780586000) (lf 1044939576281907208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195173) (lf 7231916401692590342182) (lf 3195173) (lf 3195173))) (node (node (lf 12282159251) (lf 1008889885857579032) (lf 12282159251) (lf 12282159251)) (node (lf 1414164371814629418) (lf 8486457137089800208438) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 120410684874907) (lf 7674638245168773726220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342667) (lf 1044949474571059248) (lf 3342667) (lf 3342667))) (node (node (lf 999903581552459926) (lf 109955995041832) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231119024) (lf 9150593972437638709312) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143297191) (lf 1044949472692011028) (lf 131407143297191) (lf 131407143297191)) (lf 864774700399067160)))) (node (node (node (node (lf 155659) (lf 105557411561483) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1008908577555300392) (lf 12013887651) (lf 12013887651)) (node (lf 13758931139) (lf 1117002667207360584) (lf 13758931139) (lf 13758931139)) (node (lf 8523735087) (lf 828759098526138390) (lf 8523735087) (lf 8523735087))) (node (node (lf 900799099506311300) (lf 1035927978913873974) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460059301) (lf 7822320301741961707564) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 7305586267904576503816) (lf 14698504387) (lf 14698504387)) (node (lf 3449251) (lf 111063023042592) (lf 3449251) (lf 3449251))) (node (node (lf 14026940553) (lf 119856096591962) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856932) (lf 1008922871206674484) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728659) (lf 666609712812425228) (lf 1728659) (lf 1728659)) (node (lf 3440941) (lf 7674728331454972461094) (lf 3440941) (lf 3440941))) (node (node (lf 84122707067016) (lf 7527136356769936703512) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581245) (lf 8265042167208377647162) (lf 1581245) (lf 1581245)) (node (lf 123710025195679) (lf 127552744783884) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424615) (lf 127556637884486) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1204363) (lf 94561490010123) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 981896874993221672) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 8265123246295321624660) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2023603) (lf 882787996242837526) (lf 2023603) (lf 2023603))) (node (node (lf 9887797121270329483274) (lf 1116994970222805003) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3154468903) (lf 8265123224305089069100) (lf 3154468903) (lf 3154468903)) (node (lf 114362968211596) (lf 7305649318299359805448) (lf 114362968211596) (lf 114362968211596)) (node (lf 3162383) (lf 122052099637280) (lf 3162383) (lf 3162383))) (node (node (lf 14161240211) (lf 819738698689347608) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 7822257256844736544822) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161600663) (lf 7010438364923710062604) (lf 14161600663) (lf 14161600663)) (node (lf 3522875) (lf 8191210146121038413866) (lf 3522875) (lf 3522875))) (node (node (lf 120409073868947) (lf 8043735262827291246616) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405487) (lf 981886981804605498) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287299617) (lf 7010501419716539875348) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473785) (lf 936853182003937342) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 819749693805723692) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852101) (lf 9150621011627589025888) (lf 48933703852101) (lf 48933703852101)) (node (lf 2039929) (lf 828755800259641370) (lf 2039929) (lf 2039929))) (node (node (lf 647215) (lf 1116998268757737483) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 1035927976698888244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 792708307113869320) (lf 13893198023) (lf 13893198023)) (node (lf 3326231) (lf 7231979450987862016036) (lf 3326231) (lf 3326231))) (node (node (lf 30238650343447) (lf 8043555118842196099096) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 8265042165009354391606) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426865689) (lf 828753600296828940) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162439) (lf 7453340386469849055280) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 837764092583575592) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8486421113790339317824) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 7674701299961603538964) (lf 61029808136231) (lf 61029808136231)) (node (lf 136348502523915) (lf 1044949476315889738) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122439) (lf 126452897726516) (lf 1122439) (lf 1122439)) (node (lf 12550758563) (lf 819749698637578284) (lf 12550758563) (lf 12550758563)) (node (lf 128107132035209) (lf 6493920521460625080328) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438225983) (lf 855774093314916384) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 109959619084299) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105564995961004) (lf 1116998268757737524) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912724066449) (lf 882780299661443080) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227943) (lf 8781442903887011250214) (lf 3227943) (lf 3227943))) (node (node (lf 18143619768341) (lf 6863008534118911098904) (lf 18143619768341) (lf 18143619768341)) (node (lf 11584834533905444192282) (lf 8486484158687564480566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120410617757850) (lf 891813890684928012) (lf 120410617757850) (lf 120410617757850)) (node (lf 3260753) (lf 1044957171152568368) (lf 3260753) (lf 3260753))) (node (node (lf 10625612834976808763408) (lf 123151745187880) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033730115) (lf 1116998269160849472) (lf 5033730115) (lf 5033730115)) (node (lf 1071984270166769830) (lf 6272586621870053474326) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 954846692946640920)))) (node (node (node (node (lf 548883) (lf 119852807553035) (lf 548883) (lf 548883)) (node (lf 29140078338053) (lf 954868679756480552) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295834821) (lf 9150539935839179931724) (lf 14295834821) (lf 14295834821)) (node (lf 16040911023) (lf 8781442895090918227990) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 100064618856502) (lf 106507) (lf 106507)) (node (lf 103915728511117) (lf 9150485875051465343020) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 7305604282303086018568) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178761) (lf 15570763808) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 5973385285) (lf 6493920523659648335884) (lf 5973385285) (lf 5973385285)) (node (lf 3375413) (lf 8191246172719034187814) (lf 3375413) (lf 3375413))) (node (node (lf 101165338624136) (lf 9150449835259330035736) (lf 101165338624136) (lf 101165338624136)) (node (lf 35738356244527) (lf 7822338323837052616762) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070879) (lf 675621310113693716) (lf 14967070879) (lf 14967070879)) (node (lf 3375473) (lf 999913478834339920) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 981901273039798312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893181639) (lf 8486511196778003169364) (lf 13893181639) (lf 13893181639)) (node (lf 8523817079) (lf 1044943975268007958) (lf 8523817079) (lf 8523817079))) (node (node (lf 13758472325) (lf 900825487650652224) (lf 13758472325) (lf 13758472325)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 828753600028393480) (lf 6376005711) (lf 6376005711)) (node (lf 3293455) (lf 130857453862944) (lf 3293455) (lf 3293455))) (node (node (lf 46732801155093) (lf 918817891967893528) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577519767) (lf 693631310576697356) (lf 16577519767) (lf 16577519767)) (node (lf 3350935) (lf 1044949474168406058) (lf 3350935) (lf 3350935))) (node (node (lf 12684845197) (lf 954846692342661144) (lf 12684845197) (lf 12684845197)) (node (lf 105015911309487) (lf 9150620990736868098106) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101313232) (lf 7674593213570546450452) (lf 15101313232) (lf 15101313232)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 105557411659787) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 954857684640104492) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039095364) (lf 5460866824533992112136) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 25233924184) (lf 828759098794573850) (lf 25233924184) (lf 25233924184))) (node (node (lf 1302673) (lf 918844284206678088) (lf 1302673) (lf 1302673)) (node (lf 3288719401) (lf 954865381221548084) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 882806691161735176) (lf 16040714439) (lf 16040714439)) (node (lf 3244315) (lf 1044939578160955428) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856673923078) (lf 774702707247513624) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105565532897432) (lf 7822338321638029361206) (lf 105565532897432) (lf 105565532897432)) (node (lf 66526426767385) (lf 6494019602851450667020) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293511) (lf 7305793455477668479024) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 981879282806915112) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 8265096213702441074752) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726957799) (lf 7674728321559367811092) (lf 135805726957799) (lf 135805726957799)) (node (lf 83572212170776) (lf 127557308186704) (lf 83572212170776) (lf 83572212170776)))) (node (node (node (lf 1122313) (lf 9060728884) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 8043618180232095678508) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747592) (lf 7305577260705321746440) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17249018081) (lf 891803990382395424) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 105564995944592) (lf 981894675969933364) (lf 105564995944592) (lf 105564995944592)) (node (lf 8265082710607389065360) (lf 891787498916200456) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3408169) (lf 909828290939273254) (lf 3408169) (lf 3408169))) (node (node (lf 48930482233367) (lf 8043600154838469885976) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276699) (lf 1008906380545622070) (lf 105015911276699) (lf 105015911276699)) (node (lf 745549) (lf 7305766414088694906892) (lf 745549) (lf 745549)) (node (lf 3227993) (lf 909831590682116158) (lf 3227993) (lf 3227993))) (node (node (lf 87046201075363972919787536) (lf 864791188308672552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 8486421118188385828936) (lf 14161584323) (lf 14161584323)) (node (lf 15638257865) (lf 855766396733489174) (lf 15638257865) (lf 15638257865)) (lf 1035911486239457304)))) (node (node (node (node (lf 1138821) (lf 126452897726504) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 105561572507688) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 24696963120) (lf 101165136805910) (lf 24696963120) (lf 24696963120))) (node (node (lf 1155211) (lf 918836583665713163) (lf 1155211) (lf 1155211)) (node (lf 846773498580123788) (lf 8265060173910305767468) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082885) (lf 855758700152094728) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293449) (lf 127556100014112) (lf 3293449) (lf 3293449))) (node (node (lf 10134659219) (lf 1117019159478976523) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 1035951066443415604) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544182333624451366932) (lf 7305577262904345001996) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3522869) (lf 127554489614374) (lf 3522869) (lf 3522869))) (node (node (lf 10404368998033136959498) (lf 8265042148516679974936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 918836587021303866) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 675621313871790100) (lf 6510338129) (lf 6510338129)) (node (lf 3482023) (lf 127558248497246) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 954857684640038923) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 116556688949288) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486430125394151096454) (lf 1035944470984310868) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8523800631) (lf 999881586957287446) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 954868679756480523) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1116987274044571692) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 747672310840082440) (lf 7449731147) (lf 7449731147)) (node (lf 3227925) (lf 828759099465662500) (lf 3227925) (lf 3227925))) (node (node (lf 117108257235091) (lf 1035911484024356888) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322647) (lf 8043645207327418089526) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254024700054) (lf 8191048000041778364428) (lf 135254024700054) (lf 135254024700054)) (node (lf 3473729) (lf 891813893100847152) (lf 3473729) (lf 3473729))) (node (node (lf 12617728140) (lf 8486511163792654336024) (lf 12617728140) (lf 12617728140)) (node (lf 864796144299327646) (lf 7822320312737077985344) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15637979301) (lf 7010555462912068419604) (lf 15637979301) (lf 15637979301)) (node (lf 3408255) (lf 999906875724726340) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 116553870114827) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 94566456131628) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147973) (lf 7231754255613330292744) (lf 128106595147973) (lf 128106595147973)) (node (lf 140754200477928) (lf 1044942876024799258) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 1433739) (lf 1433739)) (node (lf 4362477613) (lf 1116994970222805044) (lf 4362477613) (lf 4362477613)) (node (lf 5436465225) (lf 127555697967112) (lf 5436465225) (lf 5436465225)) (node (lf 3211553) (lf 936838888352776228) (lf 3211553) (lf 3211553))) (node (node (lf 10671562903) (lf 900803493190074392) (lf 10671562903) (lf 10671562903)) (node (lf 1116998273120780440) (lf 9150503894947532996662) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 52232909840411) (lf 8191120057635816423436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490121) (lf 8191246178216592326704) (lf 3490121) (lf 3490121))) (node (node (lf 14966579355) (lf 94566456066088) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 8265123235300205346880) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805324288167) (lf 8191246162823429537812) (lf 135805324288167) (lf 135805324288167)) (node (lf 819738704125280280) (lf 1071984268622544976) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 79791760533807327459983364) (lf 864791193073483830) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458404) (lf 7379562415175108132908) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12175256455500821782538) (lf 8191020976244990836744) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 3162371) (lf 999892582073188384) (lf 3162371) (lf 3162371))) (node (node (lf 5435957257) (lf 116557293273172) (lf 5435957257) (lf 5435957257)) (node (lf 3557187603) (lf 109959619084340) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229187940496) (lf 936823495189987336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162411) (lf 127555698212902) (lf 3162411) (lf 3162411))) (node (node (lf 48929945329673) (lf 7527109335172172431384) (lf 48929945329673) (lf 48929945329673)) (node (lf 855787295844221082) (lf 7527136375461634375738) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1567305452923551820) (lf 1044939576550342668) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3162463) (lf 1071961177267748926) (lf 3162463) (lf 3162463))) (node (node (lf 2885984291) (lf 981884780365135912) (lf 2885984291) (lf 2885984291)) (node (lf 945866985711370435) (lf 9150539933640156676168) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 16040681643) (lf 999881586956828694) (lf 16040681643) (lf 16040681643)) (lf 83571944439832))))) (node (node (node (node (node (lf 286725) (lf 100059182333963) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 918836583665713192) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 9150593976835685220424) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 747680007421476886) (lf 1957999) (lf 1957999))) (node (node (lf 110511187435657) (lf 981884780365135883) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390292645) (lf 9150449846254446313516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 828744803935240200) (lf 14698520779) (lf 14698520779)) (node (lf 3260675) (lf 127555160375328) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 1117012563684425818) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1117004865827602484) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1044957168468213768) (lf 14295916691) (lf 14295916691)) (node (lf 3326251) (lf 855775194571587622) (lf 3326251) (lf 3326251))) (node (node (lf 101715094462601) (lf 9150422813661565763608) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 9150449853951027707962) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932668928030) (lf 909804096448970764) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3342687) (lf 936857586492899398) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1204359) (lf 8456044551) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1117002666804314152) (lf 56628003282983) (lf 56628003282983)) (node (lf 56630151028807) (lf 9150621000632472748108) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 855766398478565398) (lf 811059) (lf 811059))) (node (node (lf 9887652990688889487364) (lf 1008908580441292858) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 8486457131592242069548) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 127552475889672) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260685) (lf 114355115524128) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 136347898544139) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 7084387493895012302902) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295793812) (lf 1044916486805815308) (lf 14295793812) (lf 14295793812)) (node (lf 3391803) (lf 999900283755282474) (lf 3391803) (lf 3391803))) (node (node (lf 14698111123) (lf 8486421091800106762264) (lf 14698111123) (lf 14698111123)) (node (lf 96114251527134608588390430) (lf 954865384040333370) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510288977) (lf 936830091722489876) (lf 6510288977) (lf 6510288977)) (node (lf 3408249) (lf 7674737351848366751806) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483134469) (lf 1008900880973791243) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1035951066443415592) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852103) (lf 9150621008329054142554) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023655) (lf 127553683849242) (lf 2023655) (lf 2023655))) (node (node (lf 385031) (lf 1008911876090232843) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 954863182198259764) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 7231916385199915925512) (lf 14027448519) (lf 14027448519)) (node (lf 3227927) (lf 936849888569327652) (lf 3227927) (lf 3227927))) (node (node (lf 14295408773) (lf 7084324427007554584600) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 7527172402059630149686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 7010501415318493364236) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227973) (lf 1071957878195994672) (lf 3227973) (lf 3227973))) (node (node (lf 2214846487) (lf 1116976278928293912) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 7822338327135587500096) (lf 35738356162593) (lf 35738356162593)) (node (lf 15570862244) (lf 127555698065428) (lf 15570862244) (lf 15570862244)) (node (lf 9060024331) (lf 1044949476047454278) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 188423) (lf 123151745187847) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 8043600165833586163756) (lf 102816082649251) (lf 102816082649251)) (node (lf 128107132035269) (lf 666607513789169672) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105533) (lf 1044949473094664218) (lf 2105533) (lf 2105533))) (node (node (lf 1433759) (lf 1117002668079775816) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 981890277923356724) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912858317001) (lf 7305793433487435923464) (lf 114912858317001) (lf 114912858317001)) (node (lf 3309861) (lf 7305703377987562766374) (lf 3309861) (lf 3309861))) (node (node (lf 12282224791) (lf 1035911484024455192) (lf 12282224791) (lf 12282224791)) (node (lf 1414164371814629402) (lf 9150539923744552026166) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489244874) (lf 792710506137124876) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178833) (lf 999895880608448560) (lf 3178833) (lf 3178833))) (node (node (lf 53328528793625) (lf 112155286732840) (lf 53328528793625) (lf 53328528793625)) (node (lf 1153027620096901296) (lf 1008911878103760960) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135805189808295) (lf 999880487445659668) (lf 135805189808295) (lf 135805189808295)) (lf 864774695634010123)))) (node (node (node (node (lf 286731) (lf 109960223064104) (lf 286731) (lf 286731)) (node (lf 801734203301724323) (lf 1116994970222805032) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14295802051) (lf 8043735291414593568844) (lf 14295802051) (lf 14295802051)) (node (lf 69826438291535) (lf 7305703369191469744150) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 900803497552822404) (lf 1035927976698888203) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 8043681230626878980140) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 7674521149379438624776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3482023) (lf 114361557975072) (lf 3482023) (lf 3482023))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856916) (lf 1035944469373550644) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 6051198665889813790732) (lf 14698569923) (lf 14698569923)) (node (lf 3457325) (lf 882796792335859750) (lf 3457325) (lf 3457325))) (node (node (lf 101165338640532) (lf 7822284261949826400280) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548461) (lf 8486403096093294919738) (lf 1548461) (lf 1548461)) (node (lf 15101321423) (lf 1071933684510818316) (lf 15101321423) (lf 15101321423)) (node (lf 3457383) (lf 936859785516154954) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335435) (lf 819749693805658123) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1008918473160097832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736546106405347334) (lf 8486484175180238897236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1728691) (lf 7674737329858134196246) (lf 1728691) (lf 1728691))) (node (node (lf 11611021453) (lf 102263642112058) (lf 11611021453) (lf 11611021453)) (node (lf 4228243499) (lf 9150566939844758159404) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 7674584199774221926408) (lf 1695823) (lf 1695823)) (node (lf 3211535) (lf 15569977376) (lf 3211535) (lf 3211535))) (node (node (lf 7748434236364146507923) (lf 837753097467265048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 8043618185729653817398) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716423) (lf 7305586270103599759372) (lf 16577716423) (lf 16577716423)) (node (lf 3162431) (lf 7305793452179133595690) (lf 3162431) (lf 3162431))) (node (node (lf 8043618172539877081226) (lf 8265096191712208519192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 8486511182484352008250) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738332016672) (lf 7674584206371291693076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506553) (lf 1044949475510583358) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 94566456066059) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732508196) (lf 864785690750517292) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535120437257) (lf 1035951068054077536) (lf 44535120437257) (lf 44535120437257)) (node (lf 206716307161176) (lf 7010528444612839030810) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 81605370723245044590002182) (lf 105562176995392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 100064014286900) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 1044931879700398088) (lf 14966972619) (lf 14966972619)) (node (lf 3424537) (lf 7305766427282834440228) (lf 3424537) (lf 3424537))) (node (node (lf 84022336846697872777953286) (lf 8264916047727113371672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184567) (lf 8486403093894271664182) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 7010510422517748121612) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211591) (lf 7674701315354766327856) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 864785690750451752) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 9150503900445091135552) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 855765298966937620) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 9060728843) (lf 999910174259609674) (lf 9060728843) (lf 9060728843)))) (node (node (node (lf 1237127) (lf 126450682724363) (lf 1237127) (lf 1237127)) (node (lf 6862972516324592599178) (lf 7084387488397454164012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044949476249747652) (lf 828743704423596040) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1720444884563640414) (lf 90165859352608) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187857) (lf 1035940071326973963) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 105561572507700) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556881) (lf 8781532959386884407304) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260711) (lf 855785095410728998) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 9150566945342316298294) (lf 105016045559979) (lf 105016045559979)) (node (lf 999919527894007962) (lf 101164465717260) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3342673) (lf 1071984266475061296) (lf 3342673) (lf 3342673))) (node (node (lf 10625756950164884619280) (lf 136347495333928) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033746499) (lf 7822338331533634011208) (lf 5033746499) (lf 5033746499)) (node (lf 1108013067185733798) (lf 7305604289999667413014) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 981868290710913048)))) (node (node (node (node (lf 548899) (lf 123151745089543) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 981890277923356712) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853765) (lf 954875279644983372) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407076245678) (lf 855785094336987158) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 100064014286859) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 900814491930394668) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1044919785072312328) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211529) (lf 882809985133166624) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 123154363039840) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 1035947767908483124) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385237) (lf 828743704692031500) (lf 5973385237) (lf 5973385237)) (node (lf 3391797) (lf 1044943976341749798) (lf 3391797) (lf 3391797))) (node (node (lf 1269787) (lf 864774699795087384) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 8043699252721969889338) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926708908190) (lf 6493929535256949604372) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408241) (lf 127557308973136) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597603) (lf 900814492534374444) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 1008922871206674472) (lf 100617059360931) (lf 100617059360931)) (node (lf 15503794375) (lf 9150593983432754987092) (lf 15503794375) (lf 15503794375)) (node (lf 8121147495) (lf 1044946174291296278) (lf 8121147495) (lf 8121147495))) (node (node (lf 13758734477) (lf 918839882200645643) (lf 13758734477) (lf 13758734477)) (node (lf 7449600047) (lf 1008900882987483180) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 7231871349203642138632) (lf 7449747535) (lf 7449747535)) (node (lf 3326223) (lf 828753601907441700) (lf 3326223) (lf 3326223))) (node (node (lf 10182836929063844724740) (lf 954846689523728408) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830104774) (lf 6272586616372495335436) (lf 135254830104774) (lf 135254830104774)) (node (lf 3375425) (lf 127554758049834) (lf 3375425) (lf 3375425))) (node (node (lf 12684796045) (lf 8486484142194890063896) (lf 12684796045) (lf 12684796045)) (node (lf 105015911309471) (lf 1035930177333149754) (lf 105015911309471) (lf 105015911309471)) (node (lf 17181712606) (lf 8191120062033862934548) (lf 17181712606) (lf 17181712606)) (node (lf 3416479) (lf 891820484265033796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 109960223064116) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 981879282806980652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101460473106039095304) (lf 5534653800828964536328) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 141303956300009) (lf 8191147086930162090010) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433745) (lf 954873077803057159) (lf 1433745) (lf 1433745)) (node (lf 4362477615) (lf 981886979388424244) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 891813890416492552) (lf 16040845519) (lf 16040845519)) (node (lf 3277083) (lf 7674737337554715590692) (lf 3277083) (lf 3277083))) (node (node (lf 10256632915856606773254) (lf 819738698689445912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 8043699250522946633782) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900407449987481672) (lf 828755799320117260) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3342663) (lf 882802289893998640) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 1008900880973791272) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 8486457142587358347328) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777095) (lf 882786896731209748) (lf 131407277777095) (lf 131407277777095)) (node (lf 774702707851493400) (lf 1071971067906162768) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 40134926016521) (lf 8456142859) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 8264979109117012951084) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7453151213295266594824) (lf 1663051) (lf 1663051)) (node (lf 17249018049) (lf 936839987327189024) (lf 17249018049) (lf 17249018049))) (node (node (lf 5435957261) (lf 1035944469373550603) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1008916274136809524) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1044943974328483848) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3424553) (lf 936849888703545382) (lf 3424553) (lf 3424553))) (node (node (lf 48929945346057) (lf 819738703521300504) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911211163) (lf 1035927978309894198) (lf 105015911211163) (lf 105015911211163)) (node (lf 794709) (lf 7453340366678639755276) (lf 794709) (lf 794709)) (node (lf 3277145) (lf 936853188446388286) (lf 3277145) (lf 3277145))) (node (node (lf 10625756967207516176400) (lf 900819985864507432) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 13624729795) (lf 9150503904843137646664) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915977) (lf 891795194289324054) (lf 136904835915977) (lf 136904835915977)) (lf 1035911484024225803)))) (node (node (node (node (lf 1204357) (lf 126450682626059) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 918844280247222312) (lf 11611185285) (lf 11611185285)) (node (lf 13758931077) (lf 981896877409255500) (lf 13758931077) (lf 13758931077)) (node (lf 202317522141232) (lf 127555698081814) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1269899) (lf 954865384644313146) (lf 1269899) (lf 1269899)) (node (lf 846771849111306380) (lf 8486421102795223040044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 882780298318970888) (lf 114912724082829) (lf 114912724082829)) (node (lf 3326217) (lf 891820483057057824) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 126452897923174) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1117015860944044084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 7453151215494289850380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359031) (lf 828759099868315690) (lf 3359031) (lf 3359031))) (node (node (lf 85232590957989897410068490) (lf 8486403077401597247512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956079) (lf 8043735281518988918842) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338081) (lf 1044917586854330388) (lf 6510338081) (lf 6510338081)) (node (lf 3539313) (lf 130857454469230) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1409359877) (lf 981879282806915079) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1008926169741606952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 1117009264277127252) (lf 1646665) (lf 1646665)) (node (lf 7986798647) (lf 127553415872534) (lf 7986798647) (lf 7986798647))) (node (node (lf 385041) (lf 981890277923356683) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 837769590141796404) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 1044926382142177288) (lf 6375989319) (lf 6375989319)) (node (lf 3277077) (lf 7305703376888051138596) (lf 3277077) (lf 3277077))) (node (node (lf 14295408787) (lf 1116976278524985368) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 8265006136212335362102) (lf 135801968320663) (lf 135801968320663)) (node (lf 135254830006422) (lf 765688905285763084) (lf 135254830006422) (lf 135254830006422)) (node (lf 3522881) (lf 909828291610361904) (lf 3522881) (lf 3522881))) (node (node (lf 103364428988556) (lf 9150593950447406153752) (lf 103364428988556) (lf 103364428988556)) (node (lf 864796144299262110) (lf 8265042170506912530496) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1900740) (lf 792714904183635988) (lf 1900740) (lf 1900740)) (node (lf 3441023) (lf 127556502880324) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 119852807651335) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 6863008545114027376684) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 7305541231908302716936) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153058410315186360) (lf 7674737332057157451802) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1695883) (lf 1008916274136809483) (lf 1695883) (lf 1695883)) (node (lf 3288702993) (lf 102263037575220) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 7231979435594699227144) (lf 5436448841) (lf 5436448841)) (node (lf 3244321) (lf 999889283538681892) (lf 3244321) (lf 3244321))) (node (node (lf 12282175639) (lf 918817891967991832) (lf 12282175639) (lf 12282175639)) (node (lf 136352328261784) (lf 918834387998048310) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066955) (lf 828759097855049740) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162443) (lf 1044943977012838448) (lf 3162443) (lf 3162443))) (node (node (lf 12819095703) (lf 100059182432296) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305118384) (lf 8486484164185122619456) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108608413863) (lf 1044943975133790228) (lf 128108608413863) (lf 128108608413863)) (node (lf 837753097467133963) (lf 127558247759960) (lf 837753097467133963) (lf 837753097467133963)))) (node (node (node (lf 79791760605864921497911300) (lf 864791188308672523) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068262641749675245580) (lf 7822284272944942678060) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175256455500754599946) (lf 1044916486537379848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3187075) (lf 855780690384781344) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 116556688949259) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 954875276826345524) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1044949471886704648) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233353) (lf 7822257240352062128152) (lf 48930482233353) (lf 48930482233353)) (node (lf 855787295844155546) (lf 7822284280641524072506) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1826911) (lf 7305793435686459179020) (lf 1826911) (lf 1826911)) (node (lf 3211615) (lf 891820490707484740) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 1008906378532012072) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 954873080621727816) (lf 1613893) (lf 1613893)) (node (lf 1949898) (lf 127553415413782) (lf 1949898) (lf 1949898)) (lf 94560953106439))))))
set_option maxRecDepth 524288 in
private def p39439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc34a807f000e4502361d09b0d85458606786ad0d621ecc3d186950ea201f40048428a2bf01c415d80eca2bb113c272515b8102456687081f4a2af036407582eea2ab0c643785153863242ca8a8c0d905e54536258806507de45328a7c065229b11242155149a292033a8a5c065089210ba8a4c6b10d3201fa35bc6b7019d16263368588a28f09c4177415180ca05cc0a851458d321daa342c0650d09450e35680cea283420c118513f873227ca889c173222544f60328249008201ea388c6990e2143060b980f904960a9c378508f878a0bca378c06521821e14378822f0026001c84750c180ca1a7436590c0a16f42dc119513b80ca05cc0aa5095819e42540fa513981aa039c179513784e20baa89ac6c70da9427600c80cf213a1a02382c7850e091d1e3d187468eaf1cd43ab513387aa0bca345c68b019d44c602c828f225f081411046af8d5e033a80bc0cf09ca405c356512d820e0baa895d0e103d942a610190a8a253019407880a700fa449e34c86a4a24b04640a7425786c6095a3cdc0710f35448e0ed82bd077d448604c8256a23f093c37c87ac8e2f1edc38b511d85b20f3a88dc3990791446639f86550e821ec288bc30f0262063288ac7bd0e4f1edc393511380ca03e40e381ed029e444636386de8e071e44381510f8ede1cd4355510d820e0a4c175510b85760bca884c7a90e75441e02c81bea20b165c269853ca2070aec11e51018e361be63ce86f8a1ff0bec87ec30f0e3a1d043d883bca17b035407090bc8f370aec3cd50fb85c20f223d4c7ab0f511ad635a80cea0d741ac18747718f6e1dc287cc2fb061d1cde17d83668e4b0f2439b8724a1ef0bec18650f583b60f0a879c2ff07460d9a3dcc7bb0f7241b235dc6bb0f6a1a5a878c4cb01d943be26b8596a1db080c11050eb80de077c1948168a1b30bec86c50e980d21acc37780cf0c1e08d237fc259019e427437f46fd8f661bf2873c7b10ca143960ff85cd0469438e3d186eca1c31b7c34cc7a30d31434e034824b21a5437e0338150a1bb05cc0f650b380ce42ca86dc103019d4366186905106cd435e3dd8724a1ab0c34835d06b0ca1434e01f807a8e2f1c5c18646a38f6a1a8a862c09900d207fc86282590dd643463da86fea16f42dc37650b180d24312374c1c5019e02a4345c6ad0f661a82344c757019e1a2c35b467f8dd21bc433f86890d2a1d5485850cf8d62033a342c0cf0d5a1ac433f86850d2a1d44858d0b100fd43361f580cf08561ac4865c7a30ea143262cb8536a18f1bc43c28754a18b07fc11850c387de10c2860c07b000a053a85fc053203d42f60288088a177028c26280eca17342e406750b5a16a033a363c7a30d8d42e636390b78f461ac285ac6b32056053a859c0cf0d621a1436381568e271a2438950b1801210aa857c7b30d85424e0339092a15b019c02080f902e642ae03d907f819e41fc34a50a9858e01c4193823ca14f1e4436b508ba1161ba2852c1cd029d428e3d986e8a14301b404446d38f6a1b4a3a6c7b30e99427e06786b10d0a1d44214509d8f6a1aba84dc67f21331b6c0f75097819e425683f86daa1270464848c0cf0d621a1436381508d931b243c886eea11f053c03d908d8d86422e3d98694a1131b74843c7b50d75421634486f0a1071bc406786890d6906be04f81aea10307fc11741af824a06ba83fc7b30d5941f606a907b81ae0f0a83cc071058e1e6e101823c811f01b4047468f8d1e1e6a83bc63520ce19c283ac023006e0882805c05520153fd604f81ae8e4718d47fa43bd8c6a19421ddc3bd01ce0eea208c4110a411a4634887228d271c9434987a50ca1414682887248417082c3185073a0be419e83387b8a0e3057c1a3506f816212b2836c6350ce541268248724a0d71e9c834c7b70e2d1a363d4868d0e760f22833c6930f4a194a832c6450cee0d3c33050638c6a194a830d02500711cde3498736a0bf18f4339505d83d60f2a82dc7370e3f1eec38f505984523c6282bc50120ab050c29150538f7241463dd8714a09f10ec1fe504d85f20c3a825c12b0c6141263dd87a4a08f1a34390831c8e331eac38c5045816206f2821c2c304dd410617181e9079d13f6337861b0f721eec3ca44f389e6036427e503f8c7a0e7418d503d803e00d4211503b840e08141c0428d840a0a3413750398a6214a4097503780da042c044501387ee404a332c6750cc940d61c38380a067190c331472f8f661cba818c38b0cd140be0398647087940b63a9902b8f221b22814c43d0bb618c2813c0df01ca00e2812c2070c6114e6323853900e6133421e50238c861972810c4d701d91df63d9877ca03f01b4236808ca03b01b4085808ca03701b4235808ca03313943a690178f661d9a80ac2bf0c2d404e05184cd091d14fe29f862b0a7140462d88668a01f19e4334500581460fcc802500d898e01cc22d83f10879400e2639002a01701b408684690119402603684c708c610f2803c06d021a11a40455005893a1314247500388c613ea696cd2d02ea35ea800c38f0cd13ffe1c686689ffb08241374ffb80be07027fcc123025a06ea7fbc6350be2181c7fac6510ce23fce3d28ff18f761ee27f7c62b0bde17a4164823c9fdb18e432945078a0a141c01c4feb85ba18827f4c2ff07260d927f3c209058209127f2c2dd04f93f8e26f84e31845) (ReplayFast.packedGroup 6 0x3d6c2288f54a49711142258f568b27164c924c5090acd491e05391f103dd4916085901b80aa406a921c18502d149060e98319029d48fe284858b0acd48f60ca8168a477043c1775239816e06f22f0c5e10c6148de91886eaa46b0fe431852338eae10a2918d0d104b948be3bb8586a45b0af41ea9220a4574684211522983fe1b5a913c4c7087948962808520a4470e3c175508b83f644f4845822ea443043c179521f88ba10f290ec4b50ebd486e03781df01d948661ed8668a42f00f4227849b242b01f4893d1270151484e0f08168a0b7416c1e4521182164712907c3d5077148360c390eb003e42828e2c051238948061df83c107124802905c2bf05d5482615f82eea40f0ac4867520586c60abc36886fd0336004c12e520387b219a20cdc363039e066a900c301070147fe1ea82bd05e547f61d780eca3f70af40f1917ca3f3078c81044118a0210428fbc5ad09c947d61f58428a337077c037919aa3e707bc05491f18d461b728f7c4d7239940861659020a3db1af435251eb8da206728f4c2fb06c9479e24d80a8a03f043480f46a984ea1aa28f2d0af236d478e18690690e720f228f0c5ad03dd477e26384f4852f0a5c33451dd87ae19a28edc081235346a434a51d9862a0d5a8e9c75f0d6e1a543ab91d2a3af1a6c37081eea3ab114c04051d380fe47460048428826f436409b51cf8b4607bc888d11121bd471e08091c6a39b0b2c30b51cb8a3204e28e4d03b0441471e2d690998ebe42628e2c1892141470e86f9135033947060148220a18b03ec13a90c4a2eb45d404051bf89aa0fc421e51bd87d610aa8ddc1df237304740b451b7839a046486f51b5808a029a8d9c2cb077d46c681590dea35f150c0f751ad8232071435286a10d4e1b1c36886e1029e066c0f6831523570d841e283b8a35342bc0a851a78212128c05c51a58d4a468e36390de8d53096438286a9014d46861fa8630a31f01ec84690a4a3030b2c1e0517f80f645d634a90af21bd45b602890a0a2bb0e3c3c4515b84f2029a8a7c6a3014d450e377902b02ad45060b990a4a253192c1a550e98c960d0a1a4c6c702ad0d061a0862d06914396863842aa18b00f405350c380ca456a345c0950d1543060349140a16f01a485b50ad856a43a2374c0f30dd140a603990288f7712e48ba467f80d619fa3dbc1c7215914e629c853a8daf0abc36b42578132095a3dac0fd22b91ece04d916c8b13130c2c447ab80d643923d1c4bb21851e8604a91288f3b071c8c7479380e646023c8c07322fd05460e381508f1f071c860478d8966453a3c5c2ad21891e2602e822080ff019403f407b80ca01ea03ec06500f9020603280808337025c0cd422f80d208ba055c0950155096604c8258833b025c0ce419f812e067a216c06b085910ae035842a814f0254053447b813611ea214c06b085110c60358430885f01ac217423580d208d2118c069046108ce034823282af019c0ab415380ce054a0aac06702a9053e033814e88f3026c23c447d813611f2054c095015102b604a80ac84bb026412e447f813611fa12dc09904b5022603780888f0f1eac3c647218f561c8237bc7ab0ded1b3e3d586ce8e171edc38546838f461a0a3bac7a30ee91af63d186bc8ebf1ecc8a1467d8f6619f23a0c7b30ebd1cfe3a0873e8e5b1d04396471d8e821c7237dc7410df51e163c587888ebb1e2c3ae475b8f3a1e3a39ac79d0eb518a63dd86288afb1cd42be47838e6a1e4a3bdc7350f0d1de639a87788edf1cd43b7474b8e6a1d2a373c7850dcd1dde3c887828e8b1e443bb46e18f221b82340c7b50d011b963da87448d0f1ed437246298f4218a22bec77b0af9006634380188d071a0c00c46818d02006233ec67d003144ae07c8065225542060349080a14b046403390a4a30707148c1519f820a013c850510380e2440a821c0a120850a36050828ca33b018480d5003821a400a247c0a3091d02e604e80b8847b01c411e424580e20912120c071048108fe038823e848701c4121426f814209ba7fec0a11ff910f6039843c82d301bc0b4408b80da022a048c06d01210236036808ca03b014c80e50bf821a42fa7f3c0711fcd466e16590f0a25744ac03d5183812e460a8adc5ad08a6456a8ccc4a309ed465e33d8668a32b1c6c387c79d0e1d434e07d90d2a3270aa407f83c705c91b5e04c81cf06c61b5c0cd51918cf240c28bcc0d70c2d449607f9178a1b7073c034831922491cce013803508791b5e36b825c8e63165c381c5090ad91b5e38186d68ddb1e1439943e58dda1e8c39843df87ca199c1ef47658e6a1d9281bc053206d022602880888da31ecc368509b812a03d413c8047014d1ab607f809b21b616b484d86aca31f04540b6814ea31b041c179518b869a0bca8c4c09f03ba45f2359c4370a79033e06786b30f221e0c2c1500780aa401a8c3c06d00a602328c2c6b3019d436e25890daa307045c0cd518188ca02328bfc10f098e03b28bec10f099203b2345c68b015502260c18088a2f70afc17946bf8f221afa8bcc3c703d91d4604c90b28d63033c35887a30ea2452a8bbc74d0d2945d6032809b0d1245328b9c79f0e821cfc1e75171892213da8b7d11103e945b61f7847ea16f42dc0675081855a42028b5c17f03dd45a60879164a2cf1d3c3b0c7b50ec1459605082b901d9458e03280cf0d5a)) (q (ReplayFast.packedGroup 6 0xbca9d5c07300de01b470c8cd702e63a2a9d4c07100da32d4771824d1d6d4e9e12582491d794e9686093a3802e10c29d0c07300e217ba762c07300da335c1248ec4a73f039406984faa73b1a6c3a984490852002403e539b8bfa17a29ccd08d02a94e5e15390c08cff19fc1185395825604840dd539387d6110c214539183f64e3e15a8230a71b14840a4538b809e041404553898e8e1d8a9c3d02708794e1626a843ca707177c97d4e7b9d0e092c73d53818c2617a29bfc4a126fb0fcc247537b855603d486745618ac23fd29bcc20b04794dde1c48668a6eb15740cf537380ce075435a53718a1618c29b7c0d301a20fcc02f8038a6db158c809536b855a08d29b4c1d302ad12062408592a6cf04140465365884201742e25363871e06f40e0811f1fe949e61c29278a6c301bc036818ca6bf01c411f802f01d94d761c28668a6b7014404753598c9614ea9abc6250ca14d560de81bb00ae02e29a9c48709554d463258536a69f04fc0e0534d871e02dc14e534b8812106401c5349859e18729a3ccb51de211147795345886e17ba32fc6770cbd38367068ee306323ce29a1cf291ae209d47a253418bea16fa99fc4df0c354cf6051809f0ad54cee27585baa6733fc433853378f4e41a487c5335861e4cce38e87b10ca51ace32386b2a1ab0be486a533187461c8a997c27704e63582996c7a720d243da995c7a90ca14ca6051809f0a0615b2993c38d261d4c9600e9323805e0882990c03d00f54c7e179829aa63b1a3c30d531b853a4c6606e80d105e5411e82387bea62f1a443d847038146027c3815315871a06f2989c38d07c14c4605180a10c054c3e04e809f03794c3604e809f03714c2e3218660a613190c33b8660a60f0b04104823ea60b42340a7530385764bea980c05b01714bfe0af85010a4214ec29e84d3243d4bf61068630a5f7080c11f52a3871e4a8a97cc4b907de10c48b3847ea5ef0fd428085f5084519f603481fb0cf9487e1f8921ea5eb12f41f785cd08614bce2e6842ea5e3026c25d875ea5df05dc0aa52ed8b42161a975c107051602e2974c63b0ce14b9e7c1844f1f254b9615c82eea5c7131c27b52e185720a1c96fc20504dd4b766b880451b8d1ee63dc87a4a59701bc96552db892a124c68d52d98c3a4b5e34787aca5ab0fbc25c844b25a7493c21452d19a4605dc68452cf8cea4b3632183550cc14b2e039853ea59300f424a80a8a58f01740a452c5857a0baa961c6a301514b0613a92b321a5472e02591caa57f028416180eca57b114495dc5190ab11aee22885190d7601f295cc37507754ade08a81191a151aee35d8138a56b04ac7fa52b3a29e1a5a848c06721214ac60308038a55f192431852ad854a07f41398258a55703ac06c823f00420232424c4cd109142e60e390b902a94aa60ed837705860ee2953c37720850bd608380b885db0bd406b82eca54b1c6439d527987560c041bd5073874641ca488c0b703810f9e48883e6a4c7135c80a50238c12187248ec60909c613f2488d1fb0b75240e33b866891ef19d481148ef8bf2408a437c2c30781207e08484f88f970d4c330436b8f9624741b58675103d21261fb843c903f244493c881f083623da40fc7cb123a025404c88ef0af2244433a886f200221244818709103d240e3e5891d0cea435c931866891ef23dc481857712214a8e08480b8a53b016c25083f30845240e3e5891d0cea0daa3e5c7cb120624442bb92a292071f2c481929d11dd240e3e5890325471fdc47b49038ae6240c2438573247e240a933c5030a49498e9319266a5430e641b4529f812a0264935529d8aea15ec48188f72537140c2915295835206fa93dc41b0a49418e3258344a077105429349218cf216ca471c57f0cdd22a617c839d0639223e2e085bf00c20fd421147f78a02148a3e5c88f12061fdc47b88e3124213fc288850f0f961e9c83147cb82621f2c04987270ee2498c28e88a907fe0e240d485c500ba40ec01c492191c61fdc47b857b11de223c48189210c6a49ec39392632529238e3fb88f70af623bc2bb8911111e240c2a488e309d64a662c585b4a52f106c2e2528d890e48fa3fbc88f1206140c098886f0fee23bc2bc8911251a22a40d4928f8b1615a23fbc86f02861fdc44789030a0604c494787a720d243e494ac8a9035249d6243856c911f04c42ba857311de23dc0a187f710de4a3c3d3906924ea0c3c17c888f25271404948c64b0c614a3e49086350ca6155420888e2a51b498c945c7290e3243e2944c64b02be0d12943c26520694a162bf8568a4c7025c04c9262a4eb0bdc93a5283890e159a940c64b02be14ea93fc1a90ad1418e8318920a4fb104c256527b8f4e194a93cc571120615dc47b92778a06148293ac30f10dd49ce0a38524a4e306a4937c5090ad149b61c38668a21344241e5526b85ba0a021b5c097012a02641b5526984ca18021b5c669071e0e24437884911520bec1b5872b0e1e207e1418213103d499e1c488a8a4cb09941bd526390de498617d836a86db0bfc1d1836ca1eb0b0c1bb90f4a4bf01a43aa90cb210a433c0078230a4bb026c25e875ea4b7007c11051f183da47c405352598d461d3a92bc42b22ee01fa3d1c0670f4640b40ab5255808a019c07980a70f3a42bc350525381ea125c02480aaa4a3010c222842b249f45dc03e524da496) (q (ReplayFast.packedGroup 6 0x40412387cf09ba1f223e7c06d00e64eb466488291046186439147cd80da377467e8d03088212cc67685bd196216ec038806d197a07ec0378c9101c6038403186790cea4eb46528ccd038e040415382470f92338c1e08315045e438c86787cd0f9e186483b47c9854e071c0318319078e08bc3e490829bbb01b4038806f088e110c65d8c8f19fe33ac2de8caf0b7619e433a93ad1946332c0ba82471052208c07f80630c6a0ef43d28ff10cde19cc26083c70f924fda6edc7b9077936d6039806d19ae336c2238cd898e310fc07280d309ee13fc37492cb18e236d26ecc2a703f609e434580ab084e1a9487182309baf202c16e838f100136d66da85c49bab0f6c9104dd3848e4e5a6dac0290f120e3c8084daf80524572680d3cf06bd31e60ba81c703e931c627f92cb20220e24638483390660b844004c7189fe4b2c24e901101c600a41c78c6984de180a632c1a906020df23b8d33321f1188e74784491d1514768eb913c89ff31e463283172786244c21f80e501a601b4479854918d213fc67684411a0113fe03883172786244c479854900da31a465e806f192201cc1ff86550f4e1e943b88ff10a3a13fc311853d122e192c638867298d30c5c9e1891311e61524632843f01ca034c2248c69280a039406980710b7a13ec78c8c6b98d63b72634c445089210fc07280d309f63eea632c3172786244c21f80e501a601cc0368c6518d223cc2a48cf51f6e113ca054c69a44a319618b8c6518f213649e1891300e601b4479854918d231ba632c31701ca034c21f84fb18c931f6312830e98f30c5c9e18913279621a448b864b077a22243d38c77a0d24132632c07300e201b47888c6519e531d618c8fa698d333d4632cc650b7a31ac6344c6f80e601c478993db1e2131a676c84531dad31967e384531f911ba6374807300da31d46328dd908a6376a3f7c7f70fda162c2b987ee98cb01b403986e918ea377421f93fd1bb611446e9802b00361fdc2c5842318d2128c0dc46e98dd2112c6f486e9062e10fc632939f18dd31ce125881898df11142248c6f1ba931c618c888898df31bc2de8dae98df01c46da8c6b84922062632c43f0dd21114225844918c931a607280e101a6009c7fa838923320702632cde70fee162c6f1802b003616c46eb842309464fbc0dc46e980da31bc63e8c652786190c33a8c7b0cba111c2218c6b18f21ba46394c65862e01b463e936100da31bc6388447088631e463f8c7318d61ba43f9855512251ba6036843f00c600ac00d858b0fee16c480285bd0846319c63b8c690922128c9f7809b097231543748c6498e301b463d4c6b80da01c463580e301a60acc1538c71226631b2430c753219640ac867800d21bd0c5e2cc831709c610fc07280d300e601b443084fb19e5340627d8cfc90c30c5c21f80e501a613ec43046e9808e1ba23aec75d0f5d218627193c301ca038c038806d197633f42a7940f1236173430b8d00862f501c271843f277e112ca0485770caa1e9c3d790690f0a16bc2b893d3042216f4189886124ee216a10dc1fb008203e40b9878f00f60c5c34b830f0d0e086a9eac0f900e201bc71c8f191dba05cc0e3804103f601ec8958695078a428c9ea83c928230acc8aa53d381f2039407180d300e201bc27d8e391e323b740b981c7008209240fd807b22561a541e290a327a64f560388f1900de38e4153878f04620c549ea5409a77e112c222940709c610fc9e180e501a601c427d8f191f7616f476e824910454efe9e194112812153c2a1891b11f24f2c43889250c66192c448904d277e1c52a04c4e3087e5022a08c4e3087e4f0ca04940f8a9e150c47c940d8c8e4f2aa04c0e501a601cca05540789c6501ca04540b89f63f12a04c43f01ca034c03984fb1f8d501e22584e3087e0394069940589f63f52a01d069062550067cc844b1f194ffe7c38f81888a3e029fec43f273d4ea69d393a89bef42bc0a74da580e601bc6fb816f1b4949ee280927aa7f718d433753f9890e17fa14ac29505d54fde18c82b321714fd63448430a0db0e6483653f387120efa9f8c3ef08f1424e0e69092a7df038401393771fe94fb607180e107a20f0238bc7170f4d4cde99b8654a3db02a48f68138a7d74f9466b53e9802e001c92b53b387124eca9f3c4050dca1a5a6ccc06f00da36629f2c449089e3dfa9f1c6950e9a10a292cd2590151197e322834f0cbd4f8627187f2a3c70be48f153df85c20f3a928c3eb24a14f76039807100da32e475cceb9049a3b9a9edc07300e201b4223845319714f662bb88f490fb0b8443e53d7848e092466653d581c201cc0378e391f8a0c642e68fad23023f5a46cd3d5279623629eac7f30fd24f2c2a187eca78f0394070807300de4f1a9e9c2f31ec54f461c8834aa79f190c9e553cd80e201bc0368cbd1c0e05cc73c53cb80e601bc9e4c5010a79236646c854b0a8e237246cc8f30aa223629e3c53d0a12165a9e2d2211ecd4f0e96580e501c201cc03785970c86142429e4da199b605d46434d999b323684637806f00da05b46434da180de36640368c9a9b3336840b981791b3136866d0816f1be5450e8a18234a783009c00d8148a77f3fc49dec6090cdd4eee1e293aca7730e7482f93b787924ed639f87c292230e3c48853b3835206ea9d8d069061d4ebe46e87e903d622d29d6c0e301a6) (ReplayFast.packedGroup 6 0x317c10d8e3f1942138c40c8ddd07ba0a52650c17901f200fc07180e100e601c40378f111c5e397c76b81c7049244ac8c783c507120c5418c83b91f4d31ce62f807300e206d46508d811aa2138c6a48c731ac5352603880731aa2038c06983dd10320bac12482911a9134be1b88c5f043605e4098807300de01b47c3818b27c1328610d81b51942317c0bc803f1a5e138c03880731e22038c069802907120e3c1c6826f1e6235b41758f589adb05e407c803f258134be0e380f901c6034c923875904e20e341758edb1bb93286039806f1c3238bc69784e301c601cc037802907120e3c13788451c1209d413b8d6c86e3038c070807300de32840e381c5039238646f78e231c0a0f441b883be9c0b32840e3806f00e6072c719901127f9328621f80e501a6328427d4d6d80e63b6c6b68ebe852b038c06982949bbb377403993dd19e3092475f4ca198be086c65086df19e21a640bc807300e201bc7878e05022a468a787c179026210fc07280d321a613dc07180d300e6244425182ef249933c662f821b02f203e401f86df0d321b74351843f01ca034c678917101513b6e00d91c09adb038c06983dd05d533c603980e300e235b46a890d31c1e358a650c59918be086c0bc80f903dd317e039806d0436335c62f8cf4992b02640ff8680991b03cc0544c5f9db6144c039806d0a32339c2a1806f191a05c408a8cf100da01cc62f8131194207040798c949d434f0c4894cf1887e00ac00d842300e201cc0368cb900de323494e84a319e233cc04d84b11b6a332415381031d42424276dc06d00e601bc646817102623a8e0c687f70fd93a860e38ca09d3f23cc2a788f89cf31af436a4c9580da01cc0378c8d038e04540388cb901c6038403181ef0dbe1b7436386d30f3a490418a8ce107a20ee41b083712306325271fc01b00520a5c1104e3d808a03cc8f64e2da5ae186a715c31502a9383e1ee92209c030c643c7475982e61d626ecc6470a8102ae13c80aa9baf160c3bd86cc9b6b4eb41eec3dd243136be3bd85829b0f07ec1174d4b87aa4eb26a0c6090b9d34c6304839d25d133fe4198cd708a23dfa419c44b0886335210dc21b101715fc965480181c6038433c83c08f9303ec12582a70dd31d7c8488695000a01ea28ec6790b6d13760398db509ba112c27fc4491f2513767c4836f88a63e1a18bc06d062e0dbc2238cfe862f112c18b436f80da340a18bc4491fa9086e27f84dd04361f2407180d30cd20e3c1c682f08437137427f87c90b7613fc26e821b06de112c222807100de0c5c7508f831c5a3c3c92580f902e6071c3c7824b054e455418a93ed1f490f6e0ff90c0862f13fc26e821b08960dbc039807100de0c5ca008eaf1e3a38fc7b480f902e6071c3c7824b054e455418a93ed1f650c5e37484ff09ba086c225836f00e201bc18b8e111c0e16f41258e01071e06dc698827910010c5e26e821b08960c5c03883db1dd23a142de80f902e6071c28e8ec087b7137410d844b062e01c407d83db1cf24f342de81c71d7601041268759a3ae01ea1edc4dd0436112c1ed8491093a202c251827110661d6404d8d86901713741258d41071a202a1edc43f07b53506125880090670a9c125844b092212743ac8d411b0e16f425c87b71a951d66153824b01f6112c031803d01561a9434c90e300f605cc2de8e6f03f637640a6822e86df1f24334421b89fe13743e485bb00e60dbc10d8fc888ab0ab4858421b89ba01bc039836f1c6213fc751817301f201c47898f890f920c5c071821b1f6e010c22a807b049620ca22ac06f00e638c475181c702e603e40388f1301c6038434d86e103ea0f149108f5b0f1e0f1c18a83c11f51086e037807306de38c426e8ea3038e05cc07c80711e26136418b80e307fe16f422a8ed90eb2092489e90690d361b840fa83c52442086c7ad436f8dd2137421f807300de01b4228836f1efe064c9e0841b07b7039406984f686df137427f86e90f9201cc037836f1d4a38d407c8173038e0f6c334806f00e638d40388f1727da3eac1599155049236bc76d43db80de01cc71a80711e2e038c06983150f1e3d7c33483db244535fe124908a99ef192c97f436f89ba114427f86e90f92038c0398cf71d3e0dbc419d24d243248821b7c07300de38ac0388f0b0f1e0c5418c8fa106de0f44334436f81c603841dc866900e60e1c1b781b710663cbc13a8d7e99ef034c21f80e509ee124427f84dd0f9216f4251866919ee0e346ee8dd690170b744054ddd859e092c9ee4cf78cd20e34039807100de4eb47738e0f1d02358c75f817701f200f4893913c8f93038c03986790f9231c467b85b124423d7267bc073275a3d642298f5a98e319e4071844908961f342d893ad1ec51f369e28fd28f9310fc07280d300e201bc03180fb0f921124222844b0f9a092c3e78fbd1fa638f47ef85bd09ee3b7c7568491094601040e38dd91b151f3e33c80e301c201bc2d88ea71c721e3c18a831907823eb23e6cf1b0b623c623e4c07300e21f343e48f150b6231ba3e6cf891f16114c2d88f868f930a9c12587c901f619d433c80730f9a3a8c8ec878e8f9b05dc3e681d322a91f3633a88291bb6208a3e4c07300de38c471984530b6238ba26ec4ff00e601bc0368c710f9a33d46378cf3191a33dc2268ce70b7a32b40fd85bb0cf219d49d68ca11992)))) (q (q (ReplayFast.packedGroup 6 0x3b161ce905e9d7f078c8c04eb9821648323cec0670f391e4e08587928ac307742b04ea38cea4c2a74fc04f26cd3a3e1a993089d170b047fe4e818b9a19fa73ac1a90ad5397e0d48e3f8ad218bc1c04e39812e02649304e3389ae38c616280ec9c5f04c41894e198be61972704c2030479381e18083429c0b0aec1214defa2c2000c00892d29bbb080c1204dd3a46a489a6d2c48f0c05362e31092d70ca9360607d867e9adf18bc1a34d4ba11a01f2697c05321d933e61f5842c99e309cc8c9467fa7d219fa677c4d703c6165a674c1ff26d5330608785b4993f19242f44c9582160bca630c03d18c115860968560992701b40829020991f1b240aa4c8b809e11b49b34c8783f60acc1174c838a0615a23d7c6350f5d31c62eb938498d70434236808a98c303c4959807a98bb04b42b28ff498b70ca487a4c579d72092c6784833899e158c2cb47ef890a17fa3f5c11d064a490a3ebc6470bd11f4613282988f9f182433887bf0e421e1c18d86270ba11f3689a819e8f8b113424d804901ee12cc1f593930e9e432c372876b0806151c2724689812e04640e6909c89bb025c03581d10d124e4a14ad0cb085108ae02a846b0115086e2e6938e80c701bc0388063052a086c115844b1c0e10fc03684491c723604708824b026206346fd81790fa108ae037806d026210fc64884470886323c6458c930456360462b8c8509ba4b2c037806d192204c4808818d190216f40bd8c8304f20e3c3eb47afa0ce19ba3c2c04523e519f60fd8dd28c4704c43fb45b1838e188a2d7c31525510c5e02280f323e1062e816843080c7062c14a80630892112c18b80711e32202c7e985bb052a112422587cf18e10c5e0c5821b00c605bc08a813100de01b40c6880b0fde10fc14a844b088a086c0988fbd1a5e08ac28e82950892086c01f844b01c601c47ef8f1b1b163f3c3e6809507de434c34a867d0b7a3b7a0c5c18b00c6086c0b7813100de01b49e187c4831710fc07280d309f6018c14a8449088a112c039806f062e3eec29f857f0b7a16bc32a87af0f621e1439f818a8b5f01c478c85bd18d5062e0388f191dba09249ea85ae80c7086c098806309ba018c0c5821b02e216c43f588018cea16ea3f5c06d026201bc3e2c18d0ff116c6031806d043605c4098806f0a923a8a0c5c21b00c6062c14a44dd8fee4f0c74f85430a92244a0c5c17108860454098843f00e601bc036818d0a7e1fac2d8858b0f8a327c0e390df0d8a1b3436386a30eae1b7c0c584dc8f8b08ac9f787c48fd71fcc9e1854f0ff11f1609881b889bb110c21f80e501c601c40368cb709ba1fd42e6861719dd137607280d300da172421884f700120fbc2488c8d19d2127c62e418b8182109c3fa940d235e1fb2031c21b022a0a54098843f00de01b426e8ca5031a071c03184b3084e12e467e87f521be33e4a0686c51a5e1fb43518ced0802012c3f58c8d093e3182031c4dd00da086c098806f031a1f146528071197a062c14a8063062a0c64671883300da086c098806f031a33f427187f3100216ea419c1c700e201b465e8115245a3334153862381fe4242031c7c5038e01b40388cbd022a10fc07180d300c61e743628623216a040407980ff19fa3184666822b19da0fac0258c9519820a2c177462380e201b465e82a7056633346a58ce289bb01b410d816d1949062e10d806d031613740b7817119b5137614a806f00da321c2258e1c83171374036818b052a188c4198cda8c47188c248821b00da062c21f822b18b601140378c87022a326c0e391a51919188e10d8131087e00ac00d8c6e8457039406991988317062c0788295088a112c21f80e501a608ac27b8d6f09463e0a115c073031603e4311418b852a11240398071031608ac9ff8ef71f2e44f42de8ec68457086c0c58295088a10fc07280e301a601c41158ef121a6352479d422b843600fc0c5807b087e08ac6c085bd2751360607280e301a6352691084fb23220bba115c0732801062e6a48695215e1a5c10d803f052a112c098843f00e201bc036806303161f146c08e911c3a3be4697879d038e04547c884b907de08aa6c0c21b00de1a54857829508923a3c70d8d6d838e358e08a90de845708ac3404d5183aa437a115c22b0ebd352614a844508963e0a697c02b0036328624e900518eb4a6c2114c6f8fee108a62fc2dd079d0a5603982951d16317c6da8e8098bf086c62f829500e604c40388e7504963694036837180de06343e8429598be01cc0378371052a31bc0e38e2f08a638c2637cc5f043605e4039807100de31bc7888e2f1eb204546504c6f98be086c0bc80f9007e01cc038844f09c607bc36f869900f6377463790d31e1616f478b4c6f80e63d542de8f5e852b0a5462f80f9043600fc039813101c601c40378c7509c631bc7798e191a5e071c3ac81c11d8a403c8864c6f98ea138c62f8453089e086c0bc80f9007e04c421f80e301a601cc015801b1aa204540e38c6f07aa07bc36f82eb0d7a244409c851308463eda637c21b18be31d4227837118de114c6a88115277635226a8c07300de38c26a4c179007e01cc0e3911322560c641248fa11f5616f47674c7586e2317c10d807300e201bc7c38f111c5e04549d683c507aa31d48894ca1a352434a639c6670b750a561b886670b760dc46978c73043604c40dc8c730cce) (q (ReplayFast.packedGroup 6 0x541e0d4856c98c309e46305505937215d44d4550381ae03541e055018ae615ec5ab54ff8aea28aaa7ec63517a153ee1ce83c8a9f3162c93854f78cf216eaa7ac2dd288530c661885730aea3052618cc310af63072274c4ef09d203b2a79c0a5038153c62058520a09f102c82754ef83520df23dcc6350f7128d62bb8a34a9db0e240d492710b2a21baa75c43708dd53a63858738a9cf142c9b354e5a21e1392a71c25504f94ce699c8794a7b72ab42b98aa498734f6c61c54e1945e15d451f54df816a070290cc2f9243153760cb81baa9b705ec18954058aee5012a6cd0532751535e1a88660a9ab52fc3105173a2e61882a69c2dd1fd65346a5f83c8a99f4174a66d2a5061d532e11485d0a99300840198148a447139c9115105a20a14eaa63c1bb037a531602b8148a98716fc0308220a98315445fe54bf8d1e1cf2a5ec54b15ed52ee1708d8aa9730b8453e54b785ba0b6c50b54b585b61872a59c2db1b1552c6843874ea95f2c54a56c5770ae22c2aa55c2e113a952a602d81bea94f084c52254a5a69616faa51c5710aee30ca437c38110de0df2a50c2dd0c39527e1708f42984b30e42bd8c24a93b18f45b9549b85b24ee2a4cc5770af22bfaa4bcb0d0af62c0a611d497184542e685c93faa92f15dc2bc8c14984730dc2bd8c22a92b084c5215493859208f2a48c43708e9523e21b87d6a91b07ac1e74b15962a2c329eec15f2251304601080370845303e9ee8c110af215c46074bef97de15e45fd548b85ba1a32a44c40d0b895206a409468a90f15142a4854d1339521651382131529520e2b9857716d5427605a909ca8e718f43385465a8e65192a40c5470a96301aa3fcc390a9e2ffaa3ecc390aa626d2a3dc2db2879500616d9400a8f30b6c13e47cf8c7a1f3aa3bc2f90c720c6a58ac573162951d633d9376a8e715dc2b98c42a8db51b45ea54718c6e2c92a32d465186d51be16c83c8a043408457d8b1f0a862c42810d46f2042153c579546f95ee1524586546d8a9e2ef2a35c5770ae62f72a34c9bf1342150c4d947e980c61fa2012c09f004a51627efcfd51d5e16947ef5467a8a20deaa32c5711861518e31a86390c6e2ddaa30c54f12b9517e2aa8af6a8b7516ca1153bfa77e12b2a2ec4e10c35516e2bc8571160151661be837f01425142a2bc09f01420dfaa2ac0d92601514e2d28f62a8a30c1c1848038a89f138c7f5544d8af215c45ab544b85ba0f22a1ad4351559512609c908903dd511e20884faa88b17cc3315443a76e19c2a20c7ad263b137c98e543f84260c32a1ed2d90779422e098908aa877182430d4c2da3da0e749db4c11985a15d4608527b826249eaa1ccb6b0aea2d62a1bd025044150d62ba8a9ca867084c9d45431860e18c2a17c41b0a4146662809198a85b106c9125193a3261952a15c3910d1950a60a18526a84f509c2ba85711845509e6218579183950965b78be1073a312aa11cb030aea2c52a0ec62b2839508605a841d0959507ea0f8bcb0aea2f72a0fc5710af22f22a0ec2390be1506e1809292a83304c4826541786020ed41bd541582624a6aa09c503281f018402e8524a81b30bc2ba8c12a81730cc2ba8c16a8130c043228630a80f2d842b88b62a80b2a8c2b88aa4a803084c13e468d8d1a19429ffc30107054ff61ce91e2a7df15cc2bd8b00a7db04d498453e98ae615ec60f53e18ae615dc58a53dd8ae615ec2bb8c18a7b715cc2bb8c44a207008488153d58c8a0d3c1a153d38c920d1a9e5c50926a14f162b28630a77f029414247178e2e3fb29dec647086e14da9ddc6370ca14ea617c830c9cbf0e2472f539f870a240a9cec38506020eac1be539780c622029c7c2cf05314dee1c883c8a6eb0844186536b9f5a3ea42208fa48e2f0be438b53678c8e18c29b0c3c70cda2342999c6410be14c268c98652a5ff028c28385210a460fcc09f8038a5e703a41e05273883a49ca976c38b120543b61c990eca5d3018c47548e580c62392973c06311694b061ce90eca5670b0c0ed83bea49704340465247832e4982921c03500460522920c0331fe948f62b88bd4a44713b40765219826a0c3a90bc6750cd148362858038a3e3057c29f51ed8c7a0e7433851e78c8e17c28ecc5491805414682891e8a0930e641de904923d1475e10285c0a39f469485cd0b90f7d47062099340a35f052c29f51a98be616fa8d2c63b27794666321853687c30d4c1f05119a2320f3a8c9d4030f4d45ae01c830922c31434318515da5ce336a8adc2e9054144d6930905121ed1ee63dc8652a25717dc2f5510d88261712884c061095943b68848feca1a7107c861c21f0b8942e63d483bca0cf18f41ce9066a1631824974509d883e12b2845c2110625420e03390b890af018c42b50738c8618c2833c2290f9d379e88a86709bc736a46f185a51bcd40862a1854515f51d6607c87589ffb18f48394fd381e6491a7e7c1e124793ef60e591ce8d5303d43544f9181fa430a26ec4bf09b93e2e07f915a8f0b03cc3c24d418c7635027aec0fd27393d6604a937a9e6303e48b54f2f896a4bb23d1c1d50f451eee07e87ba9927027464940ab808e02aa78dc1d126e93c5e26092f29e2b03dc8f34f0f821e4b8a76fc0f7242d095e15782569db712f423f4ec789721eca2c4c1d70b111eae15887aa8f4300f43d0483383ba20ca646c0451919) (ReplayFast.packedGroup 6 0x2872947c213226944fea60913f13e932ae9478cab274e3adaa9cc213049d54de2a78b88a947084c87b4c39a94630e2a9ac347025218c2a99c1e30a7d54c606b80d5077d54be192853caa5b192c8b0552b9522151454655298c0644bc2e055258606549245ac07101c622d2a93c5671fe9469e02d91a6aa3b2a5455a854315514a3ea8e928e805700ac3005525860a00e2a60c39d0746280aa40c063101d51a6164823e97f751a44cc855317f551a62a6854513391f2603487c896872e1c1d18b42986f5204a3494c1186d548e0d3856caa430e64339911506d1547e2bb8579182d547612682471969546e66e8f452a33092c77e551791fa24942a28916aa2b4d2ca88c64b0a1a0c1431854d98a0e00e409f8522a98f15fc85c547fa9b2531ca3f550f82be4a0429f850b087944a6677859703c244a20f2c15d03c941c63259070a8db2e9c87b8b129bcf0e646f3836897cb51b45e18bd90a862f92a36d46d0a9215145df54d9981a30fc2a18c50a98f15242a28c08a93b3de47a183c71d2151c61cc8364a65b0e4c4c4528f9dc64e9c661522986164682828c0fd1bdf01ac6f74f1d80be052267ccb7f07462cea59ac39d07322cd2090c121024618c2576c50b07f918a61a883428b9743dc1cc905086234cb41de411ba9b247b2015c11b0b82087410885bf00c2180c1f9802b09a2028c30383d9071e0c4431486690cf63c7430b91cd15da038c16480390226069c2b4857f0c8618c417b83050b960c3438d87150d1e3fc467c85a70c3533e667c866f234a527267ccb7517662f9c6278a4b072633e278ec641274218c49ca803895db00ac1c78603023616fc2e08061043a0c44334867b07e618a424384d10146185c0718039034e15a42bf86430c620484182929b29322bb267cc2291e112bb659089ed15962ba44f7c2e12771172e7d98e691e3a48a479b431187e61344051838f091e4dfc9a682bf05e6034c01c8911023e06f208dc5cb00560e3c2de811b2352465a08dc60309a2185c10f821d0056180c26880a3071e038c07382bf0236123433480390cf614442fc865718e218c4093853c82370e3c14e934d0c060f642478597006a0fec08d8603269a404c9a84297873242c208dc21d061618c4321867b052d00ae30184d101460f642e5821d043e27bc08d802b0b7e0fcc24783110c9218549d0928e862316fc1f984d1091e18a4188402b8c0613442e583d913de046c10f821d0c0e16f467c86172682175c01548b580de03841df834080570e3c90b80a30056239445a848d251d22d64728649014651c4247402b814600ac246928f00c623ac45a8aed11354a3e1c78039251e069c05781bc80571924051848f005651c61fd8f1f26c703b40579362a8070b84407528f81da068c2c6803923fb14442b44f1f8b22059c2a04cf98c0613441c785cb0b7a0f644f7811b043e087407180e71e3e33e2864d4030f2d33e6247803520260fec7fa85210c9633e429e4f1f8146123401c8e3f834e14449474e2d8ca20ef4a384cf982be531a576c3990e4527be05b934d090e0afc17980d526c5172e1c7829f053202bc8bd411b87b20e3c90b860309a209c410e821f023616fc1f9848f0c52172a36bc39323c518a626880a30c56144401c80e32742185a2e5c5cb0c8e18a208dc4d10146046c24686d70c56144401c807100e6038c03186170bea2394475888111360e8c7fb46d7891a172c2ea86298c624e5418545cb89a20c46051861701c600e40d3928e823716f41ab8211077613443039013091e00d41fd830b0c6218cc2ea8ddd0c2e40542fd80e7087e14847fa89ef1e763cf478f8ee31e72395457681ff04ae1b5c38082fd022e046c865831119f21c542e5862895db3c7c7718f391caa0d8c56d89e1157f08a455f49ef95da13640dd813113de0c4c38e87b10ca230c24f7c9ef1c5a1942576c5b50afe545c61843d9871e099430083d915da06a471f837f0596078c9004aed95da0f6413286010c061344a88848f07f60fcca879013071e19a4a8a867b0c5a46a430b80e721912bb6a8891fd04ca180c30084d1091e0fcc1fd838f242e148461849ef95da0b844f7551187b2099430180a30c020e3c05b90d3269a121414f82bf043a0bcc0698039034a06f28fec3d904ca180430184d10c0e123c1f983fb23fa544415f82f30a4233042bf9517a1724fa28ecd1d918655446132860107b2180c268848f07f60fcc2df950f071e47f42e2864d06ae00d4015901301460a7405785212a2154561c7903506f606848c055118c0e54441bd837f0c5a06840d880ed0c2a518c32887a51fe2545485f85b50afe4fec9f45515832a5422a89c6fd0db554468fc91cd0b6a17d427b550f84ca0e3c18092af239a0dea8fec64d07b219ec93643d984ca180430184d10146543c1ec862d232254448fe919104ca180c30084d12a1e0f64316862f071e028c809848f00560eb41bf88330a6d47f68c882650c061804268950f07b218b4051838f016e434c9a68485053e514480a93a10bea16f427d84ac875b0eb48fe5511aa1e0e3c0d48e3f06fe4f1c8fc43d981460e3c81a837b034206a41d680ed0056123c9bb83d92699543e1c780af05d20a72a05c9bb0a96300a9f4d3e9281554364b0855515e5542ea8585490a9a2522a85ca8d0aaa252aa84c53d242614da41bc063106d))) (q (ReplayFast.packedGroup 6 0x12cc9c948f981420b0407648f589720fbc21448d5822e07140ce48c588a2125c90a48bb8b46072c79846bb807e1aea457c1d502ad22ae1f58443114b1464201489182f205cc6cb4885914a1ce243acef906323de242dc0fb00fd0e561ca83c890331a6c03e480b98ee1ef23f2c2b307490c7632187f3063a202c2a9854510b6206445d90570fc920663f9831d1016154c2a2864b259615fc40c887510f30e7476287c30e7e16a41e54875910a415c3ee4819aa2e415c3fe480b863a216c31687f301ca0384037806d0f5e21c440585a303d61fe40c68925259604c42cb864b29da22444558ec520a643e2405c85b0f5e18b407280e1124a4b2c2bf85970c9653b444888ab1d8a4ed4aa1431d90b60c743d793c301c603843258891124a0f041ce83571ef11ebe32188ca863b202c31986530f4a3fc442d8647063a23248d288ce863b192c07180e110b61ebc1e086470c66194c3d28ff10c5a0394039806f063a206444a853f0732165ca76887890330394070807300de3b141c988af0a7e53b42cb431d8ca61ec439f87a50e3e018c0b5806d0f72225448f887505f251dc18e8ce3266a08a408a83cb1032476a3d7c64b0fe6231442d88d50c9a01c41ac93ab0c8e3a440f588c90f5e3be246ac8c510b61f943dc839d0c961f72462c64d10b6192c1ac88c51b321ff2462c01b004e052409886330fe6216c32987a720d218b4070887511aa54fc46248f387120df246ec4c103f6439246ac5711211231687c88ae914b1c9c39b489f85fe0c6a3d7c5cd0f5d216e315885b0a42018c44f87f3083615e446a489f81ca03849658597082a49da42dc7f310b6039407092cb0b2e191c3f988a5118a4f64965857f113e1fb43fe85450c121eba44fd2cb0afe18b4037806d031a04c41c6857711fa376c87f839129de227a462c7f3114a4b2c2bf86470c66154c32987a51fe215dc47a91a511f9229632187f30aee23e242dc57710b5222696b8650903303ec07c83cc8fe71fcc40c484585fe0e4c18d47f3918a018c46e87f30bea23ca3f9d3c3122623143f986070c5a1924444891726621c8ca3d88a507222114487c38724c923ce9d088c58fe60394071861690d305ac1ad47f39d422314ae4890f122e18dc32887a51fe21e9c834806311ba01c4037860921620e44a3d8cd1074622241a0834d10d21fcc87c90f7026a084447984150b893346422926911492316ae488c505c2034c07182f3121e3bac77682272786244c2fd8637087e19443d687a50d1e3fc47b78cd1122d38561a5862f0a793346039806f00da469430490b11ec23854668861f03a612fc0bb90509ddb243c46282e101a6038c17980711dda182448b4f6f85c201cc7ad85cd0c393bae03980711ede3d7c2e68eeaab9301cc03891e6ab8f1794a3443e18cee0f827c5c0451f153d762598f5c9adb05b46b64c93816e12aa3e8c1e3192503d61c387d0815703d405555c58cea16da787c4611e1d46d607991b4a9af191433a94d6a34705c48d153f780d24fda85ac0672169218603388609c33190470c428d851a0b142ff50e58b9a439410d55c3889e010c03e55c18dde1a6c03d800704614b4e0b98f5d089240ac0a88015000a4b4aadfc097212556f617482e701d956ee81e8f1cab73017c21154cda99a550a8adc0af22b556de02a808eab6b180474585f0ab67553c17755b18732510aad7c09d014612aaad6c849244e1292ad5c1650a7a2ee429d552daa4a54b2ad4c15f250218bc83155a78c5618b409740258712027c05080db01ba4804012558da8a200e409d81a50a1a5632abec10501712f26abe8bc90af62f4aab2c0d52ac956960bc816d1909568e325853cab431b4c34b559f8bc618c2acec38d0381566e1cc896c97e7159c2b6859303ba03b25f7cbef0aee15ec5f955998c9217baacbc21d0b8156560e081bd023e4b1aac9c3051fe92de65bc8becab233bbc1248cd2ab1f00e40d29458ab1b056c097558b860241c2ac4d3d10d19561e3259370a85750ac9ee55858af2279aac1c57f0b6d56062c585b6aaff162c93753efa7de2c2c2ba8afeaafb15ccabdc575178d55e60a1929a9f63084c7d855778af6279aabac273079155ce20785050a4955c6ab88ba90aea2e62ab8c5710af22e5a939c50124e555be12a91e8a2c3191c8b0556d813e02841c0556b87323ec2ab4d4951631559e33381c0aa3f0e64a375241a48209ba612d51f184955967fa81bc9b53028c6d455638b2e20ccab0c1e306f9557e1ce839914bd5576503857b14112a0e53f85771505556e2bc8bc6aab30d0c9ee835eaaaf15fc9245555aa4a554a8fec1a723f9554e2849290aaa31cc42b5554f85720afc300554d857209baa94c5c12a5254c603085bea8a7514c74252c5aa624b1278ac0491e29530e10394c2aa9707640928168aa6f076c7fa525b8066496a6d4c3f3007136766ce8b8d0a922e826cec5452a6d32466488da918f605cc6ce4dfba1be00343af4c9182de32440bc8dfa82df05b40b78ca487f70fec247554999b63d0c1258ef8aa8f4f1c9655545836206525dcc4d3087922a631e88a896f32ee41c98b78aa870e641e54fb1a8de4a9487b4f67891a17fa756cead1f620f1c7b35541834615a2a9fc38903524a4c4374b438c9254943184b35966a2d0aa9ec399165154ee08a81c721214e9e5008a110726) (q (ReplayFast.packedGroup 6 0x5a9eae496a5864e345ab51c45f2cad0f6e04c83daad430c54954cd132552342ab4fc0990136344c68f84c5257d5a7685f8d26ad37091c1258d271a1e315430c90bf1a415a662e684c12196438c215801704355a5e08182b504965a562248e80ad1b071cb4656939a125a462988d24ad1f343408881c923f23462b46c5311a11455668492d122a95a2e0e181c7038a342468581250ac63fd4b44c38903815a1e62d8d16ad0b09346875683878e3462b40d0cb085d59fe68b967d830e59e662a960d8896348a62dcc5b1a19493e30c8d2898b7070c0e281cb0392342c6928d190a5614cc62d960d1a21316e2988c5b1a263474aa5818718aa348c225816b0a5614cc9278d2905960f0c1ba8630a49f59e478b8009249d59e626085cd03fe026415a806f00d24394215824b04921d5486587571a2a343c842869f0f560c54b3d90cf2cf205ac928807d1a1a346c01d81c5039607246858d251a32027c09285330a560f5481292b9234200e2b3dc0f91a1959e6aa596779a1607146864eb99a4e59d42328eb91a3959d60859673a90e024275cd2451a36042c04c82b500d2173426083eb1a1a345c75c81871a32024421f846d085658d4690555f8046407aa43c1871a2d4cb62e683eb098210c210bc1fd04e6085c8908fbba5161cda76bc293234d3a462ea86309cf711746384ced871e02bc0e04c37a8de4a94a1f4bfb97f633b42248fba97f711042228cfc935f30dc5fd94870aaa153c4d74bb78a9e3b5a5bbca3d073228225a0cb41176e0e4c5bb4b3396820e741cc8b3294df37f45308a6f07462a226fed55f14da0e4c53d4df98a5214bc105499799364cb44cb4df39bf216846fe4c9b9cf625da5bcce91193605dc6f94b35966a2de2b38cb3f07462e0a8edcabd156e15145554d9582ee05f40bf8d94a1bb03e486e5149a292476ab37c5350c614d660b393589bc359bc6f084971a4159be24d84931a3d59b61b1825cacd7008c21e56438132590ab34c1c702a9599e3b4876108f559969839303053d598e84888612cc30054214559b9d963bf41248cdc9cf7566c4b74ca79cf6329ab2fc399073a2cc2b2ec5972aa203b2a9ec39d2a79596e5b48ba707262f6ab2cc10b2caf0154046565582160242b29c50126cd594622d85beac9f1cfc88d564d8146028404f83830c5e15b2b25c2dd0e4956be20d95aeac931054912555181be036c051809f2aa1591e333930eac8b02740508667053d590e15790b4aadb0e14ab656418146028430254cd85f65332b1fd0cb11e958f6180956cac7718b42f756398b9210c2b1bd0cb085558d63ab95f6a06b166c2d384fc835b00d4132830924d2180c81a84d1035a123a861c421218558ce10e9296879b168c1e6488587322214aa1563185961802b17c4d1239958b608a8152840307ec100830cac5712cc21750d58c724352aebd5d700f958a63a68772ac4f06a49ce5177a2ee23d2b12c49f0212131427b5623854e08c2b10c6a31919587e2cc84f88e871d343a1525981ee23d424a9258ac3b074c6b1561b81fa570ab0cc5910b6d585e61a8553136126f62a2854d1379585608381c09157012c45556138c920d2aa65c63f2995583e8809538a71f0e4c7f483c904aa4e3ab06c2c726f13b5eb0685492c1d09861309034995f32bc2258ed6ac23137c310560f8a4226baa96d52d007158362a48501135d39d62438e74a62f0e8c31c889f262e0ef2ab0c1dd2ac1582e28483fa913f08a444f560985c2274ab03c5a503e5581603280fb054a4612b01c037005e00a4010838928cd0b96aee824d05c9580628095ff8c9657f60af853ca89304540e39448a7130fb423d9389080955f6027957ca503140494055fb8fee017c290436587460bfc1b253c5a78a0e02afcc6390ca12fae304863b09f92e16159823296832fac5c283a316813a062608e80a7cf010c1f6849727ce03c403f55f78392040435b55f58c7e08a442247259fd20e4c39255f39d963d141238efcabe3008c046488991121882aeec0412bb93846020807c9b4336840bf81731c393216642817f02e63842642cc8502ea3332af7c24b2b8157b6121823f065e082aaf5c119033957a630a82690c01579e97e826eabcb133c2b1937cabc7133c9be55e1889637a2388c2090bb208fa172c71105c9577e18c8154abbb093403d55db8dc207d2aebd5d70d355766159875eabaf1d142ac55d5807a01f2ad2c0d501d213da1b3c2ff06cd224644895a518d934de04c80971a6d48a601b8035245145be0e3916eaba7071cae8916fa2de053aae8c16d1a2d573e80585ba8e971d2c35555cd871e485a8f0c10123c1572e2f985c0ab930824160823ca17b047485e8168aa7f382402980d72141545e085910aa9db01440a4547b8022005c86053b7a1620b849db5477857e454480a51f7888e47da9ecc2c904854eae09a93b0a66b057c0c952d7887617ba932c4cf091d4856317862d0a7545268a4894f0a8a252a8edcaa9156a151c4a951498aa6153455250778b060674369877ea0a7141c29050518c0e41da823c3b307bd159e24685669edf143429e4f61869a0f7a776c0611b51207e24f881e9dd719d432e4ea18b9a3e326c0c2a71b01366631e904720bd00661f6804d0031365e032914899a3082c1204c778bbe487a48bc03f022e03e40ce95a100f9244e25f939291fb) (ReplayFast.packedGroup 6 0x1774b659707adae349ab65c0e70486483c68e80e7047a008406a85dd011a572468980990486070c69484c105621f5c21f8d0d08da34840809662a4a349442e48d0d1a4e17642ef8d291a3a062cb53c1751a45062e26080d52036346c18a8d0d01ce5a9c690846d0122062c68c970701fe345c68a834d24415a9e26083eb02021104b83842b1a321d4c0ed81e320564adc4578d24a4a30354073823f0486008401b8315214202340b5902d1a4d420e2608d28a05b343480d96d708da348c68d8d1d1a4259a481688fc8bbb039c62a85dd25f6090c68796cb1a12345c19390828bbb349c62a80650386035407385c90bb2177c2ee8d291a3a1304b538d0903be076468c8d0b1a1a0adc04b80f924a21abc68d90d12e2e08f4ae481f91a26095c13882db05de3452b8bc0e101b608e4b65833702c24ac468756a79a4e176469485df1a3a130462a96a718aa0354073823d0406343c1268d1505e6315468b824d1a2a0f54841d0831a195a9e68e8d290b92070c18a81550d9a1d5c217843100ee004400a90b5056e0ac4b538d18ae2b039cb85d20f047d54ce0ef9532a2ff31540e182031a1e0104b8a970b1a32077c0ed8d0d1a124adc07c917eae1734341048d1318aa080cb8a8d0f008203e403d869d0e2633c4b8557159a1e0934b85cd272e163452b89c6cd0eae10bab88cd231a1a05d468481d903715c3e48985872e1b1ddc3a957019a4605fc68647b7862a572468982b10132039c11e82031a1e00841218607038603543db808d2d7610fc68e84c12cc60404690846d0fad1ede62a87b71a4e13042ef8d1ca107349c62a80f91a32070c073806521060c5470495c90486343c68985df0bb2347469484c12d9a1a64b068e10a107349c62a80f91a32039cb808d0f049a3454b858d29056e5c1c68e85df047e4c1c6898df9013234942619082ae17035407385d924120bcc983970987160a7ab83c1c3056e1304b82c86121060264b81c0111a2610c42e49306ae03349c62a80f901ce4e0c97d8d1d0b92176469484c124a25bfe2de8d1aa283450468556fdab92026468956fb850e0bbab7cc31504795b761588d29054a345490796dcad4f5a9c68956f785520adc68a8d29021e132c8af56f58b92452ab79d5c91a255bc60e996cca317042c8c556ef85764c0c12196cb1a1d5bb625896eb87da11eab74c4b30ed6432c9c9418b858e043468681c72016023468d802107d608fc2e4818b02a957c61f7842aa013118caf89008adcf0b2c63884d5006203b2b72c1d300ce0c648a190cf2166438c0098234a28700340079142adc30a6c139824d13a10ce668483391a315b7e0fe82ad049208c2b48c10f1a4212cc25a96911a395b760858c551a1a043c69080ef01ae5b7468896e12dbe08fab71d08d22755b86077810b18aa043c6908d0d2dba344406b96e31a3a5b8411f56e39a1a042c62a810f1a4203bc96956e181de042c62a810f1a42343401b8173038e019406c843d087e348c70885ad0d2a1a6c34c90af0dc25b340aa8c791a320c541e29502adbf12cc25a8d1d1bf23492b6ec09902e6071c15682491afe1edca088315096a12dc68b8d191a4a34a41ea8ebeadb705ac0b991ab82d23422890c2a504e60b948d59120aabf072c686520f8bb2349a872cd2120971184693468786ee158403981e309a64afc07782c30d0e345408592e118aa343c0b9904b1a2235fc18a920f1a2d412eae493070c920ccc318468786ee15840f186871a3e158c297904b1fe91a1e691806702ea1ab210bc2b5021a4394b6d8d1d098e085cb6e85c92012557c693421780da1bac37790d10d0e40ac0aa90df0632001408c92b71a32027c8c381db257e343c0768d13057a085c68a56dda722461c68756dba1ca0ad42e684c12db64bd499684311a3e346c1f4849d18df015463756db8ea61d54815908521be46c60098230a1cb10fc23184691a3a346c1f584c1265a43943a9801323615b6668481c72bbe11b469355dfa016346c086808d230e37ec6878d1d048e4cb468b8d150ea648b481595df1a3137ee0298d0f048e3454b3a8d091a2e042c0488d0d038e05ac69381fb00d2015468d802318e234a415a8dfb1a4248b49138d190b920c6464782349bf734240e3809102d6348c0809017089a16b425b8d1f099a212432395bf1a1637ec272849126da582c29d4dfb8ed61d9c3638dfaa02f12c404d810108ca406c048808d1a364b6c0118c711a525b5c6888069056a345c0c38d231a1216b422681c7202d5b5e23285df255610f2b6ac01d0146034468f8d27011a11b469084652c7e3472b69c06d021603b2b68c315064e0ce468495d121495b3e0e482a90ebd5b3604c82af219d45a615382ad1a2a45a468956cb8492345c1968d10a563468495856c983a65b1e68b832d1a1158feb57810107de01ac258809b2d8e3454388963f0ec6433c0e181c7038a342468584b108fe156cb4481aea11f423c0fa56c7a48a4b6c08084b11a4647dcb1f876a8e230a8c15282a70556344c68887111a515b1630c8d14ad8709cc68956c187aa345ab5fc4b71a515aeeb5d80212d7a0232b5dc0d92d765af62328d26ad7700dc21e96b98bbe349ab5bc6191a415ad62368090ad6701b48af91651a223ae468956b181fa01fab57c4471a455ab61968d16ad5713042175103a2060232b54ce091a1d))))) (q (q (q (ReplayFast.packedGroup 6 0x129c6f084b11a4616b422684e511a61d9cb46875e87f32ee41fc8b85ad723442343c15d05460aac5c243f989a614c4684852917721724686806d02ba2fc469083f90316349c2eb90291a520ad4adf96e50d0e342c68c8dfb013e0dd40468b4320f52e16b698d148d0f2ee42e485311a12071c5c28d1903160f6cadf8d130d0e342a1fccbf11a4212dc1fc4b858632323c5c24bf18a62085c1fccd2918e2349a1d3d08519d1085e6868d09038e5b6410b415d87f231540ae843f074e348406a8d232cae113468d43f982ba0e9c69081c388a6348a0b0d5c31a35057669181611a220e9c690815d096a34940f18d1903c2342418c8d0d03ba4adc0c585ad02ea424c8b7415d874e34840c58d0d02ba34640ef81db03c6342495b8d252d4e3ef4691415d874e34840c5815d07f234340b08d1100d2070c15991850dc22fc468481e11a4a1694849971103e9424e06a80e7078a0f1c1798d1497e3058468883a71a42062c15996e487f30e9c690818b02c2344404b80c51a1607640ed8d092dca34620cdc76f09c9062e0808d0c82bb17240cd8d1d03163154b5e8d0d033634741d38d2102c2344407480d5087a212401183f107f2347c253808b01364b6c0b5815d1a124fdc68c81db03c6342c2b78d250aba2fc20c5d09302c23444159822d044e3464977966d0315424e2e4819b1a3a03a484990ad9a36487c6935093ae020e9c69081611a2201a40e180432b86450434a8229215e1d7c04b800d1a16053c0ec8d088f6f010c68d419b8f6e066a6eac44123e9066e1d38d210336342468681e11a4a169469185b52e22111c0ae899c8f6f0e9c69084b3033634240ec8d0b012e070c0b08d1100d2343408081df1a320acc86790cb01d2039c21f842f1e2e172430b8d288337348c68683a71a42111c25981010b5a05d40cd83e18d9a1dbc3bc84e50af615621d3c3a71a4d066e0ba81611a2259a40cd87b6874f0e9c62a8d0d02c234446a48d15054e03fc1f04d4988da03a406a80e71a910f861d38c5508da03541f085dd82d602421f0c3a718aa11b40b08d111baa34946439093012e003468581d903b6342468c85dd06320f826eacdd503c234226eac1dd1a16078c68c81611a220c6486d83e18d920f82643c4bf215a34721f0cd1902c234441d38c55217e343c0fd846d01aa039c6438235048e172468b80911a2a375491083e10bf5424e1d38c5508da05846888069038646148159147212634228a3c0d52ce544f60c38090a12734340b08d110bba4adc0ed93f71a3117760e190de874f0e9c68c81df03b6343468492b70bba352e81581508bbb349c1d38d1903c6349497781df1a12076c95b8d0d01f217746a58d1d215a342c04b81611a2201a40e1869b227a343c8499184a15b130c25d8d292e0e347a849c1611a22039c15682a72d8d352e1d38d1903b6342c04b8d0d01f2078c69281df1a124adc97781611a22070c07384bf1aa21f24849902b1a2a0ab434d8d13227a5aec68745dd887e119c68d80431a9635421d3cd2702c234440e180e705660e9c68481d903c2342c6928d0d012e03e4b8085dd1a2a451cb8a86db21595c560b08d1100d2070c978875f1a3e130c25f8d291a3a1184b83c3f718e1451e1e292208bbb5c041d38d091a1a03e40f08d2502c234440e1824b078e1774856c1f50b46348a2eec3a71a12343407c81d91a16025c0f08d2502c23444159806903861b7436d90d10ebe451c2ee8d28874f5c040b08d110632070c0aa81611a220c6415981c301d2039c365902b0dda4214b8382490496343c68a923b24420a1c1e28d0d1a260e9c07c809903fe33a485685c9202a34a2b83c1611a220c640e180e72822321c84080fb1a1e5b1e6898d152d770a1c91d566da11a0202977c1df25a14506b8081611a2201a40e190ab012e342c0ec81db2281494624e84f6a28f030406681611a22070c2618d2503c2078c8a0d1551a311ede18c8d188bbb030406681611a22070c25d8d1f22aa076468585fd1a2607fcb36425781fe34320cdc1c303be076cb638d088317077c0ed8d0d228234220b0c18b02c23154b56925082c35c040b0818b1a1a03e40ec8d0b03be34642ee80d501ce01ec34a869d0dfa1c4c0cd823d2b9207e41018d131a1e33c412b91471a29066eb56818a82c3062c07380e101b601040218d0f1a36080c11f823d0c920cdc0b092b083171774684819b1a52062c62a92ef2e021edc686418bad96062c693502dad4a34620c5d251062a066c6948d0901aa039cb5d8d1d0316172411f8021006e40b404656bb81ce5aec2ef823ea5df34242ee81c301ce3154b808d0d01f2348c977902b0d36020403d844b0082349c68e93831a1d066e0cd9714ad9734248bfd6a71a19066e06a802122fe066c850517f9a1a3154684817322fd5b1e95b90de833749440c78323065e066c91a97068337063c0b58d0924a20c5468696690d8a1b4c29f8d1d24a20cbc19381dd256e066c10493072e2a1724694818b0bd1066e0ee8d0b1a32066c6895251a4a207740dc525181ce08f406a802121425aec0ae853e8bbb035407392511a125b2c2ee96c7047a0084a43d48721415b1e92896c6ad97494468480d501ce05acb808c5521420084b56823ca4a35b2c9288c552e021772b65c0d501ce08f401096cb02d64284b8bd70118a95b2e073823d006e) (ReplayFast.packedGroup 6 0x17b469481cf005a009c0ae856f01da03bc19e8d11024a342c04b82e90b9a130468681c524be4e920e7c02d004e05742b780ed039e346419e8d110bda34a4b4d8d151a2e0ca41ea95028bdb15bc6938129024e3a4430b45898652345a2b7c589039e346419e8d11024a04a40c58f1b1a4234a426484c50ade40b42f69039acf631522f6cd0b031634842628d1f099234942ae84c71a52343407f8d1520721bbc2f650399a22062c69084c71a3a1734520502dad3634543d9d22d1a2d16260e78d190b12345c1948c5a8b1312bc06c81cf1a320cf46888069024a342c04b82e90d6a433c35b908521961d942c48d290f6613342628d1d1a421734816801704365a6c68a96c105e540b625796af08551ece0928d0b012e0ba4257833d1a2201a435b87650bfe162625784d509ae134468e8d250f66347a0e7c33d1a2201a40928d0b012e0ba40e785891e3640b425784d509ae134435b8d1d1a4a347c3b287b38aba1eca816c5890252049c8168e911a4d40b630b85889e5f17f46894f1b804e00b40ae80ef031603b42658d208b130494685833d1a22009c016815d1a523c6c077818b01da348426384c9098a34746928d1f0aba4bd4b8685889e3734a40928d0b039e0cf46888069012e0ba46d786d9230a433c3bb90cb02b63c6c68e932d1e2e346c21f95b72cf13c6e0928d0b039e00d4013802d02ba14c46928d230cda1624797855b0aba348468f92272446404a6d7c6470252049c31846d9824e049426184c11a4a40e468e433dad5a0cf22f3c5e70c610cf6019823c85d30ba41518033047a0ba419e8d29056e40b219ec2e9054600ccb8542e99a220ab468982b31a320ba41bb8035005a009c00f945100660cf4692850d22d614cc097433d9a220ab468982b51a5217f468f82b31a320ba41bb8d0b06c2009c68691691a42033406481130b4a157478d8daf0db10ba668882a71a2a057401682a3067a0acc68c802701da0ab4689803320860ba4a8883b8867b009c68891691a420a9c68a82b31a320ad469480bf0546044c0ae84d71a4a5b641e183bf062a0c1468683c507aa1694a9a833d2ba63422b6cc2b51a52134468f84d51a3a0fbc26b8d25055a344c1598d19019a044c1b083771a16157478d86d90eca11fa8b4c2b51a5205742659168ad8f075c62d83291a315aee4248c550b4212d40c58d2708ba346cae1955f0d2a1a7c3be876f0b061ed42ad849120255a3e03285a1096a062c3af87670f6a44cc24890130ab6033ab46c2090c015a0e25b84d91a3e378489983ed2ccd5076181941d255d59d625b84c1097a348468e8d1f01461e42b36c1d30d32019c0c596cd1a261a54006875f056634449079306accb074c0b9878d2dc658de0c581c3838601f23c6c1d300ce062c0018009000a01040a78d0f0d9a1b1c98187570b921e3468e85e51a52577e25b82b7219d56fe0348d1301321a543af95179a320724686485b8496216a26ec5a50396347425984dd1a461824b8744dd8b4a072c2bf8d1d07d612cc21f818b02ba10ac3a987771a4e348cb8785830c1a19b42ad90cd09ba346404c8d0b1a2614fc1bb81aea7ef346c68e83eb096601ac051843f0316057426793f71a523434a8b806d02165b4c8af9165057a34446898d190b9a0724b1b96ccaa2f136423853f7899e13640ae82bf2da611c2917c77b0eae346c91788fd1a3948be21f85ad031648bc69284b503964bbe2728491218e404a917cd27249e10fc2d6818b09b2135403982cf08ca175c90f8c550222346c0bf95c30d361a7c370876f2266028cb4791f92d0607d2899c18b09b2347c6f084b109c9440e26a815d057e5b4c00e87931a4d1ab604d84b503163434036815d02ea4fdc68c86ad1a2a042cb738d268d5b05d403481cb054e1ab2863c55b0b05400e165810b2265234e68881fb1a3a086c37990e30eae130415a85cd02d601a49968431085e346c008805511a6349414d96af1a41234e68681cb219e03bc04646ef9a1a11b4087809102d60a6c69281cb02ba01b4b6a90f11a52130c04692451a3642fc68785c9220634440fd82b511a634743c890031bf60af42cc82311a321bbc336922e91a734340b5829b1a4a072c863967511a5431e863821aa207043c23680912a2e440c1a68d16a1e30afc8785263848e5a74687514787d6130422185c908561d5c34f80432283343486dc0f902fe01f2863d0c726591ac6aaf84490316130403582b1013246143af86b720561a543ab90db0d62173468893031c0a343c18a804100fe5bbc6849661115d1ac604c82b1098201ac0c586b0a1b701ac0c586b70eae5bd2866c18b00d649146868d1b039611048665093856209625f8c5c917e2344415d82f305de41ee1c5966497e317242e692631a5123769838d108537348c693810d09920fe468e8d0d00da057485f8d0f053634548b292451a265b5468d80ed22be47ec1f58443057e344468c8d290392237475c88d3abbe342214dd00b217e043426483f91a3a01b40ae8d1b07d6110c5f88d1f014603b468b87111a1a03fc1678d0f227a34240e38c8f098234a416482c51a22344c14d824711a5323e430842897e30fe468e8d1b08861c4468680ff021a026c25c8d17227a34240e3966291a709cc4e843f987f2008c693901f094f008c3c98d150e22343407f83f71a3e026c1f88d1b1a42)) (q (ReplayFast.packedGroup 6 0xb1c0cf8d0903aa058468e8c6b1a1604b409582e9022600cc45786cd0eae1e8c859801108621724122833b0c611e8e01987a28d930cf468880330d92376412b8d1505761e8e3d185c9047d376668c8dd902c23474089819f1a121b2445786cd0eae1b1c19e8d1103aa31ac685812b00ce0ba401990b32d9a004468984310582172483182449bb3058468e8113033e342436488af0d9a1d5c363833d1a22075403382e91bb242ccb6697029bb331ac685812d04ae345415d95ed0b921e8a364c33d1a220c540cf81610afe31ac685812d00663764120433d833e34243648319067a3462364d0ad1a2a058468e8f1b1a521734364819f1a12075417481130f46450c859433da15a34540b08d1d1e3634a42e686c902ba0c5419e8d168d93067c684811305720af46898d1906321b244574f1ba07234348568d15057e3c6c0cf8d0903aa0ba40899091216605ccae8831918aa400c68c50ad833e34240ea82e90226095c68690ad1a5240e4872d6a7212142b612b819f1a1207540b08d1d05d21734b4d8eb8a073026404d8d13205b17f468f4eb9a4be51ec2184c6b833e065cad381611edd1e8e0b08d1d033e34240898027005a0574077818b01da348426484c51a4a1e8c68f4b85ad4a08f22edc3ef086105860cf8d090f6e3ae40b08d10867b0f541e0416185d22e1419e85c918d631540cf8d0902c20c6468c902d1a4e0cf42ed8161062a00d400f8027005a00cc0ae916b078540b615e82c31a2a344c12b824b07b53ae6b5c833c98d70cf421b8c6b033e00d400f83f9011a0364817850d0a752e160cf8d091d7234648bf8b849d730cf40b08315033e342418c8d110bca31deae48600970b2e1462a84af004e00b40ae8c7701da4afcb184c77ad7a04341fc8d21096a3492635c19f2d952e160cf8c6b25a22e12635c33d02c2067c6848d270bbe175c6888d290632092c25b8d191a2a1ecc6904b858182032c19e85c9033e3424174811321be40acae08b849033346495f8d128adf067c6848027005a057440c433d806a0cf421e856f21c920668fd810f1a32457c18c8d108adf067c68487b70add1b6630c91ef1a5115be01a819f0db23154968818b1a12044c86f856f205612dc34d8d292b86346c73d8d268db300d419e90ac8adf00d419e843d087e067c68482e9022615bc86f90912056000c40c456f833e4b4219ec19f1a120ba408984af09a613342638d251a3e34840ea809b03165b2c8484161833e3424174811302c212bc26984cd098e349468f8d2103aa026c0c590b282c3007c0b0833d1a4215bc9258c548adf15bc68a8257006a058421e85c9033e0ba496886d9205657bc5c2456f867a3484013802d02ba043c87891650c010cf601a8161087a17240cf8d0905d2062c2b78d251a4631dc62a8c6b0db24b442298d150d9640ac19e90850d36344403e8007046931de1fc81751a1931ae691819f05d21b64365902b25a24214229869b0692234c688456f831600d40b0843d0b9214340cf8d0905d2044c0ea84b52166025c8a18d0b1a2204ac2f34161833e15bc815869b18d631540b08d11067a34548258d2125a20d2612b95c31a3631dc693433d806605741a482bb067905866358c550ade40ac34d86cb210a10fc17488d302c23454060834898d715bc366876f087e118c22f8d0d1a42346c69185ad226648bc68a834922065afa0b0c19f1a4e118422e92d102c23482469c24b10b6001c117456f833e34242b787b7838e343236cc19f1a12044c96881528adf067c684811302ad0d260cf8d0900ce0ba408980350ade0aec15e82b91a22346468981d301320d24867818b1a42412c21e85c926d21b263648ce88adf067c68482e9022600d4013802d02ba03b4b6980ef18aa34340b981c7029e42d4815809700061a6c685807d025604b4469433dacea34a42f2823e84370ba408980332166073e18a8240833f049c094819f2cde34720cfc1cf043634a41648d11058a344c17482bf1a2a01a40928d0b059634641b18257024e0cf404b8129022615bc0cf90a7230a12fc69285330c6115be00f81cf01ae086c69482c91a220afc68a8c6b058a344c36c8d1703fe0ba41188eb918aa01a412b833d024a342c04b855b0ade1a5c35784b90966109c68f8d2110b640143db456f839e086c69482cb024a0b146858d191a260d8c164856e9d73061c8504c6b8496521c62a46d9839e086c69482c91a22049468582cb1a320b14689836303fe0ba491b421b98d6073c10d8d150576344403481251a160ae4689833d012e0ba436c86af1d7240e2635c1251a16073c10d8d15057a346415c8d1306c60aec2b7cd1103fe0ba4918421b8436344468b8127025200cc19693670481086eb4d8257067a073c07581251a16025c01a856f1a4a130c10d8c5518d6347481685c9215b5af421e502d98d6347412b80d70cfa343cb5e918698d7095c2e6867d1a1e1864b4e8d2084370cf403481251a16025c17490cf21961ad48428c6b1a3a17349d1821a98d70cf40928d0b012e0ba40e780eb0252049c01a85ed11a710fc8148d268bdb458c6cb85c9008642b22b7c6d90446095c0e780eb0252049c01a801f0ade315430c8d271a4242fc2368c6b1a1e40a4469456f867a01a40928d0b012e0ba486785311a3a5834b4c433d824a59da0e7c1cf1a3a04a4093966e839f) (q (ReplayFast.packedGroup 6 0x34942988d1d2c7e5a2c68f45879a1a05746da8d1502165b546ec8e010b0e34a469284cf2d6537666868d1f2c7e37e468e45878afe36d468a92451a363434b6a8dd909b205747008d290b0e11943c983f71a4616d4b6b844d0eef28946fd8d108b0f12d42bf8db51a2a491468d8dd909b2343468e844107d610a43a987770b0e1374304860d219a16d446f4e0189a20afcb694df99a3e34346da8d150216405a6dac12d02ba36d468e8d1708ca061c89e8169011e03642968325004640a26dacdb51a3601542358d17030e023a6eccd0d0b5a348a6dac3eb08823434259818b1a4616b468b8d0d025a061c8758d1908520f1c3a986e103e536060e38c8e990f12cc22091bc970b347468882a700d6062c25786191a52134426b8d1f1a4a026c1f796af170931ae69484d11a3e135c69296af07de026c035818b095e082468982a5170b557c84f433983aa075c19c4349869213541d38d268693234c0ae935e82ab057426981550576234c9af415589a634542988df91a124b441a48695215e090411f8315058e05540e98d1891f3114469148d391a6381246ecfcf1a49234e686810f1a4222be68b8315065a0c9c68496651a31091606b92fb1a1e1a7438986950dfa091468c88d31a120cb445748d38d2a1bf41228d1901ae4bec687869d0e2642bc0e98e2b115f3f9c6898cf11a19091606b92fb1a1e03bc0ae8327048a3f9c0fc91211a251f3602091408f47092c1538257025a057434c90e30102234c0b592d1062a05a23a8c3f11a4e186473d8d288d9734240e991548587130469182ab04ae112c1618d1301321b2c688969b1d011b2e691844b2152377468c832d1a124b440e9966285870aac12b82c3260e5a6c68845e38896114468e8d1b098e487a10bc2171a210dc602082ab04ae3a0403f8d110d2a01c437e83708adf344c0e496cc86e3057415592ad1d02344c47c8d108587112c74088dc8467175c90f85c484371b2c6918d270bae34742e482c3021a31542b78d1509960dc4688824b054e343412b817f0bc60204ae08d810d2a1b84065821b21461f346928233078a0f1c18a8ebf1a311b2e16184cb22f10dc606b85d90c2d0b0e2658d2702ba1b2c6918d271a2e15bc68a87510f46315415380691a1a095c265815d02fe178c040869b0dc20b0c2338d1b00862e144578d1906e203b4635809f038a342a635c4cb02ba03b4b4f819f215522be0bf88ae970b095c1658d19115f07241e387cd8b5207d2161c2570996057427d88112902166407682cb1a32072416147a3a03e11b40488023227a05ac638829b0a7d1d46265815d0d923444125926318a91b2e68886c9859217649af45e388a2112c68d8d1d0bae487a2edc3f11cf515be15f8e0f1a2d0cf615d8b848677181c163833d1a260cec68e83a78bbe5a3411f433d897a4c1c3a685c90bbe176c68e433b858e0fbc3a686fd097a0cec9568d0f2c724bea19dc4bd0e820fbc763855b0e9a3454b1c82c7215e1bf4096815d1c0a08fc0fc825d06c23fd468596d11a190ba67fa8d0a85cb072c97842c3878e07d210dc4bf1a3a11846434161821e43c20abcd0d18aa055c0b08d151b6a345a0abc19f02ba055c15f917c833f04b4017801d0062028c68f8d27097234742eb8461270d0586038819f1a21055e6868c551a2a055c0b980c1019612bc0cf8d1102c234641e3821b062a0b0c2cc916f03ea348c30b80050dbe17942ec86991a3a578486d42c3895e05742cb95530646345a10dcd19078e31540ab8173018203347048d271a1e17641728fe72d8505866868c55033e34440ab821b02c220cc68f84b91a3a17946fc823e82c305740ab92b71a1605841b096a50785086e0a584af02ba13a48f785e50bc6347425c8d1f2c1614f20cfc78f1c020c5468c959d1d7d05860658cef0ab61f340a8415785920b2c6888e011a3104b60ae802d004e00d40cf8d0902c234746358d0b025a12bc26084bf097212cc6948d251a3e34842b1848f1066343427484eb1a460b2415f82cb02ea344468a8d190536380462a412d9a1a055c0968d2920720cec692833d033e34241748113038e4392096c33b1a4a055c19e8c6b1a16058468e819f1a120ba4089801f004e00b40ae812d1a2a46246908d0d038e4b4c62a96d30216133c8508d1f02d6026c848412d82c234740968d110b9a0cec6928157067a067c68482e92d361edc75c4157825a34440b08d1d033e3424174821b02ae1b2469485cd2dca346415e82c31a2a344cb4d861908aa3484379875725ea4cb468f90051a35055e075812d1a220cec69281611a3a067c6848113017a062c12b8d211a2a15bc15f82b902ae34a468986cb0b9a0e9a364c12d1a22067c68482e902260b2c1628d191a26074c18c8750843704b4688833b1a4a31ac685819f1a120ba408985631a3e026c10d86c91a520b2c68c81d322a51b266358d0b067634942b18d1f0ab604b468881611a3a173497c421b81d60cec692819f1a12044c05e818b04ae348468a856f02ae1b143b086c8825b086c6358d0b025a04ac9b346c998d6342c0b08d1d0ab6158c7638d1e84371b2415d8d1504ae067c68482c71a32074c1608d130132086a364cc6b1a1604b401a801f004e00b4019823d168608fa19ec027005a0574077818b01da1324690433b80660cf468886c9058e5be419e8d110d92) (ReplayFast.packedGroup 6 0x34740c582cf02ba5b1411f8c6b26bd085e1d385df02ba13549af418b839e315468a8d270856062c68882bb0bbe0d220c5c2911a423454215807302ba0fe40c584b7096234a468f82bf014603b20c5c3f91a2a10ac039815d031634a415f917b264e03b20c5cd15086a0a6c68982ad052234840c581cf18aa01942b78099219e438c67486b50e0a1adc3c181ff042e0af4308825d074634622b7cd171a2a47fca8b43f98536344c0ff82ad039e315468b82911a42062c68a842b00ca03ac25784d309aa34946948217056b5b1c0ea8d08842f026435a8705042d0a6e0e78c55053609241fc429b852234840c58d15085601cc21a815d1a2e15bc8b2829b095e134c26684d51a1e349468f8d2903f6026c9c882b5210a1a24860456f9a2e0a44690818b1a2a10ac03984351a4e073c62a806502ba344c04c82ad08aa438c84286870ade03b425784d30d6a3494344d6c726e634222b7c0a30ade2082343cd130132062c0e78c5500ca0afc15e8d291a32545caef456f8bae181214dc29b1a290a4668a815d1a4e10ac263856f1a221a1c03991651a2607fc23084fb043634a421a82ed04e20a4437590d121250a4617681cf18aa5b7c6748d0f062a0a4468b921706ad15be15d85df26bd10ae34388611a4e1b243448d1d039e31543888d1f0eaa346c2228d1d1a4e1a2436487111a3e1d5468d83eb043634a42608435039e3154032842b21961ecc1798d191a1a0ae407c856e8eab119c92847119a3a1b2410d8d29098210d41f786ef08561d3c86882f305da0ae41388d1303fe424a377c1cf2cf11b263448d1d086a057469086ef1a3e1b2468980a122ca457c688879300de34240e78c550f6e1eec15987108d93347421a81cf18aa34843778d1f229a1d54842818b0f561b2468882ad19d21ddc3dd83152d0e3422364c2550dde1a24693815d0d9218123d5c6ef1a3e347469087ab10c3442c68847ab886a073c62a914d0e9e43440ff82ad0f7645ec694951721260af489b46ef9a3a348425981cf18aa11240c58689086a019437787931a260bcc15e8d192a2e5a04b66479382ba4eb48b246ef8d120574051915f1a22347421a86ef1a520afc076806f1a123cbc3bbc4b3039e31540c580651a2e0f5468c951706325b348718ce88ddf12cc0e78c550892062c21a8065025a057415a86ef0492343c68b83d51a1a34640e4829b1a2656fcb6690cb21c610ac3d58009062a5b6c03e4711ad823462377c1cf18aa062cb4a46e7915e3432344c0eb05e61a1e1ee8d168bbb1124b5844358bba34442e48d27086a45ec69485cd1a3a1a1c42486891a423c3c80684aa8d5b5b6c68646899a4e10d48bd8d290bba34442e68d1d0b921a1c4248d1f039e31543448d1b243e03ac179468989b212f4021844f1bc24e22343c43f0bba3444693843522f634a415a815d00e6118422e8d211a361a1c8b286891a26349404c86ee8d1305740399165039e31540218d210316348c2ee8d11096e1a2405180ed0a620af496895bf00f91a2669096830b5a3432343c4d3099a349468f809b0ddd10d62ee8d110b92349c0e78c55086a48241778d2901d60a8c15e82b90b9a347490f8d1b00861a1c42486028d0f349c0e78c55087e11846908d23031612dcadf9140886b17746888d27039e3154032815d05ce1ab4690818b0d0e1b9c68e807308ba346c02184351a26026415681ff0dde349426980ed013e028c6858d1f0a6212c41f686891a111bbe22e8d1b1a4610fc0e78c552abe5a3a21ac07302ba10d48b246e78d0e10fc2ee8d1105ce1ab4690818b04e2073c62a85cd09662fc469486e71a2617f41438d1f1a1e0924020917700fd1b9e692818b039e31540328099055a07fcb608d1903ae1bfa343c5dd1a220b9c3568d2104e217240e78c550d0e34742e684491a5208646878287202a1ac62688602843309240fd80412d620864373869c8d0f17240ae88490d0e1ac426a8d288d63181c2ff468780e61a1c07646ad8b92349c0ae821b1a52173468e84c70f221184343c031087917762e482bb26064c1c2ee8d2124425c2417745dd8b924c1c68986871a52177468e81cf18aa1ac45f88d248d0f0aec904907b05e5177615d81cf069231522c3c16b02d1082e105823e89bb014c89741cf839e349a253c08d255659aa218c10d20110fe668a8d0f05370ae4b7d421785de09c484941cf839e34842c38d0907f234a410b8d1d08ca175c6388849006e129c68f95c71a4a34443568d22842f085c68a8711039e34840c58d0d0b0e342469180118966071c0ba844705360044b3143f9842e34540e796b6853705d42238d80842f3434b6a829b042e34a214dc1cf1a4234340ae91031c023474b1f8d1e842f491468d810b1a1a5b540e78d21053602342ee80231a4616b422682171a3a0fe4b6b85b50eed085e0e78d211a46113425b818b1a1a161c68481c7084a58fc1f58c8f042e14fa14dd2451a36073c6908d0d08ca347426e963f1a4a4fdc68f42179a3e133c34341cf8b0e043423685dd0536073c68a86ef0a7d073e0e7821b1a52161c236810d0bba023401196d7042d073e3888257043634a423685871a12343408685dd0536349426181c71a3a407c010805510c2346c99683eb1a2210c42e481cf2e09161e2c38d2108da0434b3946ef898e11b4377966b0f25161e68685870396)))) (q (q (ReplayFast.packedGroup 6 0x3154125807f0d2a1d3485186ef03160b0411880170859062e0e78111000d01fe0e78c551a2a0534688824b000e03bc096815d00fe05a40b5967f010101fe0e78c551a2a0534688824b000e03bc06980d1025a192c0c58d250a56348c22587cd00fe02046878043069240949588d1a83170a9c0e78c55049612fcaaf800701de073c62a80651d720b04690844903150536096815d029a5ab40b4418ba3a6000c2ee414d800e035c0af814d1a3a14b429a9378829b057c0b58d15000e03bc06b81cf18aa053434a95dd2d5105360af816b1a2a001c07780d7039e31543a68d172cfa3824687824d2bba09142e4842f0982483c69440078316095c14d8d1d029a001c26982911a49001e0038d210536347403981cf18aa062c10b8d110496095c0ae81991a324afc689819f0b92115485186951a465c048ea419f833234640a680071a42062c0cf8d0903aa1b64692419f800e34840cf829b1a3a085c688818b04ae073c62a85311a463494b8084530b425aec3d18d1f0ed613943a892da8333053414d833b1a3905360a68d130142001c690829b1a3a01cc0c5815d033203b4162924e8333062c14d8d1d000e348426a924e829b001c690819f053634740c582171a220a9c0e78c550496095c032809907b6433c2e48699029a346c1f88199270a493a0ccc1cf18aa062c10b8d11087e1e8a0a6c043089e5ac2003c21b053634742638073039e31540c582171a22092c12b815d000e0dc495f8d13033217248068d1b008609743b1869921c601ec0a6908084bb0ce414d8d1d098e06642e4843d07d20b3468f819f22e211ea0ccc2cd1a3e0a6c68e84c702ba01cc19c800706e24afc68982171a2207fc0cf818b054e073c62a824b025a115437590d10ec209741b084f7092211f42ad819905d1001e1668d1f01360a6c68e84c7033e01cc0c582171a220a9c0e78c550496095c0ae83a707b6001c40c43a78316085c68882a704ae0b3468f809b039e31540cf829b1a3a131c12585ed1a4e17242f18d22800f067c0c582171a220a9c0e78c550496095c032812d02ba430485b8007062a0c6485585871a110dc668c833b83a6075cb4943398536412c68e42cd8536347419d829b1a3a172421b821702ba0a6c68e80732176062c1678d2906720b3468c83f70146131c0cf8d11054e095c096902f2dca342429692fd007200ec69383391a320a6c68e819f0316095c10b8d11054e5b9468485311a4a19b40eb852d07ee131c0e78c55049601948148349105642aa1a4c12d02ba05ac0b483251a2d0ce614d8d1d098e01cc0e78c550316085c688824b02ba4afc6898d2708c221242e4875508aa346c85180430d2a23e442d419f8672067c690433ba096212219cc33b1a4a062c10b8d11054e095c0e78c5504960ce43658d190536347403984b7096234a468f80a323f1067e0ae829b1a3a01cc0cf84af0316085c68882a704ae073c62a824b06721b2c68c92bf0c01067e19d8d250316085c68882a704ae073c62a824b06721b2c68c829b1a3a01cc0cf91f88677062c10b8d11054e095c0e78c5504960ce43658d1905363474039815d096a130c25d8d211a52347c16590ba86730a6c68e85311a4a12d426182b51a41053618a812d02ba05ac0a691aa858713143aa42c18b9a0ad214dc1cf18aa583414d8d210316085c68882a7039e315412582571d020ad610d8d28853710940c582171a220a9c0e78c550496095c0ae9697170a11242598d290cfe172414d8d1301420b14076806f1a120b043e382b48583074c1618d188537085c68881cf18aa062c12582a70966095c224867f0b925a5c6948425170a07fc14d8d1905960b041618d092436027c0518d0b1a3e0fbc3d187010ec609740cc847e858707548f78d248583085c68880990966073c62a844903160a9c1258257056b01948e9429b842e34440ff80990966073c62a844903160a9c125825700ca474c25981cf18aa11240c582171a220a9c125829b045e1bcc851869510b60024919429b83a634240c58257062a5a1a10bc18b042e0b2469496b7042e0b0468982c91a52062c12b81cf18aa0a6c21f82b51a1e349c68b846108ce34746918d1b228e0b0a15ac041049a01fc34a86fd25590a6e693821705820b2414d8d1d0bbe2124302429b842e0b24694829b01d6062c0e78c55056a16f468786ef06e10ad60e78c55049a16f4687429b839e315468d84450536085c1608d1303160b3c15a8ddd2dc2343a15ac1cf18aa346c22280430536085c1648d2909820b046898099058e3464151818b056a093468782c31a2d0ad612b81cf18aa5b246cb429b842e0b2469484c1058203ac0c58257039e31542e482b51a3e1d5468d804307d6111414d9256856b11dc302429b839e31541268d0f0b7a346c8a38d22842f01c40c58257039e3154032815d042e348485d8d1f01360ad468e829b09720fbc126821b1a1e345c69492fb2152382419682ab0b92346468481d327e90ad610b8d2100e2057426380ed0062349c2ef8461244d0a6e10b8d2100e2057414d8d25099203b410d96408537073c62a960d0972026c10b8d210316095c0e78c551a4e086c69482ab05361a146cb85c900824bec687429b839e3154096815d0672075c0ea8d191a120cec0b4869502d60202148c2b51a2d085e693818b042e17649274217842e) (q (ReplayFast.packedGroup 6 0x1c0888d1502aa003c0c58d1d01de01ec0a780051a3640342e48d4b2bdd070e0aa800701ae5aa400b8d09039e31540b982251a2a055400380ef01ae0574aee86950d3a1bf4389822d1a2633c40e18d18845b0554007818b1a3a5ae47f3407f844a345400781cf18aa01fcb424225801e062c68e800701b2035c0ae96751a52349c2eb901482ab003c0c58d1d0196005c684800701de073c62a831502aa344411284b7096234a468f83f71a1a05cc6938e7b1a365b8cae14225802e342400381cf18aa34840878d0d0f1e34520aac3150196005c684800701de073c62a807f1a1e0554690810f1a1a34540b993992bb905560c58d1d039e315425a84b71a4a34a42f281548317005c68481cf0966130425f8d2102af34a40ab8d2480ff080c00380d7047e349c9c185d921063472007c00f00fe34440c5821bad4a005c684800701de035c0e78c55048641e4687824d1a2a349c08785df1a4234349698d1c8317005c68481cf18aa062c0b98d0c8317005c68487b70315070e0fe91208317003c03f8d110316005c684800701de073c62a80652156001402090b51a1e0c54116418b800e026404b8d131a1608240a6cced254d01fe00b81cf18aa4b4400b8d09039e31540c583c500fe1a6c3708d0d038e437203fc07f000e03bc0e78c5500f6070c001814c831701fc00780171a12062c3db814c8387005c3db8d08829b053468a80171a12073c3e48c548317005c684800701de073c62a8099012e030c6898d0b0b5e1bc20a6c07f001e005c684800701de073c62a8d0d038e1bc468b831507aa053404c80972551053600b8d09000e34340e380ef039e315403286e880ff003c00b8d09000e03bc0e78c5500ca092c1248d151a4e343c68b810f07aa34846868173038e05343af869500fe0014848414d802e342468681c7039e31540b98099012e5a840a6407f800e03bc0e781c318a9003e00b8d09000e03bc06c81cf18aa019468c81d3001e34540878d211a1a05cc03f8d11063235fc693818b1a1d01fe0078d1500fe3464096c1cf18aa1e6c6878041000e005c6848d0d02e6043c69081d301de0194ae48d132d9a1a64b1b400f80fe073c62a800f049a092c10d8d0f04063442007c00701de073c62a8065002e342468c81d3001e433c87186c7025a344418c822500264da2096c07f039e315409680411a1e08b610180070333035c11e412d80fe005c6848d1903a6073c62a8065000e03bc007812d02ba1ab4855414f839e31540218198801f01fc68c80171a12001c06b80990006003c689814f1a1e081410d81990d2a428c1128e091a21089618c822e8437001c06b81cf18aa092c11e8d108333001c07781cf18aa04b40ae86ad00f5053e03f80171a1234640e78c55049a053c6888319100d053eb7e807f802e342468c81d3000e03bc06981cf18aa04b418a807f1a22086c04c809b001a344c68f8209044a346c7768d0f033234840878d0d1a2a05cc0a7908d2bb9089610d800d00060c5400b8d0903a6001c07781cf18aa089468a810f1a4234342278173260a01f2112c21b001a0c5400b8d09039e315468683c72225086e00b8d0903a6001c07781cf18aa01943af86db0332005c68481d3000e073c62a8d21021e343468a83c721b906660e7800709b20664088419f84064ac20ccc1cf0dce315203fc315002e342468c81d3000e03bc06c81cf18aa019403f94111afe092c6878d271a2a043c690818b829a1d7c86790b50d2a438c00280132b8601f411a8d1b0892172490f8d1c829b001c0878d21002e342407781cf18aa00340a785bd2056346c34d95c280ff073cb8b4017839e3154686801702fe348a00bc1991a22062c112814d000e005c68680ef039e3154032807f0492343c68b83291a320724159875f0132344c970821b078a067a112c0072d22005a10dc1991a22073c62a807f0492343c00b8217850e0bb203fc1991a22062c0af8315029a428c00380171a1a043c69080ef039e3154032807f0fa6420434c8d130b1234640e482b32bbe1d7c69484b12059067e0cc8d1103160c540a6872f1a1a0d841d58d1903921f920ccd6ad0317005c00381cf18aa066468888d30c8e062a0ccc007002e34340cc8d1d0a6234940e5810f1a4212d469185ad039e31542298cc1029a03bc032819f043610dc5128b4d11be085a10dca4716e60dac10bc2250ebd067e00380171a1a043c69081991a3a348c2d68531198234940a680ef039e315403285c92d76347c1728227045a27fa0ccc14d0e9a001c00b8d0d021e348407781cf18aa04b422484b31e2e23d46948d1f0bfa344c1568def0396316c46e418b829a1d340038017021e348406b81cf18aa234c2e493790a5a3474b48914a829b348c00381cf18aa005c0a68d1111a6191c34a8d0d021e348407780d301a204b4229817f0f9a570c6878d1b0f36080c19b92b0829b1a5400380171a1a043c69080ef039e315403f82491a4e343c691817f2b865bfa03fc007002e34340878d2101de073c62a8d2308a605fc04040179a4634540a68d11054e073c62a824b000e03bc03f84531a42349c00b8d0d0bc61b840bf85c92b8101fe0e78c551a2a053468887a30dbe005e00b8d1d0a6234946918d15039e315400380ef1a1a05fc0e585a303ea345c1e283c71a320ca4a8140179a2a053468882a7039e) (ReplayFast.packedGroup 6 0x1702397c26d041d1c161a3939f0e0a29f21a3c3470e5e1d2c3228a8d0af615cc5458a8f0242531478e93528e972a5c2e089d10be64a5c5498a8b276e15d41cc8a8f14e2140ca04472f8b82050c1a894d715220f0c1e289d105da527a1a3d06514f9082e1a28347058e082a389ce711c0605cc65a43639dc20d8c777471185c23d121e1c57707851c162fc8a9714c60e742f993b71525158652d906714990f0e2b083c30bf22a32374c3ab06024a222b0c5610b32476c31a83c30a8a2a3437485f5154d1ba630490348d7715e454c46b78b325012337c2291dc5187e37a8739049e0f2411193d08ac315dc55443cd8a124a0a1e1c599087e150c2a8854f2a3a252c7478a7f2c12150c2cc854f087e54742a8894b1d1e29fc271856107862aac55389d305da18843cc87950f3e1bdc7f8873f079a299488d8a732b16088c2ef825108963cf21e6c39d079a3b122b0c3510be615822b7c6210d1e1c6a2b0c9d314ca2a9c31f82290ac2182455545618c3e1e6437b878704a2112c2e943c39d1e29fc555863b0c12187c3ca8ff10ce219bc8f683910afe56a453243338092100c3a580a886430b2c0f186bb0d6e0c841e181a90cfe33ba190c2cb03c61aec35b838d0382047c1d595370dd2027c2c5864b0ac2197c8f79553066a0cccb1d832125ae10dcaaa814100be01440a3935304ba26bc279856e8ac3192c16581e30d761adc1d5856123de175c74883350a791c065d3857717651bc65d2857717611ba616581e30d761ba487781a90786192c9e346ef869a41c2374c6b70d9319e47ff46b78596078c35d8ebf077e0e240d281c10c961adc00d806f00e64f240a482cb03c60efc1c486bb035233bc0e084d70d6e3afc325806f00e64f241bb83910c0e535c80886030d9249f4365c06311ca1c8c47546b7a3de1adc16581e30d760efc0d48cef1d7e135c1c481c106ee0694180809f2526180c36484e9095a017c6d48239041e1b2c963818902220f6417646e789664b4a36cc1c703dd1b2eac581488d93192c1fd936d091e57f492146bb837a4c549f946b783c60b2c26b91f9257e027c98a92008d6305ec8f046ad82f6472a34ec179122d0d6633c867506b11a262ec93d88d0f12f4b754685838e1d6233fc67926b9198e030912e89bb0a1c26e40c18ab21dcc3ba874d0dbe10a406580c103dd184625f85a3085258a42ac46058cce16da2f6c39307462f122f4c4bb0b46160a2f2c4511176438486d45e382f6478484491ca8b5f045c35d4589837a015c0dd458780ba441a2b7cd8d1faa3efc76f8d02895f048c906447f8b1e16d4263853e88fb0b74142447b8c060a7c268937e88ab1634aa04435806e09bc16287ee885b14c4924442b80a6023a1fcc265070e0a7a1f1c65105c2447a1edc6450cc50d261c781ba867b0cf41a443d78a1610ec29e43a78cce58621a4c635163618d431b8c490c660e9c4dd83d70bd210dc1a443d78c6a18dc62485f50693300c2aa8348874f0f5c31c863516e218dc62483a707b60d221d3c3e30c6a0f5c31b8c490c6617a41a486350c6e312421b8c030876243431c8b71121215241d38c3300c21404a9285e687c718d41eb863916e218dc62483490b820f6e2ef85f52c0247621ebc6350c6e312431985f1086e300c58d83490aaa15244dd83d5a0ae30ca1d3c549074e140461943a78a92148461943718b2214fa19ec635163618e45b8860706920dc461985010a4250b420a833d183e300c98e871a86e318d44868637189218e45b889090c6615242a68c03137610dc0af853d0c5e14342fa85ef0b82067c2df43498c6a291431c8b710c4a19543d39069287e2ac419e8c7d026224449f4433d8fee506c09890f917590ceea68861c86730e241bd432b8af6306a18ec9bd2c2d0c6627584ac85d33f6430c8f6c85cb0c04ac942cda8d21802160c67926250ad65fd844f19e90a6e038819e85230ab41ed425d9b422de212bd195061909163038600846304648e1422fa1e60e8c0cb92850f7108b61ce946e844b180414c86072691086e09d8910842f0994301420986560f5c1e041cf890e180a0e1c0b5083a12aa0c5c31d2a8d057664d8997073a0e8c4bc4157871a0f8a0aac1012439053e02d8da8829b1ac430b407f813a0e2403f412d820e0a2c972407f816a563a00bc4830bfd003e2509300800f01fc18a812d1a22005c684800f000e05343cd8d0f2dba5bca0a6c1cf001e0534003407f839e003c003807f029b345408882ab056901fe0968d11001e005c6848007029e346403f8d132dba343c101833c80ff053c68c812d1a2201fc00b8d09039e31546868173000e03bc104814d1a16463c01d80411a1e0a1c110414f800e043c690812d1a2201fc00b8d09039e31546868173001e033406480ef056e1e34694807b0d2a59b46fb412d9a2e003c1598d19054e34541ea82ad1a260bb414481c080ff003c0e78c5500fe344415382b3055a092468a8d191a26343c68b83d5042d01fe686800f019a001c06881cf18aa057403f8d1905525bdc68a8d21115e04b203fc00f019a086a007c00f044a34540e78c55049601fc688400f801e073c11280070222055468f8d0d0316347400b8d0918aa070c688814f0d2a42bc851904b109217248d8815082ab005c68481cf097a12ec0ab414f9a1a070c68880171a12073c62a8173044a))) (q (ReplayFast.packedGroup 6 0x3f1c0b8962d0d9a104c3ab88f51f9a028c6d48cf3033d054e1018153059b4c1c166432382065bc20a9c43f0b920c8c0a9832f8d9a1d5cb154153862a0abc0668dab1d5e04540b8815286470abc22f8ea4855f033422f900b087e071c19186b3062a0abc98385c9065e1e7436686c70eae1b7c63c86b11f9131e62e4962a865f37a46ef84b32e2633aa157c43f2016117c19186b30296033419782af206e462c0c742af9a5e10fc805845f06461acc19792fb0c92172418a8101038e052c066805300da31e4850816b031e42a47cf81150f3a1b343ab82af2c563ccc7d58fc30962590a63cc271020a021c14e8667071619741af8d7124aa371a19fc45f193d0cbe21f900b08be0c8c35983150202071c066805300da035c15182c9058e0aec850832f1f3e05ac157833f022a3f447e48f371f6612e4b2146b38202071c03382032b921e6c11e90791bba0a8c16485c9065e0cfc7e48f371f663f8425980992d02577a19fc101038e019c2d680111e663eac7e58099078e12dc84b8c788647071c066845f2016080c6f28fc702da045419195c90f3608f479a8f6505460b2404c80ff212213047ee4323a01610fc22f8fc7019a37946b686cd0eae23d47e6805300da0abe1018da9060a104c0cfcebf1d8e1802066c6b3019a048c1829290819b01b41018eed033e1acc18a8d4308be402c21f8053064642840b5934b013e037497d85c9019a3f1c7e684b91b0903360668093013e014c850816b238a067c35983151a86117c080833f1f19033606e92fb0b92036c04e80a1013e014c850816b033e1acc18a8d4308be402c21f80cd1b0a3f1c15782711a5d36162178753205633ac8528e68855f02fc7998d851f86398415784951f5646b4056433f838e12cc00890b5023239a2197cdff1ebd0c8e101806d01a24d2a0cfc6b300da0c8c044811d066e0cfc068819e86471acc0368e1f238a0cbc19180d10242067a359c45f040601b46ee8bf31fde1aca6ffcf6500223da26a1cd4303123a526a1c45f1d4a402c75484b300a6080c03690372a7e42848cf8e87062a034406b80ef1a864bec04a934b02260c1408e811f024637fc723959f039a3ad415590b29f3f37446f48de51bbe370415480109f23061c196953e9f0f48840758df89edb17e46bf4d179a2e1d2a797c21709a249a278fc8d52b42380278dc2630c013c5e0bb91749e1f0e1c132829c9dbf17e48194ec789a251a49be85112b3d3afeae493070c924e6a097c511025d129e23296d70bbe00dc25380d7047d38ce0508e329d73035407484fa9d433fb47f991ec9cf715242a28a909c6338c475485a11fbd06660cc808c93af275c2bb89d29c63168c7ef4e2b9f3e3a8477e4c51987e151c6284e0f877651444374e01807e03e40bc807a9bf7026415290ce9bf3043c27d4c7d98fa459c47a4df7a202094a6f7c4d126f93786131820e9bb3170420985fa9b6b37646da94bd161937664ae89650a8625826ebc25506d137561c9905b2be936d62a8854715e536861f8952e9b2f553c9104d6f8a0235ba6c6c63920d535be29096011ade4a026c0c4e10c4135fe20985be9adf0fc45dc4d4b8a021fdcb00813d07e2148269bc625276134a6a9e8b929a4f54949494d258bea1702691cec91e86091c77c4d218bf6170268fc4d1091d34762c8935898c705d46314d1b87ee346663886009a2f18542ff4d1588c25942689c0f12641344608696b49a1f15dc5ed4d0d8a1214ea525ca330af2292a685c577149534261c9836699eb1824a2e4cf3860a5292678c399276d33be09a8dce99db0acc1578ee098330e8c82f414589c6137c60c413d827a051401c4861838a218234ec1c50d39179602185e4802304040084ceb82ea59a2673c1c72275326e04c9604991f0e348ad4c7d89724fc2635c4932dd9316e08787768f1b19dc3c643db86a20f6a62ac4b31ba9306e087920a97f703c4aea4bf3830642f25f8c64725ad207e262881e80630d34823401d806200725c2c0951a6d2de628095fa835f07640d74b73822a468a523c4cf2ac526f61c4958e932f14245f9491789ae44a2484c6672b011aa615286a882df05fc7c8402582e205ba00ec01d004923e63258f1e91bf0c0c95748dd9bae358a469c5ff0c06135471848af88b6477a44fc05d20c1218607981ee90b7017401c92c7081e414a410c4c524a120661bb80d501ae54dc920811f19d9201e0ed92be87a70f4c90147e582ea3ef23e6c62b1add0ad615a8bfb0896111c2218cea856b0ad43e68451089a33ca3e6cfb508a6339a15ac2b51f6d1f2e9f58f868f9319d42d947c78cb63f823ddc41b28511c1630487048f731c3c14247b78c0e42e2345c4170a49079e0f3868a8f6708e410743e78c1213f2160c679071a0f9c16047aba5b219423d1c13129b91e4e30487228f1f18d432887b10e7e53ea3c6c6410f951e0e0cb957e856b0ad47e24777899613ea3b1c6eb0d46426a3acc6470a791d565f9848b01da16562ca95408e97180c2ff82c50c2d1c1699c861a8dff026437f43478e0a2944098834714c643e438a871f0e962a5c1d1863d13a2227c2f98a928ea314f408e95088e972944382834714c604c4321875112921d2c53e86770cb91d2e1c9874a8ea33a3c53e8a9721f2274483482e10e72446a382ca710e0a27423a5c2f911ee533c54847058e0a) (q (ReplayFast.packedGroup 6 0x516244ac01b25fd224600d934a911b006c8b2488180364afa438c01b23f121b600d91fa81db006c0764039803600e2283c01b0a0d215e2bb8bbe906f56942dc482987920954167934c904702c4ab2481d871a240a018c0e701aa0bbc018480f8ae6288a402c0b7053d1fe67e08fb90aba39723fac3871ab11fce281801b071206a4a83848d0b1251623f4d54f22591cc626b87308f6f0e240d4837e8acf006c0ac856700711ebe1c492948ee30b744e842eb85c20cea0fbcc5f03e352fca50418b84aa0912072c389071e29c2071d4410c9d0386087915e81a719dc4774073888a3c32038c3eb080501be09a877080db0d6c1ef406384521f3a00dc01b0315009e0fb80bd03e1006e364802700e2006c07085f906bd009e07280730036018c037806d01a64ebc0718ca519224f3401382491cdd038e3f980e5003623642a9864311c9034e069801b01c257341af40d381ca01cc3d780e301a601bc03682eb106e0b646428c991be205dc7424027803603840138d01258d01c6038806d00e6038c06982f301ca006c07087af00de0b841af8ca7100a2242072c0e501c2006c9e1835e81cb006c3f48db901c91d6e1c48c648d9712cc21445cf8ab6123a23ac55b0339039600d835f01c101ce2e7806300e6203c2fc882280e7173c411948100e601b4239841308ea034c07288f709f1187e1c995751fd1173e070864d00360d7a0c8c1bb254606e200dc7b70c961edc3d7807100de173c170801b20d21ce40c8401b8b9e187c365801b01c21edc1a8891b0f5e01c403782f706960e449db89248d9703843db83510c3e21c4037806d222d187e2e7801b0f6e1ebc037806d0c3e21b417087f50d961e9c83491168d970ef448f461f8f5e173c17093bb0f621cfc3db807100de06460c883c88b9f006c07087b706a2208c40e807300de14fc2bf91cf105106461c881910695006e00d87b70c9217d49d041918c5e064200dc7b700c61ebc039807100de203c00d86490be20b8430385cf0722584c180889b073223aa2e7c33b0f5d006e07087b706a2006c2fd80298422170200dc0e10f6e215c1a888e500c6006c014861f0ff223849dd86370f4e1eb4834875b061a43dc31382f71136170411087fd0b9e1b2c2e847fd8c0e49a2365c06311c201c42e686cb07224f723fcc6492741187e3d780e10f6e215c1a888e500c6203c039806f0bf60b8432487f5061a41a430f862f0eb11fd6038806f05ee1894ac447b78f6e018c4408063101e1ebc03192cb0afe27bc47547ed85f236323eec38f016e0a823dbc7b71b724f0a3dbc35701c10646039806f2b450386446889501c21fd4b2487ec81c3225407087af0f6e04c40c84341839607ba0c8c07100de06443fc92cb0afe1ff46ed8391073a0d043ee47f580de01b40c947b781c22254037806d0f6e064c3fc47b7a59615fc037851300da064c0398071004e006c0a487fd1b8a36c43db87f50b9a42e244ac06f00da097243ac8751c392236037806d032609743f440e180e201bc07087cd281222d2070c88d01c21ebc44a8063119247b43e0868f28061872464c07300e2181c304933311c1225607092e8911b03849cb487d8c821982402d3cf2781038607180d305e61ebc070807100de0f0444a90330bee038c072861701a60bcc464888d100a182443e8f4691931ebc81985f701c603841e080e50c2e034c179843f073a232244ac89510520b8470648c980e601c40368f391efa3dcc6698eef05c20b5c1718e808f5f233c46592cb0afe4f1c46487ae9b83093465e48cba5ce4b2c2bf88c9119636e62fc88f691931edc8e788c88f6f01cc03887b723cd36ae31781591b3f09b41c04d8580be52a26acc265250e0dfc18081e31a87460493443798c620de4af3419180da01bc0c84d398bfe180c16295e69a67106c2df4d2f8bf233ce20a85be99d717e42e14c79a86245aa3ebc1210a3e227a3ced0750f37103c2e2474384061702359c15f031d13767fa81b8894f3acc2d68fd883331334b0540cd80da014c10180cd011a066406884dd094e16fc1f8952c8abf15ec5fb44dd8406014c0668199011a034403684dd065d144624d804908820fac64387430809137602980cd040606640af842a885f025404d8d38867f157c26783fa85cb0b9419c8ff4819b080c06682cc865f192c29e862f055d0c8e04c80950136356215dc5070a490abeac3952c819b17d4066423f8a3218420cfc63102b31444287803882a73e6c30c8f42819b16fc23580cc8207276c16e8a1a819b402c0a980cd1c76402c7c88f96819b08fc1648e09040601b406680a12a290336101823f28d217240ac82af087e117c0668153033e12cc15d809d0646367c71b8e131c1634ccaf88103008a09d48a7874e8647014c06890a10592057c70442bb847e0b24704820300da545211fc20300da0aec19f823f01ba545215dcddd08be1f5a157c2af18ee0cfc9838600855f0fcc029806d040636a405182c91c1254942098ec682b303343cd8203206e137415d806d192a0d340c781591dda180a0cfce351f223e320a9c0cd08be402c21f8203055e054cae4879b047a54fc83c8ddd059205ac75285c900ce067c259832f085e432c3598db91b820c8c6e846b3ac3a3a720cfcde51f5e3f74b0e84c12e25054e066845f201610fc029820300da0c540a98de51faa) (ReplayFast.packedGroup 6 0x132427b4cfb8aba33ea876d16129ce00e2875c849270a17fa872d37d0e95438ea858aa90a96254a870c0e9237128be27184df145d43760c7938aa17b2fdc2708c06a12b137ca5944ff86de13fa7c0d5c90d12180275dcebb19693dfe33b887c9e273be40bb8e0299ff33fc85e4f119f2e3e1424d8d709dbb1714470860289ff3e2427f8cda9d773bcc2248ef6858b0b141374dc1829a1802125cdc127ae32c41258ec09b833ba46e08eba9db332c476e84491db11f2e2de87ca9e1703cc84a42779d6e353413b8ee09dcf11442258f7e9dcb3b9465d844719713b9622584531e21335e65e8f1308923c6266acf3d1e7611146614cb79dca1114773407380e632ec65b8441197101ce039844f08923c2a039c0731e211f2e3e58cd51f0233621b7c36f19b2111c66b436f88960dba866c41b09e53f867f08f690c323f52860ccdd1f2e11247c650bda17a3e0a66ad3e50882335285eccdb088a3e2285dc5010fee190c912845d0ea142e632590b782be343285ac421028e499a5b0d50116c129a6532857714d142cea269438a15b0284855c09d26350aee94b841b2c66087c15d50a99d3e32d27f3c21121a92f562fa8fe697972f542bb857b17952f56aad8bd4a14b0e4c87d50a3955650cc51e509f94aa15dc52c50979d3e4914150508d8af22e5209ed5af2c6604f4a17508983964262842c9610a8a2592841c5751301420620a903b028e249483dc21d0b8941e612a8364a0ef27fc2bb89faa0d7138ca5948e9881e24920cdc8e917fe57dc2bd819aa0cf50cc50a506380f2336a830d38b26b6070282dc22915d540d61258f389e1b3c345904fc1820237a25dbc555176d231607888c4883b59347e040c58c5a1072061c0c5018540b60809034980b040481646e781f21b9a28fc5f51809048e28f8122885f025c217447b88f61802829c065215508ce26a8232918b0124462504b83a241da3aac5090ea917a60e585e88b5f05f42d740c38186450a81cc0ff2d9d05560e58154a06b12cc8fb502d8396581a00cc09b003139ee73d951c923f515c48f501f89be3faa80bcf851f1a11047cb4e7baa5639ec2a78aa4931f263c2a685491315263e4c7855517792bb621d8aeca013181c07150038c62468428f95b89ffb15242aa89b49f7f00d421d8fbe9fe70b7488d4fef973e15c45d04feda906501a4fcc9fb0af627e2742ce85146e15e45154fe7980a524ca4749e793ce15d44f54fdd835221ba17ac29305e93f464e982dd14293f2e284858b27793f2633c933a9f8f385c0bb8cd29f8b076c8c04fc3882e01742934b41834a00e20d5c1ab168215ac3179560968306ac2b64b3396662d024e2cc3d0a9a2712627cc3d0a8a313a5e8c647086e14043a887f696c75264a4b4b5997a20e4c5ce4b5596aa2d642bd8b6296ab15e42bb8b549a1f343c5f34fc1871222d4a774fbf8a1654226ffc3851bfd3016323934497eb30142bc8bf49f7b191c2808b79244a103c63c4fb98c6a19c27dbc39d14513ed68d381c095e315ec5784b6196c215d45aa4879a27e19c22cdc59b10f13e7e20788ce8d6f1adc9ed4f91881a16fa239c4730bdd0d1609483449efb016402e81c09ddb14347764e69881e39a2610c577144904be09d812e9827304c610857b186939762838e5c9ecb04d42a693089ebf057c0c6412382463c7279bc0d701d613e21e8c3d123b93cd62079653060639a62108e689e67554c6074f0d95b20e645744eed8c9656aa763c1db23653afe2108d009d6710acadb85c688e703342394c2f8ae215dc6174c138aee15e46094eaf880e233a2cac5090b293a960c781930282023274ec5730af628b2742c5770af628ba740c0d501b2165a737c5030c6139a62838b429cc30ed41db80ec883b18bc19b8540853f0e3c14f413d8a0a141c09e841d0a4d397609e85229c8f15cc2bb8ba89c7715ec5194e378a9a15244ae4e358a5a5662719c1e301d938760b2832e9c27162c9e54e0fa1ee4a9488d4e0d869a0b020d3c2392b3104be0d3812e9c1704fc01c43b3876603b257acaf30ae62bd2704c573151d37fe1d6891e9be349fc2c4801a9bd305b4a244de5a8321fda686c58b1a1914e629f8539087621226efc38f247101be2a6806e863715e45a642ff8b161472148c3a305fe18d47508fed21da1e9c3d287b11ffa072c393871f0e7e130c1b2831b223603fc14842c1a64e0b0428e4ddd8ae62d2a694c6130c2a03b22f6cd290bda2cda342c0410d0917b669485ed16f537163099381099a17fa694cd29072654f45a941739c4e338c0b98e9a9b5748d48144da9952215c45474d8d95ee15e45784805871e20126accaf10aea2bd200dc01b1b551f5e00d87d68577006c15d4d4b803638ca197c01b065d067e00d819e82b3006c0ac42af80360aba63cc01b18f1349e00d8d4a9a03006c693489f8036227a09ec01b0279329e00d8e0e91a7006c469475580361d52403c01b100d0b0600d82c090b7006c42d44af803612ba03fc01b00fd329600d90ba829f006c0a74c9980364ac2632c01b1dd9058600d81609687006c5a149bd803659724cbc01b22d5249600d9052923f006ca33491b803656f2477c01b137923ae00d958c91cb006c4cb48e1803636a246cc01b2aa90eb600d83ac919f006ca6c44e9803613a2465c01b2a49232600d9362916b006ca28489b8036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4644328868506dd1d668618f9e86df1e947f883bb0b8a170413883571f02407ca6088790c0e17fc809937d200a036480d836e8d0b17c48c891bd07b21714988812d0c7219443d28ff1071e407ca6088791bb6181c2bf85ff23fa159c0a78ffa8be31b24342822f025a18e432887a720d2226c2f8904d02621fdc3ac489b8d921a14117812d08b21d6631c86510f621cfc3d3906923862f244f3904d29f6145c39ac2dd2c111a16484812d0c721b2432887a72622171410c90690be241340988fb5253117c631c86510f621cfc195c9e3139227847f989f0845f08bc1c786390c9e04b41ec86c9077619341ab901f29823de2117c22f0c72193c3d39069025a0cac6f289e688b31714210840f262246cc467432b8d9208bc2e283ff0b3204b431c864f0f4e4fbc3d8873f0f4a1c7c7f887ad0e6a41a49d48bc927d24b0469894fb11523a84342832b05ba186422c8d2513a108be31c864f0f4e41a4117904d02621fdc31c864f0f4e41a498885c5043208bc393812d2aba115471d90a288ab4cc4148c18b06c908be98885c504320a4428186390c9e1e9c393812d13c208bc4f842918d924c442e282190c72193c3d28ff1025a55dc56a8b1315ca0a5c14842198d920e240d4914b1b0a226c00d8455194d04b610c812d0c7219342e085c51f0210542fd87550ca21e9c8349433153245a43ac85f1286a153c2bc8a8a8be317c42bc8571153517c63238a91153a40242f84a998c9a08642e085c5082a17ec210840f2622140c82a8523119e04fc9b3820d0c8e18042ed95088eb3170432685c5082a17ec210840f26220e3c8e98039272a594a3aac6c90eb108663aa864d1532303c1c785c508f6097c1ec85c11f0246441ab82191a46349423590e522a232aa14cc59505311d5654c8639071e19a43288d190f4e41a4096864d0cf61d54a0c83488eab59140d18299991e0e3c2c987551236097c14c4d19871e19a4b22864d23220d5c10c91bd0b8217147c083d91a4638fc44846bb8d7615ec8d64a998c9a175409686390ca21e9c83494331a322a648d6c5771539346631c86510f4e41a4a1985790af62a922eac5c11f02171498886c906ae0bb48d68cab0bf640f4608805520163a7cb2b88e100723b7406b85bb0bfe0fd433385d506f206f2096c64d1a321d6409651ab8cf640023acc5c10b8a1054210840f1f024c4482b91d905da553c179838f237a02bc9a78038825b34645b1864d06ae17047c085c504321d641c783d90056348c692846708d632aca3b812d0bfe16d4af281bc9a470eec84b913323551d6632683570b823e042e29311235a0bb42fd903d18224764655805520163a7c2dd92f7229e559c0c1875884330d5c2e08f810b8a348c1c7821907b2425c2fd903d18220c2c655802b2a9e04b417981c120064dbc2ea85fe9a470d5c2e08f8105da348a68cc5c52622170432686c923b6477420a840f084217ec46787f70a02415c32392fd1a321d428eecaff0af22c328edc6c90a262d8a8ecc35b2b6e32aa8eac5f50b853b2645a96528f731ee438d424d9d92336c1268f428eb345a43ac51d384c63c6c3018613091d086613885c10b8a10fc233846b06ae3e047648ef91f26086466d49978c8e265a8d9c3072365470e5198575148927062a289c0a37b098c01551698bae404c2ff4ec3815e02cc694916886df334c7778f771d860dbc10c5133a26617b280fc7b10e7e1e9c3938a0114224e3c50e4c1797b62aac60b901f17fd46ce2e08f810e5d41468288600a3633ff45ff854d134546b62e085c508d60bb465551abab223b0a46ec1d511b9468e30085ff04de03ac9be517f84c611ea081d17f0205463e8c78630a32b028404e80d101ba4c7a8c7c20f0a0d32e662b8cb9048e33228bfc2e122fd462e13e94e928dd4626a74827a84ff0b6c13f46bb8d762a92341c5790aee2a6217ac05905e904ce0998682945b28b4a705181a9e60a128bfc2db150d37666ec85c4848309047c08742a2fb17042e2917b882a17ea516c5710af228b28bcc2db0f5545d627484a8a2df107c2e2516ba22e03ac87245dd80821772894c05f2622304481e84af225144de0ac9136a2d318040508f67007115f6054857d0d550caea0685730655459e26b874aa2cb1824a505163a2c23fa261acb830aee2dfa5d0c57b174130be6178c410ae630d25f3cbe72cbe59c28b0c255039d457e1078edc89031204243874a8b1f163c8724df5881a00e264ec60727f1322664e817f02ea322264ecc9d02ee37d2878c10f21e1456e1bd81db0701455642491bf0bfd43c6aa782f09f4f43c42db4b3996720e8c1ce8b7c96732cac1cc8b389f474dac7d38fa3088e3e827d3c443089a3e9a21cc4390e95454e7cc8e9502ea387a8a7c58b0acd45364e18609138d452e0d4850f091a15b28a3c0eb25e5450e285907290eb097443a51418c5e0ff289ec43522152f9e5d98be707262dd289dc0d701b2185a89bc48d07f944ce59a854919f3596c67c8399073a2cb285ec603058a17fa7f1cfe3217944a62e288e11a713f1e7e38f788cc319d43304875a93a21d44b751218bb2180288bc26f1b81444e0bf8e948e0b18ec382510b890a180a4e0c54d1381441e12e957d0379314662889c68b27122c2c94653a8c6194a881d4630ca1440698890ec9bf3455c6fc50e1977210f4870853aa1e3) (ReplayFast.packedGroup 6 0x38c62df85c100c20aba709ce8b224137c6206841f1195376eaa78dc0949312345868566946b29242bb8a3a8d0b1a142b88a3491bf140446f8d269b0b18bc181868b8d162f22292c1471b0a14926ddc48309491a2e0a3868a9b4315cc6234d9d989a15e461343fd8876121420583fc9a47121464947558eaa49cc4674d21963e15dc5884d19871a050268bc301121d343626c93be929f4a0c2438b0c9297252c2bb894e825b04b42a9945e956f2adc2bb8aaa953351ac54c4cb99a521802647d61505e131a674f9187182f0434256450b8a1600e25f2c7ef00712f26757892496fb41a439387a296c302d48844b2b81e647ca254c4a90bfe180c0588d4a961b459c2ff4ac5890a00e254ed309026a251a54cd23d17a51cc61c487308acf47f42b349c1938251f2475c50911d513b6276906e8277069409d81ba83b7076c0f181bd094215aa545c483099612923bbd13b0eed292e0a394de947f1fbc300826d007105060a094de93f342142a6855316191cc624393f91cea06a40d587308f4743e43d18736935f06a46f848f991f223ba4c6cc9d23d923e6136891e91d74fe49418607298d22a612a86008e5f0c1c397489b8ab6404a43cce372a191ece01a8eec8eab1414a7844738bea11ca2b3d33d0acd1a360758d168d0715fc71846738262149a2f8c63916d1163e312879720d250fa278c609267d116671d8a3c849b58d4214411189e2021c088418d8b1222d200dc01b049a082c117818d2186171420791951196594a0c6c24d041608bc2e28d25207a46542e0801b031a3c7422c8c0f071e45a40e080b3253a02bc97b85ff11f234a222cc20b045e1714692903d031a3c74608824d232a0e3c2ca8ec303810636126864d041608bc2e0801b08b245a40c6862f2bfd063669285c5182217043249003031a46aa22cc459049a193433d9001045d1166105801b0c9242da117c01b041608bc9888f350b890cbe994850324ee237c734422f865e082c126864d0b8a3494add82ed2b6e0d7c117950b131e46c416e86351112330c6dd845302fa145c4cc422f84163494126801b08b20934105832f1a4a171432686550f4e006c2e095bb06be163c2f8822f0f5a1a3c39395b705da554c2c582f70d0632acaae86731c76305a341c5df018917c6341857b29fa17c2341cbbd14fe285484a8bc68be315ec4c68ae300de2df22c7c64906020e24915866900b6559a197c5c50416349460885c100361924126864d065e063433d845917ca39eca3f82dd0c6a1a341cc93771b39116632a87a720d2303c5b18bef1d0a554c17b8bcb287e52ec34184df15390cbe2e291290602400a0c6c15f262219246869169065e01540c6420b88b2592410543f585b6084c75e420b8b8a0fd422c84190812006c98888cb1e6505960b2820a87eb17142e0864d22f6006c12685c10b8a17c43aa95111e3a0fd43d9846708ba384c2c785b48f6730448b591170b2648fc2c580d709ee4a74ab385b887eb4c448de889107e91d562f885c500360e2433483d92a2253e478e90e528aa559a1fad03d071e07040dd80b3253a108c2ff874b07ea03a426b95268dd34c4415085c48ce751c41cc825520a117c698885c508b2106400d84091196170422e95530b1e47c22eacc57197232b22a0c239069511ee2e2846b0b810f761a686e887570c0c3d9438ba1da00e4317843b0a81093600d93110b8a0934150c40f1d7d093636485c50b82006c12682a1248a303c326838b07ba26ba150c6c9181e1714326801b0d9209341c585c50b8226bc608903d0bf60d347b082a1075617c411743dd869a4cd2126c6c9049a303a1c5c41908124c4446c424d849a4c442e284090036106446c4237846e3702126c5c52622170400d864d07ba09341c590970bf60a8414c847b051640f499a8f1d03810a86647838b0b8a4c44150929d0bfe411c694424d87ba171481e8c110b82006c32685fb0c920934aa7915705de1754117937d0756381c2ec85fe8bab041c2ea959d2a9a4dbc301424d8036170432685fb0c920f742e286c90ce608bc180922b00aa09345164673803617041ee864d0bf617542e2903d182217c478e838d0b8a07041ef805b20863b722f8c5c10baa3d842f8904302823b722f8c5c10baa17141ef81952086015476e45d58c920c041d5939d1c0e18c42ec85650bfd0f7600d85c10c9a17542fd8649071617141ee82a100b6108c91583f51b4117562e2903d00360d3478e8c1108b219241c681bb03824c0402d80d708463b741fa837888b31934690422f8bf630448d186130c2a4df4634412da0ae51844b2401b825a006c2e2822f08b210542ea85f10ce61e9c83490f9282a42ca339c3bd0caa2dd42a78b528be32cac2bc8b308bab2b142bc8aca845f04b422c801b0c9a1d543118a0113e643fc4ef412d80362d5400d8b610d9204b401582552622171410c801b045e27d44f989df20922802117cd19025b006c32685d513f1006e00d86390ca20f64117812d0be1006e326822f003619ec09693770ce51a1651b8573147d006e00d822f025a28b200dc639045e19443d28ff1025a006c339c6390ca217c63d387270be2115452545f1941a0dbe2bc8a0680370e342e293110352452c6c288b5083a006c8d9839107a249fc31888eb0afe14cc3399107128108be2f8838f045e04b431c864d07b2)) (q (ReplayFast.packedGroup 6 0x3aa239bcc271cfe2fa41cc8b230e2a435c39b81971b3a3b362ba957f188d36866d08c3a8f730b6ca1982130f713aa62bb8c3a9cff1b24240cc4d0ae236742408c469cf71fdc61d4e3396f23402714c0f9213138969888d289c4744ec0484e179f6e27da164c5d905924bea70ac56324c937462648e329b872ba416e8a589b7b02649034cd79dca335a6d9c55d209536b67be82209a8f45bc6a343dd870a49e4136830107ba19a4325956d0c620abc7be8d9b2ace048c2e24d9b80b617126c3cf7d1afb45bc00d4507828e141a6bad489003504b6326812d204135860f188809a9f1904a224d47a91223ba696c6070e4533ce108927b232533ae17c839d299d339616c821327f932be2808643195b4894291840f21c21d42628c5f311ed2706a518e7b0e3521a6108801a8de70b6c114960f28651bae34794a08c570e4468b458fa2f2163ca5a45f785c24ff22f7ced9195e114c2238cac8a8318bc315854088df2bf487b8b92880b30345e1839917210e0e10f821d00710cc64e08c50865b23640b442a7916a0e0a094c061260208742b340818c6240940958c6480e303e4040405182d6467c2f785f700e2014409483151b3642dc1968cf3054e091c6c386eb0d46426c6bd817b000d04a6028816b0bee17bc8cf80532142366c06880d5064a0cc40949553055e081417281b8866317dc2f780511b360cc4055c3250c6101460b580511a2233942fb919f26b611940558d47019a10143258e14880b047486140ab80a205ac9ad84651a22339403885f7062a467c05582a7048e361c37586f30d461d5c84d8d7b1aea35e447e8d7281570144232843f02d6344467280710bee17bc8cf846f10d21014675849b015533ae7828fad065a05d471244059f4a3c040ba832d1c4102ae02380ab0d5610143b7902d1f4921a64348d2c88df3c0c7d4832d02ea388a202c6a50e8e0fac20240518bde014408691c51ba101467d78ce502d613646e88fb326b601440ba846f1c5214b408e938c99cb05acadb846b1ba205acadb846b200e3ebc675816b2b6e11ac03885f7062a467c67282a71a9e3b547548d7c9a9f091c76a4ce58bde05acadb846b19c933ae0b5805521420344adb845f08d601c42fb85ef019a048c78482a71f563ecc0088e29064a0cc40fdc11d2342227a038c16b00e20154adb846b2142042c7a940718bde05ac6759211021640dc04890a100e207ec2368dd083f73eb40bd8dcc80e3353c2f785f71b360cb467990b703f601a401d816b233e37442328071000e372c3e28dce80e313640bd8d7b012a126c03886a51919353e7d2817b1b9133ae2f7816b233e35847a48f5102f636f49ad91c5021a3d3c3e28f4b08ca3d4a434c32d1a9d17de2f7815710d117be0b5919f1ef205ec0ba8dc31c2e4d6c044810d0bee17bc2358f7a8bef11947bd415782d6467c0ab8ceb021a3de40bd8dc326b617dc8194ceb82ae05ac85080511b8605ec7bc45f788ca04cc2f7cf791ad63ddc7b887c51ee5055e0b5815719d603342158dad0bee190422f85ee9b5b05ac02990a1021a10ac2fb94ea99d7055c2e4816b233e33ac2fb90b326b602446cd810b065a33cc6d6817b1cfe35ec3b18ed29b5b001c6de87631b5933ce783817b1b6533ae0ab85c902d6467c6be8ed519d63d4c3b18ce59e123ecc6728175065a38a2675d2111ba11d8e0fd8763048e588a0abc16b02ae0244850805500a633aa0abc1570c8a05ac8cf8ecf0cba199cab38ecd19e64d6a767c16b02ae0364883865b0bf23e8a766c1c1037a047ca764d479da23b3c6a38ecd0f8a3b4a7d1c10d02d604cc7d185bb021a467c9ad84ad0a4e2fba883c645220e1974232966b011d441e8cf86672ace06f49ad811f08be430e91294ec82af05ac8cf90c324220d5433b8156a18705ac6cd954b037142de769817b1b5904ce23595b680e31d1c7d28fa31f5201c41f581329ba33ecc0bd8dd0a16705ac048808f26b6035400f81691b37366c0b681751b9d366e6cd817b1c4d33967d9817f02f605d46728dd117e638a273fcf5102f639fa851cc4716de08a452150958a5240a273ac1ab0e6112a61708e0e83570e242438e750356404425450858c061a3496f5019882647043a58a8b951617fa73bd64f0f3d28de280840f084231e22a9ce770aa6153451b4e77926e151449d4d958a5614cc8124c918a5e14a48124c8780b24a8c80842cd893640646434237a60e08dc16641938326097449947b58962124c3da4c81a15e1d3425f96611aa1319e021807d2c3603e473b4c6385b60b844a3402599223654631802502f63202631cd9518c6319a644c2e105b629fa0b9cc8902e5414689f93a6a0930b648c5504781d6454280fcd111001402630481f69ff74dc42474fb5812204342dd4ccb888e332a7cfc0f125861baa75ac4cb0c2d3aa63b18d869d0f3bcc25f8efa9cbb01a40ff49299d523ad430c8e868dff24a416e8930855b184c30041ff83fe0ab437f421b9f22086c67bd5970072087c2e041658c96232c0b2803891bf237c67b44fd8afe13f22afc55f17f91dde3bb8fd4868b0d1431848e991d2397279ac4872a513cce15092248cc319143304eed8422171276ed43b0b3a4692761c413082a2d8a75fc2a124ed3abe2819413286d3a8603080389cf71a3ca5a4e6995320b7435b48d3899a234a71bc2030599) (q (ReplayFast.packedGroup 6 0x6bc862837786ee3b8235bc0d501ae034426084bd1de63bd49b6856309d23a02342c6970d461adc7714113821e3b8c155810d196a01940848d4d007a025473880ef02263bcc2608ef90896436c34a86970e9a40e43af86a31dde072c0e281c71df6392c70186850d6f426c75b4685824a043406886851f9e192c19a8d9519311a1609280d10a6614ac21483e9113d044e22d810f1dc60aac0868cb50212353401e80951ce23be40bf86850a62380c08984bd1dea1274802858b09e5044e0e383f101de034482985b11956044c6488ea08d0b043465a8e711df205fc0878ee3055601940848d4d012a03bc77d85a309864222117ce71196a1c4c0bc91b91b6108b63a1949281f71b6c07d85ad05c207d2059c6b70de202cc138822d0e6230e431e822f15320e7400e93770cf639a43389443185e181c2f991a90fde18048eb841f132d08b637886b7045e02cc342822d069a343c8b193f90e56181c375422d845a1a1635b822f01662a6461c8ab9072618f434282d90e4a062ca21422d8d6e1bc411780b3186a1aec380822d276a263235bc94b1052252c37880b31fda1cc435b89c120ee3ec41cc87ce9383252c1178a4892971bc4248822f0166252c54c8c390d0a28d44e09464946b1a140598271045e0bb451a8ab901661bc49bb838904e23db453483510cb616fca9485c1253a5652534c685016652bc1178a9905b21bc42488f4514d217cc3048c2e94d30b643ee861c946b08bc54c80b307323ec4a57494b8de2121c05982710e6244f4aa8894a93af1ce4a8f49c1938252ba4e1c2132ad5270610982d905fa19449dd8625287e1c6c37c870f2a72094c13e828519d200f47cf42fd85b2084c3d387b10e1641a417e82848de302cc74286f104262d8a378cb63016608bc5e58e8505b2303c3788b5513822e847078c2493830e2418081a90eb60e041c8825520911bc6059822f17963a1416c8c0f28661b5c8f1871b17420e4438783890352538c1bf46718c7e0e743049442845f19c437880b304e227045aa8a83045d27063388bb49297270c46c4903890e4212338c671120602cc1388731090e191c5f449038ce202cc13887310de2193424390851bb11bc6378881d1a4120a65658577158d1bc6338838d1052240c61187310de120a633880b3103a308c9fc8607138228d235dca0d0aee282235bcb2d0aee2cc2338c6850ce22074a324671a95e02cc1098c390622435455c83dd1fd902ce35d821b0d761adc3988829016629a455b834da7f2181c33840b38d6e1aec398882916ea275c059838d18260d348a4894b213e195499b87ad0f4a04c409a868f1fe22a945558edd156656740dd93f90162068c7124c13a13e02cc5ba8ab713ae0ef43d3872720d21adc35d873110520e343d1839107be0b3c64e943c97d3142469c4b75903a02ca35dc0b30d764bb45ba4bb5a0ca2dd66118c130f4e41a45ba8bb517412dd6607962716aa006c541c21121aa2d8a059ca8316ea303c2408b75174202cc5ba8c1317d21e9a609cc23077a30925f7c1bf04aa491a5f4d06918462ed65b1886921ed12060d4826509012dd610d8a828b530e3c1de83990f4e1ec4393873f24720f2416781971bae4d322d3c5a90b56169c88c45a99b1616a48b94b3f87261cda591c1592a4600e2541c0b313ae1adc35d873110522a0c55b8399193a1c8a4ebcaa90aee2ad2059c0b315062c8c84f89d70d761cc44148b3f0422572c5598cf1156d2cfe35d8731105212a455b40b39646086c05946298c8a18a2524cb3b0aee2cfa3e7cb690aee2dd2059ce85184a29245aa80b32352304c11487cf07b22ed2059ca4916aa30ec8008c252aa23a145f78be91122450c0594bef984a29245aa8e8517de2fa68fe857f17d12fbe5248c3b200255444488bef016702cc2114bef8c5a18bc1f995072451292661d90012aa20f645d08c270c5e0c14059803914922fbc5b14a49987646a45244befaaa230ec01c9001071e238444883f10ada2fbc2798197188e084489a82550c05311e2e0865b212e13fa059c0b3043e311a613c64518764004613819f0166311e2e2805f2acd30ee83d95970bf23042613c21d043e067a5d0cc2717422e62613c57721192fa64f78bca976b0e8c1ce8c3496471adc10d8c0e9573391c7f74ab3956615dc55349c3816a107c255482994e615dc53b46718c7a0e8c33887bd0e4e45841b2478585ba4ff217ed43f06260bf416c873f0df651bc88e878504a51f7610982d90f2e1e643cf870b20d21bdc39f8285287e0c4c129946f223a0bf43c2c179039238f42bb8784843702dc1c793110436434c988838f122248e408f87dd100a17141318df48fbb4c442de8d230705086e69985c104365652240c7f51cbd09ce2408273176a20a4613942d187615cc3ee482984e62ed42ba87dda9f2311a139c27318a51cde488813121f21c5483490d70e7220a48f44273964639fc5f483991b420b3c13990f70b9643648348255032e1ce44e18c4d1d9a309c9a6873684e7368473f8be904e61cde16e8ab884e739fc5f4839904e647a46d087290e3243e40988211059e1f7473d42738422368412a82731572201439b8c2721f204c46ce4da19cfe2fa41cc83c91c1e1ce4834872721f247a40988255042239ec94b81cf1b4139ee6138d9d8af639ea4e1ce7f17d20e6482e89c320ae) (ReplayFast.packedGroup 6 0x4440b5817b02ea36c4701853123723bcc465806b07d20932088c0951e16230c45981110fc503ee0e480031a9a1d0c0898ef7007a3be42d680c9a1b61a6c3708f3080071d0c0898ef701de04140838cb51dc639c41e381c91df205bc020800301f501062d6817f22b2436a004c74302263bdc07780091df207cc65a81931a9a041c7718e710b5a05fc0b280410192436c777869b078e0724aed416589663bcc294852f0c6103260c98d4d01923bc402d8ef903e632d473881131dee16b40838ee300121d0c077804121b61a7c30c876f1dfe3bf427291ef09224bdc748404181923bc473881f3196a00240898ef701a2001401f80411b623adc0b28eff0bba3bcc3738e030a6614ac0fd45dd81923bc40c98d4d1ce2041c0f98cb51df200243a180ef0a62176c701951b038e3c5a0b2c1931a9a044c77b81070d7503ee0bf8065039240e407d40c99df207cc65a81931a9a39c40bf81071dc60594064443389623bd20c9ce7103e632d401e8ef900121d0c0898ef70b5a436c0bf86970d361a8c37088611c9617747788433092212540c945dd83e632d477c803d0e86436c34b86a3059b044c78a8ef683e704146a681131dee0b34778849b03e63bcc77c8e710b5a00243a180ef1e2a1a9c35586e10ede139406591e102ea0cfe2988e02859b07cc779800901b20fc422f90951df907ce0828d4d012a39c40858ee31df200240898ef701de0b3477885dd0922125477a83f3067e578c70a855b1c9607140f9819d023218c42998e0283e712cc03585ad214e1b448c286db05ae07ca2eec1131dee12cc7388ef90e8640b43b5876921961a8c8e88535820a3534219c0ef01510b3673881051a9a044c77b849b2dd240b214ace4b0327579477a40c9820a32d4779874301de010c03e869502263bdc3a68c548013044c77b8efb0012168477c40099df6032477980091a9a064c73841d584ea1a120c9c1d5012a01ac0898ef7096a1d0c07781cb059a055486786af0ece0a5486884e5196a125424d810b1dea3bc477181931df90b360ea81131dee12d43a182cd196a042c77182a51dc210cc3b590cb0bfa23d477a44338e86044c77b80ef09ca12542fe8ef4859b072c0898ef7096a1d0c07780d9052a1dac3c084e50922125424d8ef51de2431c9be4295807a1d0c34c87ce83ab044c77b84b50e8603bc0ea8ef507de1254b3384e483ab3bfc3808ee3021601ac0ea8e710396044c77b84b50e8603bc06c860b0c1a0b3477882950ed61e0427285850922156c9be42958e86432cb5541d5996a00f4738809502263bdc3a181550d2a1f3a004c0c91de63bec0048ef5020a32d40898ef71df60a540ea8ef0852b1ed43b4876118d5075677a83ef1ce2072c0838ee300d6044c77b84b50e8603bc0ea8ee1052a37ea0eacef5020e04140898ef703aa10cc14785bd2a5110ce65a8cab0bba3ada0eac3ef02263bdc25a874327c5002673881cb020e3b8c03581131dee12d407780090d3237ec30c8724801339c40e581071dc601ac0898ef7096a03bc30c8eff0bfa3b846fd800921960752004ce71020a32d43a180090f9d07563a181131dee12d421440c983aa3bec29a84331dea032465a810b1dc60aac15287258d0a3bfa064c4331dea03240898ef7096a1d0c07787250d2a1a7c3be876f25dd1c96738803d0e861f3a219c1131dee12d43a184330ed61da434c87610e4a3b8c083810b1a9a39c465a803d0f9f436c77c472585563bf477f81131dee176c6358ef088671d0c0898ef701de139424a84931a9a3bc40838ee3055610ca29ac08503ab35340838ee302cb044c77b86191dfe3bf42eb913a810b044c77b8efb096a1d0c0778095010a380c03381d502c902160428e7088673bfc2ed8efc810b3bec0e5809502263bdc25a874301de02140b2c75f019e1d9c2ad84e50922125439240858e86044c0688065196a042c3e78465010e117c0428ef90b6a1fc440b817b2be653ac21985350a5a36c4812816517e51f3e2da88da8e87044c77b8ef908a611342238cb51de23bcc77e810b0bb63b8c30c8efe8e4b404c77a46c38d8635b2380c1130c323bda35dc6191dc5064e2fe8ee10b7a4ab475b411381de043c084810d1a9a32d401e81131dfe1aec0c9807d1a261bc4aa4419382263bfc0868cb503263be4378c45108963bc4375cefd0bb63bca0c9c1131dfe042473881930396072477d83211ddd064e34b86a302263bfc0868cb5021235340878ee303264314342c5fd1dc1064e0868cb5021235340878ef522ee3bcc0c9846108b6546c9f38ef083273bd48bb8ef31dea3be434d86e10d2e1a8c0898eff021a32d473881091a9a043c7718685032616647984685aa32176c3428ef08327043477c8e710326289429885a31df51aee0868cb51ce21ade0bf8ef88227044c77c468585b6494a089c1131de2043c77182ab021a32d403281091a9a00f404a8e7101de114486d86950d0a3bec26181cb0ebd1a16077810f021a04246a68e7102263bc465a803d08a2436c342869b0dc21a5c351869902fe019477180d901ae1adc72581c5118a431405480a703da3d6477a8ee1092209c41e384c1067e4b7c7778ef306e60fdc68a90290b7d1ade34b86a30d2a044c778810f1dc60aac0868cb500ca04246a6803d012a39c407786b720721d7c77781c71c0602a424b8ef50ac6)))) (q (q (ReplayFast.packedGroup 6 0x124b518cb4809300f46a68e710362392c0e280ad0b32000c77b810103de1b8c3b786df0d3201d402480711c223adc02f82f50b7a546a02fc491094210cc272404981963bda01ec0ad0b320124778805f196a39c401e8ef701960546078800317f6054434d8efb0dc20d0201ec16f1c9606cc738805f196a012477880ad1df2027c07885990006000401e81cd1de6112c5fd86970d361a8c37081ef1176072477d8eef0992201c4368ee1218a3b8a0e6c45b25c500f601e80f1092202a480886a71df61b8445d416f9ce2017c65a803d01e202940568599000600040cb8861037a1b7c36e86670d321a8c5fd80a9087e12447d385ba81f73bdc65a80cb88a63be202fce7101f63bdc05680491de2032c0008ef9014a166400185b50b76199c0de805f1de6111c259811f8222044e0448e028223071c36c81550db5017e02f845f0a62047c0a1808a81f702b40248ef1019600042cc800308d2044c8038e03028639c436c86df0d8e047c07d40498092032e0798e7080933be400081cd1c0601240888e4b015a1664001845117f61a6c37088611ce101260e68e03015a00040d98e7101963bcc221804909363bdc0448cb50bca404477d40498092000c00081d30223022465a40cb9ce207347018049015a166400180cb092202a435386e103de072c0b740cb9ce2012405685990006044405486a10d4e1d0437081ef0196072c77d936d2dd63bd2088c49b092e3bdc0888ef4839b02b41608049000607ec3a986a703aa3c540548ef31dee124424b8ef52026156c0888e4b039a08c2088c4c700024db477d8e710bca044427b41fb815a166400186e103e71b6473841d587d6110c0248599000623f421488f51dee032c2608ef51dfe39c47e982711836075477141d397f603c489341938db60b4c0fa417589824e4a0b7c5311df5059615180ec82ab1d348578429002a437a0a8c101000600f45fd86970d361a8c37080a9259221842488294815b02b4059411f80be047c7528148815b000c0568ef71df205440b28155028626720aac0ad1dee055477c4165800211342298ef1196a017c04641519dfa10fc77c80ad1dee144c00180010a0205447799055244a08ac65a8f5d0e8a15640aac5ad1ce1054622e9224815b02b4912411188c632d2056c0ad0002044426284f88223044421f80ad000222bc7798ef90a263bd40a88efb099213e20a8c3ef00061844738411189e602b600080ad1de6131ca2340ada44a3be400184a3093a353477a8111015a044e0c190068223127477a8e711df2124428980011c06044477e8143089608ac65a411187de000c30888f518fa3bec3a9855b0992165c81581dd01f746dc72540ad996a112c1f784b927c62fea001c0031ce102162368efc808f3154779400382d6000435b8cb50006380c0b6916d1b61002624d83328007000c6d8817b1df1000e35b8cb5011200060008d4d020a32d4089874301de011c36f86991dfa000c6338e111de216f475b4003801200046a68105196a041c77181131dee000c77d84b51ce2072c02386e119363b8410680d501ae05ac1178301015e09ba023c0011a9a03ec0838ee3020a000c77d8e710396044c77b85a5001203bc06a8c0503de0f1c0b58eef066a08ba000c0031df639c40e581131dee169425a874301de025404284e50ed21d9c3b686a30dc230140f780a902d60004023803d02aa3adc65a90371dc60b44056408582263bdc24d8ef1010a044c77b80d9092212549be8ef4810b156c73881131dee000c77d84b5001203bc06a85a50396021477781111c06160c3bd86e303de05d477c41278936539478a408580063bec0898ef7024e35340428c05078e3b8c0858cb511763be2042c0031df6072c0898ef70b4a025425a874301de1b6c371877d0ede1614272866d092a3bfc77a85fd19da02143af806b1de5049e0898ef700063bec25a800901de03540838ee31ce216940e580fb02223bbc1e38c050db61df42c14111824e072c19a81690b0605ac3bd86e303dd03ee0898ef700063bec73885a5020e3b8c0828cb50e8603bc06c8e030e261b6436f86db0d32320463381111de61864778921f0bae3bfa020c1191c05000e0898ef701f63bc40018151196a586c34a869b0e9a42bc3708c551de614c477c8e0300823bbc0e98e710b5a3cc20a8c00301f63bc40898ef701de04140a88d4d1ce23bcc2988ef91c0616b416686a70dc21b62001c0031ce2054477985311df205d4701415181f63bc40828d4d0092044c77b849b18aa1d3c3518534800705ac07d8ef10012044c77b8cb502a23bcc2598713024e484c77c83350f8a3bbc0018d4c82a314c478940fb82263bdc07d84b709661bac77f4111996a1d0c5fd80711a9a041ca8d40fb9df203ec0a88cb5022205fc7384151801218b431780d100aa054429e83f1116a232c83e4151820a353402a80090c5a18bc3a181131dee034419a81270a62542477981831b62011492c8ef507e622d483e411181f600240898ef7196a39c40888e03066a14c47798f5d0dc247840e28e4b06ea41f2088c1131dee39c42d6874301de0f84020ce71038e00243a181131dee03bc6738151236e0c540028e4b25720f1402040fb9ce23bbc07d8cb5021601541ef8ef901f632d40858ee3078e0aa40e480031a9a0254004874302263bdc06a80d10b5a) (q (ReplayFast.packedGroup 6 0x146422180c081e300040568d4d006a3bec24f84c51df200f46d8800326fe404c2478ef11de60fa473885190886184201ac49f0ac6077470a8035004606d47fa80b924d2404487740ad9df200f46d880a5008a39c407980f100123bec0568e4b0ac6401477885190226380c6f485991065044e2b181f2815b39c40788efb007a36c40048ef9022e071404281e101f61af435680ad1de21b7480286d308e903ee36f811e81e311dc078803d1b62011477c8003000203cc0e585a323e600240f7849102261b7c77890cb12263bcc23180fa81e332d4078805681f7133427b407bac4a118477e40579df23bd401e8db1196a00fc00180571dee114c03e869b0e8a01c62d0803d1b62000c28b855880af3be465a8001098a015c27c803d1b6200fc001807080af3be401e8db1196a00fc001805700e3124424f849d1a9a3bc422881d280af166477c803d1b6232d401f800300ae01ec34d874500e24af4778407180020b0c77e4057996a000407d82c31042546cacd845b05ea3bcc6a6807100ae392a07dc5991df200f46d8803f00063bc422885192bad02a601e8db1007e000c26284c71dea4b54779401584e23adc13c8ee3014a09dc15c800105dd002605480fb015232d4004803d1b62005408b8e4b1dee011400181d30922125477a83f31c2a3bec0a88e70815300240548001233a3bf2054cefd01520024000901a8153053c65a800301f61e8200ac003001200540fd80a9196a1e84138814f00c208c47718275225e3b82118c0012b65053e13880a50002053c97282768153002400096a3015108be1f98c75202502a677b80091df200540fd803d1b62011400180a9092208bc09c86b90d821b443bc82311df616842ac423187e600f46d88e152bc6392c2ad88d51ce108be00a800907e602a424880550a2608c421140a99dee002400a80f7007a36c4022800301521a9435e81390a2608bc118c46b1df9005677c80091dee00f46d880450006000477a8495002a32d4118843f2cad08c60048003007a36c40228ef71df23bd424a8015196a000492c96a31de5005622981d280133bdc7788009089a3be2004cef71de2000c01e8db11df23c5435286bd01ee14648e580150011082e298818e829f32d475b80031dc632ac6304129800200f4118805b09420fcc76f851f02523bdc77c80a32602000c1268efb0b4212d414990131bde14fc77f86011e3644c40a7820b02b64532149cefb007a36c4001855b0b2a47f446e83831c0611ec0ca832c849b0004250930107e600f470a8348825308c425084c5200a119c2e084f9190e04a20a8c5a502a108c63fb929c845f4a746a683f31de600f46d880550846124477c8e71191a443c816422b888e3be20fdc43f07e600040fd822b10423bda115c4d9087e00f463780fa83f710fc000849d2cae03ea0f9d689035d07567018175807a36c46b686c50d461264646416f9ada380a056c03d1b62045c0018ef9015a472c65a81131de1047e0008ca5098a00f46d886d52306047c771888d057a0d8a08fc03d1b62045c0e286d5033a156c0008ca502323bfc00180ff03de3be48028ef1007a36c408b8003010a472c2d186b91df61d3429881751de5046600182bf05963b8c8928eee82270fcc02a8469194102b601e8db1038a1ac477b808501f222ec2d78efb1de214c48028ef30ab6112c34e4085838a00f46d881171c06021465a80f916e616bc36a8ef1033a156c8024085807a063c7018db1022e000c8038ef12396479435c40718b3239c404a84bf00d600f46d880030002072c079909903de0a8c36f8ca50d8e07646b18e0280af166477c804d807a36c408b84bf0006412c2ad90051de2012648994b12395011e00181e103e6380a021d61b228a1ed2020c04321b500f677c80ad007a353402b800300923bc40208ef71ce206c472581c50b3204040f786df0d32586c65a86e30ede432c36d844d0b6a01c4023804d202613942498ef480e3000c0248ef100823bdc01e8d4d1ce206c472581c5015a166408081ef0dbe1a64b0d8cb50dba1b4c000855b2bd6044a026c4b709623bfc0268ef480af000c0248ef100823bdc01e8d4d1ce206c472581c5015a166408081ef0dbe1a64b0d8cb50dc61dbc36d84911df216d4252844d09ca12dc77f804d8fa217f477792051dc101060248ef1007a353473881b11c96071405685990006010465a804301f207bc36f869900fa114477c4041807a35340d88e4b036e015c05680010082131c231808b0306380c27b81190b32127c77a90111df6157425d904a808300f46a681b700ae02b40008ef3008213ac0459011030614fa020c0491de20fac77c806b007a353473881b11c96071404b81b700ae02b400080b900e20a4c97590111d6e3b8477d804d03fa244c3a7868101120102038c5990006000477180ff03de1b7c86589131df6132404284f6809300f46a68e710362392c0e280ad0002012425181cd00e2032e8058cb480e33bcc2cc800301f207bc36f86e10d3201c475b8e1108963be2038d1a709463b5c1478c871dc63b847438c9a809300f46a68e710362392c0e28097015a16640018ef7020207bc36f86e30d321dbc0248ef300d612cc84c80cb196a3aec0388e1100be0b5475b82f51dc5032e77b80491de612cc73880ad0b32000c08080011df2111c08f40498002) (ReplayFast.packedGroup 6 0x353200ac00b1dfe3be400986f1196a00548058ef0802b002c77f8ef900261bc465a8efb006a3bd42218ef3010a353429881d48027002c77f80571dde072477c8efb006a3bd404d803d1b6200040098cb5007e03e486d80bd0d2e1a6c1548ced0d461b847718d4b002a011c0ee8d4d0b5a392c1458ef70b5e469c778401380163bfc02b8eef1df6000403d806700be0aa46768ee31a96004c6a48efc802700f46d88efb00163bfc00080571dde01ec033805f19da352c0ee8e4b022e078470181c91df2000c77b80090b5a178c6a681111de2004c77940679df601ac7798067067d017e0058eff00ae3bbc77c81c9006a3bd404d86af0d461d7c36d80151a9a000c8f0805f1ded00560e4803d1b62000c00491b5224a07b41388ee3078a306a005c0571dde072477c80351dea026c01e8db1056e002c77880ad1a9a01140798009002a032c05ec0650181005601e8db1015a353407980571dde0adc0e48ef91df600d477a809b002a32d4032844b219e3bcc5b9833e802b10fc0568d4d001200f46d880f300163bc402b8eef056e072477d80351dea026c00080550116063c2988ef300d61abc77e86a3217e00548da40ad80163bc477c8efb000202b421f80f1196a01c477b84c9234e128c05e40f18002114c2258ef71de6128c0e640ad80ae3bbc15b81c91df200d477a809b007a36c40568cb500ca00fc07c80c1a0fe436a056c00b1de2015c77782b71df23bec01e800100263bcc03580ad1dee13248d384a308d202f61c7901109e902b60e480351dea026c00191c68027117c29890dc8017015c77782b703923be401a8ef5013600f46d8800307fe14640208cb50026002c0358ef3014e353404280ad09263bdc293846311ad02b601a8ef507da00f46d8804b0006100c3a486bf0271029e24b8e3c802700d477a809b1df2015c77781c9056e010465a803d1b62004c0428d4d01e6125cb1086ae810b10fc74f4013806a3bd404d8ef900ae3bbc0e482b7008232d4009807b820203cc77b8d4d00bf322c77e4013806a3bd404d81c9056e010465a83ed007a36c428c804b0006433c357925d0d7a1d1c86886db0806124424b8d4d009e55f4138912523963b8c00992eb21263b82020c06508a203e483f804080af3be477d80351dea00f46d8800103c6015c26488811dc2017c778804b0a320fb403d8cb5032a019422880f900821a5434b86990e821b9420184971a9a02744388eff1b7a3b6c0e281c70ab6392c70181af024a3984909407b807a36c477c805f1de2146477d80351dea000c000807b1dfe1f444388d4d013e125c71e81171c9501ee01e805f1df6078c00080570992220403d930d10d901ee01a8ef51dc23bc40008ee31dfa11b485f8eb7255a1c1c3b291710d0d017e02b80cb1df6078c0008057099222047708ef9006a3bd404d803d1b62000c07c805f08961bc47798eff0a620ac4a9d8e0280bf03e401e8db1007e3bec0f1800100ae13244408ee11df2436c34b86a300be353405390c504e23b8c15e923a80bf1a5c84386950dfa1a6407c803d1b6200fc03281e3000213244408ee10722000c04e91a710e2374443682711dfe0a8c77190931b7a096c9568013038a04da02bcef91df600d477a803d1b62000c0008ef7001204042d68d4d013a21c477f8057196a00fc021845321b63bc434a869f0c32016c37e876f1dc6017c05c92eb05ea09c47708eb703fa424a02bc0091a9a3be477b8efb006a3bd401e8db100f63bcc02b8ef1092603c404240579dfa11ac02b4085892622aa02bc00900ad01ee000809d10e23bfc0f184d301da0af435d40719df200f421f84472716082c77940579d3e3532026cd510d9a1d5c8fa4035807a02b46a6804d009e015c01a8ef10942117c117403580ae0fdc26680351c9601c477d81d1007a36c408b80ad1a9a3be400191cb0d721b440ce855b091e127c77b85e31ce1015e0388efb1df23bcc01e8db1006a392c08b80ad1a9a000c02481291de101360388efb006a392c0568d4d1df211dc00080571dee131424f807b1de6587c0264071815a353403884a11de202147384071899e00f46d880351c96045c0568d4d1df2000c00080711de2030405c957d004632d48e585af091e1ae405e855b23d5030601a80c0810b00f46d88ef9006a392c08b800323961af40e285e31dee03ec0f08084818300f41a44071815a04a46a64035806a3bdc77c80ad1a9a01c477d84cf0ac64dfc778803d1b62146402580c11c0639c42d68fc0818301c477d8563099e028c01e8001024a06bc0608fcf0602398487440c1815a35340388efb1ce206d42b181af099e4dfc77881dd0002028c07680351dee3be402780c1092203f413588f910e2180207ec44d007a36c428c804b07d20fdc2018ef301e31d1c3b5902c818302b46a68ef9006a3bdc0388efb1ce216b42b184cf26fe3bc4226803d1b621464001926526da0fa40608ef280e300d477b8ef90006168473881cb020207bc36f877501e23bc40fd807081e304042d08003039607bc36f8775089a01c202bccb501fa015a01ac0f10aca00040568d4d006a55040008ca501e200040568d4d006a3bec24f8ef9014611dc8fe8e710396044c08c8cb501f2015a08cc2a3009e55f401c827104be07e478d8ee104b2544c08c41138b4600f46d8800307d20fcc1fb8ef11de6))) (q (ReplayFast.packedGroup 6 0x45ea168056822b137c4af404b8096015a089d4f70a3a136427e405792c2015c2bd895e801717e400540578166015c4b041118fb6190c280922511ee2de420785f318f2259c4ac870507463ccc4ab40fd8cea560207dd3530a06499c0d892748097012cb24895c809703ec3d6868f009503ee1de896a8097257c26f86210096256c364857912c9015e946805681e314fc90a85d71ba5032e192835a819305b436140c7aa621702060c5bd22820e0a05ec0bd20ea489a05fcb6514722c3ca198aa6817b40342e240ad9ef23dcc2258cd2815318eca2140a7a0ea44bc6d24089a06a334a043c64b2ab10216133941680fb107c2068389035222d420e90450702451c0ed888080f734a493440718c9a376400d4067a21a006a02fc217043a087c0d6848d0071016e277906e80af15cc4b1404da51a02ca025c2e1125501261c780b717de2012023c39d2885010e51285471441010682b80b2802b00542e040358d06129c7ef401580a600540509323071e4c9c85540158b7e00d44488015040a180201fc5b50165005600a85bf082a11a4a7b80b2802b03342df803f010e104c204803507064c04448820503f2105422f851f00a6002ca948def09a223648e68357008238542c582a7002a2cd47bd404185da14fc04492dd1ae23ca43548f44807f16fc01a80532142034406b80cd0a3e22441028dc0806b033428f8053001616fc22f8413082a00f401a803f008242841ae913b1c55010600580cd0a3e16fc209803508be056c29f8b0d099e4df42c5867b0cd20e3c92d403f88be11a401f815b0a7e3dbc586862d099e04bc9be403f84e6014c850903701b244ec8728fe125320c7201ac5bf082a00d201ec02d0066387201ad25b00334644059401587763dec5f38cf90a8a3e62009cb351d11002e697800991ee02ca000ce71002a00246a680130002019485440018016005477b85a5020200d477a84bb0396026c0019099002a00246a680191de2016c009809d001615fc00082a3007a380c01f804700863bfc15580411dc5011e00a8ef71de608ac01a8ef507de432c00a86cb1ded010e1f891bf0bb6135432380ed0a5a18c49ac81630b8222d4103830a807f00540058ef70b4a04040e580030dbe07ba01ec2a3002a002c77b85a50202072c0018001007e3b8c01e86c70dbe423a01ec03d1ada36c2020c2a3002a00246a68001056e0ac47778ee105160f4c178403f807a36c408a800b002a3bdc2d281010396000c16b81f50dbe1b1c6a84019802600540048d4d00163bdc2d280351dea000c02190a88027002c00a8ef70b4a040401a8ef5097600f46d8843f00263bc402583ed092613943b58747114a3be2009c0191de610fc00a800b1dee16940e5803d1b62117c77c80131969006621f801500163bdc0e580351dea000c1f78ef90d961d4c37091e0802b3be400a8ef1006a3bd401e8db1001600fc725804d013612ec0e58019008232d402380490ab606bc77e838919160702026c0351dea026c00a8ef1001612ec0e58019008232d401e8db10a320fb4001843f08c618447794049802a3bc40058ef9007a36c428c85a3000601243b9804d087e1562026cef900921dcc01e8db1006a3bd400580151de212ec28c85a307da000c00085e90ab21dfc22187611de611e42639170809300d477a800b0efa17a201fc1170aba1ab473c88d4803302fc00a8019196a00fc65a8ef1007a36c40018ef9032a14642288527133100fe01e8db1002a3bc4025800b000610fc03e869b0e8a3be42d192ba803300d477a80151de20fb4005803d1b62000c00c843f08c63bcc11f8ef8803300fc701800b0afe00d401e8db10032045c72581d900e249240d74019807e380c0268ee3203a3adc06380bf002a3bc400581cb006a3bd400180491dc20ac40fe8eff0032316c370859903dd012601f8e03009a3b8c15180151de2002c01e8db10006028402b8eff056e3bbc0ef87911de6012477c4057806a3bd400584bb02c2316c0ec85991b66392a026c00105520a941558eef1dc23bfc050919a807f00d477a80151de200f46d8800b1ada00fc65a81751a9a3a7c01e8db1022a00d477a84bb000610fc231804d1de500fe815869b0d8e1b7c05f82a3007a36c400a8ef10096002c0e58003000201d403e8e01268e10fc26384fb0b32015c0fa40158016072c01e8db10006017c7018d6d0d8e40ac36f869b002a0a8c05f81ed078a402c65a803f1c010056005805f1c0600f46d88115002a10fc01a8ef50976072c04d8003212216c407c8ee32cb232d202fd00b196a017c725809f03b2019c77c4071813e000415180ed09963bfc15b82b106ee3bba033c0f900ca00d477a800b0976072c04d80030002168c05481651c51017e65a80f9007a36c403280351dea002c25d81cb0136000c2ae8f1f11aa429c36891850db60a8c0f68057878a00fe16992211dc5005677c800b039600f46d885a30196004e01f80c8801700d477a803d1b623bec77c800b097212f47798eff002a004c65a803f21b61a54857853102dd004e77d80351dea002c25c8ef309623bdc01e846300263bc42988047807a36c477c8519006a3bd40018e03031e04549c580a71a99005677c803d000210fc3788cb51dfa31c42988023031e022a009c20b200d002e77c8efb00163bfc00986f1196a005477b800900e2) (q (ReplayFast.packedGroup 6 0x7ce0f98a25016615c420d9277144507ce3648a290436289c0a88a130c6a20441de8889287a07cc3d884d90c0e281439f909d0fde0e249bd88f883e7284c1de87b10e7e16a40a8911a83bb25244c589c3126507365e182dd1529066e080819a837f086c00d411396a606fc0f98b4702262d4400d83bd0f4e41a40ee4113863617cc5a7863b0c1227dc33a857b0aea07345a48b4b200249dc0898a630b7a0bb41aa83f483e727dca16821b14c6084c0f98b3709522ca41c481df16a207be90b80b283bf18d40ea41bf93ee2d4c0df81df1a6607bc0f9c21b14c6084c40e8b51062202cc33f8b2883df27dc5a981bf03be2cdc10d8a63042612a459488831a662d242df807d1bb9077e5a381cd8af6415c5a441bf96a627dc0df8b510c6a19443d39069039a006c5a381dd842243dc59483890aea0c4c1868b4b02620bdc0d487af22620e020e6c971043634cc5318b4904263d920dfc81d13ee06fc0e68b53166e0d5443e8b4f276e4ddca9e41cd8cea2d342bb8d33169106fe5a388f7063505663fb80b280af015c58f8159159601ccafc87a70e4e0f64590800308aa2b2a0accb1f00e606fc0ac8b1c837f01cc2e486370399015e03992ed016601cc0cb8b0315d2077c58e805707b22bdc4f682e12c221e7c39f8f0d21f5065e0cb8acb16422ba4039886b037e098c3aa80b2837f18049a68607059e30b20cbcb2103ba065c3038ae905d627b20cbcae900e649a478d8601000609540cb87270e7243ec4f6419783be2c743248ae900e621ac1b49471032e0bdc318838f016e06fc0f6c5070165077e2e48ae900e609c44338b210c7607b458f8e2d0f4e1e943d887271fe21c7c39f81df159647b476286070c1e07bc001954322363fa442281cb01fe07fa0f7d26900e507b60598b2115d2077c5658d3103da34bc57b41ed8f821a3c278942d1605077e5908ae913da4edc0eec0730722345c78641dba44a02ca071c63f0c120772039c07315d2077c58e8dc314b22c8431d860929ea19c47868acb01a70c0494980b280e727b40398af701c6034c58f407394b20b6c0ef8b1d01c62c7c21f80730b8217148aa81db069e0d4c5658f81009656dc1148079196632f46fc8ee483b701cc2e081df03b608dc7c041db800201cc0ef8b1d04522b2c37480b280e710fc0ef8b1d01c62c7c83a90eb1c6e07b46fc901d00e600041148acb0f96197a039c43f03da40746fc81df20ea43ac58e80e3163e0d3c1a98acb009608a40ed85bd00e507b621f8a5905b6077c58e80e3163e07b41a783531596012c215822900f232ca0f6c1df14b20b6c58e80e3163e41943378aca83bf038c58f85f30c8237142e085bf2a52530c318850903a60fea0eec39d29e9076e21f80791d6632fa0eac6510f4e1eb438581c58d1e05967f2818b2941038e0718b1d0c6e296459086090389038e52c8b2101c618d432887ad0d1e17149a08af713da0b6cb088b0302ca489458a40e381c62c0c0e9c41b0165038e59086350922074c30086071d862bdc09680e283a7198c00d41d188124d020acc21b0036087c10e8b21077a1e947f8886b2846159c0ac857f16864fec3038f66839b19443d28ff1163a2c848d2857f00e2087410f821b0ace508a0e2d17913d906b628083fd16850676280868a82eb03ac247416f8cce323a0b6c1971f7505960e78f350b7a44c49a9416385b60b7450e416198c61bfa0adc26d075505463b88a12829f3e4467b413da7160244adb8c16826f0b6c094c2131bee50fa093ca0d17060b8456c8119166204dc5d88129024e2eba001c003027a002c5d8413d823204dc56c4119800602cc20880b32ae2140c00188a70c96361431840038166000c5d881190422044208cc13d04362e640018bb1171a04640a78baf0c6e193c3d6868f09e22eca09ecad900062ec45c68a0d023204f40a78baf14ee0b6c31b864f0f4e41a453b943f05ee1eb437c824f04a6088c03c898302a21bbc5c14151930618dc32787a720d250fc17b942a829f000c5d881190caa1e9c8348ad900062ec408c86550f4e1c2c0018bb10222084409e8649141a046418682f71cde2ea42ba8b990836086c53b82db1a1a362a09ec003029e2ec2001c13d17063a3c8328002827b04f4a168a0d16620f140948baf04522e3408c8b9909e6137c1208f188233046409ec8a7285a3afcab8413985c2584208cc139176204f4001c6430a02260c4538a0d0232000c5d7413d95b204e45d88a0d02a22ebc59886f314ee04f4abc957082a31e340944139971a15544c18139029f2cc4a16801b0422435456c4139a85a006c4538ebf2502192c2808d270a4235bc18182030b7a245c2f54137966204be059811f9fce0442001cb31045217240b5811f06b60904001411f9662047c5c182e1024f19c45d9411f80162e3403c80b30016190c0b581270a02149cadb811e82532cc45c185f305c22ecc2e0821127fa2b62093cd2f02d64d6c5068b8d00f241942808643023f50bc5cc8b31141a34bc5c688a702322ebc279822909be334465d41158c1250f207bc0f7024d044694b801a80af10549a0404b80ae25a408b804a80af047c4b2805712d634bc088942d022a257208fc64300ae14044b587db022e257c2708d2f0232259c31d83e70afe16048cc853b12c6212421641198be6353c32e85210cee10842078b4306a9) (ReplayFast.packedGroup 6 0x994131830b00720bc40a894e721c90a7682b831b2a961fdc23f9191013e051c1c781b100da140414e86030c02553c44a85391f8a580c2c882f4829b1fdc09f809f028e0e3c33481b120ae0c6caa585010cf60ccc14e8603053e18041738833029a191c812817286670e3c334867b0fee04fc04f8147063643d4132826307be0c2c01c828729ce45f2169d02522fd06762f78cd7048e09241258ccb0ba905de70d8cd902ee3e4a050c35b1f2d01b618d905717a201b49128417080e104419a80a1119d01b61698d2f20ae0c6c994819d0b2a164c78d891b239a01b2169c2d3071e1fdc9128407082202840ce82631e360ccc30184d1202a55fc0d8829c80270eec00942d39a5e46aa016c02f005a0b4a19ac03706650286050932905d50cce13182ea84c300e445a8260864b4bf414f431b8a024a4c18183050fee2de418d80a311c200e41fb960127190c6e30180a11e650bd62c588c885e30bbc30180a10072102c64942ef81462b12175c6011a3e180a169d30f0071076e6f882ae8087010c0ed42d1a292154c2c789f8859f106420488cb086e17d40d390ec8087105405940158c9610dc02185f52382007c2048419034e005481388912922034427c42cd9ede142c29e42c38c8e3efa160c3ad06f90afe6dc813c857b190c32e90bb0be632ba15dc51301650ac603495d885572afc56d42a78746018a152c0d501b21ccc0b4425fab6e097a151c57b16b50a5636480b285275734059428ba19252d20c8c1bb032231ca13bc02505b652e213ac5010ea1099e65b8cb284bf4d6c293425ba216247c7e2860084b318ec48e423f810208fc40e8978847f08fc00187e104b202cc2b88ebf1301096612c83c5047e000c4c4896d02ba0eec2cd8fb284b308fc001825904b6011c271803d05c2167c8b9425b8102190c12c857f131208fc00185811302142429b845d24ee02ca12cc25b04b2011a12dc03d04ce096c12f4267847e02ca12fc23f0006138c21f850104be50bc279425f85c2012c11f800301023d0432d9001128a3fac2bc87dc84b726244f7896d047e000c271843f0102190c1e282ed2272411c7c3825b0a8625fc12f85010b2e44149a88f95064a36aa12fc23f0006150c4bf87e11d7d096e1c780811f26196c33442598bf2020211fc23f12fa020433a85752b022602040c25912fa420c4c3898904b225f412d8267008e1eb4347933f0c0e17fc2bc800309e22614323801b0a1255fc040922504bd099e12c897d2c92097e2bd897e84b726241de898684b326244c3823f000615c44758980847f50b44bf928d047d093631c932a847f15cc4c0423185c23602023c04b008e26841188211003604444cc80b30ae64a344cd4231807a011c4d090d512e2077439d89a30c6a0c444bd83dd1316075417083c90c5625220eec7190f524d5c1864047808e0774832897083bb011c0258677007a07744a486f31c32267a0eed2ed008f262c02581dd05f2268c1ce803d05c230dc4a4839d0c7a011c1e486070e7249a4300872720f225ea0eec23f0462012c0ee838912f508fe4c58231129225c4322804b134607744bd8301007a08fc4cf8609296a1f7490b8579133908fe2f995cb018e54a489793c51336485c2b8899c83bb07744d14231807a012c4c589a30462084425483d912f508c6ae583d9133e33c44bd422f87220ce2116c3a328e508ae2cc80b2842f4934664420b84ba32ac01ec03d0faa082cb248501285a48945bc8025126a250420784df042e24fc32188f70be624f463c8705125e0e8c799892c842f48942078941285a24d4b2480250fee1f5400d83bd0f5a1f5c347864709e224f2105c937041615ec49a420b807a24dc9468573127100f601e80b283ff34bc91282a1195d00f649d942d0af224d200fc01f007907f631c917883f71a2411641f986a21aca0fac50107f904ee1c4813a83e756bc15d40178c26005a0cdc8ed033505ce323838a82db0f7c43a4157806e44da0a8c703229d02ae21f90e2808711cc8ea40418be6170a012c0411426010c012839100be190c4088a29073228141c4875b0602288c1bd81f5244a1404291814723424bf44674043804a010470b8a128083207402f4025804a010c020893280870094512805f13ca010c0558a210a02148c83281311426533c17d941b1409010e4f2816b008628a40a88a21026a15cc511927124de05b45024151804a28944f289f705f2017c32185010a76052caa58d9924de07ca055c0251841010e4f289f70086288409a857f13ca28a4405905e8087010c4f289f705f205ac0128a2500be190c91285010a4604c43a894cf07e22ee450983d11efd010e0b5802500be02acadb935b02ae149c0218e9a815705cc0b5802500be190c4f2852b0a621d442918a21008633ba012c05f004a284c1c69216804b017c012893320ae5714510858b101d00961e2805f1d4628a447b89e502d6407c1aa81f907120e3c50280ab06524b140128131299a0544642402580be23dc0b5901f004902ae0fc83c500be3a8c0b5835511ee407c75186430c0a05cc29580aa83f3485c02f41f38b02288a02fc1f3144e21a44f281f3144e287c0fc8a13003620442ba8a23145218d418881d5140a017c4e841f993ca289c0f9801b042207e45028311145107e651381f313ca006c10883dd21aa27da0fac5731441))))) (q (q (q (ReplayFast.packedGroup 6 0x49ac0d141718afe025c04c92a10e561c3c94f88470ae2492442040c3812e226446888c710fe0e8c879872d0f8615c482f9557117d00d604b80350afe05c406181af113221fc8799115183106be07a80350afe05c406181a3035e06da0d1c09701320bc441840c382e200d42bf80f5012e063c0618831105a221413181310345063e07a88351132025c04c820a818705c404b80990186049c950872713ae206a061c17101ea030c74580351066025c0c78739035e0b741e4948d07221f7c1a886291caa0834aa6418f812a04ae04c870b24d5030e07a812b01ea025c04c80c3106a082c44c40c3806a20cc04b80990682030c0c783bb10f60e74727418f812e02647268351047e07ac72040c38afe025c04c9521073218ec31e8e4f0776078c1df82c71c9a392419480c31bd900d607a833901ea013c04c8035031e39f40da889903d61f7c13083bb10f60e74796426186a23c9a105c855226a07e6109880c836b02640c7803504c202546ae81b11b6e06d43fb88bd03f20eec43f83a31e5907e60fc8855026a1f9a0dac0f5031e098404a8099006a35740d88e7d034606be1cc81b48347025c04c8847106a20c442781eb2a421f6431e81f9105d063e07a818f034606bc0018581114615e4243889c835f03d419c80f5031e068c04b809906d21c9c39c81ae836b025c04c83690e561c3c04a926a835f16042cf8579079622dc24388be8347025c04a809911a2213c458829d06d1063e01a826102e219ac0ac80f50cda06bc0d1818f106a0e6441841af873a0e8c44c41a390fe0e6443d418f81ea0ce4192818f101a0e64404418f812a02640c78899047e07ac69f418f812e02646f3928f10a905c607a812b909e22c404b8099024b21dc947882a809f025404c88d1109e22c414f8876806b098407a85fd006a013c19c81710fd2049417489291fc216b47ed4125836a19a42fe87e92566195c32d8125233e063c06b80e704d2003c62e8631025602d41328ead1d2616b47ca418f9d164b7caf3820b0aca06ba0b8c0f50bfa00d402780951b26362430c82ed1ad1013e01a85fd04c2131440f80951b2603d4745818f1b22013c279834909f5013e04a817108c20b9c1b5403581ea17f47458261067e00d4027818f81ea0ce40d18eb902e20dac304833282e31904895404f98ba17f40278c5d1e6e190c1bc404fa7f24ad48394035806a0cfc07a826105da03d419c92b3012a013c2d086191acd013e04a8d6505a635e201ac33f01ea17f413081b50362207c33483390fd20d4c02781250cb600d2092c1b12a8a063cabe93f9035d013e0d88363012616846d38e83069e05f40b88ca31be6013cabe8125035e076421a832c86c73a9c30c945286a71fa42d185a506a607e4a2983bb26c23eb21a9c5a30b4a514c6f1834f02f2467c67e434f8fb20b743f3433f81ea17f419c834f103e0cfc2d285a31fad0d3e04a80f5067217f46a285fd012a168c6c7434981ae4fe4920433f9d5616847584261867e17f407a8097012a098469e8e6b103e39943f486191cad09861308097012a207c69a8d3b0b460d02130c09704c20d0472280970b46398a1a0c0f50671098607a83390b4a13841a0826111a222dc2c093f9117d0d0641d884f27f216044204261812a0264130433f812e02645c28e53103e394407a859d0673025c04a8099118e24640938847053a4a820acc1b102b10cce2b8890a864b025404c83511aad0bd644c8e3910a909962bc88b681eb0534059407b815e068413280f500f6376a07ed5cd01f90b9e6a98d930b9a360a07ec17f01f90b4e336884f05ba234207ec0fd10aa20b490b838905ce214a07ed217071203f4ae2857f29ae025c04c82d3106a20c442782f1905e18f4a9042d3812e025404c82f1036f226443d88b12936202207ec38905a606dc09a82630ae603f445141b78712025404c81b7117a20f414f88a0836f242433a87f7244a06dc0d985bb200a10ba178ce39226a1cac109870f24d62032173c097012a0264935870921ae4a8443b42d3812a02643f387d90fbe0a7e71c829d8e561c3c9354261a4d653a462f417f8d9205fc130881d053315c44824263a51638e2130c81d122a098410d81fe84c321cc4258825012e025404c82130f72224cb139135115907fe2bc88f082ff207448a415d802602ca0a3cfe9108a42943c540b5894a12b405a82ee815b0ec41d9408b8af226a2009c5010a46057418d81ff00da415c0a3814d071e1404292808b0a4219a409f8013264e191c05692290fae0a620aec31b03fe01b482b8147029a0e3c2808525011614843348013264e1d6410e917c815b0c6c1c785010c8e594c169830a80270d7433d957f002602b42f6815d0aaa336c03c9050815b0eec1ae813119a63de4056817f1d1102b6025808121fe1fb44bb401387760d7459a8013008e012c4ca8081015a1cdc8aa91691ef5004e1dd8b351ef2334c0bf801283ff1404290813f071e051c2929057063607fc131932704c1098e280840f0a4107fe1c7801d04c20fc4a84862d11e654cc437408b811604140de414da44a415c3fb831b0a02190c3a883f1027e4004b23889f2b9607fa0a3d0570636140404f954b0fee051c09f81b1029a190c912853d07e200e444f8324829b415c18d826306b60532131c7f7027e027c0a390570636552c912847f053a) (ReplayFast.packedGroup 6 0x4d6c01080231d96371c21e8f8b0b921a943b186c7000235b411e8e1f066e14b42f3401181163a540858f45021a3e5c0778e9f1ae23e3403584b30022023c21595b700763b2c7c28f11202e09e4023802501ee0b540f34011811604347cb84b31d2a042c7a280ef1d3e05ac0418f990b5a111c01280270306387c00881c702aa064a013ce950b5a3d146b88dc7012e46d435386e105c2009a04bcf451ae202561388279268644bc765408ba30e595c2e3407d96de290c3798aae80cb01f44d48065132a1fec04586c9137e15c44dc8093890e03ec28181c30816253cb298b23041a073a045c065052a265203ec065132a15e436489be80d343dc11f406580ca541403289b9285a15cc4d94065938e019404094f9137e019404087310115019649f839900960bec61b895300ca1cdc4d4406580960e6425482e121f6084439e857b0b8a1a3c4d984152c22011a01ac06900ca0942003c07d000e00d43d386510c6e0dac3128655077a024c00d821101ea095c43b407d800e00d43d386510c6e0dac32a83bd012e026403e88770126006c10883d9013501f600380350f4e0ef44274035816e00d4385807d012a0264935882c806b1c9c385807d012a026471c8125006a49ac41840358186049401a815904224a5a0acc4910e4e38e42899069062604c40ac40c3824a1c9c71c803520d2030c9d4831b10f5049609280b7000e00d400d90690e1608449d4941b01ea20ba092c035083600d48348125042219cc189412b89062a2a092d297006903f61368b40816f004c01ac0b701fa1c9c10d88591c7200d207ec0fd042205bc092812a82df1c2c03e8095013220f413d82d9102504ae41d882d0ae621043938e391cea20c207ec727000e006c07e8125812a04ac03e40b78af61244393870b000e006c10880f5107a217471c83d91141024e00391c1285a23b42a488fe80fb001c0498651000e18d443b80070c6a18e444b80b7024a01f20a1c31b01650496003863507ba22c205bc263000e024c32a81310c6a145c3fb88fe813744d4458409380fa024c04d87a51fe2049430380b710a221dc11683d910a502de04d87a70e4e38e41ec80b6824b026c3d38727024a050a0acc89d03e622820a1c0970132214443b926906da214a092c7a70e4e38e493480b681eb025404c82828137001c3d38727013620bc07a801b022203f6416883d1c7215cc4188e75108103d63d3906904224ea4416409b8f4e1c2c04a80990506084404d40c38422006c003409b800e044414a409380fa1e9c38580950132024c40180c3013620b2061d19100ae15e410d885881271e9c1ee87271c721c2c40480c31062084c04940c38e4e38e405bc21b0d9222742bc80028127025404c827e80fb215403e8835012a026404987a70e1607e4141407d80fa001c46880b71a2e0e443fe8722816f024c3d3872705e9024e00383bd11a101f643f80070126025404c80b7106a0934386872905060bd4108801b0b8a044445e857300fa22fa05bc00710fe18e432887a70e4e0bd424088bf0ae6004c45e409b85b60a02027c07329ae012a01ac3d91139001e0038035120a15d44788573285a23ea01ac09b0e1e1cf438490d702fe001c466804f109600d404b8099124e4a8445682dd035623c42bd88fb26f61fca04dc007009e212c0bf929f1199013e0bf809b0902001c02789048137001c0bf88cd01360254456804f120a249c1cc80c311e202dc24393f91aee3b1c21740c3800e004c2bd88fa809f001c2b9801311f500d60038915053205fc00380351096013c24088ac8177050c059404f800e21cc01a884b122a098c098891103fd00d600389150532001c04b809910e600d445691350426209201ac007122a1cc40ff400782fe03f4003804f01ea00d448c88471116015c1ce82f9186e206a01ac0f5009e030c00385711082221c431803505f230dc40a4035910e0e74485400d826a33aa003c0b30fee00d4003826d012607b4a044007806a0c0406183890176003404a809907020dec0928329000e06c41918d2b1a7e291c6ae87e51ab5001e01a838906020dec07a80c3024a0d44a0b8093012a02640ac90750c02180c17584d126ee3db4730816f085602c46aa8d5b18b2001c0be834e82b300d41c4830106f604941938645012605648c780b282b300d41c48301018619146cd832329be3fec2688600824b0c041c48381012a02640ac8d56818700d409286450185049601a8093016606a48a583890a061fcc2928595194d030e1808389012606a41c0826d0b12067a027c8c7006a013c2b888be809f231c73a8264806b063c061803501ea025c04c8171009e0d4409292a107321c9c39c83c92a86068c16c884703d61f620d1c81b20ba1f4a092c09701320494427404f812e026c04c8e591e4a4acc7ba8399009d05c60618645006a03d404d8099000620c40b8839103463c947458e8d06860f1c106954d1e7d068e04a809906a208fc429880903d60b641099189223905c604b809b034639641a881711c85068e04d80990346448c9598f2105b220220d1c09b1eea0d4474c817183d608fa061c03501ea026c04a80990776030c0b88831116221ec1ce8f2b1aee0b747a682b9225905c607a80350186025c04a809902e2213c44b8393053a0d9a0b8c0f5006a030c04b809501324a84395870f02e2)) (q (ReplayFast.packedGroup 6 0x3de063912e819b193406680f6830704d40aa4171885656dc2e2401f802a1ec439f89eb05c2446c68b8ad6802b194431b83bd002a489400f89230541007e00a83bd285a59241978027003e15d45fc401f802a19541de85550aea415c4d540158ca218dc32a83bd002a060c6274015802a0e3c0b886550ca218cc1de801f2362057c1eb90ad031e04a45a1418f8a1a0e0c0df4129843e434c00d401f877a02cc0c780270ae610dc00a83bd1202019c00f81d10705005632a86510c6e0ef4326801502e219443128655077a060c0c7802727d215cc2ba8bdb15560b7451e8b1302521f748e0862108a62ffa0c7c655077a42e47e591b08307194431b8655077a271461e90b90ae6009a0bfc2cf268105f654b943f0049042e376810a802b51fc00a8c4e82e302cc70683bd0caa46c47e483bd0caa46c43288637138a3f2c9f4406184220774386879902ca09c4108816f03ba1efc030817d0c02181c3648a1d02e23ee4180822e82fb09c4108816f00c244bc898805d0d925a240b84061a0ea496c059817d225e0174030852682fb08440ee87990c02181c30d80b30c0605fc26c817c82ff121c93b8a2f082a00920bec0b326220bac0be8b61035905f617586010c06134498882110c2e58bc07382e527fe05c436480b3284234020b8ca1d0622280a0b7c58f03ba181c386809482c704440594007800e0ac20acc0071c5105560039098819f001c0674125800e19f2085c0070d6903de324830106860e441ee82ed01ee17d47a285eb1a5a03ba07bc30127a64a4471a80f70c920f74180834307224f4c948810b0b8a049429682ed1fee03bc79e8cc3089611246c5410b81ee19241ee82ed06020d0c1c893d3252216f42968ff701de3cf479d8cd50882110c85f8f6281df058c54482e113b9033607b80cd07ba0074077801b0b8a107c6ba8239132d03362ef86490602496c99280cd053633fa077c0ef07ba040c17683010bb219242ef8239262217fc085955321da1714802805509fd049618090710265042e92d80cd0536335207bc0f701df2bec0778a9481f70f245e140ef8c920f7401282ed04ee084c75e80ef0be62f0c07d86071152084c7f290490e1a0e4437b8e07044654e207dc33b1e8e0e441648e0681ef0f7407d83dd004a03bc176827702162a5c5e2858f04263af40ee85a70b7a1c343cc8f3b08fa3fac25b80f682170f741de87a70f5a1ec438586f90e7e042c1c890fb0e4629f43038095812a1802085c3010c92381c1a282230bb2093ca9c82111072006c2e2841f147d03ee1c4963d15fa2b8452883bd0c6a0b743d8943d0e7e181c1e4860103aa0e4413682111a8e006a07aca5108de0c4453840ef85da09dc7a240c3890a406205bcccf199a110c65485bd198d026e2df8d7f082a30c204cd4a114861e5c3859400812f095c7f2409584aa5002008c229002101aea5b94ab1501009e0358c4b004e002c601406b9636025403594a7156102560138c0300d62ac404a833d0ca21e9c834809718661c2c86a831321ee2dc40988135175a26ec1c48e0d03822f8c052847c812f0444845903a812b009c6018c450aee5924619406b84364fa4013806d1805009e0358c4b004e19543d39069012a025c10893a91635025e04a8a4500d6312c01386550f4e41a400d8b1b2866026a04ac06b1896025c04a8070812f2c6c5b8806b1896009c32a87a720d2084487b8bad07ba29140358c4b004e19543d686f90422025c4dd807904a60b845f14097948a01ac62580270caa1e9c8348b1b042243dc5d6809518922dc41ee8be305c229140358c4b004e19543d686f9049e088c5b887a720d243dc5d683010c6e50aa04acb710b9229140358c4b004e19543d390690132025c58d801b04362ac41ee809481332f8c58d8a4505c201ac62580270caa1ec439f87ad0df21e9c83493df21f6072404c82110426006c04dc21b1561026612790f704020acc1d483e50469025e108806b1896009c32a87a720d22c6c87b83dd175901ae03585f311ee02cc03585f30c8234cc7758c1f0af2311204ad4a3175901ae40e806a8107212421c90ea80d72c6c5f18a4505c201ac4dd8079004e022c62286750106137c60f82bf0cd23334176947705121802041c9bb17c62914170808b188a01e431087990dee094c1098082811f0e2490b408b89c607ac8b9406b948a3124013806b188a19d4a6b881d16e22f8c11482e104823ba46cb85ba80d72914013843f0b32138c0358ab105b63a3c1768f6309e650b4059406b89c616646248a45004e10fc7478be305c201ac7b19139208e165ca878b711c0a4162035c599087e086c279403b9f0e3da2013c03b004e312c2a483d4804f291401d802716e201ac6198543188a19d470c8c4916361bcc041d5cd156101ae82b803a804f2434a6b80268077291421f890d1376502c2aa85511866312c622881d0cea190c9128be31c32312451b82e1175a37541508b70804f0f6c622854311be30ca008c2db223e57e2002ce9f1ae2022c077810d02163e5c7a2802702d6020c0088183012a3a5470f8f990b5a35c40e38fd30db2001488840118116009c04180111d2a042c0868e9f1ae2371c04b91b50d4a1b1c01d8d6d1c3d00ee6b88dc7236a1a9c3708f971f321ac40e585311f39009e008808b1d2a042c7a280d901ae3a7c6b8808f0856) (q (ReplayFast.packedGroup 6 0x2f1400380cf17260c0454b8afd004a084c07a80e50e361c3c0b240e581ea52d4303821305b20594300870d0e1e095437b873d2092039462f40f584260b643cb87990f3e41a437b873f18be51bc072c39101f5033e0038a9715fa0bec012817d0426033c38d4047800e011c5a940cf8e1e0712023c025000e2bf43798a96800f001c07a805f14a2086cae68d8c800f001c02382a70049011e00380f500be011c538939f14fa182408d8211068e0e2490b93b31b51011e003805f008e0e1c90b815c808f0c5402f802500c64bb42f6400781ea017c01a8007103a29f2003c0f5000e00d45388399276e009201ad00100be19d40ae400781ea017c9cf800714fa2cdc93686750285001e012860901ea18ec02f864d276e0b8430e839107420e7c3cb87990f2a1e7c83486cf0dee1e1c7f8873f006a46949ef81130b3e191418080fb01ca0c3c3138d410ba212fc11182490c520d2c023814b03d206040038773019e15cc2ab40e58b3e00d407285d304a212fc07cc0f902f20552072c30100be191411182490c52381c023817b06c2017c072866920c2042a07dc05f062603ec12740f58c76017c07a860902de06c40df82dd0226510c1808025072252d41098799051607dc37b953901f703ec12941bf80be06c49cf816f0c1203d459b8301004a52d43cb87950e163fc4a0090b104aa08ba0d8c16f01ea06c4012860900be52d416d821302261e5c3cc879520d21bdc7f894a3061a54e48588b7b05ee088c1c893d4836305bc304863b032e0094a5a82130fba0a2c2ba857b02622e2c94d8b8882df05bc304863b00be2b440cb881d15c1065e16e95b082df017c9cf8ae10c12017c01294b50f2a07dc7f891a50b3e023c02b40fb82f2088c314804681eb009431d82290c1252d43cc87950e421e1c7f894cb0ba6469431384250afe070a060c81d00bd02be0578d171e5e3982049c3990f45017e049805f018200543d6868f0f4e1c2c07a80fb042200940abd4b5031651e207dc01b022202cc57a93f90c0e1b24a508ae081eb0094062c21302dd0306049805f262203140608211022235f46ba8a8d11b23822060c093018a017c0608a970c6a009400a87b10e7e1e9c834830d01ea0bdc1ee8a7d07c643ec11181ec818b017c0608093025200543d39069262206fc108821d03cd0306049805f14a22bf407d81bf2a2204a4988821d07060abc21d80c50b7a03040ab84851ab1031621d8c9f17e2181ca6380c481f7017c0498129262201c42fd821d0b7e0c6c0ed8af115e5017e04980fb022618e402f81970337044410881d4832f03ec02f8093032e044c2cc82dd0c7219443d588890f6212dc39f8c5f289653ec1cd819a80bf024c07d81130c7219443d387a50f621c9c7f881cd00be2a5c69880fe80bf024c07d81130c7219443d8873f078a0f642f690fb00bd065e0898093032e006c108863901f607540d84197812603ec1e280252bf21e9c3d687b120d21a3c39f93df036250cc7f585ab032d06c607d802505c2024cafc87b10e7e53ec87d83c50bda0f6454b40fb80be024c08995f901f607e457081b114f907e63d28ff10f4e1c9c0499311039a43543f682110262006c2e2811104362a341c681c10ae602c42508a8f0d1a23920e6ca5115fa0f645688291045903ee0fe95f90c0e1e9c30085ff0e1641a412a943328f2084400d8111090e2bd2049cafb03f2024c009855e812707e45fb8093026215d42af929b1801024e04981cd152a07e45fb9485062615d438d906918021c3c39c827d01f6101412a83910f6d02961c481c1014a49ac14282550422580c6a341f983f22e4404993770cf653e46008573285a2ff20fccc0d01262f0c1cc873703f22a52049c6c9180e239c2b88579016630040498bf683f33ec402f41f39f6200920f6c391010d03de32680710bf603da07ec3071b3d027e04f83890036171412d840d01f9079e18682f7055d077689782ea83af08440b241d1a0ea17020dbc0152205049e02b90f7024d044e0898ac2824b34ccb2485fa81ff47b476284c3073a0be439f871d0d220f241e593a9207e03fc0e58124835b17e477541a3aae6233a0cfcbdb15ca02541c781a300922f6400a87ad0d1e1e9c3939069033e2f4c2408b7f062243e41088131044a0954a6e9260833f55ec10d80948217196c681409594fe068c0248bd9002a1e9c3d6870b0d1e2854a5a8607012a2b92024c049035a2f5a024c0490c122f6a024c04917b20a4c53f810b16fe2854a5a819f0f2d042e0248bd9011e02ca024cbdb03460c5445c80150e461eb41c8868f00920d84180810b121e29fa085d1cf03ae0454a1d82a905be12d408583a48093068c00a87ad0d1e012453f94b5142901265bf81a3002a1e9c3938bdb15ca0c4487f82110262012400d41a3835e2f5c59d81a3045228520d1c1b7178e06bc5eb81a3177a2f6c27887990f0e1c8459d863f09be0f9c2bf86090ba2174c3138425038746bc18f41b7835e2f5c10d8a7f167628543798ae483272cec57282f9034606bc5eb864d032506d61c488f8835f06b45ec8b3b035e2b940d8d0d50fda08440988911003506be5728a7f035a2f6459d86390ca21e9c8349066835b314405941a38346002c5ec41a380ce084459d90d515c9067e83494a315c9064e2e48bd90bf64eec3d3906900520c320c7d05b1581) (ReplayFast.packedGroup 6 0x15fc5f58b6c801b00a42cc80b3001a0114014808b004d0036021800d0052007c2f98d330af22d5a006c04500521664013800d011602ca006c045008600a40f5800d004e40245b64029801a009c00f804300522dac33a8e1916da03143ca8ff12b064692014c09b001a009c00f802901a619d40678de481a7038c6204029804e003400f85f300521e1204dc09b016503168b28b6c8137007c33a8043078a4b32006c01f001a19d4800801f001a19d40228043004e299c04d8aa3019e486204dc01f0cea0af2006c0450086009c0ae8a67155a0034045c62319d501160138045129a010c4ba8ce500790116138804504362692022c94d0922004c4d2857b135900365338aa3129a00345564043878a007c3228043008a535c0d68007011601ac4a682ed13aa01e404d8aa30a9615ec66682bf1535026e4218f3281170114ae6801e808b010c0ae801f008a002c0034045955a0f14022894d00d6022a022caad003e0d4482b903300d60bb41e18f428087010c022800700fb002c00f4045808a01f41c894d3028a34cc059407d808a009c16e8271003e19141e282ed1ea60e6403e83892c7a0c04479837b0b7e17040d2826d19310116013801f0bf217cc003804501a60e6403ec119141615e43ee944e808b0b74a69833b09c618246204043803e535c2cc80270c8a06b400380450be601f40218a410c7618240cb808f1415010e16e821300f2094c37a86fb0df241a43cf873d062658448208135008501f616e803d136e084c304916509520a2c3cb823f02621c2c1c49180808b23dc00f4043a0d21c2c1428313008a15f200fc04300fa007c04d89fd142e18e44f5824d0f7e009c69880ff21cd026e03e801f0086026c59e95f90f4e41a4021807d15ce50cc540821b07b2006c10880c48137009c170807d003e0ef43d387ad0f621c2c347873f2236026c59783d914ce05941098ac881370b843c7807c803f010c04d838f215a01f400a87a720d2086c1ec812900360cd4108801f018b010c57390f71701007e03e80150f4e41a410d801b04220314170801e818b27ac87b8a0a803f01f400a87b10e7e0f241c883cf0436006c10887ad0df2094c062801f004d031603e801b042200543d39069062643dc0bc8b97010215ec4748b9e813701f400a87b10e7e1eb437c87a720d2010c035931101362a0452b89d527be0f241c880c501ea08442e285c11afa37646ba8df10c9206d4709955881eb275452b9311061a0c4c87b825305ee05e453a894d07120dec13681410442351a062c07d002a1ec439f804315020f249ef81c9107e1eb434786f90f4e41a400d8a9b042208c4310861d0626094c26d82b701f1026e03e80150f5a1a3c3d3870b013603140eb801a818b01f400a87b10e7e010c035809b079201ce1c880728137010c03e8ae7018a285a039d311002a1eb434787a70e160594a5082110c0e17146be8dd91aea18046f88649036a3a2caac404380e61b24021407381ea1b24988809b00fa01cc08d8a7507ba299c86a8211003617046be8dd91aea3e0445a872f2201046e04d86c900fa01cc01383bd0f4e1eb4059870b0d1e044408f821100c2055c4fe4073800e01cc03e40f58d92026c03e80f50236001c039c12d00e627ac8358a56823701f4013809b01ea0ef43d6868f0f4e1c2c033821113d6055c52b4113a0ea03ee17592df02ea421207ac6c900fa009c18880c18422058a04dc07d0436006c108802707b21b2404d83112ae1026e10d8057013315e4580407d80fa03d40098c3080fb01f45d5802701321b245f08aaf01ea307406084df000e026c13986090c76065a04dc5f50135030655780990d922f8416e802700fa2eac73b8fea813303d4a13407d804e03d460e807d000e137c04c82730e0a509c61886c90181026607a89071f7a30c203ec0f5014e01f49a08d25083244ba03ec0f5014e09540138aaf04e6182458c809917c20f7403e40a78c060bac1f984890046029c2e240f584362abc013890701ea44348e084131486084413984ed01f60b6c304861d0f2e1e6483486f7049e428c0a58bab21ee2c6207ac21b155e009c48381130b8a04ac10880f517564ddc08d8be10cf6016c0a58b6f0f0a2c620a5c389060239841bd88f304d60684076411b81ea2eac1c4800704362abc80783dd18862dbc58c84e314860b6c2b7943281eb044c2e28211000e086c55780f5071a403c62184e31632290c16d856f21ed03d610d81130b8a084455780f5004d044e10d8aaf004e106c0898bab01661b2458c949501eb03d458c411388364ddc483840d083e06d41c8821b155e55a452182db016619e45f0833b0316412207dc4e71b7503d65f082dd1c1d039626f8006819f1c547f895831d890306a0d942480f74c44719405f80f60fe2023c31d0c120cc201ac44d000d009600a875d08ad001e02f881d00be009447b80070be6017a003c0071782009402f8007011e2e3c02380351525011e060839903e6011a060c00718160094628805e808f017c0038af918a20096059831b018200945df804700be033c0d785f31a6615e45dd40cf90ae00960128c09008e017c2f980b30af234cc5fc4025819e044c1ce805f0166015c17c814d152230dc01240cf822600941ce89ef05c243ec39e868f0b3a1882023c007016650b45fa400780be207401a8047000e)))) (q (q (ReplayFast.packedGroup 6 0x7c4f4404d823e013400f8a3c809b09343df873b05f2047c1ce878f1d8a47b487e944b07960b8c7e882d70986072c3ff8182803f013400f414d80123a74a7f4147860249e4a0b915b09d219ea0a2cc83001104b616b83948127024c83686672b05046e00a865282330084011826f05d503e65298ae315a63fcc58440f5862a2ce45ac407d88223f0c5e4803700f90136059804d01ea1e0c07c410b8c721a4c7f440ff8c721ef43df87c30e4e1c8439f944b028d03d6059804d01ea0e7439186070f1e0b849fc955c81f318e434990f281eb0c541c4801d0352452c07a858d031a3f7207ac389135d013605994f9009a0c5407c80b301ea1e0c68440f58e4e1ce407a40f9974e15ec5ce84870436421402140f581ea15ec51990a5173903d651e90a5174d038e200800681a74ecc00440c585c20312067c18926b50316a6a90fa816f0ad42388006815713a42dd40a58eb6002204fd081082a006c93b90751f86077204dce612085022e2b98a3c808b192ca9786308083010c80e864d000e3e642de90bf1f0617ec7c984411f12175c0a94029832a00a40358294805301ac0218211005209c4022865500821e9c3d287b1007a1c9c7f8871f0e7e022c4ef89f113c618e48f68d31028e181c04cd26913c1022e32a87a7011604d469b9308811743544fd4045800e010c03582110aaa152443c90d512e501060038043005219341ae82110caa1e9c834804100f2012c87b83d9010101062158cda805319341ae8043011602640148f99000e16f48ae8cff1d7243c426384fb01ae540c9c1816d02d236bc152402980d602640218211008a067c014809b013e2b0457786550f5a1a3c3d3870b0af6055c0208ae2813f4c2438b813512dd026e54e8a4e808b01ac04c86550f5a1a3c3d390690e16010c1088165008a2aac4aa8a5d243229b2022c06b013219543d3870b0f5a1a3c021821102ca1ec439f8007013629945268045026a250a04dd0d5073a43ec4e440998c9a01ac0218211000e3ff44c781df0155022e215804280fb0814175406ba0ae50b4021864d000e004c03586c909e6022c2de807d040a081c215835b2a521804860884903321782045d42d00d61b24279864d000e149c5db835b013101ae009942d00861934003835d00d613cc0458527176e02669ad915c811713cc1ae8007081e16f403e8205040e10aca94860105d639bc86084d1205d01f6210822080d7004ca168043244a103c2108221008616f4326835d26220814101842b05da1804175951b1e8a181c10c90510e4603ba022c31323261c742aa87b1077a25da021c0450012006c088821b092215cc0248043158e299405986c903260bf44fd40438086044402280090ae601243d28ff10f4e1c9c83480b3003635f408885c50d92064c8f68ec50c0e15fc30085ff04aa127425085b906ca559c3338131037a413404f8ad48087044402280090ae601243d8873f0f4e1c9c834870b0036086c988804315562c4c5b487ed0c7202cc09886c90326187ca4582dd174e0e440524049877a17c43284045803617040e78487043639d485e820d0a124fe4748894e80872c4c9d48b68808315cc00481ab069a280a01dc9f503aa272a014c6350c722d12013c5710011007e2b98008801b07ec63b4009805200ec006835500124c2c00f400980fa001c0148009003e010c5ef803b132201045ee855109c6199c0138609008a285c8309062808b196c3bb87c6808701f40038009005200ec4c8804117ba154400f8e191a9e572c2158a1700f2042a020c01f007600a400692ce807700a4004801f001a2cf401d8bdd0cea571440080271c3215fc26c863d07ce2f7a01dc0290012007c82b8577009100a640e801e801b007c40e800d005202ca006c00d005300244608f32801b007c33a8009142e01f40038029132201e40068ae7009204d42a58fb50f6631ec9638f1d0b8900a6004801f29ae2f741a8800d17be191403e800709c600a482b815f0092009c2a182590c123e4c2bf80f11f3500a6819801e801b007c2f983db003e0024006804900fa001c50b85f315ce19144c88079026a05c463f8121258e3c74020400d8012007c2f986451a663baca0f4009804e01f4003800d003e002456483c5073a00a482b8b0b13d60b849db8b1718a217cc02b84e30a8600ec7ea402980120f1400f92cf001a015c0148b0b244a106c04c4029801a4f82004c00d078a007c432885f0052001c004862f06020c0c1828ad7008617148d48211162e38dc4f582e1008a2c2c2bd8b01043644f405a8c692b5a295c17684d904ce085ca698227016e109c8b98397295a01e40ac4045a81e2492021c00d00120c0c31788651be22c0402185bd0af62c2c3cd95fb119d010e4328301060a0c0c00f85c1018e31944658603051a103c0f740098086007c00494d703a6003400f800929ae516a021c01f00120d442e291a91c6e41c2004c00d0052001c02580090b8a08444f582e100f2094c37a86fb0e161e7c0b28a57043658445804009803e19143188029024600240999293078a0034025800713d601e41708b0b0a96333417691392a9e463410d83d9037240f47fa4009a526002400f4029801a007c32281ad1eda516a006c00d20ae00a401380b3003e0f14ae295cd0afe01ac9dc40298086009c00f80b30cea2004ae28e1909b2) (q (ReplayFast.packedGroup 6 0x232c89786011b820b2c043402380220014038811300220014038908500464c4424688d8804700140388011004603ec02080b31212361a020c011000a19340208023022242d409280fa80834c44036811080230104033801107120f64049807307b2018436493110712104c095805b09d60c640a5909d2262096a008c04100ce19341ec9311000a0204004801100fa01ec9bb80c3082604ac276867b075a06d468c804705a101ee03d80818082019c1ec8092802300141ec811b0f4e02042b990690082019c10880852c92001400f80bf23262b1c0088a54810b19341c483dd232d0206098864d07b24c440208067071241d4040937708260704a6f812b09da19ec8988dfe8103156c03dc04100ce0f641c48073814e09b46d640418712001432683d9008203dc2fd8dc10c02031c165891e80df2c145848ad3052e2b8a035c005003e2b1c56a9317161d01269d490f714bd00ee16d82e1150900a61708a60804b4c4406b80e704d632e2002c64d26220014324951102fe009400d80292ca6561c31895530706223c1759169040a44bc03d878900a6046406683dd1ebe0d7a014c025000a012400a87a720d24c440bf862f060200a4465843b007657fc00d8211000e007c326817100de0d7c2aa906280770014181802500364c440bf804900524644110402986020bdc00380150f621cfc3d6868f0f4e41a438581290d92006c108801f061a055c07c8139149d00960028049262205fc00f80290076008420f81291afa0164029805d042212b426c80430c5e0bdc68e84e900f610947af8007002a1e9c834830d022e21e403c8024808701ac32493110c6201cc021407b8c2a08ec8f3407389de19240b3852d09d232e4694826b2b69010e2778017262205fc32480432c2608ec2ef837109d1010e988809b0c0221c4078403b800a01240358017262205fca88801f008601cc01d85c51aea37c45a1803922be01ec11990950bfe12742da407ba62217146f88de104d205fc003941d0bfa01ec0af81670a5605c4274917512421fa40ce407b8f9a150429f81e307a20efa039c06b2a224c442de80730606232c1778aec80e74c440bf806b0b7a31a4324863121da0814af486010bae02dc27481672a661502035d511262216fc0638f91029e076c5a19529034e1274039404982860012021c5d904722f92020d0751ae900a60fa807a800b020403580b3000a19e48188043001a020400280290b7a496c83a8041040a44c40248017095619fc2fe830b23ce425428e40498086081433c80490bfe19fc96f80eb0b6e162c24740498cfe0b12020c04320ea00143008603055a185402082ff091d010633c9311201e0e9c05540298cf201ac2df80c723220744a948423093a16ea002c01f0102001c006864d06ae010401480052a3633746cb84531f2d00a6040806b000e007c020854900921ec439f87ad0df219341ab8043042216f404280290c02175c7738cff04a63a7c04a8c88805301ac003854900921ec439f864d06ae08148988095225e1e240298028812b01ac00385490326007c3268f0f226643ea042c5bd000e0bb414380851a36180a020c64d06ae007c0408007008600347cc85bd008245746cb9548810b553c64a8cfe8103019c5ea82030a3d01be326808121ee012a036d0751a01007e00f806f004f01b418d806a803f009c00d8085003e1664516809383520182013c01f004e021400f85990e61021600f859901665924049801b0422021400f806b002a1e9c83490f706dd024e042801f0822106c00385c50a9e33ca042c01f0c9a01bc042821b0822106c699806b0b8a17ec32485711d5e0022042d585003d01be115801e809b0f34004403ba62201c46ba8d7d02b6265a00fc03b0d92007c026838f0436006c0378301010a06a41c0913103790216004804d04360e3c00d821f043a0844856801f002a1e9c83485750ae6279c51583130262068a037c04d0436006c108806f009a00ec10d801b043e087471f8150809b00ec00f80150f4e41a4026801b04220214037955305ee0c344f189f103be2722042d4f928360532037c01f002a1e9c83480090aea279c87b8a0680c30e242c391c8809b00ec00f864d009a0e2403784eb213a47046ec8221225e0182037c01f0076013473a830107120074326806f25225444ac38085019a0d7c0af814108fe00e411c85411cc2411402d88190b7a083a042c30125224ddc1c4801d0c9a17047188205034e051c039c5290b6901be026801d0c9a17ec6ec801f07120c04718820500c302146e0404d803e00543d8873f065600ec00f804d00c2007c01d8015009a1ec439f87ad0d1e1e9c834806f143a209c5088feb18be5284a2590f9025a044425b81010392060c5bb406f8076007c31a80731406044404a857300de002485c893080e7007c00a87b10e7e1934039944a809b00543d28ff10f4e1c9c83489cf13ba024c4e6403b803e00543d390690c9a00eca3a80c1024d00ee00f8057002a1e9c83483dd0006030487b401f803e1b2408f8056803f00ec00f931104360f6400d8211009a00ac828825508b202644ef85cb13e502663c990d513c2026407f822c8133181c0858098823f04bc4ff409fac9201aa00fc01f0077278c4fa8fe70085007e00f8a010c6a010c108803a809b01ac208809e803f18e402689c90336) (ReplayFast.packedGroup 6 0x2600493110712003c092929720ea292c764400f8012006c364800f0022069498885012bf61e74006401b80220014a16857500f601f402487852836021200bc033006e003601c826d0c02180c26885ce800b01bc0048389013a0204176809900ce016c02e809f000a22d41808589004e0d5c1ba806a800b00241c4809d0102006c037808923820bb4021800501aa06841db80610b120d5c006808d19550016004809d010200141c4806f002e016c01283b5252213a484e814b1ff216d405883210159009601283c080870024037805d05da02640338043004e0d5c035c39d1e71010e004809d01020014037809f0112016c043823900d601fc02184ac813f41d4a44408980120e24037805d00ce026400d809f276e19c41c88089004d02762ba801080df1b24002405f8af601b2002c0b30012016c002800900bd00161c480cd000a14941c480cd013a03f470581ba803b0054023800900da0e2416d801d013e18ec30480b30d92067ca218671072201bc044c30106f64c1c043401d802200240368047002a02cc364819f0aea022416d838900e204b49fe87dd00de3faca50864909b2181c84e80ad034a04840dd4011819a0042007d39d00120e2400780d9003a06ec9aa80a306fa02ec00b91bb01d22c3429f40a3802e18bc31680e9161a14da00ec0d900120e242419354801f00241c48011262206f42c4801d103e003c05881050b9e0fdc1f980b6801f0e2407e800f0172030c18480b4803b0e2498885890022007407d83af03c206d4060874a803b0e2498881bb0b1203f400e84af0c060dcc31886470e9500761c49311037a06ec2c4801d020e035407e837d07be0c243f581730e9500760049311019203b405c80c3075a0c2445a874b017e07940a440118022028c06880db01ba037c00e80f70d9226f2008c3890cd2032400880eb01ee135c2ff40c9871209acb18837e802302741c480fd037a06ec2c488ef116a00e41c08011023a04ec6b081e300020414090820904b9027606480e701e501ae206841f11dd017e2b8806a801305748c880090342017c6a183b5013a3c3c17992690642330202fc013121e05740048301019a464402f87bf24d2181c2b98047033e47b4037405f8e32057405582f7001246449ba801d00bd00260098ddf001215d409740098262031c004413182ba46443fa412989e6026c0948f8e825f15cc04440f7819a03da074c0e901b2037c46940d381a616da096c07100da084c00a412b9a0e33ec64b41299f2a157472d41279ffe0d7208fc4152199045e3328001022e401c66e91131f31045e7cb866500023e642da9153022e14c47c6411b98ae044c12541198c0e03c42ff4007884e001a08bc447000d045622280068227112c0034111889e001a03bc077000d042e228800680f301e400341038a96001a080c443000d03fe2a1800681f7156c2cb40f98ab63fd2004c569001103de2b5800881e715b400440f1890e0022075c48b0011039e246800881a7162c00440cd83520022064c50f0011031e284800881870e1416040af81e6032204ec09d015d030632383d6817f141482740ada62228fa055c21b00fa004c053c57b00e10196024857b008d00060008064813f0004139409b80023f8a04cc001020502560008b34812700045c3408980023052042c00116b902060008aa080fb0004583407b80022f3a039c00115b901c60008b1080df00045b3406d80022aa2035c0011569019e0008a8680bb000455e405b8002213202cc00117d901260008c2a808f000461f404180022e6a018c00114f100ae0008ba4804f000453540238002283a00fc0011461006e00089da8033000450d4015800228ea008d1fd001100162818008800715cc06940018046000c00080191626004403580150f4a3fc43d6868f000a2c3c56a821b15fe18248e78297287651742bf819f09b2248402b40038006006601380228007006400080230436006c1088011000a007c1888ba30056000c3648031033d00ae00c8005036e1eb434780010022008c10d801b04220c445ca8cf51745006600080230436006c1088011000a06dc3d39069002651b2000c2bb000200543d28ff10046086c00880050d9200642bd806e8033000400a87a720d2008c10d801b04221b24015828f071e38bc0e040018046000428980188003008c002821b0036007c326802b06ae0a1c02480010bf61c42000c43f0092007c02080050046086c00d8e370c9a0d5c0008229036e1eb437c802b051e0a1ca31821104e2004402382e104a6357c3d0854d27da0aac1cc8ace8093008c002821b003638dc32683570002007c0208229042200440c78b4506222c9a023c023000a086c00d8e370c9a0d5c000801f008208a4015828700220eec79c879305c22d12020c023000a086c00d8e370c9a0d5c000802b051e0a1c00883bb003e2ccc0448d6b1ef617ec2de846d08ca3dc47bb85111ee500c617081148047008c04f82950c9a008c00281b70f5a1a3c3d390690e1601c410882410022007c1ab800102ae012452d82291499008e0208011000a4c4403890850046240c241925b008e0e3401892c7038244c46e080e71fea06ea018c38d0062208c07680ad2a9e3d82023c00500e2496c00880231206011c010805d00b2445c07384dc808f00440028071004644f411b93110c9a))) (q (ReplayFast.packedGroup 6 0x3fc00b81010a3200f46e580350862373200bcdc91c42005c6b94009805601f4235901b0082015406880090599010e74d8da30a323a5c2de80431cda091c7394051803600ac0b5805102663a6c6d180871d2d006e000802b01d2006c01d805f00da01cc4e98a3926ee18ec3048197141101b6000806c811b0004046870480db15cc03680b2815f02bc18985170a363b042de8f56815f0004059871b0d1e0224310403b807600aa038c57b00e102b6566839d00d502ae0008065159e006c6ea8b25019a02ca04ec001016603341518001016603345b240978092019c16d808f80f23332046c0b30113136400f40878a32000405a4015819e0052042c187002901fe044801480fb01fc00a407b809204d4022406980d2012a02cc73500e5014e03c8c7b18da040c05a403b802a0214800403980ba084c03d403785ba0b844e44033800201ca017c03b13b20b7402c4029a30e4c9483a925b00a6002401c4021846e4f6200bc1c7015d0026004810d01b9003e0008028801300040078009005e036401b843d016e4ddc010803301b2035c040801709e500be608802f01bd005e30b80ac801300040598009011a008401980010292035403680f9002e0642036c08101a5005e277801e8013007400080810b76035406b806d01b200dc007843d021e13bc05d8c11001202ac04b809900fa038c16d801680fb023c04e8b5e805f13bc0594017998e3d540898f56801f017c03e800f204a1702007c07d0066008400780870102199c06a8001018e03e400b84f3021207040a4826d0196030200bc0d5006603e403e80870cce00bc010826d002e0304058906f0196048c0e0400f8c5e021c33381bb037a04240589003016e14a40cc800f018d03a6042801481cf02049138bb90b65037e00f80b281bb007c00e4029810202ca009c013005100ee009803a811f004c07a4005811e001206dc013031d03366288004809f013c00240cb87b60012064c0132631030e00980ee8183004c12d40bf8026058205dcc3b000902e60099046816b004c64440ab80264142053c01318c5028e00991388143407c002409d80262ce204dc013166502660098a6e812f004c67c4095802651da049c01324410236a6b800481175714002408986a20012043c65d0009021632d8004810319d4002407f8cb2001203ec641000901ee00989f480e7004c0cf407180262f32037c013077501b600983b880d7004c57540678026278a032c01315dd0186009899280bf17cc002405d8026298202dc01305d901660098a18809b17e400240498026293a023c0131511011600989468057000401580b28087001480d80d70be6090a020c005203603642f9921e807b38640024031860223cc2b980cc805b08ac00f8056805723dc002401f9002001200dc01b1a16006c00f8e3a8047001433a8e190bfe1a345868eb50f91007e00980050cea002c00f813d007a287470c802713ba03bc176809f21d6008c64288010b6e13649bb94d320a2198429580448047004c002802713ba03bc00586751c3228748b981f709b2181c01185ff0836022c0784027ab9a001200fc7bb003e28f2011c4ad094a3a7c42480b68017002c002401f800a004c00f89f129ae280433a8a1d26ee284459f80ef05da004c1dd90511ea214547a4401f800a004ca6b8a0113e219d450e88010946023c50883bb20a240044ee80ef05da592c99786d68037000451e401980260bb47ab4015800a3a8c00e4013903a0012007c12b0ff20444007401182423c72004c009002233840858fa88023040408a8ce280133e9466f81131f410016000829500320194004801300be002400280190036004c008857b073202ac00f87390029007e1c78b7c802b0e6487d8014802700440048005003201f4020808107320e3c5be873921f6007a004c0090023067c00c801080130064009800900360e647d88026803700ac2bd80408027004c00cc0090436006400d80708033086c0048019003601b200cc21b0046002400c90f720d21ce4016801b8ae6006a00cc0310046084c00c839905ba3fcc19d8739048a1c9cab740318166166401182fb0436124402c804700ba0b742b980f10c0617fc12a860703e2025c62f83c9042a18740e487970e164eac595926a805b086c0118047033e3fcc0364023801200ac10d8009012600c416e80730922008c3ee857302321872013c0150af6007a00dc0f1009a180c85e8b0d041a006a012c0010455007600080b28037031c9b34013814e01f2008c57b00f5003e7338fd90aba3f32000c7f7285a489400790570002592418d85bd0022028408f811706b2049a008c00f2c920c6c26c809b29ee0d7408b400180225924007831b20ae4a5c00480010d9213cc04d801a8003003c00096490025006e000825f06b605da009c31b07760d7404a935b1f8d004694b800f0026594c008818501950046008831b023a004c32386672c92003c82b81b32372484c13a8837028a226c0944013801e45f2008d22508360c6c00890572371004606a81d900264d52007c00f20ae34bc321831b0a0232b2007d0570c860c6c70c85f30586199c3fb93650b7e170401687d6801b03943104009801200742b9801080130024108879b26221714210929700220e2400781bb027e0032007c00904224c442e28421252e1e6c00881a50019) (q (ReplayFast.packedGroup 5 0xc00d8007018600ac02d82130de602bc5b440038036002430485c90032002c009807f000602a41c88399002200c411f40118206008a001c001005601f402d800b000e029c001813500a600940088eec8027006400b802105b2004a010c00f0032001c30480a90042084c9bb8dfc804300ac004805b015e001a00cc0190722023200cc01700121824003802b00b6008402e803905b60a2c28d8517003216f4760402180121824003807f004204d403d80bf042618742b98797014a41a403440218002016c00585c9000e00a41088213008a040c03c80210006014c682824b299251a2014c007004a0a2c02240258002016c00585c9020601e4010800300a632c4a64925b264a216a00bc0070de6003c031831526ee0262004c01b00020024039802514e6005c0594025801e4dda004c00119e201ca003c01b00160004016800101660024015805f05c200d4012800700fe012c04780b901460254087888d0c01001e003802b00be00a45924025807e00aa011c0790043008404a96551a0900867b58e231999001e2e4803500120b840158037009a001c01180211ed5008e00080b90146032407080de800f00241708035007a3ba41148007159e01fc0258171011d001e015803500120b8401b8f6b0b92009402b80831eb6001c011962f1ea217f479180170742397403b8ccd003e00fe85f900b0b8900f60128057004e016a01bc02b00120b8401280570102172401a8607009a008c3008849260e00dcaa780930b7500de77485cd1eb500d60008009007600ac0268037007a2c4c01a810300ae013c055800515bd00f601d802b00be002401e807f0ac2000401e807f0056017c026803f161e00a407f8056807f002400b801c807b000401d80090056017c026804b1b6a040c52a8017161d00d60008b13009a03fa014c009015a0224062401785b218ec30490230f2a022c7f888e28013002c000803b0092019c16d802b00be01ac02d807300ca408c3cc87950dee3fc48d2857f0012094406d807f0096040c04b8d11007d002601d804900ce00ac02f806b05b6019481187990dee002410887870c1218ec02d807500f2092402585d300fe1094120811a801300ec024806705b600ac02f8253049e01e406d807f0095000e001802b009a0052001c00100360b8416d80030722030c02c802b009a017c017860900c6004c03f80bf012201ec081913b1bd5000e0158009009a00ac014800300fe04cc2e2400380360b6c04c800100060162004c00100b2006c0158051017e01fc04280430012373c71381c700163a7c0148d7b1da609e41708316801300ac02680010012016401580e91d3e) (ReplayFast.packedGroup 4 0xb000e0074000807f0056017c001821b000a007c017805b013601bc05e8008800f00ac02f8003000e01c40194007803a009c006802b00be000c008839d000e2aea006c00f000201fc001809c800f001c00d8213001e0b84015805f000617dca198c290e361a3c00640118056017c001800f000e000403f801b21f6031439c80e520d22d6ca198a9e801f006c170800100fe0074015805f0006086c02d809f01ce001404d806f001300747a88f4b0202044c7a4800f19890006015805f0006002400880010436269a000c0030056017c004857b0001004600180070036018417080010056016c4a88213015d0026015805f00060024019803b005e004a004c007003601e400e802b00be000c17080130076004409b82fb000a0022009c007003604d4081803b00b6004a007c00f2b9d000600089b080230004553400980022e8a001c0010166009c000800900fe000c00d800700b6030c0088aab12aa002c09a8103002736fc00a808e8023000400380030036002403f80c3042600ac02d800b00221c6c39e8313002604d40398c5f0166536c050808e8027000400380c300b600ac05789b480231c3c34781568013003c001801b0186002453680471baa4ddc53d40098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39439 : (runProg 6 (evenMask 217) (s39439,get4 s39439 0) p39439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h80 h84 h90 h107 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4122 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R (R Z5101 u84 84) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1723,Z5685,Z1723,Z1723⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7211 u108 108),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z166,Z4322,Z166,Z166⟩,⟨(R (R Z1100 u30 30) u54 54),Z5239,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1899,(R Z6749 u80 80),Z1899,Z1899⟩,⟨Z3319,(R Z7437 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R Z4588 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R Z5365 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6877,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3521,Z7597,Z3521,Z3521⟩⟩,⟨⟨(R Z570 u28 28),Z4818,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1498 u125 125),Z5513,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2404,Z7017,Z2404,Z2404⟩,⟨Z3753,(R Z7743 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4172 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5128 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u114 Z1758 114),Z5733,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7257,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4383,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u118 118),Z5266,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1957,(R Z6786 u80 80),Z1957,Z1957⟩,⟨Z3372,(R (R Z7464 u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R Z4707 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R (R Z5402 u90 90) u127 127),Z1368,Z1368⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6896,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3575,Z7637,Z3575,Z3575⟩⟩,⟨⟨(R u78 Z628 78),Z4847,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1563,Z5544,Z1563,Z1563⟩,⟨Z2459,(R (R Z7072 u28 28) u80 80),Z2459,Z2459⟩,⟨Z3833,Z7769,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4223,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5167 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,Z5818,Z1819,Z1819⟩,⟨(R u121 Z3046 121),(R Z7295 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4440,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R Z5314 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z6825 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3420,(R Z7518 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4767 u84 84) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨(R u107 Z2241 107),(R (R Z6942 u80 80) u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3620,(R Z7692 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4888 u127 127),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R Z1604 u127 127),Z5593,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z7126 u52 52),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3884,(R Z7815 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4282 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,Z5209,Z1054,Z1054⟩,⟨Z1850,(R Z6727 u108 108),Z1850,Z1850⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7381 u52 52),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z4494,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1200 56),(R Z5340 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2044 56),Z6849,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3472,(R Z7568 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z531,(R Z4789 u90 90),Z531,Z531⟩,⟨Z1447,Z5465,Z1447,Z1447⟩,⟨Z2334,Z6983,Z2334,Z2334⟩,⟨Z3663,Z7717,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5074 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1655 u80 80),Z5630,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2656,Z7158,Z2656,Z2656⟩,⟨Z3996,(R (R Z7851 u52 52) u108 108),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4135 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5105 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u114 Z1741 114),(R Z5692 u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u56 Z2830 56),Z7231,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R Z188 u84 84),Z4342,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1104,(R Z5246 u127 127),Z1104,Z1104⟩,⟨(R u117 Z1909 117),Z6755,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z3326,(R (R Z7444 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),(R Z4646 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R Z5372 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6884,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3527,(R Z7603 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z586,(R Z4825 u127 127),Z586,Z586⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5522,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2427 u43 43),Z7028,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3762,(R (R Z7750 u28 28) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4186 u84 84) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z5137 u84 84) u127 127),Z926,Z926⟩,⟨(R Z1787 u43 43),(R Z5746 u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7263 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z269 u14 14),Z4403,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6795,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3378,(R (R Z7481 u52 52) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R Z4751 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5419,Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z6900,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3593,(R (R Z7650 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z635 78),Z4857,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1579,Z5559,Z1579,Z1579⟩,⟨(R u46 Z2467 46),(R (R Z7078 u80 80) u108 108),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3860,(R Z7778 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4235,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨Z1825,(R Z5831 u127 127),Z1825,Z1825⟩,⟨(R u121 Z3059 121),Z7320,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4450,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5319 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z6832,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3427,(R (R Z7527 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z490 u90 90),Z4772,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1392,Z5444,Z1392,Z1392⟩,⟨Z2256,Z6952,Z2256,Z2256⟩,⟨Z3637,Z7697,Z3637,Z3637⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5057 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5600,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7137,Z2613,Z2613⟩,⟨Z3923,(R (R Z7828 u52 52) u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4286 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),Z5215,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1857,Z6734,Z1857,Z1857⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z7393 u52 52) u108 108),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4509 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R Z5345 u90 90),Z1222,Z1222⟩,⟨Z2058,Z6857,Z2058,Z2058⟩,⟨Z3498,(R Z7584 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z540,(R Z4797 u90 90),Z540,Z540⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5472 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6989,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3690,(R (R Z7728 u52 52) u108 108),Z3690,Z3690⟩⟩,⟨⟨Z775,(R (R Z5078 u84 84) u90 90),Z775,Z775⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨(R Z2660 u113 113),(R (R Z7168 u52 52) u108 108),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4144 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5114 u84 84) u127 127),Z864,Z864⟩,⟨Z1749,Z5710,Z1749,Z1749⟩,⟨(R Z2851 u53 53),(R Z7244 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z192 u84 84),Z4362,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1113,Z5251,Z1113,Z1113⟩,⟨Z1924,(R Z6760 u108 108),Z1924,Z1924⟩,⟨Z3339,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z386 u80 80),Z4655,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5380 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),Z6888,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3547,Z7613,Z3547,Z3547⟩⟩,⟨⟨(R Z596 u108 108),Z4830,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1553,Z5530,Z1553,Z1553⟩,⟨(R u107 Z2434 107),(R Z7034 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3823,(R (R Z7755 u28 28) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4199,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5146 u84 84),Z940,Z940⟩,⟨(R Z1791 u43 43),Z5766,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7274 u108 108),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4419 u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1145 7),(R Z5291 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R Z6802 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3385,(R (R Z7485 u80 80) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z440,(R Z4755 u84 84),Z440,Z440⟩,⟨Z1377,Z5424,Z1377,Z1377⟩,⟨(R u107 Z2233 107),(R Z6913 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3609,Z7668,Z3609,Z3609⟩⟩,⟨⟨(R u78 Z683 78),Z4863,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1584,Z5570,Z1584,Z1584⟩,⟨Z2488,(R Z7097 u28 28),Z2488,Z2488⟩,⟨Z3864,(R Z7791 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4255 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5196 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1833,(R Z5852 u127 127),Z1833,Z1833⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7338,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4467 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,(R Z5328 u90 90),Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z6838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3441,Z7534,Z3441,Z3441⟩⟩,⟨⟨(R Z515 u43 43),Z4779,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1430,Z5452,Z1430,Z1430⟩,⟨Z2260,Z6964,Z2260,Z2260⟩,⟨Z3645,(R Z7701 u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z5061 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,(R Z5607 u127 127),Z1633,Z1633⟩,⟨(R Z2635 u52 52),(R Z7143 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z3978 u84 84),(R (R Z7838 u52 52) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5223,Z1076,Z1076⟩,⟨(R Z1866 u108 108),Z6739,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7413 u28 28) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4547,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R Z5352 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2074,Z6863,Z2074,Z2074⟩,⟨Z3505,(R Z7589 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z550,Z4801,Z550,Z550⟩,⟨Z1476,(R Z5487 u127 127),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z6999 u28 28) u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3708,(R Z7733 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z781 u14 14),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u65 Z1689 65),Z5655,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2665 u113 113),(R Z7191 u80 80),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4162 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u50 50),(R Z5122 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u114 Z1754 114),Z5725,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u56 Z2888 56),(R Z7250 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4371,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u118 118),Z5258,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u46 Z1933 46),(R Z6782 u80 80),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z3353,(R Z7455 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),(R Z4671 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5395 u90 90),Z1358,Z1358⟩,⟨Z2151,Z6892,Z2151,Z2151⟩,⟨Z3566,(R Z7623 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z615,Z4839,Z615,Z615⟩,⟨Z1557,Z5535,Z1557,Z1557⟩,⟨Z2454,(R Z7043 u28 28),Z2454,Z2454⟩,⟨Z3828,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R Z5152 u84 84),Z958,Z958⟩,⟨(R u107 Z1802 107),(R Z5773 u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z3022 57),(R Z7283 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,Z4429,Z296,Z296⟩,⟨(R u71 Z1158 71),Z5305,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z6811,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3412,Z7494,Z3412,Z3412⟩⟩,⟨⟨(R Z462 u14 14),(R Z4760 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1384,Z5432,Z1384,Z1384⟩,⟨(R (R u107 Z2237 107) u108 108),Z6926,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3615,(R Z7688 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4881,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1600,(R Z5586 u127 127),Z1600,Z1600⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7116 u52 52),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3880,(R Z7806 u52 52),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4271 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R Z5201 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1844 u52 52),Z6719,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z3106,(R Z7356 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z322 71),Z4474,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1193,(R Z5333 u90 90),Z1193,Z1193⟩,⟨Z2030,(R Z6843 u28 28),Z2030,Z2030⟩,⟨Z3449,(R Z7548 u108 108),Z3449,Z3449⟩⟩,⟨⟨Z522,(R Z4785 u90 90),Z522,Z522⟩,⟨(R Z1443 u90 90),Z5457,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2264 u43 43),Z6976,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3653,Z7713,Z3653,Z3653⟩⟩,⟨⟨(R u71 Z742 71),(R Z5068 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,Z5615,Z1641,Z1641⟩,⟨Z2646,Z7153,Z2646,Z2646⟩,⟨Z3983,(R Z7846 u52 52),Z3983,Z3983⟩⟩⟩,⟨⟨⟨Z161,Z4314,Z161,Z161⟩,⟨Z1088,Z5233,Z1088,Z1088⟩,⟨Z1893,Z6743,Z1893,Z1893⟩,⟨(R u126 Z3306 126),(R (R Z7419 u80 80) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4582,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5358 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u120 120),(R Z6870 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3512,(R (R Z7593 u28 28) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z557,Z4813,Z557,Z557⟩,⟨Z1490,(R Z5508 u127 127),Z1490,Z1490⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7004,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3732,(R (R Z7737 u28 28) u108 108),Z3732,Z3732⟩⟩,⟨⟨Z811,(R Z5091 u84 84),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5662 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2706 114),(R Z7197 u80 80),(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4127 u84 84) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5102 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z5686 u127 127),Z1734,Z1734⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7217 u28 28),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z178,Z4324,Z178,Z178⟩,⟨(R (R Z1101 u30 30) u54 54),Z5240,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1900 117),Z6750,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z3321,(R Z7439 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),Z4631,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5366 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R (R Z6879 u52 52) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3522,Z7598,Z3522,Z3522⟩⟩,⟨⟨Z574,Z4819,Z574,Z574⟩,⟨(R Z1499 u125 125),Z5514,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2423 u43 43),Z7019,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3754,(R (R Z7744 u28 28) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4182 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5130 u84 84),Z917,Z917⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨(R u57 Z2940 57),Z7258,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4391,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5269,Z1129,Z1129⟩,⟨Z1963,(R Z6788 u80 80),Z1963,Z1963⟩,⟨Z3373,(R (R Z7470 u80 80) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R Z4708 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5410 u90 90),Z1369,Z1369⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6897 u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3579,(R Z7639 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z629 78),(R Z4848 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1566,Z5546,Z1566,Z1566⟩,⟨Z2461,(R Z7073 u80 80),Z2461,Z2461⟩,⟨Z3854,Z7771,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5170 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,Z5821,Z1820,Z1820⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7301 u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4441,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5315 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z6829 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3422,(R Z7522 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z479 78),Z4769,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨Z2253,(R (R Z6944 u52 52) u80 80),Z2253,Z2253⟩,⟨Z3632,(R (R Z7693 u28 28) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z705,Z4896,Z705,Z705⟩,⟨(R Z1605 u127 127),Z5596,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z7128 u28 28),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3886,(R Z7821 u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R Z4283 u90 90),Z88,Z88⟩,⟨(R u117 Z1056 117),Z5210,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1851,Z6731,Z1851,Z1851⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7388 u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z4495,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1202 56),(R Z5341 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2047 56),(R Z6852 u108 108),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3475,(R Z7578 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u107 Z532 107),(R Z4791 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1461,Z5466,Z1461,Z1461⟩,⟨Z2336,Z6985,Z2336,Z2336⟩,⟨Z3665,(R Z7723 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5075 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u80 80),(R Z5631 u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2657,(R Z7163 u108 108),Z2657,Z2657⟩,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4138 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R Z5107 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z5701 u127 127),Z1743,Z1743⟩,⟨(R u56 Z2832 56),(R Z7236 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z189,Z4343,Z189,Z189⟩,⟨Z1105,Z5247,Z1105,Z1105⟩,⟨(R u117 Z1911 117),Z6756,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3328,(R (R Z7446 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z366 71),(R Z4647 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1282 u90 90),(R Z5374 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6885,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3528,Z7605,Z3528,Z3528⟩⟩,⟨⟨(R Z593 u80 80),Z4826,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u126 Z1541 126),Z5524,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),(R Z7031 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3763,(R Z7751 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4187 u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,(R Z5138 u84 84),Z928,Z928⟩,⟨Z1788,(R Z5752 u127 127),Z1788,Z1788⟩,⟨(R u121 Z2956 121),Z7265,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z270,Z4414,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5276 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6796 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3380,(R Z7482 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4752 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1374,Z5420,Z1374,Z1374⟩,⟨(R u107 Z2228 107),Z6905,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3594,Z7654,Z3594,Z3594⟩⟩,⟨⟨Z641,(R Z4858 u127 127),Z641,Z641⟩,⟨Z1580,Z5564,Z1580,Z1580⟩,⟨(R u46 Z2469 46),(R (R Z7080 u52 52) u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3861,(R Z7780 u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R (R Z5177 u84 84) u127 127),Z976,Z976⟩,⟨Z1827,(R Z5837 u127 127),Z1827,Z1827⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4462,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5320 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z6834,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3428,(R (R Z7529 u28 28) u52 52),Z3428,Z3428⟩⟩,⟨⟨Z493,Z4774,Z493,Z493⟩,⟨Z1393,Z5446,Z1393,Z1393⟩,⟨Z2257,(R Z6955 u108 108),Z2257,Z2257⟩,⟨Z3641,Z7698,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R Z5058 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5601,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z7138,Z2629,Z2629⟩,⟨Z3955,(R Z7832 u52 52),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4288 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),Z5220,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1860,Z6735,Z1860,Z1860⟩,⟨Z3230,Z7396,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z332 71),(R Z4510 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5347 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2067,Z6858,Z2067,Z2067⟩,⟨Z3500,(R Z7586 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z546,(R (R Z4798 u90 90) u127 127),Z546,Z546⟩,⟨(R (R Z1472 u30 30) u61 61),Z5481,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6992 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3691,(R Z7729 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z777,(R (R Z5080 u84 84) u90 90),Z777,Z777⟩,⟨(R u1 Z1663 1),(R Z5646 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u113 113),(R Z7169 u108 108),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4151 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R Z5115 u84 84),Z875,Z875⟩,⟨(R u114 Z1750 114),Z5712,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u117 Z2863 117),(R Z7246 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z194,Z4363,Z194,Z194⟩,⟨Z1114,Z5253,Z1114,Z1114⟩,⟨Z1925,(R Z6762 u52 52),Z1925,Z1925⟩,⟨Z3341,(R (R Z7450 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z387,Z4666,Z387,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5381 u90 90) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2136,Z6889,Z2136,Z2136⟩,⟨Z3550,(R Z7614 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4833,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1554,(R Z5531 u127 127),Z1554,Z1554⟩,⟨(R u107 Z2438 107),Z7035,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3825,(R (R Z7759 u28 28) u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4202,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,(R (R Z5147 u84 84) u127 127),Z942,Z942⟩,⟨(R u107 Z1793 107),(R Z5767 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z3018,Z7275,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z290 78),Z4421,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1146 7),Z5293,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z6807,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3386,(R (R Z7486 u52 52) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z444,(R Z4756 u84 84),Z444,Z444⟩,⟨Z1378,Z5426,Z1378,Z1378⟩,⟨(R u107 Z2234 107),(R Z6915 u52 52),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3611,(R Z7671 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u78 Z684 78),Z4866,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1585,(R Z5571 u127 127),Z1585,Z1585⟩,⟨(R (R Z2501 u108 108) u110 110),Z7098,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3866,(R (R Z7792 u52 52) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4259 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5197 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1836,(R Z5868 u127 127),Z1836,Z1836⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7340,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4469,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1187,(R Z5329 u90 90),Z1187,Z1187⟩,⟨(R u71 Z2021 71),(R Z6839 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3443,(R Z7535 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z517 u43 43),Z4782,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1439,(R Z5453 u127 127),Z1439,Z1439⟩,⟨Z2261,Z6968,Z2261,Z2261⟩,⟨Z3647,(R Z7703 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z5063 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,Z5609,Z1634,Z1634⟩,⟨(R Z2638 u52 52),Z7145,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨(R Z3979 u84 84),(R Z7843 u108 108),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5225,Z1077,Z1077⟩,⟨(R Z1868 u108 108),Z6740,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7414 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4562,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5353 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2077 u120 120),Z6864,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3506,(R Z7590 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z551,Z4803,Z551,Z551⟩,⟨Z1484,Z5489,Z1484,Z1484⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7001,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3725,(R Z7734 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R Z782 u14 14),(R Z5088 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1692 65),Z5656,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2694 114),(R (R Z7192 u28 28) u80 80),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4163 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z888 u50 50),(R Z5125 u84 84),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u114 Z1755 114),Z5727,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7252 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4374,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1125 u118 118),Z5260,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1937,(R (R Z6783 u28 28) u80 80),Z1937,Z1937⟩,⟨Z3355,(R (R Z7457 u80 80) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z405 1),Z4702,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1363 u28 28),(R (R Z5396 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2154 46),Z6893,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3568,(R Z7627 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R Z620 u14 14),Z4841,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1558,Z5540,Z1558,Z1558⟩,⟨(R u46 Z2455 46),Z7044,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3829,(R (R Z7765 u28 28) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨Z961,(R Z5155 u84 84),Z961,Z961⟩,⟨(R u107 Z1805 107),Z5781,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z3029 57),(R Z7285 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4430,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z5306 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z6813,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3413,(R Z7497 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z467 78),(R Z4761 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1385,Z5433,Z1385,Z1385⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6928 u108 108),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3616,(R Z7689 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4882 u127 127),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1601 u127 127),Z5587,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7118 u28 28),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3881,(R Z7808 u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4274 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u53 53),(R Z5203 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1845,(R Z6721 u28 28),Z1845,Z1845⟩,⟨Z3115,(R Z7357 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z324 71),Z4485,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1195 56),(R Z5335 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2033 56),(R (R Z6844 u28 28) u108 108),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3469,(R Z7550 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u107 Z523 107),(R Z4786 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5459,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2295,(R Z6978 u108 108),Z2295,Z2295⟩,⟨Z3656,(R Z7714 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z745 71),(R Z5071 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1643,(R Z5616 u127 127),Z1643,Z1643⟩,⟨Z2647,(R Z7154 u108 108),Z2647,Z2647⟩,⟨(R Z3988 u90 90),Z7847,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨Z162,Z4315,Z162,Z162⟩,⟨(R Z1097 u30 30),(R Z5234 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1894 u53 53),(R Z6744 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7421 u52 52) u80 80),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4583,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R Z5361 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u120 120),(R Z6872 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3515,(R Z7594 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z559,Z4814,Z559,Z559⟩,⟨(R Z1495 u125 125),Z5509,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7005 u108 108),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3749,(R (R Z7739 u28 28) u52 52),Z3749,Z3749⟩⟩,⟨⟨(R u1 Z814 1),(R Z5092 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z5665,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7198 u80 80) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4130 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5103 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1735 u50 50),Z5688,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7220,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨Z180,Z4330,Z180,Z180⟩,⟨(R (R Z1102 u30 30) u54 54),Z5242,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u117 Z1903 117),Z6753,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3322,(R (R Z7440 u80 80) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),Z4643,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5368 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z6880 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3524,Z7600,Z3524,Z3524⟩⟩,⟨⟨Z575,Z4821,Z575,Z575⟩,⟨(R u126 Z1530 126),Z5516,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2425,(R Z7020 u52 52),Z2425,Z2425⟩,⟨Z3756,(R (R Z7746 u28 28) u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4183 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R Z5131 u84 84),Z922,Z922⟩,⟨Z1765,(R Z5737 u127 127),Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z7260,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,Z4394,Z247,Z247⟩,⟨(R u7 Z1132 7),Z5270,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6789 u80 80) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3375,(R (R Z7472 u52 52) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R Z4730 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R (R Z5411 u90 90) u127 127),Z1370,Z1370⟩,⟨(R (R Z2187 u110 110) u122 122),Z6898,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3589,(R Z7646 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z631 78),Z4851,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1574,Z5549,Z1574,Z1574⟩,⟨Z2463,(R Z7075 u80 80),Z2463,Z2463⟩,⟨Z3858,(R Z7772 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4226,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5171 u84 84) u127 127),Z969,Z969⟩,⟨Z1822,(R Z5822 u127 127),Z1822,Z1822⟩,⟨(R u121 Z3048 121),(R Z7302 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4442,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5316 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),Z6830,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3424,(R Z7524 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z481,Z4770,Z481,Z481⟩,⟨Z1390,(R Z5442 u127 127),Z1390,Z1390⟩,⟨Z2254,(R Z6945 u80 80),Z2254,Z2254⟩,⟨Z3633,(R (R Z7695 u28 28) u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),(R Z4897 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5597 u127 127),Z1606,Z1606⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7130 u28 28),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3895,(R Z7823 u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),Z5212,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1854,Z6732,Z1854,Z1854⟩,⟨(R (R Z3123 u108 108) u122 122),Z7389,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4506,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,(R Z5342 u90 90),Z1203,Z1203⟩,⟨Z2052,(R Z6854 u52 52),Z2052,Z2052⟩,⟨Z3489,Z7580,Z3489,Z3489⟩⟩,⟨⟨(R u107 Z535 107),(R Z4792 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5468,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2339,Z6987,Z2339,Z2339⟩,⟨Z3670,(R Z7725 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5076 u84 84) u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1657 u80 80),Z5636,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2658,(R Z7165 u52 52),Z2658,Z2658⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4139 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5108 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u114 Z1744 114),(R Z5707 u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 Z2834 56),(R Z7238 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4350,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1107,Z5248,Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z6757,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3333,(R (R Z7447 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z367 71),(R Z4648 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5375 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6886 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3530,Z7607,Z3530,Z3530⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),Z4827,(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5525,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2431,(R (R Z7032 u52 52) u108 108),Z2431,Z2431⟩,⟨Z3787,(R (R Z7752 u28 28) u52 52),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4191 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z5140 u84 84),Z935,Z935⟩,⟨(R Z1789 u43 43),Z5761,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2957 121),(R Z7268 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z271 u14 14),Z4415,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1141 7),Z5285,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6799,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3382,(R (R Z7483 u80 80) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z431 65),(R Z4753 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨(R u107 Z2230 107),Z6908,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3596,Z7657,Z3596,Z3596⟩⟩,⟨⟨Z644,Z4860,Z644,Z644⟩,⟨Z1581,(R Z5565 u127 127),Z1581,Z1581⟩,⟨Z2472,Z7086,Z2472,Z2472⟩,⟨Z3862,(R Z7787 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5193 u90 90),Z982,Z982⟩,⟨Z1829,Z5845,Z1829,Z1829⟩,⟨Z3071,(R Z7333 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z316 7),Z4463,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R Z5322 u90 90),Z1177,Z1177⟩,⟨(R u71 Z2016 71),(R Z6835 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3430,Z7531,Z3430,Z3430⟩⟩,⟨⟨Z499,Z4776,Z499,Z499⟩,⟨Z1426,Z5447,Z1426,Z1426⟩,⟨Z2258,(R Z6961 u28 28),Z2258,Z2258⟩,⟨Z3642,Z7699,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z5059 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5603,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2632,Z7140,Z2632,Z2632⟩,⟨Z3967,(R Z7835 u52 52),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1067 117),(R Z5221 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1863,Z6737,Z1863,Z1863⟩,⟨Z3231,(R Z7402 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),(R Z4511 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5350 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2069,(R Z6859 u108 108),Z2069,Z2069⟩,⟨Z3501,Z7587,Z3501,Z3501⟩⟩,⟨⟨Z547,Z4799,Z547,Z547⟩,⟨(R Z1473 u61 61),Z5483,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6994 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3692,(R Z7730 u52 52),Z3692,Z3692⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5081 u84 84) u90 90),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5652 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u113 113),Z7176,(R Z2662 u113 113),(R Z2662 u113 113)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4159 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z881,(R Z5117 u84 84),Z881,Z881⟩,⟨(R u114 Z1752 114),Z5715,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u117 Z2864 117),Z7247,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4366 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1116,Z5256,Z1116,Z1116⟩,⟨Z1928,Z6772,Z1928,Z1928⟩,⟨Z3351,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),Z4667,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5390 u90 90),Z1341,Z1341⟩,⟨(R u46 Z2147 46),Z6890,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3563,Z7615,Z3563,Z3563⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4836,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1555,Z5532,Z1555,Z1555⟩,⟨(R u107 Z2440 107),(R Z7038 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3826,(R Z7760 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5149 u84 84),Z943,Z943⟩,⟨(R u107 Z1796 107),Z5769,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z3019 57),(R Z7276 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z291 78),Z4422,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z6808 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3388,(R (R Z7488 u52 52) u80 80),Z3388,Z3388⟩⟩,⟨⟨Z456,(R Z4757 u84 84),Z456,Z456⟩,⟨Z1379,Z5429,Z1379,Z1379⟩,⟨(R u107 Z2235 107),(R Z6917 u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3613,(R Z7680 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z686 78),(R Z4867 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1590,Z5579,Z1590,Z1590⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z7102,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3868,Z7798,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4263 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5198 u90 90),Z1023,Z1023⟩,⟨(R Z1839 u52 52),Z6713,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7343 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4470,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1189 56),(R Z5330 u90 90),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2022 71),(R Z6840 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3445,(R Z7537 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R Z518 u43 43),(R Z4783 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5454,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2262,Z6971,Z2262,Z2262⟩,⟨Z3649,Z7705,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z5065 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5610,Z1637,Z1637⟩,⟨Z2644,Z7147,Z2644,Z2644⟩,⟨(R Z3980 u84 84),(R (R Z7844 u52 52) u108 108),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4310 u90 90) u127 127),Z141,Z141⟩,⟨Z1079,Z5227,Z1079,Z1079⟩,⟨(R Z1869 u108 108),Z6741,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z3302 126),(R Z7416 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5355 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2078,(R Z6865 u108 108),Z2078,Z2078⟩,⟨Z3509,(R Z7591 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z553,Z4805,Z553,Z553⟩,⟨Z1485,(R Z5493 u127 127),Z1485,Z1485⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7002,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3727,(R Z7735 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z783,(R Z5089 u84 84),Z783,Z783⟩,⟨(R u65 Z1694 65),Z5658,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2695 114),(R Z7193 u80 80),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4170 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z897 114),(R (R Z5126 u84 84) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7253 u28 28) u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4379,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u118 118),Z5261,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1951,(R Z6784 u80 80),Z1951,Z1951⟩,⟨Z3357,(R (R Z7459 u52 52) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5398 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2160 u58 58),Z6894,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3570,(R (R Z7628 u52 52) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R Z621 u14 14),Z4842,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1560,(R Z5541 u127 127),Z1560,Z1560⟩,⟨(R u46 Z2456 46),(R Z7049 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3830,(R (R Z7766 u28 28) u52 52),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z5156 u84 84) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1814,(R Z5782 u127 127),Z1814,Z1814⟩,⟨(R u57 Z3031 57),(R Z7287 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4431,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5312 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z6814 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3415,(R Z7512 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z470,(R Z4763 u84 84),Z470,Z470⟩,⟨Z1386,Z5435,Z1386,Z1386⟩,⟨(R (R u107 Z2239 107) u108 108),Z6929,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3617,(R Z7690 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4884,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R Z1602 u127 127),Z5588,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u114 Z2602 114),Z7119,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3882,(R Z7812 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4275 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),(R (R Z5207 u90 90) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1847,Z6723,Z1847,Z1847⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7375 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1197 56),(R Z5338 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2036 56),(R (R Z6846 u28 28) u52 52),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3470,(R Z7557 u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u107 Z526 107),(R Z4787 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1445 u84 84),Z5462,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2310,Z6979,Z2310,Z2310⟩,⟨Z3658,Z7715,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5072 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,Z5625,Z1650,Z1650⟩,⟨Z2648,Z7155,Z2648,Z2648⟩,⟨Z3990,(R Z7848 u52 52),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z163,Z4318,Z163,Z163⟩,⟨(R (R Z1098 u30 30) u54 54),Z5235,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1895 u53 53),Z6745,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z3317,(R Z7431 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z341 7),(R Z4586 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),(R (R Z5362 u90 90) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2082 u120 120),(R Z6874 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3517,(R (R Z7595 u28 28) u52 52),Z3517,Z3517⟩⟩,⟨⟨Z561,Z4815,Z561,Z561⟩,⟨(R Z1496 u125 125),Z5510,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z7007 u52 52),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3750,(R Z7740 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R u1 Z817 1),(R Z5094 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1706 u113 113),Z5670,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u117 Z2761 117),(R Z7199 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4046 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4131 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5104 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,Z5691,Z1740,Z1740⟩,⟨Z2825,(R Z7223 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z185,Z4339,Z185,Z185⟩,⟨Z1103,Z5245,Z1103,Z1103⟩,⟨(R u117 Z1905 117),(R Z6754 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3323,(R (R Z7442 u52 52) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),Z4644,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5371 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z6881 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3525,(R Z7601 u108 108),Z3525,Z3525⟩⟩,⟨⟨Z580,Z4824,Z580,Z580⟩,⟨(R u126 Z1535 126),Z5519,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u43 43),(R Z7023 u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3757,(R Z7749 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4185 u84 84) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5136 u84 84),Z924,Z924⟩,⟨Z1771,Z5745,Z1771,Z1771⟩,⟨(R u57 Z2946 57),(R Z7261 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4396,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1135 7),Z5272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),(R (R Z6791 u52 52) u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3376,(R (R Z7479 u80 80) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R Z4731 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5418,Z1372,Z1372⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z6899 u52 52),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3591,(R Z7649 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z632 78),Z4854,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1578,(R Z5550 u127 127),Z1578,Z1578⟩,⟨(R u46 Z2465 46),(R Z7077 u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3859,Z7777,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4227,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5173 u84 84),Z971,Z971⟩,⟨Z1823,Z5830,Z1823,Z1823⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7305 u52 52) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4443,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R Z5317 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z6831,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3425,(R Z7526 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z484 78),Z4771,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1391,Z5443,Z1391,Z1391⟩,⟨Z2255,Z6950,Z2255,Z2255⟩,⟨Z3635,(R Z7696 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z710 7),(R Z4903 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5598,Z1614,Z1614⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z7135 u28 28) u52 52),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨(R Z3903 u84 84),(R Z7825 u52 52),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4285 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z5214,Z1060,Z1060⟩,⟨Z1856,(R Z6733 u80 80),Z1856,Z1856⟩,⟨(R u126 Z3203 126),(R Z7390 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4508,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,(R Z5344 u90 90),Z1210,Z1210⟩,⟨Z2057,Z6856,Z2057,Z2057⟩,⟨Z3495,Z7581,Z3495,Z3495⟩⟩,⟨⟨(R u107 Z538 107),(R Z4794 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5471,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6988 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3689,(R Z7727 u108 108),Z3689,Z3689⟩⟩,⟨⟨Z765,(R (R Z5077 u84 84) u90 90),Z765,Z765⟩,⟨(R Z1658 u80 80),(R Z5637 u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2659,(R Z7167 u108 108),Z2659,Z2659⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4142 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z859 u113 113),(R Z5113 u84 84),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u114 Z1746 114),Z5709,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2842,Z7241,Z2842,Z2842⟩⟩,⟨⟨(R Z191 u84 84),Z4351,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1108,Z5250,Z1108,Z1108⟩,⟨Z1919,Z6759,Z1919,Z1919⟩,⟨Z3335,(R (R Z7448 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5377 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6887,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3531,(R Z7608 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z4828,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5527,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2432 107),(R Z7033 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3789,(R Z7754 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4195,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5141 u84 84),Z938,Z938⟩,⟨(R Z1790 u43 43),Z5763,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2963 121),Z7273,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4418 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1143 7),Z5290,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z6801,Z1977,Z1977⟩,⟨Z3384,(R (R (R Z7484 u52 52) u80 80) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z436,(R Z4754 u84 84),Z436,Z436⟩,⟨Z1376,Z5423,Z1376,Z1376⟩,⟨(R u107 Z2232 107),Z6910,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3606,Z7660,Z3606,Z3606⟩⟩,⟨⟨Z651,Z4861,Z651,Z651⟩,⟨Z1582,Z5567,Z1582,Z1582⟩,⟨(R Z2479 u64 64),Z7090,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3863,(R Z7789 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4251 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5195 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1831,(R Z5846 u127 127),Z1831,Z1831⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7334,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4466 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5326 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R Z6837 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3434,Z7532,Z3434,Z3434⟩⟩,⟨⟨Z514,Z4777,Z514,Z514⟩,⟨Z1427,Z5449,Z1427,Z1427⟩,⟨Z2259,Z6962,Z2259,Z2259⟩,⟨Z3644,Z7700,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z5060 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5606,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7141 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z3971 u127 127),(R Z7837 u108 108),(R Z3971 u127 127),(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,Z5222,Z1070,Z1070⟩,⟨(R Z1865 u108 108),(R Z6738 u28 28),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7407 u80 80) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z334,Z4535,Z334,Z334⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5351 u90 90) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2071,Z6862,Z2071,Z2071⟩,⟨Z3503,(R Z7588 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z548,Z4800,Z548,Z548⟩,⟨Z1475,Z5486,Z1475,Z1475⟩,⟨(R Z2347 u125 125),(R (R Z6997 u28 28) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3696,(R Z7732 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5086 u84 84) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1672 1),Z5653,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u113 113),Z7181,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4161 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R Z5119 u84 84),Z885,Z885⟩,⟨Z1753,(R Z5716 u127 127),Z1753,Z1753⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7248 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4367 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5257 u127 127),Z1119,Z1119⟩,⟨Z1931,(R Z6777 u52 52),Z1931,Z1931⟩,⟨Z3352,(R Z7453 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),(R Z4670 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,(R Z5392 u90 90),Z1355,Z1355⟩,⟨(R u46 Z2149 46),(R Z6891 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3564,(R Z7616 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z599,(R Z4837 u127 127),Z599,Z599⟩,⟨Z1556,Z5534,Z1556,Z1556⟩,⟨(R Z2451 u127 127),Z7042,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3827,(R (R Z7761 u28 28) u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4206,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,(R Z5150 u84 84),Z954,Z954⟩,⟨(R u107 Z1799 107),Z5772,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z3020 57),(R Z7281 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z293 78),Z4427,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1149 7),(R Z5297 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z6810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3390,(R Z7491 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z461 u14 14),(R Z4758 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1381,Z5431,Z1381,Z1381⟩,⟨(R (R u107 Z2236 107) u108 108),Z6920,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3614,(R (R Z7683 u52 52) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u78 Z695 78),Z4878,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1591,(R Z5580 u127 127),Z1591,Z1591⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z7115,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3875,(R Z7799 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4266 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5200 u90 90),Z1044,Z1044⟩,⟨(R Z1843 u52 52),Z6714,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z3102,Z7350,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z321 71),Z4473,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1191 56),(R Z5332 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),(R Z6841 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3446,Z7547,Z3446,Z3446⟩⟩,⟨⟨(R Z519 u43 43),(R Z4784 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5456,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2263 u43 43),(R Z6972 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,⟨Z3651,(R Z7708 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z5066 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,Z5612,Z1639,Z1639⟩,⟨Z2645,(R Z7148 u108 108),Z2645,Z2645⟩,⟨Z3982,(R Z7845 u108 108),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4311 u90 90) u127 127),Z160,Z160⟩,⟨Z1082,Z5228,Z1082,Z1082⟩,⟨Z1871,Z6742,Z1871,Z1871⟩,⟨(R u126 Z3303 126),(R Z7418 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4571,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5356 u90 90),Z1235,Z1235⟩,⟨(R Z2079 u120 120),(R Z6867 u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3510,(R Z7592 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z555,(R Z4812 u127 127),Z555,Z555⟩,⟨Z1487,(R Z5502 u127 127),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7003,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3729,(R Z7736 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R Z784 u14 14),(R Z5090 u84 84),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u65 Z1698 65),Z5661,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2700,(R Z7195 u80 80),Z2700,Z2700⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4171 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z909 114),(R Z5127 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u114 Z1757 114),(R Z5731 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R Z7255 u28 28) u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4382,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u118 118),Z5263,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1954,(R Z6785 u80 80),Z1954,Z1954⟩,⟨Z3359,(R Z7461 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),(R Z4706 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5401 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,Z6895,Z2171,Z2171⟩,⟨Z3572,(R Z7633 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z625,Z4844,Z625,Z625⟩,⟨Z1562,Z5543,Z1562,Z1562⟩,⟨(R u46 Z2458 46),(R Z7051 u52 52),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3832,(R (R Z7768 u28 28) u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4221,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5165 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1818,(R Z5788 u127 127),Z1818,Z1818⟩,⟨(R u57 Z3033 57),(R (R Z7288 u52 52) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4439,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R Z5313 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),(R Z6816 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3417,Z7515,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z473 78),(R Z4766 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1387,Z5436,Z1387,Z1387⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6934 u80 80),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3619,(R Z7691 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4887,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1603 u127 127),Z5591,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7124 u108 108),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3883,(R (R Z7813 u52 52) u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4281 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),Z5208,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1848,Z6724,Z1848,Z1848⟩,⟨(R Z3119 u122 122),Z7378,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4487,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1198 56),(R (R Z5339 u90 90) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u56 Z2042 56),Z6848,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3471,(R Z7561 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u107 Z529 107),(R Z4788 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5463 u127 127),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2332,(R Z6982 u28 28),Z2332,Z2332⟩,⟨Z3661,(R Z7716 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5073 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1653 u80 80),Z5627,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2649,(R Z7156 u52 52),Z2649,Z2649⟩,⟨Z3995,(R (R Z7849 u52 52) u108 108),Z3995,Z3995⟩⟩⟩,⟨⟨⟨Z164,Z4319,Z164,Z164⟩,⟨(R Z1099 u54 54),Z5237,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1897 u53 53),(R Z6746 u52 52),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3318,(R Z7435 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R Z4587 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5363 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z6876 u52 52),Z2083,Z2083⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z564,Z4816,Z564,Z564⟩,⟨(R Z1497 u125 125),Z5511,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2401,Z7009,Z2401,Z2401⟩,⟨Z3752,(R Z7741 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),(R Z5095 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5671 u127 127),Z1712,Z1712⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z7200 u52 52) u80 80),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,(R Z4121 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39439 ok39439)
