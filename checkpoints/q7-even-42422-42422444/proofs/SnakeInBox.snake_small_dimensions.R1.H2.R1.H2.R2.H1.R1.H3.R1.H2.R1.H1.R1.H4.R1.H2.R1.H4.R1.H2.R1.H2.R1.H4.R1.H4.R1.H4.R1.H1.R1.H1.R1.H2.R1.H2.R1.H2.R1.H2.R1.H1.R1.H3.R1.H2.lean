import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s27779 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1053928081825529884) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1532083) (lf 9150666019036560490540) (lf 1532083) (lf 1532083)) (node (lf 1761493) (lf 8634085150467459645526) (lf 1761493) (lf 1761493)) (node (lf 3227925) (lf 7453232291282698944544) (lf 3227925) (lf 3227925))) (node (node (lf 401441) (lf 8486421093999130017820) (lf 401441) (lf 401441)) (node (lf 12953575611) (lf 8265006138411358617658) (lf 12953575611) (lf 12953575611)) (node (lf 123709890896033) (lf 7305586267904576503816) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490145) (lf 855785096081817648) (lf 3490145) (lf 3490145))) (node (node (lf 120956816408716) (lf 954868679756480552) (lf 120956816408716) (lf 120956816408716)) (node (lf 127007486173379) (lf 1080969471201968192) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545429098570) (lf 738667307118788620) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 125353386082344)) (node (node (lf 1333091880732491784) (lf 8633913990591875072044) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966989007) (lf 1026938369496236104) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367919390896) (lf 936839987327189012) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 117656804573256))) (node (node (node (lf 1409359877) (lf 6863008536317934354460) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578662) (lf 8265006136212335362102) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 9150621008329054142554) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 7453340377673756033056) (lf 3457321) (lf 3457321))) (node (node (lf 152835740327954) (lf 8855401011470265925660) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115624272048) (lf 7822338323837052616762) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772442787) (lf 828752500516749320) (lf 15772442787) (lf 15772442787)) (node (lf 3457387) (lf 1071964475802632260) (lf 3457387) (lf 3457387))) (node (node (lf 123705863954589) (lf 954875276826345512) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979623499) (lf 8634031095177303195712) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726093) (lf 7231817308207136849932) (lf 15906726093) (lf 15906726093)) (lf 954857688331354156)) (node (node (lf 8633913991695749628042) (lf 963864884029227052) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573325) (lf 1080989262411497544) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147495) (lf 127556636950548) (lf 8121147495) (lf 8121147495)) (lf 1008918476045942860))) (node (node (node (lf 9195012228) (lf 8043618171436002656284) (lf 9195012228) (lf 9195012228)) (node (lf 1515703) (lf 8412634131997808754742) (lf 1515703) (lf 1515703)) (node (lf 14832804045) (lf 9150639029324633423974) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 882806693040783396) (lf 3227973) (lf 3227973))) (node (node (lf 1269787) (lf 8855491083462813499420) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 9150539925943575281722) (lf 15235375299) (lf 15235375299)) (node (lf 1062975421309026468) (lf 7453277314084833198088) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539315) (lf 1044946177378304068) (lf 3539315) (lf 3539315))) (node (node (lf 11476983971) (lf 1053962166686400552) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478159274122) (lf 8412724209487914467392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1044931879968833548) (lf 16175194347) (lf 16175194347)) (lf 1053942377423388726)) (node (node (lf 130303739076749) (lf 9150503889449974857772) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 8855419052257054507084) (lf 14295916691) (lf 14295916691)) (node (lf 25233924214) (lf 7674728322658879438870) (lf 25233924214) (lf 25233924214)) (lf 1053959969877868630))) (node (node (node (lf 1433739) (lf 8855301932278463594524) (lf 1433739) (lf 1433739)) (node (lf 105015911211163) (lf 9150593966940080570422) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 693629111150739464) (lf 14967070879) (lf 14967070879)) (node (lf 3473749) (lf 127555698212902) (lf 3473749) (lf 3473749))) (node (node (lf 18143888236557) (lf 1026920777309929512) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 8634103149472806371386) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 8781532959386884407304) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 85770967253020)) (node (node (lf 1368103) (lf 7822239236948668891180) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 981896874993221704) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 747682203089190932) (lf 62129856716849) (lf 62129856716849)) (lf 105562444988480)) (node (node (lf 35737416605737) (lf 8486484153190006341676) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 9150566961834990714964) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973728446) (lf 936849887898239002) (lf 15973728446) (lf 15973728446)) (lf 1080990363466727526)))) (node (node (node (node (lf 1335429) (lf 7084324429206577840156) (lf 1335429) (lf 1335429)) (node (lf 12550824099) (lf 7822257256844736544822) (lf 12550824099) (lf 12550824099)) (node (lf 1843413) (lf 9150611998930776129622) (lf 1843413) (lf 1843413)) (node (lf 3227927) (lf 828759099197227040) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 8043735265026314502172) (lf 1812111379) (lf 1812111379)) (node (lf 12953575583) (lf 8855301948771138011194) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 5903651732698609958920) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 936849889374634032) (lf 3391845) (lf 3391845))) (node (node (lf 12819112095) (lf 1026926274868150312) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 8043699256020504772672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245291) (lf 101164465160204) (lf 131407546245291) (lf 131407546245291)) (lf 128652189450280)) (node (node (lf 1342130966025822242) (lf 7527136367765052981292) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 16040714443) (lf 1008926169741606984) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 936845484885409812) (lf 974899) (lf 974899)) (lf 123154631229512))) (node (node (node (lf 9463472261) (lf 7822239228152575868956) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091735) (lf 8855301946572114755638) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 8634103170363527299168) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244331) (lf 1044942876427452448) (lf 3244331) (lf 3244331))) (node (node (lf 14429905047) (lf 8634058096983858167836) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 8412634134196832010298) (lf 1597507) (lf 1597507)) (node (lf 195719848542244) (lf 7231871349203642138632) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309935) (lf 1071965575314260038) (lf 3309935) (lf 3309935))) (node (node (lf 123708011454621) (lf 1080976068271767592) (lf 123708011454621) (lf 123708011454621)) (node (lf 120410416455883) (lf 8265105220901695832128) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177901) (lf 6493974566855176880140) (lf 16175177901) (lf 16175177901)) (lf 1008900883859898412)) (node (node (lf 3020251173) (lf 1035922479140896812) (lf 3020251173) (lf 3020251173)) (node (lf 123159329751244) (lf 1117019159478976584) (lf 123159329751244) (lf 123159329751244)) (node (lf 7986798647) (lf 7453178242589612261398) (lf 7986798647) (lf 7986798647)) (lf 1080976070084001868))) (node (node (node (lf 1663115) (lf 8633913981795782049820) (lf 1663115) (lf 1663115)) (node (lf 1581241) (lf 8486457137089800208438) (lf 1581241) (lf 1581241)) (node (lf 1826911) (lf 5534653800828964536328) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 127555698196516) (lf 3342663) (lf 3342663))) (node (node (lf 120407194837147) (lf 864785690750451752) (lf 120407194837147) (lf 120407194837147)) (node (lf 55530505150531) (lf 8855401027962940342330) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219142) (lf 882806691161735176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424633) (lf 1044946177512521798) (lf 3424633) (lf 3424633))) (node (node (lf 15235113123) (lf 1053965465221333032) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 9150593972437638709312) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058063) (lf 909828289194442764) (lf 132507192058063) (lf 132507192058063)) (lf 1116992772206690358)) (node (node (lf 1062946280693858444) (lf 8412670155297269645356) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 9150593979034708475980) (lf 14698569923) (lf 14698569923)) (node (lf 16712130793) (lf 1044949472826228758) (lf 16712130793) (lf 16712130793)) (lf 1008926172627337306))) (node (node (node (lf 1695879) (lf 963856087936204828) (lf 1695879) (lf 1695879)) (node (lf 104466155389082) (lf 9150611981338590085174) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 882780298318872584) (lf 1843297) (lf 1843297)) (node (lf 3424599) (lf 1044949473899970598) (lf 3424599) (lf 3424599))) (node (node (lf 1946378253) (lf 102259413696552) (lf 1946378253) (lf 1946378253)) (node (lf 1026932878448541828) (lf 9150620990736868098106) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404901) (lf 7674755336560062316552) (lf 132506789404901) (lf 132506789404901)) (lf 963856091493089308)) (node (node (lf 1324114368224616482) (lf 8412535047308448284716) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 121510062301325) (lf 1080976068271767624) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317723467824) (lf 909811792090447892) (lf 202317723467824) (lf 202317723467824)) (lf 981890280943468608)) (node (node (lf 106114751783085) (lf 8412724198492798189612) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967038163) (lf 9150593983432754987092) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 7453367395972985421850) (lf 3260675) (lf 3260675)) (lf 1080992562489983082)))) (node (node (node (node (lf 1597575) (lf 7895981168451274506268) (lf 1597575) (lf 1597575)) (node (lf 1507506) (lf 8412553067204515938358) (lf 1507506) (lf 1507506)) (node (lf 1794139) (lf 9150639020528540401750) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 1044931881311010848) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 8634031075386093895708) (lf 12013723795) (lf 12013723795)) (node (lf 7084410014100092207262) (lf 963872580610621498) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 6493974564656153624584) (lf 15504023779) (lf 15504023779)) (node (lf 3539301) (lf 909831590682116158) (lf 3539301) (lf 3539301))) (node (node (lf 14966579355) (lf 1116998268757737512) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 8633995066380284166208) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 909804095509004300) (lf 129207851638955) (lf 129207851638955)) (lf 136348770959400)) (node (node (lf 102815948431523) (lf 8265006130714777223212) (lf 102815948431523) (lf 102815948431523)) (node (lf 1712209) (lf 1080983764853276744) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 111063023042580) (lf 2023651) (lf 2023651)) (lf 128651921014856))) (node (node (node (lf 13221601413) (lf 8412535038512355262492) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322647) (lf 963870381587365942) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 9150621011627589025888) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391789) (lf 7674755349754201849888) (lf 3391789) (lf 3391789))) (node (node (lf 1319063) (lf 8634085118581622439964) (lf 1319063) (lf 1319063)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 8191102041038283653128) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457393) (lf 127557308973136) (lf 3457393) (lf 3457393))) (node (node (lf 2617548835) (lf 1117009263874179112) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 8855401031261475225664) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855504637150434525356) (lf 7453205258689818394636) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1116987274648551468)) (node (node (lf 3288702989) (lf 7822338316140471222316) (lf 3288702989) (lf 3288702989)) (node (lf 131956429430988) (lf 8265096220299510841420) (lf 131956429430988) (lf 131956429430988)) (node (lf 16712130775) (lf 1044923084546768918) (lf 16712130775) (lf 16712130775)) (lf 1026937272601968724))) (node (node (node (lf 95118293049477) (lf 7527136358968959959068) (lf 95118293049477) (lf 95118293049477)) (node (lf 1531963) (lf 8486466144289054965814) (lf 1531963) (lf 1531963)) (node (lf 15101321431) (lf 6493884492663606050824) (lf 15101321431) (lf 15101321431)) (node (lf 3244363) (lf 828755801064947750) (lf 3244363) (lf 3244363))) (node (node (lf 120409073868947) (lf 963864884028997672) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 8634058113476532584506) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643271) (lf 999900281473581064) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539321) (lf 8191291228506517274698) (lf 3539321) (lf 3539321))) (node (node (lf 88255274378863047984037892) (lf 1117019159478976552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495239061920055308) (lf 9150611986836148224064) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407411994831) (lf 7453340366678639755276) (lf 131407411994831) (lf 131407411994831)) (lf 102263910105146)) (node (node (lf 16040468655) (lf 9150539918246993887276) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 9150611993433217990732) (lf 46734814781461) (lf 46734814781461)) (node (lf 1933532) (lf 7305631313796454940698) (lf 1933532) (lf 1933532)) (lf 1035951068658057312))) (node (node (node (lf 927837191354269830) (lf 1035913683047874588) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 483373) (lf 8855491097756464660534) (lf 483373) (lf 483373)) (node (lf 193520556703776) (lf 999873890375335944) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440987) (lf 999900283755282474) (lf 3440987) (lf 3440987))) (node (node (lf 1946329101) (lf 981886979388424232) (lf 1946329101) (lf 1946329101)) (node (lf 1630279) (lf 918839882200711232) (lf 1630279) (lf 1630279)) (node (lf 1117024664621465828) (lf 8191291192222633558024) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 1116978478823964700)) (node (node (lf 1035927981531652230) (lf 837764093523214380) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 1008922871206674504) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074417) (lf 891800691847462932) (lf 132507192074417) (lf 132507192074417)) (lf 1053947874981527616)) (node (node (lf 105564995961004) (lf 8486529189186280128556) (lf 105564995961004) (lf 105564995961004)) (node (lf 16577650887) (lf 9150611997831264501844) (lf 16577650887) (lf 16577650887)) (node (lf 3514795) (lf 7674755346455666966554) (lf 3514795) (lf 3514795)) (lf 774704900767809564)))) (node (node (node (node (lf 1335443) (lf 8486276978811053899804) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 7527136373262611120182) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 9150593986731289870426) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162407) (lf 909828290536620064) (lf 3162407) (lf 3162407))) (node (node (lf 46731190509573) (lf 8265105201110486532124) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115691389105) (lf 1035930175722291258) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 7453205256490795139080) (lf 15772475619) (lf 15772475619)) (node (lf 3457383) (lf 891820490707484740) (lf 3457383) (lf 3457383))) (node (node (lf 1318945) (lf 126450682888232) (lf 1318945) (lf 1318945)) (node (lf 1477224663142154248) (lf 8043735284817523802176) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1062978719843958954) (lf 1071933684510261260) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94567328710700)) (node (node (lf 6862972516324592599178) (lf 8855301941074556616748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192777) (lf 1053965465221333064) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859763) (lf 936856480001851412) (lf 1859763) (lf 1859763)) (lf 954875280248963148))) (node (node (node (lf 1368199) (lf 837755297430192156) (lf 1368199) (lf 1368199)) (node (lf 9076626847213796245654) (lf 1053942375476953142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853149) (lf 9150621013826612281444) (lf 14832853149) (lf 14832853149)) (node (lf 3309887) (lf 1044926384021225508) (lf 3309887) (lf 3309887))) (node (node (lf 1319049) (lf 8855464061865049227292) (lf 1319049) (lf 1319049)) (node (lf 13624729795) (lf 8412670162993851039802) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 1044928581165465608) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391859) (lf 1044946176975650878) (lf 3391859) (lf 3391859))) (node (node (lf 11208532131) (lf 1117010363385823272) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 8486484164185122619456) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 201218144985194) (lf 1044926382410612748) (lf 201218144985194) (lf 201218144985194)) (lf 963870384875814966)) (node (node (lf 95119232770189) (lf 8412634126500250615852) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 8634040108973627719756) (lf 6107619411) (lf 6107619411)) (node (lf 2023607) (lf 828759098526138390) (lf 2023607) (lf 2023607)) (lf 981902375571374166))) (node (node (node (lf 918820095354028164) (lf 8265006121918684200988) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 34638576115739) (lf 8412697182392592056374) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245099727) (lf 7453115184498247565320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490125) (lf 891813892429758502) (lf 3490125) (lf 3490125))) (node (node (lf 8043618171440365453450) (lf 1053936877918584872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 8486511182484352008250) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 7453340364479616499720) (lf 128108608413863) (lf 128108608413863)) (lf 3383707)) (node (node (lf 15369347237) (lf 6863008545114027376684) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082829) (lf 9150639008433912496192) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 1044946173620207628) (lf 16040911055) (lf 16040911055)) (lf 1035930178205564986)) (node (node (lf 12819226791) (lf 8855401020266358947884) (lf 12819226791) (lf 12819226791)) (node (lf 14832804037) (lf 8634040113371674230868) (lf 14832804037) (lf 14832804037)) (node (lf 16040845503) (lf 828755800259641370) (lf 16040845503) (lf 16040845503)) (lf 1035953267681312868))) (node (node (node (lf 663565) (lf 7822338307344378200092) (lf 663565) (lf 663565)) (node (lf 368669) (lf 7527136375461634375738) (lf 368669) (lf 368669)) (node (lf 15101321377) (lf 6124994647185017716744) (lf 15101321377) (lf 15101321377)) (node (lf 3375457) (lf 1044943976610185258) (lf 3375457) (lf 3375457))) (node (node (lf 121506840682637) (lf 1080966172666970152) (lf 121506840682637) (lf 121506840682637)) (node (lf 1468229558448218178) (lf 1008911876090298432) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 136355549880550) (lf 1071984263790706696) (lf 136355549880550) (lf 136355549880550)) (lf 112159246352424)) (node (node (lf 26940786663433) (lf 8043618180232095678508) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 1080980466318344264) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057660081) (lf 909817289648668692) (lf 132507057660081) (lf 132507057660081)) (lf 112159246352456)) (node (node (lf 131954281685164) (lf 8855473077860397006892) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804653068487) (lf 9150639019429028773972) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 7453223284083444187168) (lf 3260681) (lf 3260681)) (lf 954848888546983964))))) (node (node (node (node (node (lf 1106053) (lf 1116978477548240924) (lf 1106053) (lf 1106053)) (node (lf 1466531) (lf 7084387493895012302902) (lf 1466531) (lf 1466531)) (node (lf 16711950551) (lf 8855446079352376918102) (lf 16711950551) (lf 16711950551)) (node (lf 3293461) (lf 7674593220167616217120) (lf 3293461) (lf 3293461))) (node (node (lf 663585) (lf 8633995046589074866204) (lf 663585) (lf 663585)) (node (lf 106115691372703) (lf 8412580091001303466042) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101206689) (lf 7453160220494521352200) (lf 15101206689) (lf 15101206689)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795))) (node (node (lf 120957017759884) (lf 963875879145439272) (lf 120957017759884) (lf 120957017759884)) (node (lf 127008023044291) (lf 1116998268757803072) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 747674506507747340) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 125353654517800)) (node (node (lf 1400875) (lf 8855274919476792344620) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1053959967663112264) (lf 16040730831) (lf 16040730831)) (node (lf 1085497268139327664) (lf 127554489204756) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 117657073008712))) (node (node (node (lf 1409392645) (lf 7084369465202851627036) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578646) (lf 8412580088802280210486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 8855491117547673960538) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522857) (lf 7305793446681575456800) (lf 3522857) (lf 3522857))) (node (node (lf 152837887811602) (lf 9150548916650155622428) (lf 152837887811602) (lf 152837887811602)) (node (lf 106115624272032) (lf 7896125300132025040954) (lf 106115624272032) (lf 106115624272032)) (node (lf 8634112179769926238370) (lf 7453223270889304653832) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506539) (lf 909835988728627270) (lf 3506539) (lf 3506539))) (node (node (lf 12953329823) (lf 1008918473160097832) (lf 12953329823) (lf 12953329823)) (node (lf 1486237360156401730) (lf 8855392024062220468288) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 15906726061) (lf 7305604284502109274124) (lf 15906726061) (lf 15906726061)) (lf 963864887586111532)) (node (node (lf 1417261) (lf 981879282807144492) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 1117018059967332424) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121147479) (lf 999913472794427412) (lf 8121147479) (lf 8121147479)) (lf 1026932874287022156))) (node (node (node (lf 1155211) (lf 8264979100320919928860) (lf 1155211) (lf 1155211)) (node (lf 16711622839) (lf 8633995060882726027318) (lf 16711622839) (lf 16711622839)) (node (lf 14832803997) (lf 9150666050922397696102) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 891813892295540772) (lf 3211591) (lf 3211591))) (node (node (lf 50031738724379) (lf 9150638988642703196188) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 8043744288718243676218) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070777794724) (lf 7674638242969750470664) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3252619) (lf 1044949475913236548) (lf 3252619) (lf 3252619))) (node (node (lf 12013854883) (lf 1117012562409111592) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 8486511185782886891584) (lf 1679437) (lf 1679437)) (node (lf 132507192090831) (lf 855785093665898508) (lf 132507192090831) (lf 132507192090831)) (lf 1053942377691824182)) (node (node (lf 1062946280693907620) (lf 7896161321232462676012) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 9150566957436944203852) (lf 14698602707) (lf 14698602707)) (node (lf 25233924214) (lf 1044942875756363798) (lf 25233924214) (lf 25233924214)) (lf 1080981567373705302))) (node (node (node (lf 1695883) (lf 9150449837458353291292) (lf 1695883) (lf 1695883)) (node (lf 102816351084699) (lf 8486529194683838267446) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967038159) (lf 720650709317615624) (lf 14967038159) (lf 14967038159)) (node (lf 3490133) (lf 1071957877524906022) (lf 3490133) (lf 3490133))) (node (node (lf 2214830107) (lf 1035927976698888232) (lf 2214830107) (lf 2214830107)) (node (lf 125908377182341) (lf 8855464078357723643962) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 7453376393276635529224) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85771235688476)) (node (node (lf 30239321546787) (lf 7896026213243641315372) (lf 30239321546787) (lf 30239321546787)) (node (lf 121510062301381) (lf 1026932871938015304) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317723713616) (lf 101165404733460) (lf 202317723713616) (lf 202317723713616)) (lf 918839886160166976)) (node (node (lf 62125695672361) (lf 8634058105779951190060) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426780905495) (lf 8412724220483030745172) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255903944894) (lf 999900282681540634) (lf 135255903944894) (lf 135255903944894)) (lf 1080990363735162982)))) (node (node (node (node (lf 1597573) (lf 774704902646890524) (lf 1597573) (lf 1597573)) (node (lf 12550824083) (lf 7896044233139708969014) (lf 12550824083) (lf 12550824083)) (node (lf 2040021) (lf 8855473100950141190230) (lf 2040021) (lf 2040021)) (node (lf 3277079) (lf 7231916398394055458848) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 8265096193911231774748) (lf 1812127763) (lf 1812127763)) (node (lf 12819325111) (lf 9150449853951027707962) (lf 12819325111) (lf 12819325111)) (node (lf 7181475939) (lf 6125012661583527231496) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 999900284157935664) (lf 3424613) (lf 3424613))) (node (node (lf 14966595743) (lf 1035933474257109032) (lf 14966595743) (lf 14966595743)) (node (lf 1035945575395639430) (lf 8265060184905422045248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307900137643) (lf 855760899175251980) (lf 130307900137643) (lf 130307900137643)) (lf 131950455947304)) (node (node (lf 1342130966965346338) (lf 7822284272944942678060) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14966972615) (lf 1026940568519524424) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 127555160375316) (lf 811091) (lf 811091)) (lf 125353386082376))) (node (node (node (lf 11074084997) (lf 7896026204447548293148) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 8855464099248444571744) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 7453376406470775062560) (lf 3260715) (lf 3260715))) (node (node (lf 7896026205551422750854) (lf 9150566931048665137180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 8486421110491804434490) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 7305658325498614562824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342703) (lf 936859785516154954) (lf 3342703) (lf 3342703))) (node (node (lf 15101075617) (lf 1117004865827602472) (lf 15101075617) (lf 15101075617)) (node (lf 129206509478091) (lf 8412679173491640680512) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 828750301761896460) (lf 15906676941) (lf 15906676941)) (lf 1053936879865249836)) (node (node (lf 24741897609229) (lf 1053936877918814252) (lf 24741897609229) (lf 24741897609229)) (node (lf 131955422773452) (lf 1080992560946430024) (lf 131955422773452) (lf 131955422773452)) (node (lf 7986667575) (lf 7231844335302459260950) (lf 7986667575) (lf 7986667575)) (lf 963886877818667092))) (node (node (node (lf 1155085) (lf 8855274910680699322396) (lf 1155085) (lf 1155085)) (node (lf 16711688377) (lf 8634031089679745056822) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034775) (lf 5682227753418909384712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408201) (lf 7453340379872779288612) (lf 3408201) (lf 3408201))) (node (node (lf 102814874558611) (lf 94562832187432) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 9150548933142830039098) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219110) (lf 891813890416492552) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3449251) (lf 1044949476047454278) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 1080987063388209192) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 8486529200181396406336) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194319) (lf 936849886958714892) (lf 16175194319) (lf 16175194319)) (lf 1116992772475125814)) (node (node (lf 11879702699) (lf 8486457131592242069548) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8486529206778466173004) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 6125039693076896153626) (lf 16712016057) (lf 16712016057)) (lf 1026940571136852058))) (node (node (node (lf 1433759) (lf 981870486714122268) (lf 1433759) (lf 1433759)) (node (lf 102816283967642) (lf 8634112154473037873206) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 891787497707831304) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 828759099868315690) (lf 3490135) (lf 3490135))) (node (node (lf 18143888187405) (lf 918836583665713192) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276495052932) (lf 8855491099955487916090) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835916005) (lf 8191264170624869285896) (lf 136904835916005) (lf 136904835916005)) (lf 1026906486007955484)) (node (node (lf 819750800901554310) (lf 8633895976193365557292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130306155323533) (lf 1117004865827602504) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192107241) (lf 747685501624123412) (lf 132507192107241) (lf 132507192107241)) (lf 981890281211904064)) (node (node (lf 132503030849709) (lf 8634085127377715462188) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134471) (lf 8486529211176512684116) (lf 14430134471) (lf 14430134471)) (node (lf 3293443) (lf 7674728324857902694426) (lf 3293443) (lf 3293443)) (lf 1117021359509012586)))) (node (node (node (node (lf 1204363) (lf 8043555121041219354652) (lf 1204363) (lf 1204363)) (node (lf 12349489316) (lf 8633913996089433210934) (lf 12349489316) (lf 12349489316)) (node (lf 52232909840411) (lf 8412724223781565628506) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 855785095008075808) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 8855392004271011168284) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 981886979388538938) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 828750301493461000) (lf 15772459235) (lf 15772459235)) (node (lf 3359079) (lf 936853188446388286) (lf 3359079) (lf 3359079))) (node (node (lf 12819095703) (lf 112155286896680) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 8855355995265201438784) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071986469458690250) (lf 936825693675880460) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 819749699509993516)) (node (node (lf 129204227498147) (lf 8412580083304722071596) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750395977) (lf 1117012562409111624) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023635) (lf 114361557975060) (lf 2023635) (lf 2023635)) (lf 128652189450312))) (node (node (node (lf 13221798021) (lf 8633895967397272535068) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 981884780365283382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 8855491120846208843872) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 1044946174962384928) (lf 3359031) (lf 3359031))) (node (node (lf 12416376969) (lf 9150593952646429409308) (lf 12416376969) (lf 12416376969)) (node (lf 13624713411) (lf 7896161328929044070458) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1044926382142177288) (lf 125909316706469) (lf 125909316706469)) (node (lf 3482023) (lf 130857454469230) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 1008923970718318632) (lf 2886000675) (lf 2886000675)) (node (lf 129206509461699) (lf 9150548936441364922432) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999)) (lf 1116987274916986924)) (node (node (lf 11068262641749675245580) (lf 7896125292435443646508) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 8412670172889455689804) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7453223278585886048278) (lf 16712130743) (lf 16712130743)) (lf 1035944471588290644))) (node (node (node (lf 112710479093893) (lf 7822284264148849655836) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228341787) (lf 8634040096878999814198) (lf 4228341787) (lf 4228341787)) (node (lf 123710025162911) (lf 828739306377019400) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293515) (lf 828759099599880230) (lf 3293515) (lf 3293515))) (node (node (lf 6862900449933387776138) (lf 981879282806915112) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505150469) (lf 8855419042361449857082) (lf 55530505150469) (lf 55530505150469)) (node (lf 131407277777095) (lf 127555697967112) (lf 131407277777095) (lf 131407277777095)) (node (lf 3187075) (lf 1044949476315889738) (lf 3187075) (lf 3187075))) (node (node (lf 11611185315) (lf 1080992560946429992) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 8855473088855513284672) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411994799) (lf 7674728317161321299980) (lf 131407411994799) (lf 131407411994799)) (lf 918836587893719098)) (node (node (lf 11745452199) (lf 8043744281021662281772) (lf 11745452199) (lf 11745452199)) (node (lf 186922681647172) (lf 9150621000632472748108) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577847519) (lf 7453205266386399789082) (lf 16577847519) (lf 16577847519)) (lf 1053965467167572064))) (node (node (node (lf 106505) (lf 1053928081825792028) (lf 106505) (lf 106505)) (node (lf 483357) (lf 9150639002936354357302) (lf 483357) (lf 483357)) (node (lf 15101321437) (lf 127552475791368) (lf 15101321437) (lf 15101321437)) (node (lf 3473755) (lf 127555698245674) (lf 3473755) (lf 3473755))) (node (node (lf 88521223397517) (lf 1008908577555300392) (lf 88521223397517) (lf 88521223397517)) (node (lf 56629748359235) (lf 954868679756546112) (lf 56629748359235) (lf 56629748359235)) (node (lf 1117024664621465828) (lf 1044949471886704648) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 102263909990440)) (node (node (lf 8486322024707295297670) (lf 7527109346167288709164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 1026937269984591944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507191877809) (lf 909815090625380372) (lf 132507191877809) (lf 132507191877809)) (lf 1053947875249963072)) (node (node (lf 131953275027628) (lf 8634103141776224976940) (lf 131953275027628) (lf 131953275027628)) (node (lf 14430036119) (lf 8634112170965712289876) (lf 14430036119) (lf 14430036119)) (node (lf 3547567) (lf 1044946174559731738) (lf 3547567) (lf 3547567)) (lf 837755296490520604)))) (node (node (node (node (lf 1597587) (lf 8633850931400998748188) (lf 1597587) (lf 1597587)) (node (lf 30239992635415) (lf 7822284278442500816950) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 8486529214475047567450) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 936849888300892192) (lf 3227943) (lf 3227943))) (node (node (lf 1243008891726479364) (lf 8412679153700431380508) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115691323553) (lf 1053944574500208698) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 7674566185375712411656) (lf 15504007363) (lf 15504007363)) (node (lf 3359083) (lf 909834889216999492) (lf 3359083) (lf 3359083))) (node (node (lf 53330676293661) (lf 128649974579240) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477224663142137864) (lf 8265096213702441074752) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1071985919098699946) (lf 7453160222693544607756) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 918828891043889196)) (node (node (lf 8633859947400709554314) (lf 9150449846254446313516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6510223433) (lf 1117015860944044104) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 127556502716436) (lf 1728691) (lf 1728691)) (lf 963882479772155980))) (node (node (node (lf 1630343) (lf 7527109337371195686940) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651826838) (lf 1116992771199664182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 8855491123045232099428) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 7453250307880231714852) (lf 3350935) (lf 3350935))) (node (node (lf 1515681) (lf 9150611967044938924060) (lf 1515681) (lf 1515681)) (node (lf 14161600707) (lf 8486457139288823463994) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 828759097586614280) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424627) (lf 1044949475510583358) (lf 3424627) (lf 3424627))) (node (node (lf 11476967587) (lf 1008926169741606952) (lf 11476967587) (lf 11476967587)) (node (lf 8634004080183119200394) (lf 8634058116775067467840) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 201218144985190) (lf 7453250294686092181516) (lf 201218144985190) (lf 201218144985190)) (lf 1008906381149601846)) (node (node (lf 97318390243469) (lf 8486421102795223040044) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 9150548943038434689100) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 7674638250666331865110) (lf 16577781975) (lf 16577781975)) (lf 981902375839809622))) (node (node (node (lf 918828891447050372) (lf 8412580074508629049372) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638576050203) (lf 8634058111277509328950) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070935) (lf 7674476113383164837896) (lf 14967070935) (lf 14967070935)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445))) (node (node (lf 8043618172539877081226) (lf 1116987273641295912) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 8634085135074296856634) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 7305793433487435923464) (lf 131407143526599) (lf 131407143526599)) (lf 774704907143184412)) (node (node (lf 125905692565637) (lf 7084369473998944649260) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849541) (lf 9150666030031676768320) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 8781559983183671934988) (lf 16040911023) (lf 16040911023)) (lf 1080966174479351866)) (node (node (lf 16040452263) (lf 9150548925446248644652) (lf 16040452263) (lf 16040452263)) (node (lf 120960574963908) (lf 9150548947436481200212) (lf 120960574963908) (lf 120960574963908)) (node (lf 16510730462) (lf 7453250302382673575962) (lf 16510730462) (lf 16510730462)) (lf 1035953267949748324))) (node (node (node (lf 270345) (lf 7896125283639350624284) (lf 270345) (lf 270345)) (node (lf 1564735) (lf 7822284280641524072506) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 6493929528659879837704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408225) (lf 7674755355251759988778) (lf 3408225) (lf 3408225))) (node (node (lf 87971467575436) (lf 1116994970222805032) (lf 87971467575436) (lf 87971467575436)) (node (lf 1468229559387750471) (lf 1026926274868215872) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 136355549880548) (lf 675616911396077580) (lf 136355549880548) (lf 136355549880548)) (lf 116557292929064)) (node (node (lf 26940786647049) (lf 8264979109117012951084) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 1117009263874179144) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789224625) (lf 936838887815544852) (lf 132506789224625) (lf 132506789224625)) (lf 112159514787912)) (node (node (lf 1466419) (lf 9150620983040286703660) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 9150666041026793046100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 7674584212968361459744) (lf 3293453) (lf 3293453)) (lf 963856087935942684))))) (node (node (node (node (node (lf 1138821) (lf 6715389547731715719196) (lf 1138821) (lf 1138821)) (node (lf 1466515) (lf 837769591081353270) (lf 1466515) (lf 1466515)) (node (lf 1843415) (lf 8486529212276024311894) (lf 1843415) (lf 1843415)) (node (lf 3162391) (lf 1044926383752790048) (lf 3162391) (lf 3162391))) (node (node (lf 663601) (lf 9150503880653881835548) (lf 663601) (lf 663601)) (node (lf 12953575607) (lf 8486367067296275890234) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714698912) (lf 7674521149379438624776) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309923) (lf 891813893100847152) (lf 3309923) (lf 3309923))) (node (node (lf 10805829787) (lf 981890277923356712) (lf 10805829787) (lf 10805829787)) (node (lf 127008023109831) (lf 7822338327135587500096) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545428901930) (lf 765688905285664780) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 126452897726504)) (node (node (lf 58827831877675) (lf 9150422824656682041388) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1080981565829988424) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 882802288551657492) (lf 974947) (lf 974947)) (lf 119856096297032))) (node (node (node (lf 2483200005) (lf 819740898920677404) (lf 2483200005) (lf 2483200005)) (node (lf 11437512780695877238806) (lf 8486367065097252634678) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 9150639022727563657306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 7453367399271520305184) (lf 3162411) (lf 3162411))) (node (node (lf 152837888065559) (lf 8412697168098940895260) (lf 152837888065559) (lf 152837888065559)) (node (lf 106115624206496) (lf 8043699252721969889338) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 1044925282630533128) (lf 1876069) (lf 1876069)) (node (lf 3244399) (lf 936857586492899398) (lf 3244399) (lf 3244399))) (node (node (lf 12953329821) (lf 1026932871938015272) (lf 12953329821) (lf 12953329821)) (node (lf 1486246156249423938) (lf 9150539929242110165056) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16175177957) (lf 7453178237092054122508) (lf 16175177957) (lf 16175177957)) (lf 981879285827190828)) (node (node (lf 3288703019) (lf 1008900880974020652) (lf 3288703019) (lf 3288703019)) (node (lf 132506252353743) (lf 1053968763756265544) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147447) (lf 127557308121108) (lf 8121147447) (lf 8121147447)) (lf 1026932874555457612))) (node (node (node (lf 1269899) (lf 8412553052910864777244) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 7896161326730020814902) (lf 12953526455) (lf 12953526455)) (node (lf 14832738461) (lf 9150666053121420951658) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 909828290805055524) (lf 3260743) (lf 3260743))) (node (node (lf 1270046982634954770) (lf 9150666010240467468316) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1613893) (lf 8412679170193105797178) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1044931879700398088) (lf 1892455) (lf 1892455)) (node (lf 3375481) (lf 1044957172494745668) (lf 3375481) (lf 3375481))) (node (node (lf 15235080355) (lf 1026943867054456872) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 8634085138372831739968) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090799) (lf 882806691430170636) (lf 132507192090799) (lf 132507192090799)) (lf 1080963975187660854)) (node (node (lf 1062946280693907596) (lf 8043735273822407524396) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 25233924214) (lf 7453376400973216923670) (lf 25233924214) (lf 25233924214)) (lf 1080981567642140758))) (node (node (node (lf 1302663) (lf 918820090991411228) (lf 1302663) (lf 1302663)) (node (lf 104466155454634) (lf 8634103147273783115830) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967038111) (lf 792708304429285384) (lf 14967038111) (lf 14967038111)) (node (lf 3359063) (lf 1044942876830105638) (lf 3359063) (lf 3359063))) (node (node (lf 15944730714125) (lf 1053942375476805672) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964839618) (lf 9150611983537613340730) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9076870068535266164902) (lf 7674737322161552801800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 954848891969896476)) (node (node (lf 56628540153895) (lf 8043600165833586163756) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 1035940071326974024) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317723713584) (lf 882790193923571732) (lf 202317723713584) (lf 202317723713584)) (lf 954868683179196480)) (node (node (lf 62126769446957) (lf 8855419034664868462636) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672326) (lf 8634085149367948017748) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 127555698114586) (lf 3195139) (lf 3195139)) (lf 1117019160485757030)))) (node (node (node (node (lf 1204359) (lf 7527046286976412385308) (lf 1204359) (lf 1204359)) (node (lf 12416606373) (lf 8043618185729653817398) (lf 12416606373) (lf 12416606373)) (node (lf 2040033) (lf 9150621006130030886998) (lf 2040033) (lf 2040033)) (node (lf 3293463) (lf 7305703374689027883040) (lf 3293463) (lf 3293463))) (node (node (lf 5570224147) (lf 8412670146501176623132) (lf 5570224147) (lf 5570224147)) (node (lf 12819325103) (lf 918836583665827898) (lf 12819325103) (lf 12819325103)) (node (lf 7181492323) (lf 828747002958528520) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 127555698294832) (lf 3457381) (lf 3457381))) (node (node (lf 10671579287) (lf 1053947873035026472) (lf 10671579287) (lf 10671579287)) (node (lf 1035945575865442438) (lf 8412634137495366893632) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407411962027) (lf 882782497342128140) (lf 131407411962027) (lf 131407411962027)) (lf 131950724382760)) (node (node (lf 102816082665643) (lf 7896071249239915102252) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714439) (lf 1035947767908483144) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 107764488110100) (lf 679987) (lf 679987)) (lf 125353654517832))) (node (node (node (lf 13221568645) (lf 8043600157037493141532) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841255) (lf 918834384642572342) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253801626) (lf 9150612004428334268512) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 7674737335355692335136) (lf 3309867) (lf 3309867))) (node (node (lf 10805764233) (lf 8412724189696705167388) (lf 10805764233) (lf 10805764233)) (node (lf 5033730115) (lf 8633995063081749282874) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 7453232278088559411208) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408241) (lf 127556906319946) (lf 3408241) (lf 3408241))) (node (node (lf 1008911880453079196) (lf 1026937269984591912) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 120410282221763) (lf 8486466149786613104704) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 7231844329804901122060) (lf 15906676909) (lf 15906676909)) (lf 1053936880133685292)) (node (node (lf 3020251149) (lf 1080958476085690412) (lf 3020251149) (lf 3020251149)) (node (lf 1080987069898670284) (lf 1117021358502264904) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2040055) (lf 7453205264187376533526) (lf 2040055) (lf 2040055)) (lf 1008922874092453972))) (node (node (node (lf 42334217805837) (lf 9150422815860589019164) (lf 42334217805837) (lf 42334217805837)) (node (lf 2039993) (lf 8265105215404137693238) (lf 2039993) (lf 2039993)) (node (lf 15101321435) (lf 5903588682303826657288) (lf 15101321435) (lf 15101321435)) (node (lf 3457353) (lf 7674755351953225105444) (lf 3457353) (lf 3457353))) (node (node (lf 120407060603027) (lf 918828887084204072) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 8265123232001670463546) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400238163494748198) (lf 909828288926007304) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473785) (lf 1044957172628963398) (lf 3473785) (lf 3473785))) (node (node (lf 55528088969251) (lf 1117015860944044072) (lf 55528088969251) (lf 55528088969251)) (node (lf 1495239061920104460) (lf 8634103152771341254720) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194287) (lf 999900281742016524) (lf 16175194287) (lf 16175194287)) (lf 864793392365174842)) (node (node (lf 11879702695) (lf 8634031084182186917932) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 8634103159368411021388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708339384) (lf 828750302701420570) (lf 136905708339384) (lf 136905708339384)) (lf 1080983766665396314))) (node (node (node (lf 1695903) (lf 1008892084880998428) (lf 1695903) (lf 1695903)) (node (lf 855786745484361882) (lf 8855473083357955145782) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556818512) (lf 909801896485748744) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359067) (lf 909828291207708714) (lf 3359067) (lf 3359067))) (node (node (lf 2214830101) (lf 954865381221548072) (lf 2214830101) (lf 2214830101)) (node (lf 8412670172895966150788) (lf 9150639005135377612858) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803303) (lf 1044946173351772168) (lf 136905372803303) (lf 136905372803303)) (lf 1035913685262712860)) (node (node (lf 1035923583015338118) (lf 8855256905078282829868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 963886874261880904) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107185) (lf 101165807435796) (lf 132507192107185) (lf 132507192107185)) (lf 1008911878707740736)) (node (node (lf 132504104607919) (lf 8855446056262632734764) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038151) (lf 8634103163766457532500) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 1044942876024799258) (lf 3318163) (lf 3318163)) (lf 1117021359777448042)))) (node (node (node (node (lf 1335435) (lf 8264916049926136627228) (lf 1335435) (lf 1335435)) (node (lf 1458340) (lf 9150422830154240180278) (lf 1458340) (lf 1458340)) (node (lf 50033349713947) (lf 8486511200076538052698) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 882806692772347936) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 9150539909450900865052) (lf 14161240211) (lf 14161240211)) (node (lf 4362477601) (lf 1008908577555415098) (lf 4362477601) (lf 4362477601)) (node (lf 15369789635) (lf 7231844327605877866504) (lf 15369789635) (lf 15369789635)) (node (lf 3408231) (lf 999903583229689918) (lf 3408231) (lf 3408231))) (node (node (lf 14966579351) (lf 116553870278696) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 9150503900445091135552) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458690218) (lf 999876089398591500) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 837764098019508268)) (node (node (lf 129205167038635) (lf 8486367059599694495788) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 1026943867054456904) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023603) (lf 909831583300042772) (lf 2023603) (lf 2023603)) (lf 131950455947336))) (node (node (node (lf 1122439) (lf 9150404801462079504412) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651925158) (lf 1026920777310076982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 9150639026026098540640) (lf 14832853205) (lf 14832853205)) (node (lf 3408183) (lf 1044949473497317408) (lf 3408183) (lf 3408183))) (node (node (lf 1515671) (lf 8486529180390187106332) (lf 1515671) (lf 1515671)) (node (lf 14161584323) (lf 8043735281518988918842) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 7305676339897124077576) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506545) (lf 1044942878440718398) (lf 3506545) (lf 3506545))) (node (node (lf 3422871587) (lf 1026938369496236072) (lf 3422871587) (lf 3422871587)) (node (lf 129207314800843) (lf 8265123235300205346880) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 828752500785184780) (lf 62129856929895) (lf 62129856929895)) (lf 837769595577647158)) (node (node (lf 97318390292645) (lf 8043699245025388494892) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 8634031101774372962380) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 828753600967917590) (lf 2023655) (lf 2023655)) (lf 1053958870366240852))) (node (node (node (lf 112711552966797) (lf 7896071240443822080028) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959840795) (lf 8855401025763917086774) (lf 3959840795) (lf 3959840795)) (node (lf 15101321423) (lf 7231754255613330292744) (lf 15101321423) (lf 15101321423)) (node (lf 3391821) (lf 1044931881713664038) (lf 3391821) (lf 3391821))) (node (node (lf 8043492070650799079562) (lf 1008900880973791272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 9150566947541339553850) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 1071957875511640072) (lf 131407277777063) (lf 131407277777063)) (node (lf 3219847) (lf 1044957173300052048) (lf 3219847) (lf 3219847))) (node (node (lf 15369281699) (lf 1117021358502264872) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301387) (lf 9150620994035402981440) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040943823) (lf 1044942875085275148) (lf 16040943823) (lf 16040943823)) (lf 1008908580441292858)) (node (node (lf 12819226795) (lf 8412679162496524402732) (lf 12819226795) (lf 12819226795)) (node (lf 186922681647124) (lf 8855491109851092566092) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577847487) (lf 7453223280784909303834) (lf 16577847487) (lf 16577847487)) (lf 1080987064931844192))) (node (node (node (lf 270349) (lf 1080949679992668188) (lf 270349) (lf 270349)) (node (lf 532525) (lf 9150666024534118629430) (lf 532525) (lf 532525)) (node (lf 123710025212113) (lf 5903633718300100444168) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490139) (lf 7453340383171314171946) (lf 3490139) (lf 3490139))) (node (node (lf 121506840682651) (lf 1026922976333217832) (lf 121506840682651) (lf 121506840682651)) (node (lf 56630687899719) (lf 963875879145504832) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957033582820) (lf 8781587002582412951560) (lf 131957033582820) (lf 131957033582820)) (lf 105562176487464)) (node (node (lf 26940786663461) (lf 7822257251347178405932) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 1035944469373550664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057856721) (lf 936836688792256532) (lf 132507057856721) (lf 132507057856721)) (lf 1116998269764829248)) (node (node (lf 1080969475564880044) (lf 8855464070661142249516) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 122609976631495) (lf 9150621005030519259220) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178761) (lf 1044949473094664218) (lf 3178761) (lf 3178761)) (lf 864776894657396764)))) (node (node (node (node (lf 1597603) (lf 8855211860285916020764) (lf 1597603) (lf 1597603)) (node (lf 34638307581975) (lf 7896071254737473241142) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 8634103167064992415834) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 127555698163744) (lf 3260711) (lf 3260711))) (node (node (lf 10182981046450943836164) (lf 8486466129995403804700) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288670369) (lf 1080966172667084858) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 8191075019440519381000) (lf 15504007331) (lf 15504007331)) (node (lf 3391851) (lf 936856486981271620) (lf 3391851) (lf 3391851))) (node (node (lf 6510092321) (lf 131948912115752) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 8412670166292385923136) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 6125012663782550487052) (lf 16175177963) (lf 16175177963)) (lf 918828891312324652)) (node (node (lf 8633913991695816810634) (lf 918828887084433452) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965257) (lf 1035953265466703944) (lf 7583965257) (lf 7583965257)) (node (lf 135255098540210) (lf 936857579513495572) (lf 135255098540210) (lf 135255098540210)) (lf 981896878281670732))) (node (node (node (lf 4899282953) (lf 7822257242551085383708) (lf 4899282953) (lf 4899282953)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 9150639028225121796196) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 828759099465662500) (lf 3522881) (lf 3522881))) (node (node (lf 1515657) (lf 8634112140179386712092) (lf 1515657) (lf 1515657)) (node (lf 15235342531) (lf 8634031091878768312378) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070778040516) (lf 7231916385199915925512) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473779) (lf 1044943978355015748) (lf 3473779) (lf 3473779))) (node (node (lf 12013838499) (lf 1026940568519524392) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478226456714) (lf 8855419045659984740416) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 201218077835366) (lf 828759097855049740) (lf 201218077835366) (lf 201218077835366)) (lf 1026920779927552054)) (node (node (lf 130304007577765) (lf 8633995055385167888428) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 8412697194487219961932) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 909828289865531414) (lf 16577650871) (lf 16577650871)) (lf 1008923973335646294))) (node (node (node (lf 7527046286980775231620) (lf 8486367050803601473564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015911276715) (lf 8412724203990356328502) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099679) (lf 1044912088490803208) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391829) (lf 936849888703545382) (lf 3391829) (lf 3391829))) (node (node (lf 1286173) (lf 837769590141796392) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 9150593969139103825978) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 7674728314962298044424) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 819740903416971292)) (node (node (lf 15369281669) (lf 819749695013699628) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 954875276826345544) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 1044949472155140108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1116994971498381370)) (node (node (lf 16040583343) (lf 8265123224305089069100) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 8412697198885266473044) (lf 1761367) (lf 1761367)) (node (lf 16510730430) (lf 855785094605422618) (lf 16510730430) (lf 16510730430)) (lf 1080989263955099748))) (node (node (node (lf 401417) (lf 8043699236229295472668) (lf 401417) (lf 401417)) (node (lf 35738356244535) (lf 7896071256936496496698) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305041) (lf 828744803935240200) (lf 15101305041) (lf 15101305041)) (node (lf 3440993) (lf 1044946175633473578) (lf 3440993) (lf 3440993))) (node (node (lf 120957017759898) (lf 105557948629032) (lf 120957017759898) (lf 120957017759898)) (node (lf 1468229559387742274) (lf 1035933474257174592) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1925227) (lf 693631310173995020) (lf 1925227) (lf 1925227)) (lf 117656804573224)) (node (node (lf 1333091880732508196) (lf 8412553061706957799468) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027448523) (lf 981902372551442504) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587536) (lf 101166210138132) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 116557292929096)) (node (node (lf 3959873587) (lf 8855491092258906521644) (lf 3959873587) (lf 3959873587)) (node (lf 15101255893) (lf 8412697199984778100822) (lf 15101255893) (lf 15101255893)) (node (lf 3178773) (lf 828753601639006240) (lf 3178773) (lf 3178773)) (lf 1008892084880736284))))) (node (node (node (node (node (lf 1204357) (lf 6862963500321660567580) (lf 1204357) (lf 1204357)) (node (lf 12550856883) (lf 7527109351664846848054) (lf 12550856883) (lf 12550856883)) (node (lf 2040023) (lf 8634103164865969160278) (lf 2040023) (lf 2040023)) (node (lf 3211543) (lf 7453250305681208459296) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 7896161312436369653788) (lf 1543675923) (lf 1543675923)) (node (lf 12953575599) (lf 8633941019886220738618) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 1044917586049024008) (lf 1859683) (lf 1859683)) (node (lf 3375461) (lf 909828291610361904) (lf 3375461) (lf 3375461))) (node (node (lf 10805829783) (lf 1008911876090232872) (lf 10805829783) (lf 10805829783)) (node (lf 963883583311200390) (lf 7896125303430559924288) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1630361895557480490) (lf 792710503452540940) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126453166161960)) (node (node (lf 1342104577746755618) (lf 864785691287486508) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14966972619) (lf 1117010363385823304) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 891809487940616212) (lf 974931) (lf 974931)) (lf 123154362794056))) (node (node (node (lf 4630683653) (lf 7527091322972686172188) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091751) (lf 8633941017687197483062) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 9150666044325327929434) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 7674728328156437577760) (lf 3195179) (lf 3195179))) (node (node (lf 14429642899) (lf 8486484144393913319452) (lf 14429642899) (lf 14429642899)) (node (lf 106115221553312) (lf 8265060181606887161914) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542276) (lf 828753600028393480) (lf 195719848542276) (lf 195719848542276)) (node (lf 3285391) (lf 127556637884486) (lf 3285391) (lf 3285391))) (node (node (lf 15100813469) (lf 1053954470104891432) (lf 15100813469) (lf 15100813469)) (node (lf 113813212455107) (lf 8043744292016778559552) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177933) (lf 6125039685380314759180) (lf 16175177933) (lf 16175177933)) (lf 981879286095626284)) (node (node (lf 26941055131661) (lf 1026915279751938092) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353741) (lf 1080990361923141704) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798679) (lf 127558247759892) (lf 7986798679) (lf 7986798679)) (lf 1080976069815566412))) (node (node (node (lf 1400971) (lf 8486340029205837201436) (lf 1400971) (lf 1400971)) (node (lf 136902151184567) (lf 8412670160794827784246) (lf 136902151184567) (lf 136902151184567)) (node (lf 8265136760400524181660) (lf 630578715964833800) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293511) (lf 936849888569327652) (lf 3293511) (lf 3293511))) (node (node (lf 102815008792731) (lf 837764092583575592) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412128323) (lf 8634040099078023069754) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808136231) (lf 855785093397463048) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408249) (lf 1071984267817238596) (lf 3408249) (lf 3408249))) (node (node (lf 12013887651) (lf 1035951066443415592) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 8855446067257749012544) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 891813890684928012) (lf 16175194343) (lf 16175194343)) (lf 1080963975456096310)) (node (node (lf 1062944631225090188) (lf 8265096202707324796972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 8634085144969901506636) (lf 14430134419) (lf 14430134419)) (node (lf 3080313) (lf 7674755344256643710998) (lf 3080313) (lf 3080313)) (lf 1117010364661170262))) (node (node (node (lf 1433735) (lf 954848888547246108) (lf 1433735) (lf 1433735)) (node (lf 104466155454618) (lf 8855464076158700388406) (lf 104466155454618) (lf 104466155454618)) (node (lf 8265145767599913156766) (lf 101164196724744) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408215) (lf 1044943976341749798) (lf 3408215) (lf 3408215))) (node (node (lf 1946378261) (lf 864793387331960872) (lf 1946378261) (lf 1946378261)) (node (lf 954875284410613892) (lf 8855473085556978401338) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 1044943974328483848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 963856091224653852)) (node (node (lf 1324087979945549858) (lf 8264961094718503436332) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 114912724033677) (lf 1053954470104891464) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 891797393312530452) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 954868683447631936)) (node (node (lf 62126769446953) (lf 9150566939844758159404) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104419007622332438) (lf 8855446078252865290324) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 7453340374375221149722) (lf 3227907) (lf 3227907)) (lf 1117019160754192486)))) (node (node (node (node (lf 1335431) (lf 7822194192156302082076) (lf 1335431) (lf 1335431)) (node (lf 12349489316) (lf 8264979114614571089974) (lf 12349489316) (lf 12349489316)) (node (lf 136354475983060) (lf 8855491115348650704982) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326231) (lf 7453277327278972731424) (lf 3326231) (lf 3326231))) (node (node (lf 10403111059) (lf 8486457122796149047324) (lf 10403111059) (lf 10403111059)) (node (lf 12819325087) (lf 954865381221662778) (lf 12819325087) (lf 12819325087)) (node (lf 106993846205060452603936802) (lf 7453178234893030866952) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3506533) (lf 1044949474571059248) (lf 3506533) (lf 3506533))) (node (node (lf 12819095707) (lf 1080969471201902632) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453701) (lf 8486421113790339317824) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 891789696731086860) (lf 131407411765419) (lf 131407411765419)) (lf 136348502523944)) (node (node (lf 129204361732267) (lf 8043645201829859950636) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 1053962166686400584) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 108863999754260) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 126452897726536))) (node (node (node (lf 11074117765) (lf 8264961085922410414108) (lf 11074117765) (lf 11074117765)) (node (lf 105015642841239) (lf 954863182198407222) (lf 105015642841239) (lf 105015642841239)) (node (lf 990912328639266970) (lf 8634112177562782056544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326251) (lf 1044943975939096608) (lf 3326251) (lf 3326251))) (node (node (lf 12416458903) (lf 8486511165991677591580) (lf 12416458903) (lf 12416458903)) (node (lf 5033746499) (lf 8855355991966666555450) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 7674593206973476683784) (lf 128108474425541) (lf 128108474425541)) (node (lf 3441009) (lf 999913478834339920) (lf 3441009) (lf 3441009))) (node (node (lf 1335331) (lf 1053958868151468072) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 8634040102376557953088) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 7305631306099873546252) (lf 15906480301) (lf 15906480301)) (lf 1080958477897957420)) (node (node (lf 3288703013) (lf 1116987273641525292) (lf 3288703013) (lf 3288703013)) (node (lf 131956429430990) (lf 1117024657037197384) (lf 131956429430990) (lf 131956429430990)) (node (lf 16712130791) (lf 7674566193072293806102) (lf 16712130791) (lf 16712130791)) (lf 1026937272333533268))) (node (node (node (lf 9887797121271134789636) (lf 864776895194464284) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16711688377) (lf 8412679167994082541622) (lf 16711688377) (lf 16711688377)) (node (lf 123710025162959) (lf 6124949611188743929864) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195211) (lf 1044946175230820388) (lf 3195211) (lf 3195211))) (node (node (lf 120409073885339) (lf 954857684640038952) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042054213) (lf 8412697184591615311930) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777123) (lf 936849886690279432) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506553) (lf 1071984267951456326) (lf 3506553) (lf 3506553))) (node (node (lf 55528357437477) (lf 1117018059967332392) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495237412451287052) (lf 8855464081656258527296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943847) (lf 127555697999884) (lf 16040943847) (lf 16040943847)) (lf 102263641669690)) (node (node (lf 12819243183) (lf 8855392013067104190508) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8855464088253328293964) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 7231844337501482516506) (lf 1941725) (lf 1941725)) (lf 1026943869403299936))) (node (node (node (lf 1695919) (lf 1026906483658915868) (lf 1695919) (lf 1695919)) (node (lf 532539) (lf 9150620988537844842550) (lf 532539) (lf 532539)) (node (lf 193520556818464) (lf 936823494652624904) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391835) (lf 936849888971980842) (lf 3391835) (lf 3391835))) (node (node (lf 2214830093) (lf 963872580610506792) (lf 2214830093) (lf 2214830093)) (node (lf 1026937276964839556) (lf 9150666026733141884986) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136905372803301) (lf 8781559980984648679432) (lf 136905372803301) (lf 136905372803301)) (lf 1116978478555529244)) (node (node (lf 1035927981061849222) (lf 7084387488397454164012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 981901273039798344) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074449) (lf 882793492458504212) (lf 132507192074449) (lf 132507192074449)) (lf 1026926277485690944)) (node (node (lf 132504104607917) (lf 9150593961442522431532) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038103) (lf 8855464092651374805076) (lf 14967038103) (lf 14967038103)) (node (lf 3482023) (lf 7453376403172240179226) (lf 3482023) (lf 3482023)) (lf 1117024658043895920)))) (node (node (node (node (lf 1597579) (lf 8412490002516081475612) (lf 1597579) (lf 1597579)) (node (lf 1507492) (lf 864791188845625398) (lf 1507492) (lf 1507492)) (node (lf 1558297154224275530) (lf 8634085152666482901082) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309861) (lf 891813892027105312) (lf 3309861) (lf 3309861))) (node (node (lf 945853788618670227) (lf 8043744272225569259548) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1441187619047604256) (lf 1026922976333332538) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 7305631303900850290696) (lf 15369789603) (lf 15369789603)) (node (lf 3424615) (lf 127556101013566) (lf 3424615) (lf 3424615))) (node (node (lf 14966841503) (lf 125351037042728) (lf 14966841503) (lf 14966841503)) (node (lf 1477224663142154308) (lf 7896161332227578953792) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1071986469458493610) (lf 127552744226828) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 94567060275244)) (node (node (lf 129205167022243) (lf 8633941012189639344172) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192781) (lf 1035951066443415624) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 891820483057057812) (lf 1859795) (lf 1859795)) (lf 136348502523976))) (node (node (node (lf 1237127) (lf 7084387479601361141788) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925142) (lf 1035927976699035702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 9150666047623862812768) (lf 14832853197) (lf 14832853197)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871))) (node (node (lf 12416458889) (lf 8634103132980131954716) (lf 12416458889) (lf 12416458889)) (node (lf 15235326147) (lf 8265096210403906191418) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 7453250292487068925960) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359091) (lf 7674755366246876266558) (lf 3359091) (lf 3359091))) (node (node (lf 6644097059) (lf 1053959967663112232) (lf 6644097059) (lf 6644097059)) (node (lf 129207314768067) (lf 8412697187890150195264) (lf 129207314768067) (lf 129207314768067)) (node (lf 1648379043718709350) (lf 828753600296828940) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 100064618414134)) (node (node (lf 97318390292621) (lf 8265060173910305767468) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 9150539935839179931724) (lf 6107603027) (lf 6107603027)) (node (lf 2023639) (lf 7453250300183650320406) (lf 2023639) (lf 2023639)) (lf 1080980467862077524))) (node (node (node (lf 774704907278172292) (lf 8043645193033766928412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3959775259) (lf 9150548930943806783542) (lf 3959775259) (lf 3959775259)) (node (lf 15101321375) (lf 7305541231908302716936) (lf 15101321375) (lf 15101321375)) (node (lf 3457357) (lf 882806693175001126) (lf 3457357) (lf 3457357))) (node (node (lf 8043618172539944263818) (lf 1026915279751708712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289283) (lf 8412724206189379584058) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 7305766411889671651336) (lf 135805324288199) (lf 135805324288199)) (node (lf 3416479) (lf 1071984268622544976) (lf 3416479) (lf 3416479))) (node (node (lf 11611185285) (lf 1117024657037197352) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323595) (lf 8855491103254022799424) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943791) (lf 7674755338759085572108) (lf 16040943791) (lf 16040943791)) (lf 1026922978950807610)) (node (node (lf 16040452267) (lf 8634040091381441675308) (lf 16040452267) (lf 16040452267)) (node (lf 14295916741) (lf 9150639015030982262860) (lf 14295916741) (lf 14295916741)) (node (lf 16577716415) (lf 828753601236353050) (lf 16577716415) (lf 16577716415)) (lf 1117015861950873696))) (node (node (node (lf 401421) (lf 1116978477548503068) (lf 401421) (lf 401421)) (node (lf 532509) (lf 864793387868880954) (lf 532509) (lf 532509)) (node (lf 15101321425) (lf 6051207670890045292552) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 1044942877098541098) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 1035930175722176552) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468220762355195970) (lf 981890277923422272) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136355080093924) (lf 1044957168468213768) (lf 136355080093924) (lf 136355080093924)) (lf 9060286504)) (node (node (lf 22542605918217) (lf 7896044227642150830124) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 1053958868151468104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856689) (lf 999887084514967572) (lf 132507057856689) (lf 132507057856689)) (lf 1116998270033264704)) (node (node (lf 131954281685166) (lf 9150611975841031946284) (lf 131954281685166) (lf 131954281685166)) (node (lf 122609976631447) (lf 8855491114249139077204) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 7305649331493499338784) (lf 3227913) (lf 3227913)) (lf 85766739132444)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150359765465805717532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424633159703) (lf 8043645207327418089526) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610379350219) (lf 8855464095949909688410) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 1071957877122252832) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 8634040082585348653084) (lf 1237015) (lf 1237015)) (node (lf 869299194036617376) (lf 1116994970222919738) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442819) (lf 1044923083607244808) (lf 15772442819) (lf 15772442819)) (node (lf 3441003) (lf 127556503666756) (lf 3441003) (lf 3441003))) (node (node (lf 10805829789) (lf 136347495497768) (lf 10805829789) (lf 10805829789)) (node (lf 50032947060803) (lf 8486457142587358347328) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906726117) (lf 828747003226963980) (lf 15906726117) (lf 15906726117)) (lf 954857688062918700)) (node (node (lf 8633913990596238000266) (lf 954857684640268332) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096337) (lf 1053967664244621384) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 999907975236206612) (lf 2023543) (lf 2023543)) (lf 1008918475777507404))) (node (node (node (lf 1188989886728839172) (lf 7896044218846057807900) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12953526455) (lf 7896125297933001785398) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 9150666049822886068324) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 1044931881579446308) (lf 3547567) (lf 3547567))) (node (node (lf 101165808402568) (lf 9150620974244193681436) (lf 101165808402568) (lf 101165808402568)) (node (lf 14161633475) (lf 8855392020763685584954) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 7305703361494888349704) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3506547) (lf 7674755369545411149892) (lf 3506547) (lf 3506547))) (node (node (lf 15235063971) (lf 1035947767908483112) (lf 15235063971) (lf 15235063971)) (node (lf 8634058123378647646346) (lf 9150566950839874437184) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090855) (lf 7453277316283856453644) (lf 132507192090855) (lf 132507192090855)) (lf 1035927979182309430)) (node (node (lf 130304007577741) (lf 8855355984270085161004) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 8634058123372137234508) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 936849887629803542) (lf 2039929) (lf 2039929)) (lf 1008923973604081750))) (node (node (node (lf 1302667) (lf 8633941003393546321948) (lf 1302667) (lf 1302667)) (node (lf 105015911276699) (lf 8634085132875273601078) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070927) (lf 675614712372822024) (lf 14967070927) (lf 14967070927)) (node (lf 3424597) (lf 999900283486847014) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236565) (lf 963870381587218472) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 8486529196882861523002) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 1044942874816839688) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 837755301926486044)) (node (node (lf 1026915284114751620) (lf 7527091331768779194412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 963882476215304264) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974385) (lf 909809593067159572) (lf 1974385) (lf 1974385)) (lf 105562176553024)) (node (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 8634058127770183745620) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510599358) (lf 909828290133966874) (lf 16510599358) (lf 16510599358)) (lf 1053968765970890854))) (node (node (node (lf 663561) (lf 8412634117704157593628) (lf 663561) (lf 663561)) (node (lf 174826644299830) (lf 8043645209526441345082) (lf 174826644299830) (lf 174826644299830)) (node (lf 15101304993) (lf 7231799291609604079624) (lf 15101304993) (lf 15101304993)) (node (lf 3473761) (lf 1044949474168406058) (lf 3473761) (lf 3473761))) (node (node (lf 990879889489084556) (lf 918839882200645672) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211393151171) (lf 1053947873035092032) (lf 118211393151171) (lf 118211393151171)) (node (lf 61030076604459) (lf 720652908340871180) (lf 61030076604459) (lf 61030076604459)) (lf 123154362794024)) (node (node (lf 1333088032240467976) (lf 8486340038001930223660) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14027448519) (lf 1008923970718318664) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919587504) (lf 891803990382395412) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 116557561364552)) (node (node (lf 1499315) (lf 9150638997438796218412) (lf 1499315) (lf 1499315)) (node (lf 16711868629) (lf 9150566962934502342742) (lf 16711868629) (lf 16711868629)) (node (lf 3195157) (lf 7305658338692754096160) (lf 3195157) (lf 3195157)) (lf 1026906483658653724))))))
set_option maxRecDepth 524288 in
private def p27779 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc3128d490c4a3ec47df4fdb85620fb41c583069f973f2c04d4e0f8cda19e42364625817a189466080bb00f6383a7ecc0a30bd3135c2f446bb9faa1aea7ebc37f07513f562ba85d09fa707042e84fd1804e026a7e7c01d05d13f3629583709f9718142fe462581021892782cf05052133be100826a8c4b01f467746198266186431281670316086412882909e0b07742ed4cef9e0a326405e8e188a7314e46774fc986d6016a7d1c5b70bb53c1605c8ee581763332656c5210ba120762958ef68db312e417546d78cda105a361c60101351afe35f8e010d8601ec656458f8be6163a36ac4b90d970ac417546c3817a396a15bc2b7056a1672360c02f03820dbc02d46bf8176396a35ec5b708a2176a359c0e50d651aee1d78f0507551ace0448fb88c3b3dac30e84d71f1d08ce119859504751aae01d8fa28d430e5c1a546979dca2072345c6cb0d751a0e36586968cd31b2c33446558d961a2a31fc6d70ca918c636b86308bcf1b0c2f346018d86180231ec63f0c79188e31f86228d031a0c34046758d0619d2335c6830cd5198e34186628cb31a0c32c469b8d661a8234cc6b30d31195e35986568c9b1acc326468d8d661a322f5c6d90bd51a4e36c869a8cef1b64349463b8c761aaa247c677091d1aa633b86a88c2f19dc30b45e58daa17922c7c6c10b1d1ade35f858e8d0b1af42c745eb8d6e163a247c685091d00062f580008bd317a400045e78bce00022f2c5e500013e0e01c8f829e77011c79d4f37808e3cda79cc0471e713bfe01d8efe8673012419c405d8086017202dc04300b505ae01c816a8677012419d433f80920cfa0b7c03902dd05b601c816c82e300e40b841a1808e06820ccc0470331066e023819a833b011c0ce4ef5808e3bd20cfc047033d0c2601d8308815700dc05540598086016202bc04300ad3ba60228ee881ab011406a40d3808a034a06cc04501b10c2e01d830a861b00ec186430780760c1a78dc2b91e3505ce01c81729f8f31b40728c589f8b022406f80c49f87127c00f4fc1815e39b27dfc07d19993c161b58f049f673ecc07080df1a213ef60598d909f7702cc70c80df1b213ee612d86158c2a03127dbc0bd1d213ed605b8e909f6734c40728d729f6300a40204faf816e377a7d6c21d1f1d3c5e23d8f169f57120c1d746158c2a062a369c52303891a9e2a085e08c2b1a9c30a46398cee18e2308c6d30c213ea604380a09f4f04e40af4fa58716139a7d1c37f00e13e861c080708c87190c327c6d50c9d3e7e02381cb00e10cf6024833c868301241a04f9d894a057a7cdc2d909811ae636b86b90b1d3e662bd81f69f2f090411b4f9580d614ec13f855f052607da7c9c57b03e53e46045825b043a03147c786090c2518b633b862c8c831b0c32046498c761922113c139044d3e3e04580a09f1b096c0c34f8b8772112c20c4f6780723d9a7c4c17d0c421b32353c6a70c553e1e0dd81f09eef010c0dd8f769f0b052c10a4f83839a05aa310c6b30c413e0605883fa8be317c43314f67839a3d9a7bfcf2d08dd19be36b866e9efb182431446c98d961b2232ec6d70cb93dee09482a49ef30e0c03846258da6189230dc6c30c3517de36185f69edb163c7b686869eef00bc02b46278daa189a7bac129054d3dce021802900ad05a609981689ee300ac02046098d861822302c6d30c09089e0ec8039044e05aa7b7c6a70c291866369861881af011406b460b8c161a9c30e45ff8daa17fa7b6c6d90d6d187e0238f6c8bdb17b430f469d8dae1a727b6c1d50339036e02280da9ed704cc0b340db811e036a7b4c03903b23d9e09c816a8d6300e40ec813902d917be2f786b0805b00b40204f65808a036a7b1c5470bb918de1cc8f308be717cc31b4145828605142ce4f6187aa171633185c50be317c43674f5f8b4217027aec5a705ea0f927adc1ff04213d6678e801e8cbf11bc1da867d0cbe0f527abc13b005e057a319c6d90c653d561008f53849a08427a8c30305853d3e12482109e9b08041084f4b886e174235dc6bb0b1d197e365865e9e9316b42ee4f4788aa3cf27a2c65b0cdb1b643364f4387ca3d0632d86658db2199279fc26704d208240cd4f3d83da01c2251c0190036128a79dc14903ae066a79cc1d503313cde0e9819a9e6b110429582dd06e13cce290843706620dc2798c5c11e5f11b4796c6c90d9619f2795c3b507a504f609e813b04d53ca6133826b1e4f011c09d81d503353c1e15c8f069e4b01241c282b906813c8e32284d78d4e182a268c4d109ae1672790c201041d3c7e0318069003d3c7609e813f0b393c6e01d8385060d3c661c780709e2f0e0478ac10b08cd3c4e29785d09e2311ec787c381075d3c360fb8f0b80d604b2784c5ad0b6a13c2783c049070a0ce2782c4810ba13c0e23a85d09e030dfc01d82b10611010601a80409dff0dfc1834efd878a0f1c2cd820f1df705740aa801e9df314bc77bc4450ba13bd60a081988a0b0c8428245c38b8612a4779c6c70d131b5c3444ef18a5e3bbe21e85d09ddb0c8420e4eeb8b461712774c09501a93b9e2d285c490973b9c137827710953b9e43082731511273e5918275139d3b9613b827913312076430827510393b8e1df83c1003d3b860f2856882e705040e981729dbf112c1dc84169db30e4c76c4edd82ca05f276dc39507322f2276cc2f5062d) (q (ReplayFast.packedGroup 6 0x10aa6fcc27b054537ce28e85d09be30ae418442ef8caa1a7a172c2e500160bba6f7c5ef0ad137a6018835d05660b9a6f3c5990981377e32e8689094e162c1e94ddb82b208526eac249042d374e21b80550b7b033c08042b58b2e12fc25e8033056a0b9a11bc5bd015208da6e3c2011b8b06541354dbd8926144a6dbc129054536ce21b8331085136b621c8d949b5319ec2364d95819e10aa6c8cf2d0b8135e624b801e9ae71b3c2e04d698d8e17026afc67b0cfa197436483d50b0e17026adc497092a007a6acc3d3058a040c1bd8119072211c26abc3bd0851354621985d0995b10f46564d3b83d601c2698c10900e134962a68070824304840384d1b8d923b9a675c249054d33a60ca851499b3056465bc2010429328e32b8672991f08041324c8383de1602636c1d718b304ec0cd46bf8b821b2434f46b38bae099a31dcf8b0ce218be36485c08c5b122c283462b876e1072312c5b70bc5187602180708c3710dc21746198062016230ac4990a25182e21f81028533073c14c8f988c0300a402c45fb83a215cc1c1855c88b311642fbc3c3085117d6086808f01a514e629783788903108c77442f38b6e1772154c0930402034a050c21d014108c61f780aa8453057c10182108317147c7ee40d781a6035c04a8428831312847e1416988861742057c2bd05761672027c6250d7e013c0578cb700f601fc0398e071cf634ec6ed81691c763ddc01780b30a6d05a60b481cf05363e6473e416982ee04c473a81691f8236da0b4c21d1f5a182c0b340af809e39b2045c36901f20162027c6bf0c4a013c03d807f00e6022c6e98df11a4a35a40b48043004202bc0e7829b02121aac30c8def0bea00fc1888df31bd215ec1b38483076105a60bb8dd52002377a057cde71b5208740438f6b0c160282045c04f00e601fc03d86bf0c4a022c6988d57015e354414d81cf1f323562057c13304b6062c31486091f5a1aca045c04f00fe01ec35f8625015e022c0bb81691bf2400470c4169839e0a6c7268f871f32393a045c07f00f6022c7188e19039e0a647cc8e32811701fc05d8d911d56073c08480430d560a6c30c85f5004200fc04485fd0266062406e808b0c2a02746de82511d460f3c1488311046208bc0b48e9a8313042414d8483025905a60188367016f0adc17340af809e01fc03d86bf026618940578e211ae638c412d80890042062c30a862901ba17dc30d85e71eee0aa46fc8177007e05a417984c503ea38aa057c04f0d7e04cc31280b702ee02bc7488d911c8a096c0448f7701ba1852057c189011202bc8008e4a815f04cc12d818b0c5218247d68fb901ba3ddc0578db2831340046bc40b7809e01fc35f8625016e06246c8808900423a44099825b031618a42fb861b0bce00fc0b482a905e613140fa8ea2831302bc03f80b7031202240108229053a14e475c857b090201440fc4539816614dc2408eb88a6f03e42e842298266096c0c586290bee182430d85e7007e3eb40b482a905e613146e281f586fe0c220c4cd950c3a357a05bc1331d6e096c0c586290c123eb46e380af1d55013e0278c8f1f62349403a8f6e809f1afc312804f19b102ce0df8fc8809f04cc0fa804f1f8e316403a8c99011618aa027c04f0166352403a8e188167013c0568d491ff2022c6de404f839e04cc14c80b3016e07dc0f88fb31b5a03ec2af81a30a5202240c486290c5e18b430086090c7608a402780750106346c6ab8f8f0ae6059429b8d5a809f17ec6988023009e027400082c7005a3892114c627100107d67d88c6d1dca3fbc6668ee51932020c67480890266185412881cf053208a47c38c8319463ef40128219052201b408b8ceb03ea18242f380a305520f741f0830719c507d631486a50312068c0fa855f0ae614e27b9c68b0ce2105a66cc6bf026633647c88ff69b5b35cc03a8d1099b304cc66c900304b6062c31486091f5a36b47dd8fee99b303747da8f7d19b202b46664cd982663dcc66c4f7d815e02dc66cc13319b2320c12d8fad1efa062a7b9cd491ee6068c0c486291d223fc46de4dad9b5a037c6af50039b2a037c710461d843a18727fec54b0bb53fa60ff820e9cdb02f47364e4d9fd239326d4cda9015e377a7fac36b1fe911462db84510bbd1ace35980af1ffa3522359cd1b0d66357a800cf77037600bc02d844501fa3ddc01781bb00b6111414e86c303f13ffe29085189ffb1acc6c84fc58a423bda7d7c5550bb53dbe7d78dd28c57320c6668229845231b4128818b0c563dbc7e280af19313fee24984bc9ff303946c842298226073c14c822905213f2e28e86278a82145a045c1090536073c099808b0c2a094414882191f1e181c0f88627034606227decfa9004a021c7e54fb783a215c40f94fb5809603947e38fb50266096c0c586290c123eb40568d5e9f233edc0998fb91f2202247de8d5e9fef33647dc808918d93fd61b485d09fe718a47f8c6091f593fbe64c80df18d93c362bc85d0890315ec78681f9090206fc2e84fed822e0a427f5c4410ba13fa614d81cf1eee00bc0dd80f900b607d4361c5270ba1031612d80c48c27031436186129fcf07c40fb8529038d3f960de85191fc716641084fe1839e045c7d04fbf8a4e3bda78cc1171e313a1e15582f68a87150c03846258c4a3efc7434fdf856e0baa78cc1dd1e313f7624985189f7f) (ReplayFast.packedGroup 6 0x52c25441a780c200540b5804f1c26092403183ad034e1b7c2ae41a780c200540b583ad034e3aca36fc1a70092010c023818b0a461cf40e281c703be052c2b28e250b63195435741a78092011c2998535034e1d0a1ffc061002a05ac12487e70e961c441d6c1651cc1069e291851681d309240218045034e03a436f41a78086011409280fa809f013c0d382490eb61c540308043008e1bcc0f981e31a7a06b473541ab9b72394c10e8e80834f09240278715034e010c0238e73035a353a0d3c249009e1c5439a80610086001400a816b0de6069c0b28759008213a43ab815f029e32840398d34834f1c540248043000a011c00a8e511a6e396c0d381ab1ca638dc2bb857b02be12e41ba8e5d1cae0d143a9434782560a8a027c04f081a0d1a1a4c52b05d50d1e1a48346809f0d24027834784e21cca07fc5b51ec5013e12480630086005c002875d009e0eb407f83ff0b6210c42e6903d07520b9c38c87ad0f121f243d083b705960f4c6a2865b0cda105c1a38e9c8e3309241ff875d009e0eb407f8017000a16c42e6903d05ce018c1d482710e421c64817871c8dd3053c25643ff8eba40fa07fc06300be010c02380452012110c1ff80ff0e46119c6a68de31ce2096c0d38e9505363a2a1d6c04f0eba09241d6900907fe1c9c37443ad8eba0eb420386e8875b013c3ae8249075a101c393c06300be01143dd846720750eb61248043002e001421885ad0e461eac2e68783075a1e6c02682cb05ce35121d6c4372065013e3ae80630092010c00b8005008a11240279009086210b480e87230f7e1ba43d5843705ce0ea43cd8783009a0b2c1c98d52809f1d7412485ad075a1ca43938407206a01240228047009e104c20580431a3e17342248017000a1c8c37487c1009a062c3cd82eb0a42176c81c83748e531c9c39484070e451ca60238045030a101c37480c31bb11c9e20387ba875b09240318047208611148229047075a1cb439487270f921f343ce8185072e39ba394c063075a012413887290e5e1c741cb83211d551cb6138872ca08f09242d685cd000a0054277815f042d411682185cf0eba004c02480470a3216b42248063207e165c73e83faa087010c0228100a0830e542b1503f84e21c8a80ec049008a10e4216475da03a0f74124806300be16b42e6875d08ce176c0928fb7054d40f622290328ebb010c02284390eb940ee0618de2a073018c81bc56f075d40d6030801502d540ce03180490086005c002903305d60dcc1bc8575075d40ce0318049008614ac2778df8a03b09c480e50318b360842817c39305963a72816c12b054d40ae29985e08c4f1474313502985a2129a813c2d1204b1adc811c66307a5408629285d0a03f0c8476f501b888a0dda80cc2d107a5405e24484c8869309c41a44d6d8d8e171a6b1c4990a9e146a389c1851ce50d26124871320361c841a4901c9a9335b46b180e11a110d262d2900d0e520d241db901908721c9a1a4c049008601142e086c70d9e1974340901707a604642388101088a1c741a483451a91406e0218045203e09cc80d501f8886407613986daa037040436d5019809201141d983b7085e1c9a80bc043008a03ea80ac5330bb9123e02180470a5a123a709c043008e07bc70950138b9e0712808c043008a110c080500d80860114806500f8866403a39fc5a50b421cfa807c049008a1134216500d887e04a407f500b8642105a804c049008a10d43785007876e0f523aec12501fd1d3624581850642141a378c3bd085d027e2e780fe8027017c3a6875d013e004c055840704e61bc2802c4490831400e29185d09c2714a40e246dd8d1a129a04fc05f002602ac04f827b0b6e0fbc2ef448f82b2071a04fc75d0e9a027c2478e130db910c602480450861384e2d281fd1c25189e02480470c4d400624584a89ff31b242e3448f84e61d32000c48f0001384e11185c10be717cc3684df9875e0dda6eec043008a10fc09380fe8e9b1d3436f875d8086011405880fa8e9b1cd4009805f0156027c05a874d080e1d742d280b10b821b143198ddd1bf2088a6eec1fb0421350e03081f28eab15042c040e981d234240738d1e81d303c40748d628e9b1d3439a801300be02ac03082911a861d52218c3c308b610c26a1c0dd00be004c0558061052211440964755808637746a1827d0ea9350e6a180e11c251d566ee804308a21d5408d8d2b01ca35b26eec0451b9a377408d827d08a21d527fbc1d3028205b27c1c1391eb63e0a7f8c1cd1f8d3fbe018805a924324b449082cd12293f7e2c2858b07c93f760a381490b393f262ce814904d53f1e09c816c9f8710dc7034fc180ee02046264fbd821601c27ddc38d06193ee62bd837f07553ed60e581b51f6704ec0cc4e7b821239ea7c8c48b0b853e1e2568f7d9de617026cac3c31b293dbe24584aa9dcb00cc7ef47a39cda01c4022826a8ef33b943bc82cf0f453b9616882cb0f153ae62b28eb78bde1b32751c489091a299274dc51b0a420ce2748c38d0bb539f61f682bd0bb6136c1844e7b839e0a4273ac1cf03e139b602381d500e1393e21c81009c9b024c7b24e4b8066007a722c10d011e02aa71dc3ed1be30e2c1864385870a37c2719c10f04c207541484d5f9abe11b2718c44500aa040a715c83d04ee29ea712c489095138861da83d49c3310ec2e84e078786))) (q (q (ReplayFast.packedGroup 6 0x38f42e84e4189f613e424884c09c7b019c2bb84fb0a5a07ca6d0c5d91d691bee1cd80690df636841888da51b361f061d487d90f81368637d84e580763682270c4e50b22138237dc39b047601a401d86fb1b3a0ebc01c803b1afe36742bd8d8702f2384237dc39b0022000c00783111c0a366437d83d91c820ba471e8d7b1e26057a71ec0391b0208ec71e4e418072360411d84b91af638f60bb8e118e1e3cbc2e346fb862238146cc80391b0208ec36c8d7b02ee1bea702c06907520ebc2bd8dd91b0b01f46c24de386aa3f526ecc3631fa9374674f83111d4d36e67528d5f86223a7236cc01100061b6237dc70f1abe1bea6d4c3dd081d348e25c81bb02bd1f763ee85d086df0dbc2e847e98fd237440728d2e8fd303ac06f8d228f4f174429585250f4d1f7629387e90fde1f7424587330b8d34d61b685d08dfb13a42dd86fc99630cc42894c898a5e01541bd4c618ba2312e00880030a4e149417447bb88860f6a3dbc3bd086a0f6a191c2af06450036032800d1dee03523d5c4350ba11db63858c63188e0384630470b8e1631340728c888e1703ac06f8c4a8e030464340846e847708ec3db8d350b961c043b6840b0e151df61ec85d08e17019c01d8039006a0044001877d1996396460582eb09de1c2c0fb87ba8efb019c01c80350022000c189830f194e332417584ef0e1612e40fb87aa8edb172c01d80350022000c20584070f7a1db427684ef0ef91db637f876d00ce00ec01a87d503ee079c65d83131d091df63e882eb05ea1d166058cca8e031c0439b8d350b9608ec01c80350dee1d14276878f02ca01fc65347458f6e34d438087370dee101c3c085ab08161df41da87870b961d7c65885c90476019c01d8039006e07dc3ca81e71ca636e474587450436087435b84f51d02121c2ec84e69b2f00d46694d53806a31ca6a6c037006a321a69ac24d0fbd1fa629385210fd132c601b80350d0211bc08c80be8f6f092c20587b70fbd323624484a6991707bc15347e18dc209cc3a747b7991608ec0088003191a31a417584eb09de101c65883990fc21eda658c03b0f7a1f4417a8d8e8fc31f843e183b51eba3d047104c8d991600dc01a87870efa101c05f87810232197a645cc8b00fe08ea645c23b00d2019401b80350022000c69a877d080e02fc09286e10e023d4c10b859b0552322c3a282eb19a2332464684670ef2039430d843718a60d842e84c8b80d2019401c8035000632c4645846701ca313c02c8057086e3f4a69ac23b007200d400880031a6a329c66482eb0f361d1269ac23b007600d41878cca98d300ec6348313062a365a634c03b006a31ac1878c6898170c4c18a8e988e8b1d1438586fe9593004400184b505d516ce2d982470b991f9e1898cf68fc7092c3efc5ad0b991e7629685d08e1713bc37b83990e151c062d982430e011d1627584ef0f3a1f7c1cc874502ca1f823cec4eb0f391f7e39d81650fa11f6e03483a91e961f6603483af0a4e0ea23e6c17519891f2621c80cf01f91f1601a8c9e8f830d8c2e847598eb2327a3dfc1b503e11ece21c85d08f5b15d47f547ab994205d465d47a982f205dc71e479d8e6e05943c747058a5a05646f3820e8e0300e401b81ff047108ee2d6840b080e09342e6823b0f391bf601d80390922138a11dc06900ca119c2d6803b0022000c2e687ab04760ebc75287010e0a0bac3d486fd05ea1bda382c035199e00ec7528e9d06221bda380c035199e019c0bc81771d12391c0f981bb0de508ee034806508ce1eac2d685cd006a000c00784ed09de1c0411d815f0a52174421c84370752016466786f380e6352a11dc01100060bac01a86f304761e3c3d987d9059e33240bb8e408477004400182eb02ca08ec3d646f3807600d466581771c8508ee263803b007200dc01a86f305ea176411d87388e03004400182eb00761bf437b86fb0e0a1c0417a82cf1d311eee01d8035199605e474247ad807200dc3c0877d0f0e1e3c3c585a7076a05942448737047207ec35c8da88f5716b42e68069007239741d783a90aea3d2a3d4c4eb0e091e762ed8eaf00d240da3cdc039006e0a1411947898872040a3aec38d06111d6e24c851a8eb338440bc8e048eaf16e42ee442388463d923a9c14502d51d2e1e282c10b391cf678987a88e6b10142d085a30b4a29542cf873d16621cd4145826f15911d1e09087208e6b168c2cf85a118161cd42ef473f8d3619ca39eca5518160a1438c873588ae17742ad84550f8a1f0c03847338d8e1a24253472f891612345e5472d8a8e1ca62da85da8e4f0b3c391c48b094d1c8621f84848e3b09047ad47198b720a142ef4715878610a41c283fa8e230b34253470d821239b2384c2cf1bbd196632c868e8e0f081410a47038a6a123428046f39d4233541888ea8834f013c24781a68dbf329c72b83111cb1069e124804f034e1b7c2d681a68dbf384c27a85cc834f013c70981a7091e13ca1ffce511cb613fc73141a780c200540b5804f1c2609240d387470e1a0eb43f141a7809e384c12480490086011c1ff81a70dbe062c29185190e0607140e38517090e077c0a585330aca16c425446df8e0e018c03087090aba14d475941a78e7e013c709824900c601840248047034e39cc75685c10d8e1a2436f855d0fbe13fc75946df8092010c023818b0a4614643ed81c7090e) (ReplayFast.packedGroup 6 0xebc30183670fa9180e2418d2a837f01cc02b8313007636e46a5870f037e15dc2e841bf8076015c1898db900e6352c03d81bf0fa50546008800305d2016c3e184a50346180c30b81508e1f0044001836d0e1d06fe033800303ee07cc09281bf1a6a0162631cc5f075d2b2656483a898af0d6c2e8424587c2028a02bc03b18ae3a9c01d8c57048a015c631807f1d49318e01d808b00e6351a3e1c0110006016417380dd0f85022e034800301161aea62bc0bb00ad1be675e83151d95015e122803b0072315c6ff8c631c1a325c02b81bf190206ec6fb81770df10a6614c83a88df3000c02c803b00d2174437c843f07521bfc1c98e2c9903015c0df803b0ba20da41b68c8080af00ec033800300ae016c2228e2f0ba215dc0f94c97807601cc6974c819c460c547164c6380fa091262bc07b04891f0e1e7809c8f731b042e847af876a168c3d6cd870b811e6632e83d28e93172c721470f87b20b9a335c43706ed179e1f2866b1ae511a601b8035017d0e7630480871f52058c2f3429988fa1e62122c03b006a332c05d8c97048a020c672847d00ea1e6462b4245806a00ec01b8c81026e332c12280bb192e021c0518607053200d401d8c9700d20ea4234839d0046009c62b836719b50e7601a803b006e32040438039195601d462b836719b60d643878ce3196a0ab41ce470f8006015c01d8035036e1eb2234c5ff006a00ec01b8c81192e021c06e807518ae0d9c7e88cda873b04cc2f243198022000c21d87ae848b00d401d8ccb017600d401d8c97006a00ec122829981063392122cd81006a00ec1ce8483192e11a401a803b0722332c03385cb0632193436685c70fde0a64122870f1f321dd40f38cbe853300d401d85cb006e320401c8cab0e92087466b82990f5b020465f44698f860e761ee80350076332c034839d07520ebc6c085cb0f5a103a1cec0350076339466580bb0106325a09bc7b908d20e7463181371aa5318e3dc8da2873b0e743dc8c629aeb00ec01a8caf992a326c1878c9698ff00ec01a8ce719be0c3c6794c6f861e32ba635cc5b061e3152633ccbd061e330a234c7b9073a11a46358c6f006a318c2418c9f0b96319c2e886fb88921bea637cc6b0f720e7401d803519963324649830f0906333a3ccc5d100d20dac3cc83aa98d711a42248119073a1ee463385d1006a31cc20686fa98d3046401a8fc100ea31423bcc069075614943bc4c6788fa318a632c037006a31fc1878c8498c700d46348c6e8df7173c37d848498c300dc01a8c7f061e3214643847d0b961bec2e84c5f88fa17423dcc7b900f6317c01d8e5098bf1ee401d8d8e8df701a42ba86fa8fbb1b342e347b986260c441ce806900761ee46dc8dd10fba0ebc2bd807d1d051f76241807b1c291ee61ce831106261ee46cd87dd0b9610f47218d848fbb36647028d9a8fab120c70a47b9873a0c4418987b900d236641d5857b1b091f0e23e8fd48f730c446cd839d80d200440018c6b073a0b9c3dc8d530626369420483a88f73000c008839d0f4f0ba425a877d05cd0e761ce87a7087a1ee46d38da48f730e743d380350f7231bc1b38483188e01d463147b98f72172c1ce87a7087a390c03987c306ce01f46c447c380fa341a3d3c39d0f721e9c3e182c51c0a02ec6ba47c398ce36923d3c03518de0d9c6238c7300d20ebc01a857b00ee31921cecc6b06261f0c01a8343073a01e4623836d0f4d1f0e63583130f7200d463985cb08d200dc62f83e10022000c17587dd1c4e0f6463087d507fa1f0a3eec01100060bac1ec87b918d600d41898c730b960b141cc87dc98d700ec3e08c6b1b39394605d8d7098d700ec01a807f18d5389e2af84fa8f831f0423e8da68f8301a43e04c6786c6369a3dccc670f72369e6bf85d098cf00ec01a8c671b1e0c4c6c947b98076368c3dc8d8e9b4700d463347b98b9e004400183d905ce10dc006835b06c611a4224803b006e0c4c6df8eab1bc23ac41f084130db2083c3dc8d9f8b3616541fd4d878be20f4a6c0c03b006a339a6bfc06906ca312c1d547af887a0b9a3ccc00309ca016a3bcc7790f320b343d74d7b80d215d41ab83aa9aef004400182eb0a560b9a3e9ce1b0626385a3e7ce230626389a37dc3ab0a5613ea272c5290ba10c6e162803b00721b1c36686890c9a12bc18d84e70b3a151c2a781fb0faa1f4c35c839509161e7c16e87ce88d31bec01d803518d611a403f8d9c88d300ec37d8d9f08ee11a437d84e5006a00ec63580391afe01a41d7857b1b02361a37dc0690df60c4c1888d771b4a366c6d384770f8135de37d831108d235dc7028d7a9b0305e437f4d7b86220c4c6cc80110006003c6c08d7b0db212e40af83d91e260ba26c0c0391b0205dc37f4d778df60c4c6bb847708f235d603d8d749aef368c241807b1aed2b2620482e68df700d463980350df61014633813718de02ec0418c62826f00d47288ac8826b04dc09a85ea9cc71704638c5eb0d891bee01a8c670df62b2605d8c628df700d463886fb08e611dc2048c6f18d2354c56485d08df700d4638806900ca08ec233840f077a10d41ed86fb010631ba257c2c5090e12bc25387ce8df700d40348e6b075111a601a846907361bec63380bb1cc6318a735c36700ea311a731c03518de11a46398e51806a01a41d7857b01023192723c491097d1f363e68cb29c87)) (q (ReplayFast.packedGroup 6 0x10e439c46f9886a1be210fc1cd043d1ee62228c888f4f10e46ca47998a3e36f20b3c11102cd120608884808ef3143479d474983a63bd239dc33d06760ef415983da8e73033c2164733819e1c3e215859b04d51c2e0eb80708dff0e5c23646fd8be23baa37dc1290e411be606783d08ddf161428346ed850a1d5a375c1cd02e11b9e09c816e8dcb124c28f84be8db33a6c28a46bb8ad23adc2e346a58402099a30bce2b04de09cc429460384de09cc42a45e59d5a3acc27f8e728af30b447b743e7876a0f9a29dc3130df112d613581b51e5112be16882cf1225108e6aa807319bd0f8e2d8856482cf025421141318262059a1efc13b02bd0f461de842a873b167415b836f893a007a18dc2b11dfd0c66269875c8533050479b421f89aa05c2045c24d0b9901a6290849f065e144a02bc1f10a5207da012c43f09c900362d084890e661702001c037006a0034012805701160a6400180bb18e9000e01b80690022000c18983190752087c3d38dc886330c44189831b006e0c6401b80bb06c636aa18dc03700d20c6c1d780bb1faa36c218dc313006e0c6605d8dae853301ec0068037006a0a6403a8c4885fb11140814299806a003401b808b004a015c14c821f190a1c3c6a6839b0b96390c63d836f1a9a00d401b803918f2004400182e9097231dc0ba86fe853300d401b8069075e0ea41b48fd5190d022e006805701160a64188847d090600dc2e88d7f00f636aa14cc08b001a009402b8c5f1afe3182045c00d004a015c10f82991a9a172c0458057001a180c10f429980ae003410f8037004a0c4c6e485cb006e0c64721807d1b75087e01b8c6506220c4c6e0415188820f6a09bc0f300b104d62958eee81670edc1e9409d876e1e62045cc4b096a13ea006c0250116003404e8079001a02cc2048d770c0502ce012808b001a027405d80b30802020c6bb8035189a1c3c2e840b3804a022c006809d01660e6c00680250176022c02b87c50b96103c1eb87bd0fae0bd41f183df0b821f442da831a81670094045800d0106027605d80350166027403a8c9a813b02cc05d809d06c612bc025803500ea0e72059c0bb006a02cc30b8c4d053202741b184ae816702ec01a8c9b18b61c3c0408cc30e9233ca006c08b004a02ec0598151001a04dc09a8069043e0ea214cc08118a104d605d8137081204d410f877918bd087e1ac8c68826b00d409a4137806a327c6bd806918be0ea46f183ae826b020465e400d811602cc01280bb006a003464c80811981003602b82af004a022c0a880b3017604dc0348035043e0bf41d487d9075e0de414c8445086e1104013800d0e161b941e882cf0dd614ec09a840704760f843734135811604dc0438039006a103c37783dd0dfa171c05186ed0d8a181c2d085e500ea04d4627453b806a0e767e08c9085fb02ec23e8477081a174401a8c69193e1bec64e4299806a325403a8c54843f3fd4034829882a3015c04580350166319c01280bb010235d2059c08b004a02ec02b8137006a02cc6ba8c7f0b9638f410f81511c8206ec03a8c6a843f015c01a808b026e009405980bb1aea087c0418cdc843f015c01a808b026e00940598c7f0ae214ec10f84c70abe172c04382ab1c860e741f082451e460bf21cec057061e022c01a8cf108e60e7470886fe873b04dc1ce80568a7733d41878ce0873b131c1558027073a1a9429d421f807200d46378ca8816702ec034803b007200d4059821f0af215cc2708cf9095e11f43ed83a9001a11141b4870b0dda131c65944af9e1a087e03483ab075e054423e8f1282a3019c0f940b380d2087a045c0250176015c03480030622022c03d81510c2e38a403e8e0b016615ec631423388fa0eba0a8c07b0116015c1888025017601a40a887c11c52087e2e5857b1c7a318a0a8c07b004a02ec039807d1a510276034801100062b22045c057026e009405d809d00f60c44189808700761f3c04581510f7237ea0a8c0391c0600840bb813106de054204ec057004a0c4c18880bb007601ec3e7870f011701cc699402580ae04dc01a8003001e022c35d8ccf061e365c664808519760274011802518a6348c650409d895e00d40458137006e31f404386bb199e015c1878cc9043e0f840428cbb0f86181c2ff84691b2e00e4653809d1aee1b6465081310bca0abc62b8ccc813b00d401b8c7d010e00e46538065079e027406e8409025a0a6c2008233198e087439c44af806a022c35d8ccf00ae0c3c6648d970022000c3d3421f88d2022c01a80570d76333c1878cc91b2e00e4653803b006e334423c839b043e1cec11985d90bae335411c84c70b32139c3e8421f84761f5c01a8cd1006e31f401c8ca70076087410f8cc70b821b1c2ec85d70d12335426387d1095e139a3e1c469011600d402b86bb199e0c3c6648d97026e00dc63e80870072329c01d80a1198e09146688479073608ec3eb85d90bae335426387d109ce166425782390d1a1cec366821f0b811aee034846909060ea401a808b19a611a435d87c318a51aee1b480690d751f0e01a808b19a601a403a8c9309060ebc2bd80771975185e6bf806906ce0ea4301c3190ba1022e02b806900760c4c039807b011637447588d4f1c3a0d9c0dfc4830751022e03d807d00e6015c18981bf1d1234f40458e08837f01ec0398057062201a40df857b0756) (ReplayFast.packedGroup 6 0x9d458448d38766321459348cd872e23344c786bb11a5233613a8e7d12091bd64df856709761bd446689b1121709d458248cd89760e5c466898b119e1aee0f386ba919b09d473e89008deb26fc2b386f5121626244668201002a39ac38d87ad03ce171c36386cd0cba19bc2f780b30aca0b1429a8df71376030474d8f8b1365242e10082151e5203043ed8ff90ce11bd62b389bf0dea09d447f81e312161c7450c490b8402005473587630f5a1694773862f0d8e19c4357865d0aca02cc29a82c5161e37dc74d80c11f162c1a37ac3210ace26fc1cb8d870d7e09d41008015042a3ca473e80cb1216240c37a8efb09223aa24dfc9bf167a09d44f249bf8976273c5f489bf04ea2c4a5f4c5671832080438e821517d225b260cc567040209d438e821514522fa679485a501822f2631786710fb5159e25d85671e46365c1408e710182323c61b8c3518322f245f48183064219cc34d85050e0614cc7578c309e47159c77fcf5513de09d45a4456784023d3c2b34bd785e6119c2f045678ace3d5446dc9e704ea2cfa2b3c8db1dfe365c1408e7112aa030462289ff17ae078c1cb8dc9182216dc1798d890a6611242b386b58d6a11b277fcf5513fe3bd613a8b5891b708047a788da9d5f16d42ee48db8976236c7578f5513a13abe46d84bb1eaa3a6613a8b249bdf07940f1890091b73a641008eaf1eaa266c4e08397042a236c79481e71bdd3abe74c8f551d5e3b4613a8b149d5f08041cb8275042a244479481e31bdf03043ed8def0ce53ab60f389869d333d5474c4ea9878a3212750ceb70ad13a6e2dd859d078e0f1477d82149c1f383c20b4e9996b609d45004e95870e0cf2745c5c70d761b1c366865d0c4202cc18a821502960602740c37d067939f61cb81e30d75271658c8275138939c6100824b042139ae0ae82149cc7149415a82150b3a125477d46b58d021ad2728c39707262c02721c39707262de271ec4490a0214cc6544e2f817603f2715c1e503c6241a6cbc2811b2d38a61c3833a87ef09ac13381d507ed389e1658f2a9af70f0c6bd4e238a66176a054c0a904791bbe1908eed0ce219cc317869b0ddd325e2928c96869b18fc34e834d035a141a708c449082d382e1db8e0a9c1b0edc4ae896b1c170b2c1c9832107a60d2c32b86609c0b1694701c5c5016537de6fb8f291aaa130400485cf191137fe1db841897d32f245f48c191dda30d2644c05b02011f6e1db8eec87ef1f6c0cd82e78012007417342078b720a2c1038c890eae152c3bc846707ee16726fdcaf705962c22512cdf71e5212fa3d6c497092a36c23d3c45b0f4d16362d285a1144916262c685890f5937e66388f5e949316942d08a489bef166424b8d5497d330641db8be89bc73ec405f4dd1808601240318df8990f0c1c2704015808a00546aa44bb990e110c1008215097617426e4cf8b0896383a6e0c33d1b7b0e1c1c48ca8990f110c810820104220f6c10a83bf07820ef40aa815d1e523c7c64380bb075e040c79a805a8cf311b433c841a9aff0c846bf4dbb821203f26dcc045008e09a26d8c209003e36be0658d549b57279c7c589da84130824105801e9b4f17046d2c5a50b4628726cbc26904ce011c2ca8d969b4701bc0f94c7f98fe0de26cec1cb0335365e1408f3f04d229360eb85dc8533168c2d28a4c847b081c14585b9053208f26cac06f08cd3646299869d0a09363e13287790b39362614085de9b0f112c7078ede9b0b0e5c1c98b909b030e5c1c98baa97a70c845e94d7f87263b426bdc4e309be35e61c683069aef030420e4d75830635ce103828b04c90e762da839c9ab312742ce4299853209926aac26b04ce07540cd4d538a4e3faa6a6c991131e3b7c4c64d35872611b2699c06d01a934be292849109d212f2694c5bb0b39348e21a83bd00660f6a3edc7db0335320e2948c8299eb14cc0ef858099e33df43914ce199c21c8a672c3b519c70b3c3938ce1a0461a3a66ec3b517fd336e1688c488c8f1aa43234cd7824a040a66ac16b09cd334616882cf16cd1f6e24b87da99870df46614ccd80660baa665c2d11bbd331e0a785c299870e9c19e4cc1830618b265fc489197b16842e14cb58d8e3d7a261c4c3097e0b846bc4427884e1672659c4ed0b9932ae1d3857c995316b42ed405d805e0172399c4390e65327e2e684ed17393276243859c99370b9c2604c99805e016264bc49109d212fa64ac3cb01a210aa648c2d10019322614585b90bbd321e15f80951e3e0d02642c5b70b3932062d784e698ff0d041be837a98fb36442374c7b8d3e19543914c79873211c263bc0030f2d1d7e001875e98eb31a42e34c6f823e01c2635c2c1068131861458c6098d3111436386cf0cba1a046ac4c679a761602632c3910ac5318e24685a11cc531862dc85e298bf16d424884e698b7198c3474c578b6a139a35fc5a10d7e1c0a047c10d011e035262ac0d504cd31463a58340989f1a743568562989b007c1058c4b878e1672624c3b70c563d141e94ac9985e297c1d689488cf319b433c491388e23cb42e344c985ea13223edc13b09811f661678f2a8faf0c1c27347d5872216020adc2e102b613023e8c10500e11f1617784a88dc3000c37047c38b4618ba3e0c14103a606823dec5ad0bbd0fc608d8b5a84630fc473e4115822a08c21f3c5a307cd14ee1c8853a8e73)))) (q (q (ReplayFast.packedGroup 6 0x3e1a103c4fb09c502a614c8207015118962a3872d0afe3f842be42078b6e080410382811b1217741f48d8e847b19b46ff4207937e1c6c10387a70c4a36ac4f1420784ea26fc38d86550d4a031c64787a717d235d45ab820704792fa632a8c8f03061e9c2db8625167a3efc2ee8b090a660b445f4465584ea18943d38daf1675189635280c1191e32dc0a5813b0336075c31284491bfe19c432a862f0b0a12a26d7c5b7202a069238dc71b051636ac4b58ee70d8e1c244d54dab996e052c4b147dd8d1a1f726d3cfbf148535d659d8b57144e3efc2d28b1105a2380a50fca1f167a16947df85c11612332c363471b85161e9c38d82750516289c2d285c10d8e1c2457f471b84ea1c6c1db8ce3196e052c7c885a5142d1c6e13a8a1f0b4a1c6c7c84c7b8cea40124e0c763138126fe7aa87a7137e279c1db89ff19c626ba5e1c4630bb526fe7aa8ef504ea1e9c59f83b719c62c0a0d4cc271f7e2f0a0d2c1a50d5a1a2434e90010352140a054c2990f4e08044df80a89833031c46ccc8f11b206b25f4cc7b0a0502a65f48299015230624b1c9630b8d30661008c19139a35ce4b08d3f891616946b94c19983209d450d4c1984ea169460c8275029e24025f4c2991eaa1e9c5f08bf90b6e2fa41008d970502362406085dd191e11242998d8f03060ecc281873f083131266c785dc85330a644f5c2011e9d258e77990008533258c1008c491a7e1c7414c82150296170436382750d1240044f54d739f0a170a69fcb451652168c660c5c10d8e32ce3448ca39f0a4002624c9631dfd271e05d810292c7159c1008f550e3a08540a58f290182328c62489630402085479480c102963b9c363868904ea32cc1fb89c6996740044f14ca3994632cc13a8daa996719c432a8275200227fa651cb3f16661bd45ac496399460fdc13a8962994709d44b24c499b4e1b1c3448215029631241fb9001165d31268008b3a98333e445904be99d3227425ebc0cf0d4a08044e585d71b592ce62d78cb28af3316c2bc4a258cc602ca4f7cca306951b5e36b868687c7079c1f1900093db00646d749b38f7a26cc23349dd80a60bf24e9c0c101f91f1624486b8835f052c10741a5891615940d281af0f8a140e245850293973f246aa49c7a002275a4e2c5b10ad1270e24685a90a6a26de0b284ca93673d241c787bc92170e1c2334907966e09d44ef462b8c56234e39f8500919b00741e647ad851a3d240eb8c8e8f3f03047c546f18886033c378476386420b440598c490cc2030434d8cc104d51c7e15b82e88e37263c0a789048ddf355413580190ddd1bd624584a91f1619b434346ef803a0f347ee46c985a202cc33ccc5b095919ce1688ce08c77076c3a94589819e12ea04ec09d0acf033c10084bb9e52085204ec81d01390fde2d1863a847701b41d4409d8ace12ec10083f7018e08540aa81ad013a1bd425d856704020fdc063821502aa06b404e89c70976159c10083f7018e08540aa81ad013a277410084bb07ee030411d8589136e27bc3ed86710d921bbc77381831ae6259a2c4c9070fb619c4364827516921bbc77381831ae6288211dc4bb04020fdc0608e6b002a08ec3cf8588835b0a0464788cd0335027625d81ad013a26ea1a6c275139902760d6809d13c609d459d409d835a3d541a689bd13fe171c04e89aa869b06b41a6827516210d360d68f5504ea2d642e38aff013b1b1c165809c835b159c25d81ad138a3d541a684bb13620c844e8820107ee030433984e90b8e272c4cf86c7091a0e4c34e85010cf2372429984491f46270a339c201002a39ac25d871f0e350d3625d890b1eaa12ec13a8b25064219cc27485c7163e2bcc363848d07260d32339c201002a39ac3b287ad07ee03042928af3056a0e4c6428dc9162d16262d68672835b06b47aa85890ec609d44da4763840239ac00a82750e4a279c3d685c713461b1c165865d07a63cac1d98c8513a516262b381ad1eaa08047358015167e1da43d6876309d2171c59c8dfb0d8e12342d085890cba1ae479588d28ec7080425d80150ed239ac38dc7ad0a4a0ad4642840e835b08042b384bb07ee085406580c11cd600540d689ed0ec609d44e0871b0f5a3bec2e386c70cde3e2c75489b28ec708042b384bb07ee085406580c11cd6005458a87630f5a3bec2e386c70cde3e2c7548b0693db16b4339876304ea1c6a339c4ef04020fdc06580151cc506b6100856709760fdc06081ad0ace080400a8e6b09760fdc060823b0fb619c43648e0b135e3b9c3778d751c1908ee3ed86730d360c8429284ef18920b1425e84870f5a14044f2823a835b1f6c33886c91c1606b413a85c716050fde29283f6835b0c841008e6b002a14948108dc109de289406080f718921f6c1628673097a1a6c24387ad0a0e019c0d281ad03e234fa4f2c533089232a22b3c201137e159a37ac9eb04ea2d122b3c6f50976159c4e3c9c704ea2c6a2b3c6f50ace27764ee82751669241e13a8b0a8acf159c37a89e50402241c4c888d503ce3a2c4d249079c5609d448382011d162be24f2c9ed04ea2d1a37ac2010dea26fe6cb8281018e323c466819b11b304ec10a48cd80de075c5eb46ef876e1bba37ac5670dea236446649bb939a09d459048d99376265c4de83970d7623624ddc275162239f448648cd93fa09d45ab46f58ace26fc37a88cd136a) (q (ReplayFast.packedGroup 6 0x3d9250fc10901f5125e24b8a1e9aeb0f141614d73814e025a66ec1c7039207ac0d04cc782ba27a2660c4b90585328616d83bf07b5326e29f8514989716ec6254a1f8a4a287a526c0491499321e08b826698f7032c0804c6d80ce07c2635c0cd020131262c98d7a8e2f033438b4c198ace321a5f0c06f03e12f5e03581f097770ea42c04ac3821e3d92054cbff01523042526c2b3003d287e004801d1935280604380a2857f0afc19c49fb87260b2c1a847d38fa6324a3b1c439079603343b18e29085d1d8e21c876308560cec0668f1e8da31b4466e8be093ef032421549ed8196025c05880fc9377160c4dd857e93d3274410849e793a216723d4c2b113a105d60ba8ca10f5238da3f3cecd0fce3b524f1c4bf0b3208524e8c203040a007a4e0c2db12c11eb61e1876282eb05d43d649bb87060ea24dac381075126c61c9847092c31c1c10a8203003d05d60bd8175194d257e6698e8d02f23982483c1030202047c7b248db82b207223f7c05520351fae12682168f5b394c3d48cba8ee30ed456147698886271a3b2c4450a711d8e21c84288e57172c74e4717879610aa377c1d103ed16261cc8d8516c1159e2dd84de8abf122c388453180061c5a1a6c1830699141e067842e869b0c7428341ed85620c2a09fc48b0a0100561408264801f005400740a986422eea00ac4090139003e1008015015202748068129087e1a8c1408265054a07b4786819b0df6003c7a340a9802a0274094828104ca0a940e581f2802b080400a813f015106a614580fe827f162438e8fbf03520d3409f853104ea26f42af896a8a6309d44f1413f9f7e04fc3b182751a7e257a09fcfbf04ea26d44b282d1027d0d3638e834d1f7e09d424589b112c23b9c36386890e22267a0d4cfbf0e3a16240d4853116762c44513855f85a23812298cfbf0e3a1624298876313123efc38e8763143216943ee88fe8a63157c50f41a99f7e2c845828a1b0b4a35a424586890e222bca09fc5a519e10056054809d087e1624298856703521bbc38e86a3002a027413a89e30e5604fc4b546ef8ace1c7435181a9002a027459d8a270ee204fe1db85a50c5e19c410a8f290182401409f45678e3a06a42b38d3f12ca0edc671895c8acf1c7404e8567013a1cd46604567834a14cc35e82751b4a330214bc3b7076a2c9a0d4c9bb0e3a06a438e8d728353027414b87ad034a14cc35e81a90b6a09d458f429784ea2c8a0d4c09d002a27b4377856718920a342ce86a3034a14cc2ed845518d61d943b4829703520b145248cf08ecb09d43b240a9840202a22b6c2d10ad91f962268dac899314d426440a981521dd6202809c8a6314c42e84731887e1742392c24b05451c867b68e248d470a3c0638266827f04fc0d681270e4115b61678b6a893b0b4424e44bb851a15342ee40a9813a005421f80a9097604a46cb8281054a031c13281cb0336003c2e885310ada3cf422a85e0897702a425d8f550d4627444e089fe8d473d5477a84bb01523d5474c87631da112ee2c488db081a027224ec2cf16c104fe146826503ae1782054c13f015106a604e80c7035a12746d880530352115409082fc8353176c3908559024104fe7a78fbf027e16b42da86d103521fac39887ef0f5a1f920d4c4bb018e03042da85ad013a3efc00a81a913a227fc50089fb091614d4670862b058a0c7414b828d04ca060c0eb85030bc231ec35146d1876e0ee45ed41a98b6a16b47df82750e4a2d6a09fc09d0b1227b400a86ef0ace06a409f877504ea1cc209fc09d002a27b42c486ef0ace312414686d10b3a031c3b48db1027e08523b4c2b705820a5a392cb590f5a2d52368c053024e0bf20d4c6d100061c5c13a875e81530d0c2c4809d13da00540d486ef0152159c1408c48815316241a181a901521c9413a8768835316b42da8c250352279c61087ad8a6a0692054c09d002a27b42c480a90ace236c368c0c70b12005404e87ad042a3c740af800b00660a5c6de83408acf031c2c983cd00220adc15f8297073f0a345268264852f10fc0d6837301e61c8422a8070835b0e8403840a98dde16b446d409d84020a5c36880a9013a159c4f482151e52031c0d6839e8acf08042b3820117ae0a5c4fb80a9013a085479480c10802241a4eac04b0205241e48383f7165609d44ea4bd7852e0ef45eb49f7815227da20dc5010e7e106a24dc5bb0b3a0dbe24d836e97d316943ee49df891608540a5871a85330b5c1ed40a98532100405449d380660ba44e5c01d02bd23664e98f8a8fbb122c663471b8fba12a237cc4491c451b460678267077a1be42eb89ca835b06b4140813b04c918f6224831d082d11ae1e2849b1a510a5e0548297040211ac2b3cd970502033c60c446b813a27a41cfc27516810a5e14b8d97019e031c140820111b10a5e5f480a9013a27241cf809d0e3a08044f989691dce1b1c337856713be0edc38d89d50b6e085479480c11dda37fc4dc84491f7e27d4636899312d23b9c368863d04f6235c0f386bb08d60a5a1cfcbe9013a02a44e4809d073e09d45a6439f84ea027438e8201144616942b38b370c5e19c465b8f2901821f6c5868fbf073e2d3a636cc8f18da178a1cfca230b4a18bc357890903c60e7c2b449c9939209d458e4be9815227de1008f4f013a3d544dfc9f704ea2d4238dc2011f16030425d46558b4a) (ReplayFast.packedGroup 6 0x7cc82acef1075d414e08980aa86a70d4c1d5505189aa345a725c2b71c95413e09c81430429413614e8d08a09702e4623422b84563422824cf8f19f9411e6238e49817a34221a9c3531a1939062968e409a9301c46928ffd0702160268fcd1f1a9127de21c89f69b1711547fe42ed80660bb20bbce491cc205dc6694d3984d6043c1324c5d9a8234e462e4d8386d226d2639cd8b18e605e46c150458126034a81ec27704de20e2804c24b15e1393e13a8277101534a61258af299bf0c4c1878cde86c70d8c26ec4910a8e16d481e84dc86c712442a385b506c613721ddc3bb1a5119ae02180451c9d0d260228049086e10b48048043002e0014788866b06920dca81fc39708e11b4e02180470da5234e19088d3082d0d8e69785250afa15fc7eb83631e1940f603180170a8e1af4183475b8092011c3ad4d678b2a166426e4d2781ca349a3f4c7e91acd40ee030805f009e0a4281bc2430fbd33be023804519dd3d8e2da84991ec5130e29584c29e5b14ac25e4d598b6a356230dc01b0792186c7968428a06b011c024818aa06701640e34fa388b63e8a817c2d10e45408e18e813ea03b384c027501b8256103a80ac3510cb212b2805c253083140161ac837d07553fe67b684a69feb045c7364fe586ce18627e8c4631ff9106e190841a8acf13ec2b34fcf8a46126428a49b7832a065c0af44818b5226da131c2630902363a7e6c4990a9e14527e4cf1b19013f060ec8f6902d6050c1074fa983b21d4a7bec28105413dee6ef8d689ef31674273822d828a08b275fc4fd06420cfc75f4f638a9e13727aec5330dd939560048fce8e571cac7614e4789f63b0a116c1d9045a05aa71fc52d02b2391a23fc54709d2149423f857c9c530e3c7144e398a9e32a2674c5b708ca177a652c38f070e1852643c111190d137e2da854f09bd1f360b28ce88eaf1d5c3e68ca48eaf1d5c0bc81771c7d1d5e71c817b1ca90a0e14182851a4a1d5a798c5a308963cc27acc433087e03527a3c02900b53d16017805a8daf0edc24582d1094e0c8436b4f439efa1c9a79fcf2b076a3d0a6e6c3b92015109e213826a8e2f126438b4d1f9e7e373468f4f418a7e185279fc0eb1a3d347607580df1a393cee2ae838f0bbd373e0eb81a094e716a40b28a729ad70dfc1864d2d9c46177a690cd2101ca037c6964d219a4203ac6e74d679ace343a6b0cd611a05359e6b880e11acd35866b080e11ad5347e69580df1a3d37360728dcc9a7305e469c4f379fba066279acfdd1e7128c62d285a314613cbe03683aa9e47001c7914f2d8222034a791c01b05d1074e0a081d302d53a6e28f8e9a8bd314a40e140a38bd2028a78fc3310c353bfe219844d0855076e0ed81709deb077c2b44ef3889611ba051c0a304493b562db85db08b60a7e1c383388507048c141829e9da30cdc2144ea3847e3d6a750c23f1fd1313e6278500923b00cc52647ad88b61eb248cc919123614d448e43f9820a034a17bc3f907ea3f720cec2af05ed05260ce81990292144a74ec47713693a6e24985149d3315042bf4e8d8a8214521e8c43507a1192e32e864a9d1712643b246b38b2a164c06786b31b591e0600187809cfb143c19d4e6381863e2a715c4e50139380e046808707a933a60fe822087cb0ed41f24c9b86223b0a635c1fb0bd529ce0fe827d04412396344869d1c4a140c0a5818303851e6e29481ef0afd1e1e0018786883f107c28947658a4633a23a1c23f0f351d0621c8c6a8e2f147464d46fd80aa1d92283c4390a0d056e297815a8c4b10e438b4375836a3f921b9c3750b9e0dca2fdc02b1eb117c60f480708acb1bf41ea44518866380a21dc5ad0bb607743de43a79d421702090c121074d06b635d88e48243092421d87430e820e9c0d68121147106b622886bd05120a1c7bc4121874e1034539843b14a6168c23b8409149606b409083a114861704242c5f11c4d06b62d187430e82121414482870b8206b43638a430cba389a090c1210e861d04711829f0bf61782242c5b50bba177c2ad84571f410e9e2068a73074e289a23fc72d0a8e03fc2748fe10afd11f631280fe874f10ec1c8847d081210145258a3914a6168c2e086c70d9a19742f78e2714860e9c5388ee11e2625aa21dc12108fe1af4529843b090a1134204840d14b6292c5398a390772168c731443b88fe1af4529843314b60ee421d8a4b147238ac363840d1dd629ca23fc47f0aca114452985a30812292c51c83b51cc735a4715c1210cba19bc71584850892113452d80b3082e0b1416582cf063a290c7e68a649c5710f41e982cb1485159609085d9090a10ec21e8a39081a10145258a4314e6294c16587ae8243048423fc40d14e504860908e63106504867158a7108fe11e42ef85db03ba04ac51385330e861d04090855914d63d7c36685ef0aca079c4724e63825609dc51342698bba075c1cf82690126035271bc14b095938ae23c847f0e861d042ed85df1ffa34c60ee8d3088ff16b4539812b144e16d4535859f08fe1704363868904ea25ac2e8852d0a5e29947518a430e2228e2692c54b1a4938a60e88fbc9c470a2414380709c1b0a1c2ee81d11ef5380e22684849bef046c2374db18392071c0f481a09ae7082400f80cb078e35ca6d7c1290c15365e1be83a893db08244f649c185c627024f6c4431dc627b400f4d7b820a))) (q (q (ReplayFast.packedGroup 6 0x168c1dc844b0bcd35fe1c98d7f1d7e112c1668c0886a7112c1c983529e07112c1cb83529c931004183838b061635e4394461b89323922274cfc51e050d8e274836289bb13a426e432d865a186a3b1c0190ec51c2e2cb870a801f12940074f418a5e3d2a752c1b91ead0a66220829889bf126426f45e983de17a2746c51d1d19355e21a8d5699bb147c7fd4c498b6e3f42086c51d1e81036e08680da84d30a3413445fb806a17ea60cc52919b91f5e2d787d68ec7001c3b1470b87923122262c2b105760f6a1bbc37f037d0c6e78d831b06ed0e362898519071a1c2a212c4250989050e0dd8142833f0664034819f00de3064184474580620acc1ae82e883b31d14752417183b205c274bc4891d2d3d667c284ac9e8f0b447bd4913852a244a792c4411e253c160ef83910ad1316e244823318b640a2715c4391c5505a629481689e073be404e4f018b560bd42448ef582ca1332775c5a90f993ae67bf8eea9d43117c7fe4e9798c23caa741cf8b01c63bca70fc5a30b8231f43678681010611b22b0c5611c3d172e71a85cb1c351f063e08c829ce73ae42e04e679dea0a9a719c489090136261c18d3098c3316c25349f782ca399a230c44d195105b61c1816c833f067c0cc849900de0c22216c46113ee10b4214810f0b26178a06bc07108be155406b89f78b9e05ea06bc42d0852035c2c985971b1231842f18e330a35117622e89f69c93153c30a851b0a461d226c1c439019e32223e0cf030ba2360c0e4453f8afe257c7fb853f0f8138de4af894c9bcf101c4d0424384863fa26d9c52b1fd536167a380be9a4719bc33d80ed08dd08d614282349a3320242ef4d17850220246c442938a3e0a4a68ac14b042d344e0fe86b89a23116c1e18db28d071abc34184808acb0ed42b24d0f9c4633a469244d589aa076a22ac5b508aa15642ed480985460a8471485dc900f343c404826f100d343e13a8271106d343613c82771321248613c827313091ea601d87a881a7034c06c8111085112be25789211249342e05783069a1307647f64921924212bc1658916895f12bc4904d078a821bb2682cfb513d60cea681c5b50bbd340678285de99ff00bc0804cfd82663fcc7c64cfb821204b267ac05f025932ee29487aa9963356c0ac82d6988f05642e789c11783379c10a4a1f87960f2477d49ef8a820bca2c4c5891b0a2f024a0c521196101a600e8199033e075c034490b86623f2a23ec4ed08f91fbe65d8e89062a3a0a3dfc019000e057a377c523032a071a355c3970ac51aa67ac85d08ca705942408cf502f9190e2938eee8c73057465b460d9282122c49e45ed8a8217722bac5c103ce3e222a2c53f1d15150e2a285428ae70b7c0a8423783fe090411b425b9d2e39cc12d8de4846b07fc750823f05423e0c11a453982ae32da286c27704de210226cc049070e3ef2262c111121510ae0888f6486cb07bc15043578a5214bc1d54353864227bc6e642f98a6a158a16bc52d09810ab6065826b037203ea155c5950b261eec136c215058a38da119c3b5203108766918cb683e3055c10a41cd803e3b8c16b87ba839714bc3f74143805e016c77b8f768273043c50f4131839a3d9c75181f0820f0dcc2978f25086e0dea052c1430262341c68b857b02720dfc10e8d19014a00ec7cf8d0504663ee41a181070ba20d5c1b28d111a1a13fc15683250ca61aa429e4139820e345c6878139026208742bd8d19075608cc155826d0686392462381cb1a0a17441ab83651a22343427f8311064a190c17c42ab855e0aac1a98d10868341541d5433b83961efa09ccd1700de04e47cc813082733924623904d02710af60e98f67038d07a67518f66820f0af468184c51a2e07a419d8d19098e343c1c281071a2615ec7dc8f0106fe07e41198538867715c437741e99a2e07a42bd813083d3131468b81e91f6e07cc0e78f4909f107a615e8d0303d204c426280a5043a34642638d0f06fe1aac00b8308857b131468b81cd1fe23fdc0838d130af607cc0e3852d09e907d61c281f50f320af427a85750a250a4e24984c0843b0a4c10e43198ade0e0c7d542fb85620c62149cd1704ff15bc1c181d120ae0eaa136c5d10a5e07ca115c38108ee119a10ec1431a0d08661a0833b086e10aa0d0c5d50a1a16720bdc5db0b22144a0a0c4c705f1029605281319a26041e03f80830281029682380a51a16042409c40a585f60294681821d0262041c09c4131814a340c10e8d1700d6183431c85ed026205e46838f99052609fa098c0a51a06087468b806b02623dac03e8d011a0a341c0da8f9282db15cc1d7416b9fba06820a1c08100fa05068258cfe820f041c082904919f50296052822b209d02967248cfb188e416467f81091a16041467e806b014a05b40b59051098a086468c8f8f0c1a18e4354807d1f29029667f81091a16041467e80a500da01ac032805f02860504682826d04b631bc09187f304ee239a052ce4900d6311c68b80a51f8e34040bd8d071a123e6403f8d12814b311c05282fb99f6041c09cc07b19fd029668b84d9188e04e40528d1502160bea09ccc4700d605ac0e981391a0205ec6838fe71a13311c684817b1a0e0a7417dd05919fd029668783e1098a0864052860f0c9200f417d505180d641440b64f959f2a341a17dc3e105f5413e035904f02d5416603d8c46a0af) (ReplayFast.packedGroup 6 0x102c2cc8f4d040e034c7da81bb01ca0ccc1fc829b04b50cce6ea82491e9e165403082051ee23d6c20080bf20a63462072c44319ad034e1248f4f0b3616542cc840b00c237540ac820701ca3d6c27186e7040a343c0ab840108123d3467581251ee2257c68c859b003e0a6464c81190b32034c29185130a2a0ccc38640d38b36007c14c814b0b2a01348098e6f058a247406985db08920d4c31d84ad0d0e1a3c336868108de252449989231b9a24ea072c2491eb637547a7859b0b2a1664205806102b2081c27186e7040a343c0ab801f05321004204801102963d347b8854901223c6405f8789023204941fc8d891a62257c1e8855507120b0c16280e506a725344aa8939123e250c1a9892a81cb039431dc945122e249449e893507263cc2072c4ad01ca1a3c13987e70d021ff443e844b0ff515262ca8d1889c716642ca859b09c618ec6b3420789f613dc64583650a923de2030cf4f0b2a102c2cc859b04923d6c7a6801700c2013c7248753034e123c7098206924300cc114471184e209cc405465584e2269a0ebc5130a32075c79b416b9f6a096a072c4ad0d1a09cc3668ee7104901360ea816a802310247a7859b00220f6c21a84010f7601341248f4d01d2102c1028d0f1baa03940ae87051d121954388884104f225e2388c711107e09e44bb47118b461704363866f0b32166c2f38edf05e20c74161465592422132072cf4f0b3600441ed843508020544026840b1baa052c0fd82491eb63d3432a80e50722337c5728a15153e2ac45658ad5059a16ac1dc8353095a1c44576868715d219b4086831d1dbd337e66f8ce7159e3cc45624ce799ce282c55185a51cf9339e2d18f311cfa2a9266fca911e622a4a072c2491e9a3d3c2cd80110f7608141ed843501b210040a8804d081637540a580e519be20e45488a9308960fdc0718eb899bf0f6c21a840102a21eec7a68023072620ec5518aa50896179c1fb8eb9061e037c6c640e595ca2a7c558884d07260b3480a8deb01ca366229dc53b19be339a32ac3b1004614fe29f8a8d072e2a7229fc39307322aba008c04d04923d340748f4f0b2a102c6ea814b040a16642cd8d0f058a00cc3d48d4502b23a2400882990caa2b9447d8a9f15620e4c80a804b00460ec401681ef19160d9429481c51b1214fc7bc84f68cab09247a68dd51eb635140ac82c5029636145028655152d361602682491e9a37546878f5b1e9e166c10280e900663514744829902b20b140a58d850b4a170436786811f0e2aa41c989b11ed6046464583b09b0b28447c385a30802282a6a2cdd5006609247a680e91e9e08146878d851a8a3a2600f80031d1135166ea80331e9e166c1248f4d05320b6c6a2897d04f22112744c74f003d36166ea8d0f00663e722a4c5491a6135161248f5b088610046448125020639146c2404d9a1e01341628dd5029609247a68f4f040a1e1c7ad80e90066007c16d8ad708162b74256868d0d9a3b9c507404d84923d347a7859b040a1e1c7ad80e91baa283c2058add152a013400f8299154e16940a58d450e0a2b5c73ec2cd1f0d35161248f4d1e9e166c3dd884304f225ea026c57302ba055c019802f154e2b5c4bd87bb059a210c0268d449a1f080c7a747cd812a322215ec535057a158a179c5b709760bcc2be85db051e3e822f9cd0f1c460bca13ec27d0f9a17cc7af4e7b9e32136428942ef8e460bbc09f47d1822e1ca2022c0450fa12cf659e8b4708962cc2210c421070e0afa0f2c1e703ca1fc2737cee307b538a60ff8f969b7f0ee458c4d938b463e4267ec2491a311bce2ce83cb87961bca63fc127087e03f2379c3c9003d15862b08e088c330db430c4209866e0822250c06d0671064e29184a10326145223bc477076118461c48e7c8bff03441e5809684bf043c12f904488b301b41d74335854234c415342bd868a1402098c5a119e104167638e7709fe3b02062c0c506120e1428b85cf08b1031624f83370a3502b6015822881430cd406b4023818a008c10b80a11d123ddc6a5807500e6333c0568e1a8047008c74480a1842e3dc403e8cce8047008c0628f77042d026e2ee8e290bbd008e10b8d4b004601dc74440238c2203147a68023042208141fc8de11eb6068c6df81bd036a0af47378e5d0f1233f474940239b26352c01186111b7e021c0628f4d0de63a240988e5d0f123a4c05086070bfe026c0728de1020a0aa23c4c1090536073c14881ff0b7208e2154c2a904211bce03b8d4a8c23085c7b880be818b0314302cf71042d036e06d80fa818b031463f8e1a8bfb03ec08184391585031605c80c4865b04941534065a08a024c0328437065a2742062c0b11b26333c01082171eb603747a68dbf010e1bcc092809b1bc217f43028611018a39747d6807d1d2639ec74440c59ed2074c74980c51cdd1bce07986f281b71e2406d4f6b9ee2333c3798f71199e06ec03e8e8898ff01ec66748099a9601d470d423f8e320a1411f88088c9701542978c7e862f3cac32583168e231c442448f6c8e2312243884f5789f21b92158c5b7056210bc1844ebf8a9e185243ec86b136221f2703c1091a0130de40181e711891c56573800d15c51b5601986d487e330dc1f888c48beb1c541f785f51c0d3a462a08fa282d716542cd816a885f118c74840918122414a069c0d3085d024e04980d88bcf)) (q (ReplayFast.packedGroup 6 0x10fc1d88b71072e37d4765825704a639fc75d850f050a3b5c0b984c71cd11f9e5bd8b6f082b12242d08b7904e6219c21f83b116e20e5c7698df5082a09546fc461189e20b9448f82d11bda1f9c43e83b705a2184248fcb8b152e18ee5ce8ba1174609cc437843f172a0e5c7988f5f170216dc31d487d975e32445d347978fce0b446f683b70c231d3c06186110a1621c421f83b1172e1e461cb8ec28a171224646850b0d0d184616886110c8f09bc57e4611991a09bc3468b030d9a3d7a285c25504a617ac75a85a10b520a1451d414182823c1c2858dbd06720b04116861110f908b62d6859d0a9e32041168f488c231844801899f04ea1e1c57946118c222a4c80186468c230c743cb86111231195e3c88ba68c230b441db90030f16336c05980c30cc2196c34686570cda3234308834b082e21c45cb839108921bea48cd0030ca91e5e3cb8a9691ab0b443c8450b8a1621f654682710ffb400c4ce450b82823c1c28584fb1ec5142e0a0850b17161fee5b787e7972632445c6450b8a162a3c3f0c2710ba2148c4cf450b8a1613c4172875f05a237b473b82570f2f0b443caca990f2332343c0ca250d1d1d7e80187568a17142c2e841418282400c3c0831fa0061d7c6b18757063e0b4405986610d1a323454c827113511e2e3c5878f84e209bc4c3478b92e209d453b478995f61e1e12584f50fbd1d3e54f8c91153105063a781411e92142628485d08283400c0a08781951a09c44ce41418e9e400c0a0875f9526191e13889a28283050429ec5b50a9e17720a0c2e509e21d5c0a0831f951e09c44cf41418e9213f41688ec10826399418f85d10a12177476385b71be23af426381410c8e14f212cca9d175e2e9c12c85a109123fe23abc655152d1d3e3a785ad20063cd23a7c74f03aa1d7c8018199028e35643ab827315251d5e0ea82e509e23cdc2eb84130eae09cc547475f84e62a323abc2d104e62a5a3a7c1d505ca17442918f3703323c242eb8009191221ac433886f10ca0b44209cec51d82104c6f647438416029c2ff4207800608741de80cf040e3c7c6c144bf89f212fa2b6cb7b0ada2e8a350c00307963b4400f4611974e1a845b24189800606221e4c3c90c221cca39bc54f1d151cce22685da84cf17b44f786a70b2a164413384250a251c0624f829e854b39cc2e081df0d9e1c0415246f78a3a3a62370c5211e951b7677c89708657000c3998dad03220f2a022c54f0e5100e6001852900aa071c0e481eb088a38c408080450746072c1958329007232dc60c4039803206446bd40358b823adc82040118932148c28d87491901000e01c8011049600d401c89eb00061f82264c48d09910d1e124834688d30304717403b86421afa01bc4490e51004663b8011007204ac01d8468802300446d487810072000c36e8787007209242d28469023231f4224803704211b763a18736802300e41248035002209cc370463b8d9e1a0436685ef0dfe1be4355460d876a344a033c0670429151610a859b0f7500ee1248038806f00ec01b8d9e8a6337cc04e433b862238b201ac039006e00d409280be86670b3c2448c610fb1005610080148573111c2e840eb8eb203ac62e40678b360f6a02bc5a10db900e619982410666000c01c824d0f2d00e600187370ebe16fc2d2860d007231b415c803918da019c02b80030c1a1cdc2d285c10d8e1b3434486210a621e2c2a281df00061bdc0a5833b1dba40043c787170f211516001863b0ebd14c60ac84bf0b32376a01cc75f0a62000c37b860d0e6e16943af85bf00720ae62e086c70d1218ec001875f029605643c584f720021e442a282b8807314a400187370b4a00e401a8757029605643c585c10d8e1a248008e990f211b7629a8e728c1b000c3ca87370b4a16fc3af8067006a183437b84fb03ee079c662807f074d18363af80030c1a18ee65b82b88c1b1d7c0ac853184ea14c22a4c0bb1c61072602a852f03910f66296873087a310e4272438d8cc2122436e4353a0621eea199c75f00063d3415cc26f0e9d0a6e4db8c8e841312642a78c56840f033c1038dc50412141a103c59b0796065c135416b850236e468b40d988be0f42056ce231a31018606980611e9e08142cd8d0f1baa092405683db0066007c6508228815b0364069806108023d3c204840b0b3209247ad8d0f1baa3d342e78441086a0f6425e815f0016392427182491eb637543738599097a057c00580ad0296165468c8f390122039405f895f023226ec71183b102d6145412d891f1232081a12dc53b19e6326c765416b8762257c2998f19071215540b5825b040f081c2d085a511c5096e4af8e3712aa247c6bf892a840f05ac31d820712962b240d288d4840f31f47c8844b126d05ae49e860d127e32f44a140d981a601842008f4f0b2a102c10285990b3609247ad8dd51e9a03647b4809101ca05ac1ed85cf050e0a240388d4909f613e477d83010ab2315a0b5c033097208a206cc0611e9e165467e40d380c210047a7840b040a166c6878dd504923d340ab8159003e0a6406984c50572110c0b5836509f603620b5c5cf049216647ad8dd51ed2024407282a7024632641c6804d202503967b88789017d03661248f4d1e9e08140308d0f1baa055c00f80d3098a110c21a80d9002205ac15040d39e9e166c10280611baa09240ac80110b2a) (ReplayFast.packedGroup 6 0x18b61db867319222e920b9c0030c4e05cc316866387722db432bcc490be518ee27b86f68c5b341c51781fd16f62dd42448a490a821a143468e2509ee24543cd814f133d05ce68382d1076e05cc5d48a3b0a1f12240fe85a91ff105ce6838c9102e628da280cb8b16e62e8c1db850f173e0c842808b9d0a8e1cb43768449146a105c68d86708a030edc5d1848d0b42140429986ed05ee28d2280c32111a61404224869f0e321a2c0fe8a348a1f1504683850f0b6a1264396810d01fe0a7c78382870c57007466a450f8a8209c44d3850589ee1e6a098c4770a1211dc00885050a1e1844098872d089209bc36b8afe82630b441378b0315fe04c457e42ef86420bba287c4770a1e18461378af28a1f00442a0850f0b6a126408680ff0b0b3c1c15f8f788a1f1414287826f08ed142e001851d0a8215f437b862702f6144c7f085910bd9141623b849d84de2bea23bc011152e2a7c5498a8f076e0b4423b8a9b0ce62a3a23bca93151e02cc33186cf1ebe3b9c54c8a050b6a1264086801983fe0afc2ce40118006004400c8a8d04de2bc43bd85ad123e34643ef828509ea3f0408885d904aa0e2c7f18c5684ab000c0564111800616b465485591a59004600880191b820b9423b825502222dbc24e8b8f00061e142d6827104de268c57b824b0fbe33841d983b5042e08445be84f51e3a055c2cc82051ea2007a263c68b089207f438c8a2e8223006412a850508362de43bf8321002211dc6e0826f04e61e2457988670fbe13d408883b1098e2dc2282c2550022006428284768223000c22a85ad022114165bb826f15fe092c68a86c884ab004400c84771b822dcc5cf800317160c845d0878d0b5a09bc57d824b04b2346451a8289050e09545ce850508aa01c2282cba107622e54263c3971d55095624685a904a911de54d8a97151e2a4c20dc2d106421b5c4f282ee8033004400c8b6116d62a345b38b5d16c60edc20ac48b0ef609bc5788259145a169417bcd131ad1096600185b9047d095e0fe8c6284ab14d41db87030c561a7c12a868a8033004400c8a8f00062dbc5bb8b7316f60c8412c8b750b6a09bc579848b0efe09cc433823f145e07f42d282f707722db420d853304ae105220dcb7916de2ddc19085db0d7a3a541d88b71072e13ec769441586422de4627841b0722390c22486fb16e1095e001877f0b6a2bcc11f8a2f0642095c3168d1b0d3d0bde24583210d0a1adc34d86750c5a095c77642598d7e2de207ac32105a2105200cc0030022006407a82590b6a0bdc3c28b9304de2bdc11f838d82e628ca17bc011003203d412c826f05ee0b442da838d0642105636b86f905dd0e3600185b50f262eb411f831f947205ce2d28f46822305cc7068071022234b217bc3b70ce62bfa12ccb8b173e09bc57d8ba11746000c3c685b5047e28d42d28bc900061e342da823f146a1694139886f06420edc060825702e62e541cb8e0f0b8211243638d910bb5094e299850482e710fc09480fc8283000c2da872908aa177c29981dd18ca1d1a07aca9b152e2a4c01dc3b70ce5006600c82d100762e4c0068b8c80770edc46a8673174900665c58b9f17462e8401d8b9c8023004400c80f5028224d40b98011003203d443e814082e7004400c80f505ca05cc16882530d1e2e42129c011003203d43c3817305a2004400c80f50cae006400880f502e60b443c5852302820b941378273109e1cc41d88af909ea1e420b9c1410022006407a86108283004400c80f5082a2a3207ac5ad1c7212640b381111c9a167200cc259098e13c4008817300322de413987e110ce10fc07b80f507622dc41cb8d5d00ea38d200cc01905a205045c68ba90f0240a42c28f4682830b44646868d0d9a1e047af8b92803305cc31d875e802305042c985970b36094c15f80191c72153c75f861b0a7a358c00885231e7202bc17b838b0fad0066129893704a6105443e814104a60afc00c841507661844168831f174e0e341e9431f8f0e105423b85088033094c0a082bf063e400c00c450984de2bda00cc5091e9232a479c83e90032233220aca970fce2a3a129c25304b313ec12c4413999635b212ccf6309be3c1c30d425382820ecc12c8b6b151a2d8c1298b6484b313c40a0817304b22dbc5b98b7b16ea1f8415f841484b3050427881730b2e0ecc172850b0b9e18ec1688ded057e1e5c2898b9104b2368420942bf8b260afc2108fae8c7718ec5c5411382263402285c14102e60ecc17284f104e21d3c2e885230eae26a4168850b1bd91d3e1378afb0a1f2c0c6488afc82e72a5c3a78a8e828305042e781730a1e126475f8f070459143e0b9850f126f2a3449ac4f50fbe247e13790088a1f05cc2878a8f10fb13d43ef878984de34a2287c78905a2143c32b8b908a1f05cc3c482d105ca143c347cb8d191a1a3c3318f2b16fa100c1d88b89072e1caa287c3b7028205cc3c487e705a20b9423b831d09ea37b412b80b31cee196c287866d1c2232a223bc2d105ca13d4209847708e602cc7618661072e1a346468b968fcf0b443cac79515251e260b98a970c2309bc3c441738282173c0b985b50932153c75f85dd1e0e3de20b9c173098f2d845b58a8d16ba2d8c5b283b704a712242d0826f15e23d7c3638d131d4628b20b9c4f1028218445478b7316ea09bc57987e71e0e2dd45bc827310ce))))) (q (q (q (ReplayFast.packedGroup 6 0x4a60d2812916d22ebc39a8f4682530044219844d0ad6069400c827104e604a45b589af10ee17442918bad0df610cc33983b3085240146d74129889a1c642098a2d10ca169409486fb0b820e4436685ef030915ae00c8611034a0064137850b95e2104c58144c784de2c020d2c019063e0692230cafb04de00620d2c011003209bc57d8b6317462e843c68259146a16940d28b950b8209cc36686cf10de17bc34084390d561bfc48c853308922e7c39485351739069600c826f15f62e845d18011089a1e3412c8a350b4a00642e086cd04e617bc43781290df60e440c2c2491ccd006600881a5082e06940c28019151e2a5c1728a8d05a2000c2d688e90ea2092c3ef82591a3213b45028a9902ca3f0472b4019952e06940c2801108c200645464461951e29dc665869508c22a54474850b1952131c50290370ad61ecc81e450b999619ec224845b1bee2a4441c83b5087219cc6f98a9a898f32a439685331c662a62230c4610a82100c54d8a91046b0ed433941a5830a2a5c0088a9d046a000c3a88a8f098e2a342d68f4b04963d042908d1912e22a6c0d285331952117c71144c7898e2a54284c2d11bbe19ec35686ff13ca1aaa263c2d1089a100c54883b51e5619843468c8d153238e43398a9a846b006454e8a97030a2a3c00882e5151a08d41d88a95072e0b443954235951a0b4454e8a770ea211342018a910466198481e868d0bde32340a08a98830b004411a8185082f149c7a54235953e2a5c0088a9d046a061420b8a05050a1c643768449089a116c2998a951522168c15244179e821b844b884c7153508d653b8509030b2a5c54f8a8f08262a32008c185002208d428584170e2116162ca8599040617b479c8e8c8a1725c47df862c830b004411a81850492000c70981ef0a4e0d941448e231a4a0e8c2c0441780223efc11a430180aa1bf4080831d1aed043627282f7000613dc39680ff021a1c5c1c38ff485ef1504293850b06aa15f211ac011082e000c00882f7030a0c0431585ad049608d40278d1905121614388462b92e218ac316c279107118ae00187510b5a092c68c82890b0b11140928f4f1c9a03f2180c01105ee06142c2827304961f7c77c85ad0dc613d40018d190422085c2cd859902ae27a4711855906023de22c2c52f1dde2a545498ef91072101c548823d88961614803865f0cb6038c11e458581ce348c6ff450f975638e45d34509a07a09d436e42f780220bdc20bca8f071b09c4139899f1df2219a17bc18500220e3420b82f708ef09c413989af1df221da17bc011030a0e3420b827104e60bdc4d18ef910d50bde0088ea3076e09cc13884770a02169428482f7135514262d282731df221cc17bc48b05ed14064ae8ef9104911de1db82730a423bdc41285a50b821b1c3378d13091221c475f863d0089105e54f8a93076e105c23b8a9a898f2fa447444778ea2096450285a51f22052c6ea44178ea2096450285a50a423bdc7778839152a3d842e080ed0d8e31f43448dd50892052c0228e2515310e360088a97063f09c413989a71df221ba0e3c52f00aa071a0c2c011030a04c63c7852f02610616008801994ee0064297827512e104c613782731dee213a00cca771dee40f2008c003002204c42d68019063e105c5b38b610ef62a345ae8b63030a195c5164185876e06143158b64830b11dc24585a9030a14cc1c68ca8882f04c40088019063e14045b78a8f16e62ddc24584170e321bb4224853311a6161c263441780061dfc517866300060c843bf8509082d140600181310022006418f85ad0b0a140431687850a1e195e12382851a31143e00185010c5a1e141688a330c562e3428783b50cae2df2316c2d10836246c3168a39048e0a141b286c9029e26aa316c3b70a1e2e94315c4ed0fc516162d68b8b152e2e7c1db83210b0a1124315848d0a12234c7ae8a348c57092c64f45858e5a1c645ce8a350a1312342c2431f8b5a150428e86270bda32a412b82bf19060e0412582548033006418f8af088fb000c6c58fa118cd0afe0ea8149057e3cd200cc0190a11105e5ba847d0e5a14a4224899f082e1cfc3a6458583fa16a43458f730d3e38f2284c611151d00660988011093a00642808509083609bc57f45019526106c54d401985a216b42a0851d02e617b4654811704ae0754148879500321e042844019a052121c00c8512893b127454b42579f961c047464131802204c45b08b6b151a2d745b183b7063e2bc423b82570a8e1cb40b986ed16ce28b42d2838d891617ac3439001029609c44ce852903de1f0212bc477076e2d8c5b58b65091216841c68b67030a14cc3768257145911de3bd81fd04b228b20c2c68b0bd61a7c34385032002060c0c2814b0bd226721c6cb6b16ca16845b18489076e341c5168d1319690c7e1378a8c82e703fc2a385b5093216140864131802211dc098850102e616d42a3872d01fe1bb41438505063e2dbc1c68b92863f000c39684490a8e1bb418f8b770efe2dec5178321091607f42d286631ee50c7e34285470dda16d407a831e8a0b147424c810d194a3c1c315833882e714043fd850102e618b45bd8b750b42131c1388505133d131e0018b7709160c843bf85330a9604fc34f84c7077217cc5b644c7898e234a316c62d0d0b2eb424583b705a21c8c07a86870b3e16e42f581fd1475) (q (ReplayFast.packedGroup 6 0x35a11bc28b046d04a607b82530a1603dc141825307620b9420a8413025103de1c68445087e0e7c1c68445087e0c7c28580190022111420982750ef6267410080f713be2d9a07bc0030a7208046e280f701961bbc0c481531d5235ca1c6c283002213a414182e507620c7c285838d08290e7e17283b108290e360088413071a36ac5b3438d882609d43fe431f97462e8457d803b972a00ec5b14283880a006600c840e845b046c0a4cef30f8619f200cc283045a006421e82830292094a141c019087e103a12cc5c10d8e32cc57f827710e5094e06b8afa80330064207403b872e1aec48b401980760064127cf13048f393c4278279130d006601d8019029208b657a827710d105260a48b03043f09dc43b41498b463d1c578812984ee219201dc019002200ec088cf131f8a003a01dc0110076113435980cf0fca1ce41e4870e807700640888b7d15ea2d7c01d8b830ba2148c13a89a08223000c0088019040233bc2e886a3025204442da8455073e01c2088c11116d62d9c5b28cb3196904a600882010a46044457882751339044616882330cc21a347ac401997462bec5c0801901af09dc437401980322d8c78980ad84ea269a00cc0110b460ed45d0878d0402174431786710d3e09d44d385390a462e7c00c8b8b089a0caa00ccdcd06423bb4224870301822e7413587290306094a008c0110222006410f840701ae1dfc2d68ea10159035e08880190b5a087c0088ea10292035c0088129086e044400c821f048e16b475083b5045a40740564247800616b475086271c4617b2094c1110d86044400c821f002216b4750812902931e0c056c0030b5a02b2094c3b50252044400c821f01ae0524116c0030b66091c376857105061dec33987928293000c00881110032087c2d68ea1203a02b206bc0030f1a087c0888011003216b475080ad849e02b200cc0110222105c00c40a180061504313833112160284216818f01ad028629385410662242c4a081490b2207542f640198222006400880a1045a09cc433422d887209c42e88529133d028600181110022087c18f80a1045a087c08880190e22384c1c6827310ee2194434887304b20ed411985a30916209432d81fd0bd50e36139886e814308b410f81110022189c74880a1071a103a210cebf09320e8678d84e6871b000c313844d1c461a9a116c003043e0444008822d063f16dc22d8431189234b2116c0110222087c18f8019071a08b413889af133a26ac4d08ea305a2122c1da85a312ba07f4812438d87a2195218fc4391be5087e00c821f05e309bc139884e8143000c037806d01410a962db85f4845b00441e88110843f04440088439003213943c741299be6044600c8111071a00440888129086e3c4c38880188263136c1fd4129822204a40988fc5002210dc789801904e20c7c4d5824b1d4625740fe8de709160ed42d585eb042e1a1c0a59000826304440988018834b12242d38720822304a400c81a50852087c5bc8b5d16e2390c0888449049611b433f82730bde0e844334111843e1dfc0d2812900321e24088421f8852069409480190022087c224845b08be1144125822d0ef616b412a422d88920b446658667054a2e141da82330ce619845d5868d205232342438fdf174e0bc42a78c81084208b2152cccb0cf6199c16884490b5a14241528b7f0cc20ed43468673205232345cc84871fbe2e5c2a782f11e9232047bc84218842186a228cba116c62e541cb824f08da19fc13985ef10de0e860928e66843f04a42038451034a04a43de82890e3232a421480190022093c3ef83a1043e09cc432421f8c4a049405582a7043e039410b43a187422e142848b7e87430b441da82330ce6198434683a1191a14245cb8e39173111460d281290f1a093c088c7df022213d2214c40d0251069600c81a5098d0e863398c8d0a1d08fe001806d1e5e1d1a0d2c4610252006400881a5089a08fa15ecaf104662bd2152c2330dfe2dfa11fc26f15e62bc42848af8834b11840948019002232a4299840d04de1e3c1398af315e22be442782d1087217442918aff0916129c2d886aa827f0b441da8ce115fd04a600c8129027e11da0c2c26f160504fe0948019002204fc1388f41135905062458d12827f04a40d28019002206140a0813f0892116c0018271071a0af41d085b9050a1bb429982a50b461e0c11f43a1946209cc13885c10d8e1b3c6ef8681058a11b41c88f331e8214044d589a10916183209fc71904e20e3409f85a51e82257209fc27104e61704363869d086e3d0428086e11356122c68983b3076a10a44d0831d1f4614cc09f42bd9e8226920c2c003002204a4226900f02820af41d081851a5a1abc2cf862e857b04ac228418580060e441d085631c4640aa0a0c011003204a47a0878e8253069400c80110ad604a45bc8b5d16f605045b8877f04e6219c12c8439145e1f842d28b770b82122c67886c70d9a1b3c34e85ef0d020af435586ff16ea00de2998036828304a45bd8b79034a2d742b58019002211342198719145e16942e086cd0bde1b1c34e877f04e61f844338b770282122c67882bd16e904a617281290762061420acb6b175e15b45cd83971c8d06162b581a5003200441388273082626743bd886504b210e42e88a2d0a4616945b385c1082a1b1c1da869d16be3e8c3d685332045) (ReplayFast.packedGroup 6 0x95a142c0ad15f500ee00880610075096679d85dc849f1a1c3498502807700ec0088259050a2bec2058b030b8e1b1c3448247196e052c65f9001049e2bf2142c011081609dc14282590076004443b88750b8e1b1c344840910da1b8c123820103e232dc7ac87f702a60b1435d83c902a20e5c43242a58b6a0dbc2ce42858076035a12cc03b0399094e04b8573003d08fe08b8d95052108de1ed806707820efc0ab8153003d081e22d82a4839b40f41788a76835316d42a785e2830b118c0384167850a40ec28740d995863d9422b85de807700ec04fc061002100ee04f8f550022027c0c2803b081202740b38401088603645818af515f22bdc2d1844b0b8231f436381190cde23620c2c09f00760044204809d0886410c20080d915f22c0c57a8af11ca23cc41038af681b3027c01d80ad09f60e340088cb702963d34204809d088632fc05d8103005e3e9c26f8275135100ee04f803b175e00440c28ba08077004404f84090802110c01d8af916062bd42d185c10d8e19bc06c80551ba604043cf8af681b32bc406c8e511e622bda01dc011013e00ec22180550202032c8218539196e054c0e6403b8022027c06c80110812100401d8b6b17362e4c5c383971b0e372419080c11b8e2eb201dc011081200ec0c2c5c70d8e1a240c240d98886033c37880d920061cea0c2c4432086080429c8cb7055606a40a983c8807700ec5d1416786621bc209ccf050f71027e04f840b0021027e008809f088604e42cd81671c5e084209cc09f0272061454f4139893a004422183db1fb60b142e386c70d1200347ac81ff09f6138c3238a98821f0154483410d9a0204e42ef409f8022110c00c8401021e164c2ca83db042a0844717876901821d147528d57021a1e2c00884430b260f6c3a28595042a052c2c881c10a32027c155868d0d9a171c0c2410d821a2e8a0eec20d1241043e08785de8353110c1ed821504220adc78e80330ed2057c02a82e8821f1c74008844301ee0a440ee810e82d700cc3b48216821f110c2e885db0b2616541ed821504221b043b4409f952e2a7c4b18a9a80bf017c035806d021e042411f861b06d6027a07bc10f1b75006620480118022006473880f682c303543df8cb6827f31242f9410d972a2e041fb8b8a81ef004400c80f70b6e09240b540f7881e004400c8281068d006607b816100220434579801909d2094a00cc10d02c22dc4008801915e62dec09f86c70cde2d7413b827510ce267c2948419082a1ecc5b68b77203e2dba0b0c011003204345b98af304b2094a09fcee71ebe28bc0d48b74821b0c7c09f8019021a0044361843715ee058457d88fd0836213c11b85ad09762be43b0823d15ea19566248070827f004400c8161063e2bec08688fd0836091c18f8af1002200640b08afb021a101c57a8415027d106e274841b0caa1eca20dcaf105a22bdc20d80b315fe198432b868d0dd2261a086c31f02c22c0c57d8019002208042098af109d2197c3638cb315fe0434123465f9ebe3b9c57e81a9142d195e2a0819504ae32a232ac51d1c550c7e07b831e8007000c73d463d80061bca1e5c00307950bce00182f282d7000c0b5433580060cd2069c00301a5018600180608137000c04d462f80063462316c003188d18ae00189608c4f000c50f461d800632c226cc00309b1186e001874686df000c1b7449b8006126a308c00313cd150e00185428be7000c2f945f58006392a2f8c003123917ae0018d30839b000c0e645b9800635222d9c0031ab516c60018c4c88ff000c23f456b800617c2287c0031c45142e00189e88a13000c6924501800635ca26dc00318dd130e00189ec894f000c526449f8006331a240c00313a111de00189c0873b000c1ce44618006130a22fc0030e1911460018e6c887b000c69d443180061872216c0031e7910a60018efa884b000c77e4071800601c200fc003003d0f260018ee2873f15040ca839e863f0c7c008816109d2087c008801902c20c7c2748247002213a406b81a304ee08044ef83c8863f058418f8019002210941238003040216dc25d8c4909ca111c22d85df051e1e8a20cc00308311096001831f0833004400c8c4919de16dc25d82010d4601c220ac5410eca06542cc85911f9609ac21285da8793149c77b880b021a21ca18fc40f02c310340b0428b8d2a1202141c69d0d29058600c801102c22bec3218af105a2101457a82bd1d2e196c57e866d0b6a151c39680ff09761ccc224828b15ee37342828afe82c30a0c0b08019063e087a1cfc2570bb50e3613a89ae863f190c202827710d221942d18f468507058400c801104b310fc0128df3001d058606b8019087e1394056401980322bcc0088f5516f22dcc5bd80110e3a28bc65b84fb122a16940a58cbf0b8615d45ba848b02c2137c5bb425384ee219a127c73715fd08de100828f190e1ef2094c49f1d51006600c80f79eaa004200cc24f0032004407b8237142d03de008824f01ee08041298b03025200642d285c10d8e1a24337825919462bfa12cc201048e16dc68881951b8a2bdc0478d3901820edc20c8ee901aa112400d85db008a1d741fd424f81ee087c07b8019002209dc12782371049093e07b80110402091c1298129003216dc2d2824f086e09640ca8dc5196e34e40a58ee9193a1c6a127c0f7049e04a2129cafb01ee))) (q (q (ReplayFast.packedGroup 6 0x9c44c6433f8b821b1c34e85a100aa14bc58e8b2b076a31d20a2c1fd1ff100d62d287451652205c4348af90b821b3434c844320422d1c24f8b430b6a3284363866f20222c2c1d88395006a14cc0a28b35067e0ee41908eed08d23aaa0a2c44319420ef412e87b705c6392400f814518bd205e40b8b408e8b110c3a29021104a21a616e847e904b16942e086cf0d021b342f786c70c7e208c4128865962620e61cc8569010302042384825888626c472881190206012c1a882c508fd208e5808af11ca240fc40cc0810ad11d162d285c10d9e1a042218011102e2cac36e8169169e0e6431b84711e62112408c8b3702061edc3a28d56902f1694113cf91044e33c23eec5a513162c743ee890085df0b44177480f829632da406c9c316591e8e1a987a287670ecc77f480b829605648008a22900f04d4428480582aa08523fec8c904e2239a1a9c35320220b6c1a647fb84ee1ffa3f8cbb3072e2f8a3f3caa1072e2ada3f1c26f0e7e3d1c55747e18fea09e446447cd891a059417a84cc8f8709bc13a88c68f83111481047bb9ed2074c64747ad88661392253c26f1571072e3dc84a703951e8e10b892106a507262d287971e8e1c1a09cc13903911e7e00d823e8947128c642472b8e5622da3b1cc1d08262efa3a4c39506a10be658d8b23163e2bcc1cc82f88e0f09bc13a89728c5b26241388a7880af2f2c02b8bce830b11940c2421b876a169410d461b8a5a278a2d0cf91091633c40a582c5038d15ce13a850384de25da26ec27711250f9e13b8275101d086e2468c6305ea133410d83e6899309dc1378820892b09dc13a880483e31c1c26482d70b3207c2217cb4f093e2caa118c42f04610a062cd857282cf0a040b34111888a044213ec5a104f90ac615881ec88c308bc230447788ee11fe808861a885f16dc217436386c611fa1dfc4dd08fd097600d8762845f1254281404d84ba0132048c22f01210a661df8298833f1d240cf42ad9a5e3902134c06b04d1082e10582ac8c3b123c31644c9891e187224fc5a709910d3624f8216838f071c1a686fc8f0b12943cd80108c07180c15f87848f373d0c2c38ce28f2f1e544c5827114f51e5613a826f12e91e4e411827912b51e4668688588f1f263413c88548f07122c3c1478d940609cc411478990b209cc54047858c0629f223bd01108ed1e0e1da8c6b19651e063c0899704e22a1a3c0c27504de26023bfc98b04f2214a3bdc76510a209e44c4476584ea09dc406475f8ebe265c3b0c27910bd1d7e13a827710351d5e1658e2701662ff23a8c5a30b4a36941378a0a8e9f1cd47a386168e9b2af41378b208e6b1cd453c827310a11d1e39c8a8704e6217a39fcabf04de2c8a39dc5c10d8e1a2467887090abe1c441378b048e7309dc13788488e6b09dc137883a8e6721e413b8b048e57220c7a388908e433b14766831119ed1c3e2dd85990e1e1202178c5b505e11c7e0f8871e8e33156412a4711859e0b3455042f186de0bc2387c30309cd1c361dc8d128e0317646c745738ae61202131c2630bb91be61478c871a051bce6df8b168de3381c2ef46ef8b4616945228a3f0826293a287c50f0fe609e446346ed8b9e1f342ce46a9818e16f60e086a8865710e43e485bd02320144237844906551b06360884504ee2a0a371c09d0bed1b7604e83c08daf2c3413b887e8d8722b413b8b408d8309bc139885a8d7f012c1a8461b8a8a1eec0ae861a837706ec02d46ad87020e0c39446a3969e09dc45c469f8b46169452a469384021a4a34dc5a114c517a6567844b1589105629484150bd11a560da8c8e8d2710f40da8d3887770eec13a826f12fd12ce6b08d1d1a4e372a1e0c4b307810c7e18f845b1a011a3e1478ce88cbf168432f461587b6185442d46858a621fd413a87f08cfb19cc40c827510b919ce13b8279132917fe10585fe84bf097c108466784e22a02331c66304ea09bc4ac4663940609c44ad465f8b4616945284657882a070a323c5b508aa167418384e28c3705541e4461584f2264a05bc5b5016d032606c80c9089a34022fbc5f704de09d44c145f7933209c454445f38a563d2a2c9c4e30739154e1e384288a6309e413b88c88a1f09cc13887f0896709bc13a897c87af12cc1eb450385b23cb224ec5550671126e017810288c71fd447380c31209117622d85f6886f14b446d441b931e09e442b43d787ae167220cc23b0259105664c81c487470e8c038406d80da04b21edc27504ee205a1e0c99304e22a0a1ddc99504e22a12133c80704ce09cc13c896e87430074005815e871b30147108bea863f0f0c22e42f18792167215fc277107d0aae13a897a84cf09dc40342578a4e32aa120c55b0ab201c211fc3c50935089e162814b0a89087e2a8855300e1035e1d08614815b150428e82570bd9027e396823f01fd00662338d008023004420580188077150428e82668033027c1558019160600ec008840901ae087a00cc019015a0aaa06bc169057d02b657d803b002208047a68cb70482052c65f8a1715fa16942da85470e5a03fc2e18227090e139c1dd838b1a15006615580ad003200ec00880d7057e091a06bccef040200ec008816903e232dc38e814b02a60f2413b8cbf104a21c42d285b5193a170a056c0d701590afe221853081af00ec008816901ad0aae008803b0f1605a40e64257857e) (ReplayFast.packedGroup 6 0xf3601a85a504ee0a1406685c10d8e1a2432382c100210a161df8285026a0efc093843f01fa0a147df89dd1c6200d406683cd0b4a170436286c70ae61e5c3c183c0879b080400787c9196e032c0af801d079a16942e086cd0d3209d446b89f5138635644f84285806a0efc066828507b21aa42d285488d530efc142841d824e182c1ec841c850b00d41df80cd0d520a1439d878507810a161df81270d5203342d280350b821b1c32e800f0f9209d414289c90eae26e2354c3bf024e10fc07e860b0d5210fc7e9871a8e8b1f8c571473b8b4a049c21f80fd094e3e440a5871b842a165410280c88d530efc332c127087e03f43058cb704161aa20f8c15903e1194e1ed85a50b821b14363827504ee0f9c3c188108c8f09dc4464637891a194a318c3f71dbe3cc4060831d072209ac0dc83728c3b14ac10a82d98b32081410184c105b20b8400f455f873225c22a4c5c10d8e197413782750f2e1c1c2b98e2712e10efe0668646839302740e486dc869f1d3c36042dd9136389c43742db840234fa160cf430abe21e212ec73b0021089e2ca8dcf009a177210dc25d0796141c359863d0582007a066c409006a16942e086c70cde086c06682e304ee09d413386db102220541008cb71e5203047228f8b102610d42ff861c819b0b8c2d285c10d9a17bc363863f20220d4c23f84770886027471780bb058a0b6c16e842920420334081826f00960efc1a78275064225e210dc035044e152422085a504ee18c4456886f07b6139410d88b88a93089c01a82770b4a170436786810d9a1884318886f10fe1b0c36087ff13620e4c69a8cb7052a06cc351844902963b7439688b4844f169411386370dba0a0680882990502152410846378b4a00d42219011044e1b7411b82c50b821b1c008826f0c7e18dc33286f304de2b8c5548ad7072a06ca379c4431e9a3f4c3b44665842e32dc3b48ae31552012c3a446378b4a00d422185c10d8e1a2400884e50dba003c2af8706838f16942e086cd0d3209dc44787f9038e221c44782f510cd14c61cb81b2877f2a9c55789730a7e3b8210dc3990367244c1d340358b4a00d431b81b3043610242e086c70cba0efc3c785310efe091c13c8e27026a2622298c5c10d8e1974429884f1c4e201a15ec53105790efe2d285c102b214b41df849109820b1433287af0ce732dc30146658c2e14b40ac84910982080429c8135016d0efe36686990e8a0efa298c6970a62270c33943bf96622034481421b8de618dc0d98035077e1e443c785a50b821b1433286cd0d321c6c123821b0cf91e462d285c10f5a0a5c3a28b2d18c607ec6ed474582b21b3434c86c70cba169438d81f19e560b140f846f38366149470c8636838f123477a41af89161a2435c900103f606ba0d9c1b30f2200d42d285c10d8e18dc30a8ef10e8906ce24580350b4a170c0a581b3196e099a0d9c5a50b821b1c3c886371de2197434481c703650a5e14b86f28f23102431b472789163fe2385c159042d18de31b80350b4a1704363870b0c8d1c6e5798b1f0f9a2402385c2e30cde1e3c17182670f2233bc1008cb71e5203047c5841b086a034430ecca108510b8e30e848f02b207c46ed8ca105c6120231bc6370c8f16fc20746378b4a00d4217c42f0c621852217c71b0c8e16fc27d80110e36170436786810d9a1a64363866f0c622d043b7885b085e1b045a78e831696080465b85390f7618dc59b870b089210d43db8c9507391c6e3188b2a8c8f170436786810d8e19bc3188b4110b63a0c65d8b368c6317043638689091633c438d82c50296019c65b8441039a157c39a449f901e4002230c1fb04290ca671080ed207d0af63fa886113862172117c22f085211820e3c3cf102e1c9c15e41b3893e2c7201ac035087e049c2d285c10d9a17bc0e381b320420f641948af51662263448181e30ad20e5409a8b06865304d4363865d087e040c194841d8c72016a194c78b1c4e18b209cc14b027106ce20485a50b821b1c3378631087e049c58b90211646040c07e804b01820f643cb898b196e1f246f7814b163239cc0d983b909fe10720e3c5a50b821b1433286cd0d321b1c01a8ddd087e049c2df8409038e03f43a280111c6227743cd8b2b0782190c10d8cb70f92032c5a5815f06de13ec00e83cd0c8d071e01a85a50b821b1c34484090d3a2c7424f85a1001e1e5a01ac0350b4a1704363865d0cde071c41c8b1b16522be47138b0b088a0ed48108f2b058a209422283010f721bf459a8329075d20e60e385a5006a170436786810d9a17bc4348865088a14ac810886b00aa31d41da8af510722cc2435c5c10d9e1a0436685ef013a1b8c41c878a90cb169401a85c10d9a17bc3678681038e21a4363863f10ca2bd458383931362382c1658119164e0d4421c89d490cb170436786810d9a17bc363865d1e56387c2258dfb087240844118e2710c921a658b8af310d22c14222902110722c8a434caf3072626c47988b190872408440c8b22904b0274333c66713210cfe53f8271131d071e2d28035038e0cfc2e086c70e8b19743a28817963a2cac57d8e2716191d1632e8689093e1e6c15e449f960a157c57941c78b4a1704363869d0d122c6c5948b411e8e0ed4245872320022c2c68982c502962a040e3800e88d3015463a433f8b821b14363833f013a1b743cb878314fa)) (q (ReplayFast.packedGroup 6 0x100430b85a5055a1b02123c1fb009614bc0e48039048e3bbc15f86a30d86072c3fd424783f600d401c84010b4a17043638689093e191a0fdc04b006a07242d28039023a07ec066826f15c62b5c47a81cb83961aea0fdc055088a33bc63d82010a7232dc0a985b7003e17d43a586fc8393091c0e4804b02b607ea14acfb1194d07ee01c803503f60a540e4c1c904cd0a563ba82db07b507ee1238035009600e477c84011e82185c2d286c10a1a0edc0fd4247806a33bc158403980720a541338295048e00e401a82c1040233bc2d285c10d9a1a6465b82bd02ba05542dd8491189608fc2d842c1848e0a5401c8035009616942e086cd0d3218843f08cef0a5616dc1b1868f196e12ec33e814b074618da14ac035080a012c01c8247052a1f042d2886b016d0a5609a809c848f0a5401a8401007216943bf85c10d8e18543848246852b00d420282950072169415686dc852b00e401a84010fb907267df804a8073012c01c815b82b214bc10a815b0b323e6a0adc159091e0854315859902b5020605982c5178100e60258ef1006a012c01c840103920a542d282bf169e2d040408010857f1694156cf4300210a5658e848b0b4a170c4078616839300d40258039039107ee2e081fb0d8d07260e4829483f7122c0fd41c98b4a0ab40e442b1989216dc34784bb00e107263b781c90d810ab67a085c10d8e122c15683b703f71ae40fd8cb2855b215c3b58273039229fa14ac4010ece185c0e4c5b718921a3c25d829480731114821803902b2187201cc0cd080200e42d280cd1c6204640e4411d8b82047436341cb873200420e4c5c10d9e1a04363869d0b4200445a78c79168104e61628138807338c408c85a5007205640a9815700aa07242e087410d8e1b3c0e5811d0d020e442388b40810317043678681073202041d342ab8b6e0c7a14ac527087a16e20e4c5270b821b1c08e8b41166e2c740d8c3b708d1047634e85a0809700d4202804a816f199c13782aa809700d42d280b71dce1b1c025811d0cde197413b826f04ea1d9413386db040210041f38f47004e18544098cb70786057479480d10b66321208ec04b016e00d404e84010392100406e8ee70d8e19bc32e85a504de09d4383879512f6009c29889790bee015e21c9020809702dc77386c70c7e169402b811d04de056413b81b1009632dc39a404b84ee0564298804b196e212a0d8ccb71085012e0ac82e3092e3364025883c823b015c01a80b71dce1b1c200811d0b4a0d3c1008cb30dad04762d28ee70d9e1a04363868904ee06c436181b110de04744d841b185823d1c43340898b6e177a02bc035016e3b9c363865d0b4a100402b848f02b20b746ed826f042e32dc2cc820305ae0b1404481b101662a4c5698acd03660e5455241b18e7e1f9c0d98ab68113166416b85950b3614b464b8c49056202d411383fb0386119421e4057806a100405b8ee70d8e19bc32e85a504de0974044805703621e9455482010a7232dc0a9846b0a0106c60d8826f01ba0a5202bc401036209bc06e8ee70d8e19bc32e85a500ae0a5601382950f4e304c49e8c1f0b121aea02bc925179e079c02b429584de1d14105c53115ad06c64968bef0fe21aea044c26f1dce1b3c34086cd0d321884363865d0b4a06c40448bc50f4a249455482010a7232dc195814b02a62ef428080b3003608fc3978bcb02ca3b7400884cd061e244a044c0dd1dce1b3c34086c70cde1974013808907a2304c56787cb1716080429c8cb71362054c08c8501041608fa044c4010b7e0f4449e8acf183632dc0b282e5002213dc3dd82cb1cc9009e80380b30fb6009c04486128363100477386cf0d021b3431084a70f622ecc5f1892d040214e465b832b0296054c3dd8bdd0a020c8400d823f17d6059476e85b7189212ec14a874b09b6380205bc035057e02dc0d882ad0b4a1dec133877f0b820804363866f042a099c1008cef02ba3ca406087db0836034421485b31d510ab620080348363169405b809d006a100415f85c10d8e197431f87970c5a0ab4371878b10d60b2c1ca899106a206c41d342ad88021e5c3c59021059610e4059833e816f0efc15f85a50b821b1c36786810d9a17bc31f81590b7e11741e680b7196e0a143c440b785c6056417c86171c7e0ab41008539016d117666c8734879b0b8c0ac8497079a32dc3c4804b9832073402589fa879b05641718cb70c2d0efe01a82bf0b4a10040ac8215196e166410185c105ae1b1c36686cf058a17bc34082dd0cba18fc0e3c1c701662c2459a8af7050a0e4c35f8c1885bb056410a859905ae085c200843908ba37a44e341c796362c145798393038e26c2142c8231ca20a1215fc035080216942e086c70d9e18fc340825d057e2c7212ec5c10d8e1a242009001029632dc12e42bf96822bec5868393050b26c416581c780ea0d42066c1271c61031e65b80c7019616f201ac2bf038e0a141df80cd006a04d41f385a50b821b1c32e827504ee1d947278e2710210afe0e38285019a194c01a41c7850a0efc066803505ba071c2d285c10d8e09bc32e82bf026a0f3215fc15903e232dc15f43cd89ba09dc39987f90d760e5443341c7806a0b740ac8285019a325c2d285c10d8e056432e81c703e219ca16ec3bf1de20a142d280350b821b1c32e86c504ee0f342a482dd0dad15263c18f4710f5) (ReplayFast.packedGroup 6 0xe42028027007200d40078a2304ee09d441880cd12d1003e0138039006a003c778825c801f03340078662804f015c01c8035018e288c5208a4f04ee09bc2d185c71062284436381270d12197433787c9004d031e02b8035023a031c2d18da501bb09dc41540c78b8233c4363868901ba031c13b82d1104d047602b8039006a049c21f8103023a1d44398800f038232da08ec48b0b8233c42e186c702961a2465b80dd04de031c1688a0681bb28648178a1a80af102401cc0350072015c0ad808480af00e401a808500ae171c363868901ba288452e826f2002203c50740dd8b8e1b1c34480c701ba072c100811d04ee328c418411d84021a24405821481bb14bc23481b10b0e04745118a5904de374c50840c79436291c13780c720010216042825c80af00e4200828101b900e62e38039006a015c510826f04ea283c66c896680af00e401a805704ba33640e54081943609dc41440578d8e19740fd8039006a02142968159196e015c1378a09010207c450682dd1415015e01c8035010a05646ed859905ae0b141018cb70d9e1a0436685ef0d8e197431f81fb1432286c0e38057050907ee01c803503f60b8c12e41fb806a0b8c04241cb89921e3201cc039006a072c0fd425d892a1e4a0fdc1fb04ee094e4138831082620a20fdca191446104c50d41cb8072100406ec03501ba132413b8cb7105620c40a58d9281bb36942174039806a00e4042c09d0cc500e601a803904de02141238cef0a72080465b814b02a603743d38501003608fc01a85c70d8e1a2432e866f20021a6c0fd40dd848e080467780dd0436072a123ca091422104c50341fb81ba00d412e80271481072e2e386ef0d8e1b14344865d0cde009c51e8a410f0628fa013c1cb148e009c52c41cba0023d1c063c14b196e2822042c035007240442008443046e0b140b485c70d8e1a243918a4f14ba290453385a30a6100e650c8a230826286c2008da519e20b3450b4035810a031c09a85a503961704363865d018e00e401a8405081209d44de89cd13ae389c4d541cb818e021409a8035018e102459085a5080a2c4459785c1090a2bfa063c039006a1d7c01c8035013a1e02042c039006a1d7c0428039006a072c042826f007200d400780c6839709d44f940c784ea2602042c0350072265c3b08035169a00e400787808073031c0ad80c70a5e3bbc01c8035010a1ce40428035018e00e40e58277116e224445882010a7233bc2d285c10d8e19bc6ef82c5196e052c0a98cbf0b8622f424385b50c7a22a4318889f1d5216c20e5c2010a7233bc01a8085018e00e42008f4d196e0a640a983c9003e02d412985ff018209dc458889f07ee22a2042c035018e00e45a6885f168a1dcc2d28747040224342e086c70d9a1b3c344865d0c421a040e581fb01da32dc238814b00fe02140c041fb96420f542c5880f0951072e220826d046d031e01a8039018e072c137827702b232dc42441cb818e00d401c85a50b821b1c0e582770d12220c45b889105a212b40a58cb70e71072e13b85a50b821b1c34488830e720b8c45b82011eb20b3443941b38b8a07c2063c0c7007200d466c8746818f00d45888b4d006a169401c885f0b821b1c3448273150e08047ac82cd15fd00e677c8035018e06cc01c85a50b821b1c63f826f155a033c5df865d07b22f342048bb519a202ca063c1b307b206cc20280390b4a170436381b3006a31fc13781270c16197420480c70cca2b1c1198ae0818f031c55e41b3839614b40d98401006a00e42d285c10d8e19740fd815905ba3364137808115a107ee66c874c839700d40e581b308022ed45e685a50b821b1c3848b66839706cc01a80390b4a072c7a3826f15c21e9c3b18e0503cb0b2c00841cb880216942e086c70d122fb43a684010f6a32dc10085390296054c71285010f3e2fca0d9c1b3039600e401a85a50b821b1c32e8cd903e209bc56341cb836600d40e58bb90b4a1704363865d179a1f645b341cb836600d42d285c10d8e19747a38c071c4e00420d9c039006a06cc1718be5176a2f640e58bf7072e1aec49741cb86c640845f9843917be179c17a8b76836716942e086cf0d021b1c3378689006a072c3da8be5176a2f645f681b306561d320d9cbdf1dbe3cc43a683450365072e01c803502d207945e38bd50396249a0f2c443202208dc16281690b4a00e42e086c70d1200d40f28c291eb209bc1008ada83cb110c11b82c5007200d42d285c10d8e1a24137853118762bac0d9c2011eb100e60d98405006a06cc2008b2100722d5c2d28b450b821b1c36686cf0bde1a040e48b110a5e0154634858b0272056c5a641398d12377c09c84a8836700d459781b3168a033401a8b2f03662d141ec803516222cbc0d98b450b4a2d342048f47164106ce01a803916ae16942e086cd0d9e17bc34081c9162214bc0d941c9a07e0e5c40c4039806a00e477c8b108073169401a803908022c842e086c70cba3d1c5a68aff20420b2c21c80b3167500e62948035165e1cc429480350b4a2d142e08039162206ce02a82811642012e1da8c688073169401a85c10d8e19740b48b21082607c45a64035806a10140d9804b039200e42d2869704ee07941d38275102a0e6472741b3806a101402581c90072027437185a504de09d405b855f0365012e0fd815b009507ee01a81fb048e)))) (q (q (q (ReplayFast.packedGroup 6 0x4ae0b284b28027092430280130117092410885950116041680d809b849206b4151404b86aa365a009c2490c0a092402581050492026c10780130aee17442b885950096103c23985da8137012c1248105009609240f48f5b1e9a0844102812b068e103a026c4b901c5012e1248217002613bc27682490b9201347518f551ea608a480e81dd00160c2c02582a70542048c284801102ce176c1c080648097004c27684ef009a09247aa85c91d46407402587bf0256026c392404d8492004c0f78e1302ae14a41b2850b1ea6166c2cc804d09ca10540a281c506d20d7c6418fbb0585071e12486048027092410b8f710025038e4e582ea8027092407180128257414c072404b9ece3da415040138096092410b8f7100250416816840e81c716fc2078347025606b2009c0130b7e406c0e340cd81c6041418880cc838f004c12485bf081e06b41a341c184b600420d9c37f075d06c62f882b302aa0baa0d6c211012202fa0a2c2e51e2604e61b69012823b018c08e41219ed216bc114804f001604742f587d6823b1c64394838b1ef103be019821681c733b465c84ff19f1037649c82f512a103367678ec909fe39e2061ceb119a60c5474f406583b201946af8cce8157334c75883131d4d02066f88fbb1951004e009840d068e0924816812b010202ac43b4081881a0924816834701ba27ac75182890552030c0e7808081870a240618455019a1f1c565856b09f6187c38989da819b03bc1da80e3106a213445d85ab0199038e67180e281df22541398ac081d322ec071c27315c9030e2788de501c62f6c5658c091146030c67183b317fd038e071853505ea3acc7dd8ea681c72fd46728c3881bb103446289eb04e62bba009c013081d021635683ae80273a8c009406598160c3c6644013849216b44f58065002618bc048821080cb019412487df0b5a03742d689eb04921f7c0328e3b0f0e069c3178287010a020415340858492021206ec43b0bb6157403180dd09e90216108821709b20212040c08103e503762d682490c5e0a1c3ef8fbb0aba36f41088217010b166c2cc8205198210a2040c9eb04921c143ce852d02b2056c17386191b61019612487df13d613ac0088065010a0204417888b113222b442185ab076a033624582cf0289020612487df09d600441cc808101ba0a9c22480110732077c35a8568810309243ef85ad0101021645c88a119ca224a040c2490102021401140818e520a9c13f80ef1011019612487df09d600440328081180630ac6728be6810309243ef84eb00ca00442d680e3042203a42cd859902463c440118395019a020431789b306921e82071c2490e5227ac2d680e30e3103be0218718819b0e2c183801704a9019612487df09d603344f58065089203bc08c846f042e19ec0a58689200209cc57140ef849203a639280ab054d038e13980e880cb033412487df0e52133c2ac87bd05123f0421d84eb002227ac2d68211042e03942cd82050406089c0328431004609540b3901307261cf2066c2490fbe13ac0088399019a19fc2f785630ad214cc0ef8729054e03767888022819b1f7c2758011073211c4236811908921c94153872904fe038c12f8de0818f07442ae40b38c5e02062ec8f7880970184124804b01022eb462287ed018e02cc2028c35073208440118205045e0ec2063c2490096020446180c70fda109427c84910b761674100827315d9031e02580b391860924207812b205a0d1c055c21704be3ddc68f408180962eb44618bf9187a1c2433d82cf188a092427d8e9f05ca02042028c3507323ac423880ef06ce353a040cbad17f230f41678c11081e1f6477786610a5e1a344ff84ad029e2552025c40b04921f7c02580810021021678783190bb50206751804b09ea10342e4840704923d5410882170b361664102814b00ca008c0408c331182303c4a98c3b17ee2bac6c082cf0fb22f54330865b0d1a19b43748e6313fa3d046114081873230045f28c2900df0b3c33c87d880cb11647b880ab017e0c641d7806f06fe1d4c273404b9d46012c4398f5504e62a6a025c4eb081a101c124804b106622c4460889f1122200445e85ab07320bd418b82c505961c14441881b0a563d2c0f188a90ad2112c357866907c9012e275840d080e09247aa8211042e069c2cd8599040a12e40ae84b70dce10a42e8804b004601941cd8c3280cb069c1cc8395129230bc52f8adb178e05947a580651bae030c60b404b876235ac1aa82c280731a0c355403585960bd418b400f806a003c513802704ee20ca013c00f006a048401a8085004e003c01a808102b6290a013c035001e297c0138a530802292c0408a43007229c453280850a5e171c23486c70d9a162c2f78138804f00d40078a5f0b4617040408a43004e14bc02a82810096292a040c035001e00e45388a5f144e0e5c0d64039801e00d46d38035001e00e42008a4b0826299451c82cb06c629ac7af86c70cba02cc52d80578f4e0aaa01cc00f006a294c2d185c10d8e197451c80391496389c6d34039801e00d45298a3914be369c2d185c10d9e1a04366864d072634d4798844914b61edc39682c51db229aa013c96b013a09c4509400f8072101401a800f00ae009c12e8081018e03742d181b2818f36940d98a1c804f003c01c8035024e10fc08183d90cc618e409a805a801f) (ReplayFast.packedGroup 6 0x7cc2f04009801600242ab855503320ce428c41f39e720754148801d094107be29190330a321454005849c83bb17740eccfed0bb507462e9829f0a25026e1e5809a83830a3c22841b388ce1a9a0d8c3c11c4a0eea0c5c18b15c5069e2a785b5008a34242ee40ad8a8216dc74880ac833f1504056c0ad0bb5066e0fe848918e1062e5578f47157d059e226843300c61a82055c67d0ef61854648806080bf017c4cd805f0155051665787cf062a0cea0a1c06b033634e209fc5c1000b1b1c30a80050cf9048e5ac826f15d9013630b804d0d81036e5ac82771185013e027881e818f036c06341059f7635ac2be40e580da0eba024cc930092385206dc27104ea2a2a063c98504de266a061cb5b04de2bba059c7070c5902ae13b881e81370cdc1614085810a2fc416582cf17a1021616682cf176d01a676d824a80c710cc64a406187ce1dfa02fc279009f09d4431404d88261cd2024c3111c2d00ce100848100d200ca023c5b70aaa2f0a019c59909020cbc7ff40058d123892001c2490c0a1c74001809b00660ff41248db71eea100c21f900d0e620a2402f80491de2011c3ce856b09f60bfc00280aa809340347ba82891b6e073c0f940338492026c019804d0e160122026ce13027d012604d84070066000c124809b024a018405f8e3109f60fcc1d880aa808f085c0ab850a806727ac001812504920a9c0ec8003049200cc1a6800b0036011c1178217017e06ec06d4047800609240198217096e02fc0a180da806700cc0018249065900ce01982ad013500ce12482111baa018c0ee8f670b3200cc072810480872f8c1658bc48067070427d84f51f6e320200bc2cd059e2ec2002c3ab07061af2001c003080a026a001c09b080e3a8c00182a903de000e001804d0492026c002801700660e140d98217042216541588373005e120417f82548067013400280170006092404d8303042e3d34108859b0b32081410182b1090210a40ab802f09f60214181830506e60fcc1f680bf02460fe410c8fc3043e067c36c4017808e010c677804f2026030a002c00300c2013412481b3000a085c1088f671eee0ac41b980e5070900160028043009233bc0278373091e1b2a001c061002e031c03080170166092404d84f91baa000c019815d02ae004412d80630289000e0308017016613e4026824901360844102822f02ce000c0a2c2a71e220af2001c061002e02cc27c8dd5049201347a68211040a08bc101815f0a5e059c008809b0b2a166412d862f028a0a9c143822700060af20b3c2490422165427c81671e1e05b42ed416784920742031cda3075d005e002801700c633bc027901d091e0d0427d82eb038102ce05980c7827e026a059c249042209240268dd50136166c2cc820509c613ec0ad815d097210a46ba8327018e026c2dd80b3066a176a063c4e31ece3edc15940c399de013c2978dd0809b3a8c04d8407009902ae17281c0809b013415582490136018415f84f90dd6085c7a68211034e3ed42cc820501560e1415881b102b2062c6d180c702ce13e406141b184923d340d38211042e026c082815709020fcc17f80bf024615aa055cfb50dd613e413f815d02b210a46d182070362062c06380ab02cf059c2f28ba5075a28e2103cda309f233746ba84bd067a173c103427f85ca09fa15fc04d0556092410b82111ece0afc27180e584923d3410b809b07e60fb40728d02857f092410b821101363d9c27d815d02b2350c7db870e820b368c1d08308809b01841558249042e3d3402684f90dce257c16081590a1d02ae27c80aa809b092410885950b36085c03082ab020a05640ec804d1f5218ba026c09b049208442cc8217055601842ca810502ba05640ec848106060afc0268d750e1e0e2412a4105876213ec172810481570ec405542c187620b9400884af038e3b0a15fc30309c50aae75182aa857b08442cd85951f010ace2dd836f09cd0ac607787a885570aac0f7c09b03de0ab60ec813e85573a8c154c24901363df4150d01d027d0a2621f8f0d05121bea14ec6cd0c4205f413c89a902ca2572144c453089e10b2071c03301c50a166428ea90aa503ae24c823e81c303ac63940a58fd21db41888d21014a0a140708d64847f312c11f801e850b35bc1888d7084ff13dc1d881c084db0dc41c2825a84bf006c17541c7838e0e4c1cc8928838f252c1ca89228137071c04d405f822e017a04dc09b0025092e5d78b6b072e2e6a107cd79060e0e2c394409b824a026a009c061002507ee78d8cc304b507c66a982e88117148404540c38762030a0f4c1d309aa3a6a0d6c1ad194d0766677804e83a302ac008410581860042045c44106f1004e0e3801280971c5c74d84f68027004c04581051baa103404d81231be614747518f531eaa40742cc85430a2614540258fb50b01022e0458dd4835b39641898e5c82cf1fdc13c88ca823b3c6c2698798811727ac08e808a8243145428b80490311047604d901b0136059c12582a10026047481a815502b212c425b8f390a2a14641c48334823b17240b3801309ea126412582a11d463d4c2cd811d0242117c29181570cae1b4c28c832f0901059e0098fb5035a059c27d41ad82b206b20b3c29d0246059a0d6cfb71d35059e7518f531ece16640b38fb71d36146c7e484f482cf148c0ac83750a2a13d402485510ad5)) (q (ReplayFast.packedGroup 6 0x2b1442283291551037e00082bd002607940498193001e037c12480ed029209cc10388331056168c2e081af0d8d05260f48a0e81db003c06f82490b4a170436380ed04e6081c0d788b1113e0c2445440ed8b4a170436786810d8e19bc17f830506223d840d780ed15b62b440a48ac683d328245068a0b047a208206fc0df14ba29644188a47047a293a06fc5a505ee037a0c9c0010b6a064c15e40139c7e004c007811d8a9e04740f48c5e83cb000415e800303c905062d285c10e5605043634207862e221c1dc888883df2acc2098aa283cb081c0074093857a0004049819b8b6a064e24c85230a9e14540e980d682c7224c45c88a10f06230208ec11d09f503a64958943129e2554177893081cf1c0c14189c28003000c00040d395962bb45728ac1046a2ac2050c8fb04de2442000c0010133003c0bd4039987a30fc6168c3914d200e45e8409381a6003a026c48b11ca0a2a000c00302f60af40268523012613940f7819b0142039c27e865f0326000416180990cbe0b8204cc2dd1479000613d865f000202642e086c704e603a204cc0990b821b143198eeb04e6223a04cc2730ff1000632f81e5050e3b9c0fe86c70d8a197431982211dd6088c0b188b5179630141c68e03076a1ebc04c86b9058e00020f7c5410bda1a9c2c8841e83cb24b45f5827d00062c720c9c2bd0336013404980a10326039c32f85c10d8e08b4008419381ce2ae45628aa903ca1eba073c013031e376a026c0e7009a0af4049819b05d23d040c981ef04e6228c45f8c5b110907be13988ba832709cc44a40e7857a024c0cd804d05d23d0413f404d857a066c04982e9009a039c7a0865f05ce0b0a073c04d0cbe0af40cd80930a46354417480e71e82170436786810d9a17bc363827301d204dc45c40e9999621ec0748880826f21fc0e488ac81d3122430640e78a4635447a085c10d9e1a0436685ef04e621e444581c91125013615e819b01260ba40268f41048d01360cd82bd0126197c17485c101d20134363884519963d0441d404d857a066c04982e901d2197c2e086c71e8201342b28ac519962a8a026c4f3009a085c073815701e203b46f28d4f026e3872026c249009903a632f85c10d9a1a642798ab911da2aec0b28489099614cc0c9816f075a092430b409383360af40f7829305d2024c07482db0da20b0413988ab100622cc45188bf106a112c24481fd1a261a2c31a867120163baa16dc84d15aa2b2c56e823d1581024e15e819b03de0a4c174809305ee197c2e086c705b609cc17c8489062e344c417882d061220aa18bc3b7076a225a17cc8af113a0c2445342db84e62224414888705b6223a17bc273114a22b4184889a852707bc0cd82bd09ca150422382f709ee05643cc835b0525024e0f7819b0cbe0af417484f305f2170436386cf0cde1a0417f8311060a024a188c841108620fc184c44b1c3d0c161db877081273d8407382490422024c6f242ff956a2acc41e8e83156d037e55c8ad7159e2b1442283b50bd231f47b080df07ed0be615e82e90336197c36085c10d8e185c17c8489197e052c30183b508c21ae217cc84704ee2a12174c1591ead07be001817b000607ba16ecf4705b90b9e16e82e19e8e09cc41342dd84e620a2165c3b70f890b0e1398830850f09cc3ff418f8b3216540ec818f1d1907be0f78cad03360132116c711050d07be15e8cad02b2124c0f7818f000605643728ddb0b2a076427c419b857a148c3d582bd0336034c0bd419b857a0b8c16180d30a4638640e5865f0336197c2e086c7045a07f4165826f04e6215442e83b90f890b2e137827310ad08b632f822d0b821b3c34086c70cde0b2c16e88371d0629f216ec65f0b821b3434c8277107e211c78080108597143453f422d8cbe170436386c50c6608b4165826f16862ca416dc4890e190b2e59a8a73182908b654082771085066e0cd82cb11e2239c477822d0fe50b2e165826f08c60fdc48142cb84de24120cdc93b11e624cc4a38f5f0772066a161c2bd05c6034c36042c18582295c2d38a6e858316a42d58c0c857f09bc47d42bd8006099a08dcc2d1176046c5a8429f93a61eda12bc00f018d06ce5158b5503662cca0f9cae9142a2b2c0d9c2f513ed067e13b880283331bdc5f08bd71cea06ca035c51d0a82067c2c88e8d0a2607cc3538387053e119c00e806b033100262a0800909ee095a004c51d033e16440048e8d07be08520d2cb3f16a224444cd8a2b16aa2ccc54583b9029e0692034c3b100d2079c74740e1817602f407042b384de2b0201cc535091a00e2158c96502ca2782095c94d14c230c409588b2855b32841d042a985522c92103c54f1f9e0114757818f040d0aae5158b33167e2d642d583b90e4d086610c80c901f90aa613b8894851f00cc10a41d783fa163a019c521088a166c2ca8599040a00cc0eb80530662241a0bdc17b151609cc43142898a56166424082e109810a1e3448709191a2aea042c0850ad907662a081d90bd909fe5748acb15622b9462d8ac0834b07f40d2427987620192138cb5104de2b9212cc8bf1146225419988ba84ab146428985571f65092e1e384a280171134312859b0b2a002a117c4ab1ede1224620421f8b223a3210cc4790de1081e22b829083a30a4412c417b84ee09bc426400b81923bfa004c00b0b220744004817b0a2a) (ReplayFast.packedGroup 6 0x24294802502d200cc01380370e5a03fc04f811718920a440e780de806f00dc5aa8b3f151628ac58a8b51164a12241db85a903fa409a01bc26f01a62ac45608ad515ca2bb42db80f480670034004800102d2014c7df818f042a052c0198037167e2c545a886c9164900de1378ab115822b543648ae480670004004800d031e08540a58fbf011a014c0b480330b1a00dc02a8cbf161e32fc7a38b1e80ab16345a58a2302ca1704366862102fa01f40bf403782c62422019c001001200340c78215029615047df808d00a605a40128529006609bc12385a50b821b1c36686890c4200dc65f8f5915760b44555403795be2b5c76e81df0faa244a019c26f11ba23d42d2817a8013000401b8053000200347df8173006616140044053801a14940298ddb02b21654101818f044e186c0e181eb0ae20772029c00d0a4a00047df8731006600de01380c6806702b4035400d800200cc2da8037001a1114821806700aa0a040878101000e006c10280950c56167424c8ccd0c95003600080330b6a00dc029800d00ce02cc050808d016e2d6c59f8b1516a22d245928b59072e0c84168834b0cb240ba05bc0c303ce09bc0918ab115ba2b045728397138a40ba046c4990a460232059c067001a000401985b5006e014c20090110886066c11b82c5018602cc5458a2b16a207f415540b384de048c5588add15aa3c0c56540a392ae24ac4a6894312723c0c4aa4053887e049c30580fd0192081410a8fd30f7d00de006803702b6031a01bc001006616d40298491001a00dc0518b3f162a2d2459280c70a5a2c0c0468e0b16b1028e0068001006616d4248803700a6019c296808d056609bc091813715b902362da854f034e3afc78384e680cf0034063405388ee0d4c23f820d07ad00de21f87310f3a086400382050dd900ce0068001006e1114019806716aa2cfc5458a2b16a212240fe85a900a62c941db86b71ff219d41628301018d019e033808d15de29d44ab8c2718862fec61f8a730b520edc24481d6811b111482180c7021e001c00d862b02960afc138808d04de2ba2046c1e71c4a1a4413786231dba2852033c281018d00de0068001006600dc5aa8b3f151628ac58a8b51091216a40fe8053164a0edc813405396a228ac54581fd16aa16a42448b3f0eee10042218b33034a0ee411b82c51ff100de019800d000200dc03382bf0186079c159826f15622ba456e8ae505a2014a033c0c72022110c11b82c501860afc0f3826f15622ba456e8ae500a70e5c4e28c8c806f0034000843f024e377408180fd018e01447e9862b042a006c2ca80d880670034063852d1bb605642cc84be801b0004007800d088a410c0198215006e069c26f84fb09320a1408e4033888a410c102810f006500de000800d088a410c01b8e31021e001c00d80bb0a1500de000800f001a00dc27984452086148414780330f7e084448380531d4a06247ff835906ba02f41368010806f000400684452086003c290814102b6124c147803302960954142831d0cbe170436386cd0cde188401b8d4d00ce1ff40f1817d077605943314067968e2cc459e8e1e806f1f0c05b85f70cbe1704363866f0aea09d41588edf0a0500360078001001a16d424c854f034e139c7838d630a7a3afc0ea82910b9e03da006c141000202cc03380370b1a170436386c50c6605240b1818b08262c7c53d8a1b1632003465f848902ca07f416482d3029a344c112808d0772028a0c5ca19161e2c245828a7903fa0b2a0b1c8ff082624020a4c6cf0d021b342f78163169d00de1378037048e16942e086c7029205ec0f383a70fce1c24008417b91da3d1c475414984de082c554406788024044221865f02921704363868900ce08dc162817b16a600345a7417b8d9e1a0436685ef02f6003458781c9168505ee36786810d9a17bc0b1cb0d03922d02033c3c1077606c4006814b058a019a0a4c4010cbe110c8088149046e09bc16285c10d8e1a2438a816303ce0e9c29f8ad9191a2b5a0b1c8f5001a23da059c00f05d2050405b80b30bee171c36686cf0bde1a040e44149816e02cc29885f68283003c0008731081232b428f85230f2e0f0420980b281bf151c5dd409982d21e8a009c9dd0451000600080130542037c04c413795622b547058a9e81bf004c00085b703b227bc06f81d50e2d03b628e875481bf004c00085b703b227bc2a081cf03aa3a6c31d40138006004a049c2ed042900de5578ae308262afa009c17b002600042db800f0932153c0d384e70ace3a6c3cc8037012607540fb80df07d63cd206fc15905ae0d7421b40938606153c3ad84990b6e06a41fa8c850c22057414440378606153c76a401382f6003c133800105d210040e58ee70d8e1b0430b87090399000600082bd00261cb407f854709ca045c01b8003052100de29481eb03aa195c0e283690b01004e009800302f5004e00082bd0026064c06f8f41012600dc34f85c10d8e1b140b18273031500de00082bd0026064c06f8f4103ca024c01b824704e6094a01bc00f0b4a170436686cf0bde1a04076813704e6050401b8413076a21ea01bc87911161bfc01b86aa826f170436786810d9a17bc0f7813715421f9c55b8249207e046473341378b821b1436384130f062ab2076c6cf0d021b342f780ed04e604da076c6cf0d021b1c32e8ab915ae))) (q (q (ReplayFast.packedGroup 6 0x47a6800d0056003c004803b1e82002c0a58433089a00041008d5102a6055c677806307961eb415284f3081200e40de8fd30f76038412c8010807700ac01b403992aa24ac4a78931127215e4119402b801a002400082010056371429180d1196e055c01c402b80121b8402f802b0a3a002c00087bb001a012c00680ab0012003414f800a8057017c00680090002002c3d587bb015616d401540398002080467789b70312099428c81210baa109a006c00d001e002c0ac805e801b0004005815d02aa002467781670a3e1eac207400b996e0002004c0090002080410a800d00161bcc207400d8002002c004800d1f8a0272006c00b000208040048215001a103a009c4990a9e137c2688c56801b3d34221800d1912004c02d8102802703cc3b4400d888602ec24d400b8012002c00680011df20444656800f137d00360008009087e080410a800d1fa610fc0938102801b00041008009042a049c7a2860a8017002440e8001001a0024100821502b233bc0298e6b0016103a006c001083a0022005c443055a130a004c0090026002c0008cb70f76052c004820100721cdc2978cd9001e3bbc0068f25008209ac060873701b609dc45d88b311461bd4455400d8a5e3bbc39b8cb719b2052c7a6820119de060c0dc81b500760034020c86316662cfc592823d1691003639b86d10df20104394846707020e1c1b982a901b609dc162800c808314cc06d8277007b018445d403b8a5e110411b831b09f6138402b80e101b614cc45d88c507c6218a01cc5b5000232dc3dd8039004e04ec01d8521005712642a780d68017002400580139aa6190c207400d99c222ea005c009001614bc777840f00123c94005c001196e052c005800d00bd002e0048135081e000465b87bb02963d340048db308820a6401384f300220c2c09d8ea507be00ec16f802b195a14841bd808b0a7602ec22c831d02c202940068013025500260008009009a1cdc00785b5040233bc65b8ddb0296054c0ab80510a5203fc396854709761be4005801108ce015c036838b07021c7c02085b9028a33540ef811b090e12a43488623007a0602028c001001201340288069081e16d41008cef08aa1be4134807080d332dc0ab81530402376c7a68cef05e2102400d8069017a00441d8820f04b501a61008ddb0b6a1c7a028c00100a20132033cb5104ee22ea030c24f200101461008ddb09f5013600485b5000232dc026836301fe1cb42a384bb004e1414793404d80021eec01c8027027600ec025c4fb09bd00ee100803b1aa900e600087bb0b6a080424881550b3a00e408e84de807335540a18ee8801714a42eb85d908f90026000800b040233bc7a68cb71bb61b9c00485290072003c028804b00c202f4008810504b6326402b8e81009a1a4c0da816d070203343908c251822112c61a404d8a5215fc0708533117620d445f804d1185018665b82011bb600e41008cef1e461c7c03086931a6612d2030c5290afe160c2ea823b18a9012e025800080a3000400580090072003c29482011bb632dc204805100220b9408280851d7a01847608f7103f5018605482f518422f4c62040518002002c025c2011bb613da01cc195043e0e7a004c039000208040058ddb0096003c0288009002209dc12c405192aa03a44ab853512a100e600082010016376c65b814b0812012c00780510022015c0048039059a09dc442405d80d20fc43ac4057833e2442028c00f0146002401c822f0d0e036c13b8677118a20d44e188be809732dc29c82011bb60654291829b051a07dc32b403b82860582005c00b00bd004e4518d871155002e3428001196e052c005800f0cbe37cc01d84470026077c2e086cd0c42015a01dc001001e002c2a0804b0a3a1a1465b840900760664130805100ba34142c0405d8cbe003c02e86e702963dc40fa841909ee12e42e086cf0d020184427885910ae2154428844b1a69018605284b30eda05e414e40518016003c28e80010812150432f8685196e052c2e086cd0c4209d4028858103be015e0be825d02ca19f2028c39104ee20544098f311021012e74d80268027150428e86f70b020e9423a804b03821a9a005c013001600de007805e8013003c5aa800916b5004e0008cb70026017a013c20104d634e40b040138296003632f813e80170034005851f0571003627c851f09261df425e400b89f2147c70c82b50002147c70c84f9092612f416282010b3a167c02f8cb700ba052c00582970b821b1c32e83d300c1002e00581f90d2e1704366862103ce3504039818080171f842e086c70cba09d44688f2b119d00265ac8a2b01ce2c545ac8321167d000600580091e82002c0048001001a04941248dd50be6004a006c25700161b84004400b8002002401380570002009c0068037081e000401380090872049c005860b1fa6085201bc001001210e4013800d09ca19ac20483bd05c608dc27d8f231caa014400f84c5006e003c2c984fb00220ec40b7805503e609bc0d94055838e0374765405180a205aa006c00d081e000400481270016182c7a2821480a7080c402400d80021e8c0068768806f148c3d94009800200247a781251baa009c10189dd1c6220740af4033850a0852006c05b1fde0032013cf4f024a09246ea8205054e0a8c2fe802f037500360178544801300040068fbf00a6) (ReplayFast.packedGroup 6 0x394c1b583af0a6e15ec01f403180b639740128031060e0aec186802900ae37f4730848306ee0ebc0a880608063019c653802506fe01c2014c067194e01c4012802906ce00c402c402580ae37f405880671b6a39640128e5b1afa01bc02a806b0339015603780551afa329c010805d1b6a021c0128e5b1cb20abc02b8dfd035a398418c80631cbe09147ec8607025e193c19284fd07fe01f40398e531a6e06dc6ce406380ae37f40318dd91e2101be02a8ca71b6a39641f08e5f00de01c603f8e5c80df01c403a40559afa329c010805d1b6a021c0128e5b1cb20abc02b8dfd1cae1b7c042806f1cbe0f7403f8e5d1e2e104419186510c82015203ac05700c637f202ecd7d1b6a021c72c80571bfa0d0c02d8e5d00ba395c03386df010a018c72f406f9d0e01ae32284d71401019e02b806a80bb0174014c0291a6d018e23d89b480bb016c72e834300ae37f47f280f90906017202dc05700ce37f202cc37f00b63f5c398805880b70dac1ab805a80c313b4207405780ea01ec14a8d36804b018c6fe806f004a0d8402b402580c637f40308063004a37f2031c0631a6e02241be8359037d02260338e5c80c701cc0314085848a0f8430786491d0d020e2bd807d1ca501c61b380731a6d01ae05c8dfc80d335f41ee83f3140236d2014c073194e02e4034402586fa01ec65383ab075201ac69b802900b60094300406f80ea34da035c48300d301d46fe406780fe018e05c8ca680c3020c72e403f994e00fc039895f02ee3ddc69b405f89de1f7a02ec3b11faa398202bc35f0ba1015616a84a50021014e2d68ca91fda1772027c0010b5a148c71c8fcd0a9e32942ee87d108a100ee2d685db0bba09347e087df09ea126402782090076009c6858f4d028e3ce2028c0510001007e2d7801e80a301447aa8a9c80a3000c263404f8a463f3c0e98420809b189c308404b8fd60002023c54d0ab613d2017c02f1fa6057a022c4d31f75010e084810b0f7901060e781f6807b06f40fc403989aa00e201dcd631e36082201ccf491a1232a2003c00704bd00de13a88ca806b05c40ed8f488067351c62983131a9500ae6f88fbb0bb5009e1c78fa4803f13ac2e6401b872600d200bc14f00dd004e0ff80131c51005616782f50b4e3cac79f866108921a642ed8533202d004e3588238801f051c113400d88160002005c40d0001002600b8042800b16fc000c71d000233bc10080090b6e0014108821500160994146800d0a72054c28083c5015e16dc05a8012801b00046778201001200141088405013a00cc094800b042a100405d80b5017a0044666800d0b2e0fa41f58e8d008a13cc12d84e907610036094826b01961e9c2db859d0312277424d85cf008e08c419c83fb0e02145a005c009000a0004100821113d6085420085b719de04ec00585391bb606540dc8501001e11ac3a582b70dfa02f404284f70845002e0028001001208041088405042a33bc005809d00663a942db83e9017603ec13085de8017080410885b70b3a1de435e809d09263a9405d80fb04c21772002c009000200140058539196e054c22d83c30b6e08046778f4d0e86007c05780b507f5002e0048001040233bc00582651a720a3432a8001040200242db8005001634e41358ee9002a035400d800704ca0a343a98ddb011e068c1ee8251001a003c27d801108020bac03382a9059e399473b8dc31b3604cc0c386290c122802006c0010016080413580051a72035400d80091dd20994146808f19de1cdc29185b7001a004e0c283fa801b0e143ae851680170004002818d032a002c00485b7040233bc65b8ddb02ae06e4006868f189213946288013056e100417540138802111c1d18372801b0014000819513d6003c65b81b50372055c0a582011bb63d340c881d303060024677800d08d608fc00f8597014e025c27d826100260fb4270853300ae038401e88c28027165c2db81310bc500360008201000a376c0ca89eb001e32dc0da81b902ae052c7a6819103a60024677824b003e015c7548487017a13cc6398c5d001a038445d400d89521a44078862310c622fc41a8c371db9001600089eb006e0004100800504ca0a34135800b001216dc6778129001a0f0c0688d110ea616740098189092608740498cb70bf63a442798d1100220ec412d875d018900361008cef0066009a002c001001200142db84bb001a316465b400d800200240028cef0b6e074c10085410a3a0bcc2ed803309ee126400983f518ad001600089eb006e003401585d903a60024000820119de00cc00284990acd00ce2498032800b000465b814b032e00ac006826113d600242db8f4d040233bc1f483ef017602f41f6859d012e124c2fa80111d4a0294002804e80570034000802b1e4e32da015c1d3001200041008cef032e00ac24c854f01d618e42b3402b800233bc100800913d632dc0a5802b0b2e00cc02f8005800a171a015c001001216dc100800d0342176a006c0010d4a00242db826301120022005c405001300044f58001040233bc004800b042a033c21c86b304d604f467f863d07961f94283851109d2086a005c00b0072103a005c03b1e4a00047a6803b001210d42728039000233bc005815702a60f2c3dd802b001e00341008237002213ec1d88f230be217d41ce81ed017602f402a8d570366175c34a805c8073)) (q (ReplayFast.packedGroup 5 0x3947858f4d00ca134c0294017800209343ef801309a601247b8804a80270014000824d0006001c7a48ca900823c3c2b085ca800b1c74002400d849a02c40098242800b001c0028001049a000c00c800d002e007c012896d005227e2012c007000209342d684070006001400681f9002e007c015801900a200d45148025006500d61268005005209340018f55003e2d4c1378ae680670784742402594da0bd452a4017801a00040038051000a000c203840b002e006c0198025139d00ce13a89d8804b0ed413a89f519c627f200dc007000209343ef84f5080e153c01d401796462cc44cc8017169d0036000824d000e014400187df080e102c0068b4716462cc41da801b09ea2d3c0278ce316ad006e126815b003e2c4c00d8b52801b0004126870b00023d5400680248063084405f820502290096003800310950036000824d080e16b47a98ef90b3616641028015001a02fc08a8030801b0054000824d0b5a102c17280070fbe0ec47a985991eaa085c27a80030032014400284070232047c6808449004e119c3d9803d004a0026004800c804b11bc137867b15c61c2455f401580023d4c1028f55000602e47d88014804300dc02881e31d59006600087df00721eec7904015800216b408180fb021a10e4215400f8b5a0062003c001049a18140008407000d003601087ee800f001c04c8fbf00021f7c27782e51672020402f4007801a00042d687df09de003c01280070006185a007c05d0722000402a806500022ce42d6800e800f000459c85ad000e003e203802a800f0f3c00087df09de2ce42d6800300be009400a8061001e00d40ba800b000d003e02e8391000216b400187df09de009400a806101da0b940718ee509ca003c09c401583fe3b94121400780020f3c00187df09de017c172852700ba0e4459c80550b02152c023871d079e00fc0008007002a00cc82981150f7900ce00080bf008633ec21881ab00ee00ca030c5711e92073c0294015800216b447088e3002a237a02fc00100ba0e44032805480bb00043ef80230ade3d242038ca9022e08ac20b8e9c804300840bc8cc8804b080479080ef056e009202dc04302590016001890f000a255c1268f4d04de23e202cc44501fa0bf46f184071c89007600e809a806f0044000824d006e000c47e8f2104de23a201bc003006e23f202bc52b05b2084a02ac05f002100de0ac8036807f101c00040318bbe02442ce402982ca0082012c1f1199900860338ca7004a015c6fe80291cae008418a8e611cba0dfc2418083075d00860188d7d00ce329c010802500ae37f403484d70bf201fc0398e5d00fa34dc1bf848306ee) (ReplayFast.packedGroup 4 0x5804b1ee21c74000824d0006001408c8030800700043de80050232093400185ad1e9a044c05f400580020934205800d0e3a3d5400a800f0022001402c803105ca0072002c007000209343ef801109ea003438e801b001e3d4c10185990006006400a8f55042e001420385ad0816047c6808f0f004e3c543d984390cd600f401782410fae315c1d086d5020e008c1cc8009038d00460078001001a093438e8015042e101c3ef80070b5a007c40e84b9005609e2007c00d0002093410b80030fbe001c008881d02b212dc1d881f9004217440118e0901f201e469e400d80020934001801300221f7c00684b91e420732006c001049a004c008801f000e000c20385ad0e0a07e40108e09008601b467a8f0b001a3d34025800f02ba005a00ec001049a000c20387df000e16b46548d01008a11640a240178002093420387df0006014c02280070b5a007c258804d003a0742009c001049a000c009802500b6005a012c7df05f63f6c654401780260004003824d002e00b43e94017876200b41b38c9300e634aa009c001049a000c20387df000e16b400b84f50056009470a80491c2e0c3c70d801307623dc481c8056804b02e40728064802f000412680030fbe001c38e80170172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27779 : (runProg 6 (evenMask 217) (s27779,get4 s27779 0) p27779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h52 h54 h64 h74 h76 h84 h90 h94 h100 h108 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27779 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4917 u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5310,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5798,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3415,Z7417,Z3415,Z3415⟩⟩,⟨⟨(R u8 (R u7 Z342 7) 8),Z5007,(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨(R u127 Z1583 127),Z5514,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2495,Z6757,Z2495,Z2495⟩,⟨Z3762,(R Z7688 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5117 u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1803,(R Z5595 u100 100),Z1803,Z1803⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6887 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4166 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5231,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R Z5674 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2928 u128 128),(R Z7102 u74 74),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4952,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1363 u28 28),Z5436,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,Z5830,Z2332,Z2332⟩,⟨Z3512,Z7455,Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5026,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5532,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2551 121),(R Z6796 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3806,(R Z7747 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z788,(R Z5138 u84 84),Z788,Z788⟩,⟨Z1879,Z5613,Z1879,Z1879⟩,⟨(R u126 Z2806 126),Z6924,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4216⟩,⟨⟨Z1075,(R Z5249 u100 100),Z1075,Z1075⟩,⟨Z2058,(R Z5695 u100 100),Z2058,Z2058⟩,⟨(R u57 Z3020 57),(R (R Z7156 u52 52) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4528⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4971,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5458,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u126 Z2391 126),Z5864,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3635,(R Z7523 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z599,Z5051,Z599,Z599⟩,⟨(R u65 Z1704 65),Z5549,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2611 u122 122),Z6833,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3841,(R Z7806 u52 52),Z3841,Z3841⟩⟩,⟨⟨(R u65 Z849 65),(R Z5168 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1923,Z5632,Z1923,Z1923⟩,⟨(R u127 Z2853 127),(R Z6990 u52 52),(R u127 Z2853 127),(R u127 Z2853 127)⟩,Z4354⟩,⟨⟨Z1121,Z5266,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z5729,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7267,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4608⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4988,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1487,Z5492,Z1487,Z1487⟩,⟨(R u127 Z2443 127),(R Z6732 u74 74),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3712,(R (R Z7595 u28 28) u52 52),Z3712,Z3712⟩⟩,⟨⟨Z654,(R Z5096 u84 84),Z654,Z654⟩,⟨Z1757,Z5573,Z1757,Z1757⟩,⟨Z2662,Z6862,Z2662,Z2662⟩,(R Z4074 u100 100)⟩,⟨⟨Z917,Z5212,Z917,Z917⟩,⟨Z1960,(R Z5655 u100 100),Z1960,Z1960⟩,⟨Z2888,(R Z7055 u74 74),Z2888,Z2888⟩,(R Z4424 u100 100)⟩,⟨⟨Z1193,Z5287,Z1193,Z1193⟩,⟨Z2207,Z5766,Z2207,Z2207⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7357 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,Z4698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4924,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1279 121),Z5421,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5805,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3425,(R Z7434 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),Z5013,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u127 Z1589 127),Z5518,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2509 57),Z6764,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,(R Z7692 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z739 71),(R Z5121 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1814 u100 100),Z5600,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2749,(R (R Z6891 u28 28) u74 74),Z2749,Z2749⟩,(R Z4176 u84 84)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5236,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u71 Z2019 71),(R Z5680 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z7123 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4956,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1373,Z5440,Z1373,Z1373⟩,⟨(R Z2342 u125 125),Z5839,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3521,(R Z7466 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z529 76),Z5032,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1659,Z5536,Z1659,Z1659⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6810,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R Z7753 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z800,(R Z5145 u84 84),Z800,Z800⟩,⟨Z1899,Z5618,Z1899,Z1899⟩,⟨(R u126 Z2813 126),Z6935,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4228⟩,⟨⟨(R u30 Z1081 30),(R Z5253 u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z5700 u100 100),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u57 Z3033 57),Z7182,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4544⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4975,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5468,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2401,Z6714,Z2401,Z2401⟩,⟨Z3651,(R (R Z7529 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨Z629,(R Z5060 u84 84),Z629,Z629⟩,⟨Z1718,Z5556,Z1718,Z1718⟩,⟨(R Z2634 u52 52),(R Z6840 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3860,(R Z7821 u52 52),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z856 65),(R Z5174 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z5636,Z1937,Z1937⟩,⟨Z2857,(R Z6995 u28 28),Z2857,Z2857⟩,Z4362⟩,⟨⟨(R Z1128 u94 94),Z5271,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z5736,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3105 108),(R Z7285 u52 52),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4624⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z4993 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5497,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2454,(R Z6740 u74 74),Z2454,Z2454⟩,⟨Z3719,(R Z7625 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z5103 u84 84) u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1761 u100 100),Z5579,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2693,Z6869,Z2693,Z2693⟩,Z4088⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5216,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1965,(R Z5660 u100 100),Z1965,Z1965⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7062 u74 74),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4438⟩,⟨⟨Z1210,Z5292,Z1210,Z1210⟩,⟨(R u108 Z2216 108),Z5772,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3323,Z7371,Z3323,Z3323⟩,Z4710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4928,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5425,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2295,Z5812,Z2295,Z2295⟩,⟨Z3441,(R Z7442 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),Z5017,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1600,(R Z5523 u100 100),Z1600,Z1600⟩,⟨(R u121 Z2535 121),Z6782,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3783,(R Z7735 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u71 Z746 71),(R Z5125 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,Z5604,Z1822,Z1822⟩,⟨Z2764,(R Z6895 u74 74),Z2764,Z2764⟩,(R Z4184 u84 84)⟩,⟨⟨Z1054,Z5240,Z1054,Z1054⟩,⟨Z2030,(R Z5684 u100 100),Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R (R Z7131 u28 28) u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4960,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,(R Z5445 u100 100),Z1386,Z1386⟩,⟨(R Z2347 u125 125),Z5845,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3528,Z7474,Z3528,Z3528⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5038,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,Z6815,Z2590,Z2590⟩,⟨Z3829,(R (R Z7761 u28 28) u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z814 1),(R Z5155 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,Z5622,Z1905,Z1905⟩,⟨Z2821,Z6940,Z2821,Z2821⟩,Z4246⟩,⟨⟨(R u30 Z1090 30),Z5258,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2082 u72 72) u100 100),Z5710,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z3047 121),(R Z7200 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4568⟩⟩,⟨⟨⟨Z290,Z4980,Z290,Z290⟩,⟨Z1447,Z5476,Z1447,Z1447⟩,⟨(R u127 Z2433 127),Z6720,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3665,(R Z7568 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z644,(R Z5064 u84 84),Z644,Z644⟩,⟨Z1729,Z5562,Z1729,Z1729⟩,⟨Z2642,(R Z6845 u28 28),Z2642,Z2642⟩,⟨Z3864,Z7834,Z3864,Z3864⟩⟩,⟨⟨Z887,(R Z5185 u84 84),Z887,Z887⟩,⟨(R (R Z1950 u46 46) u54 54),Z5641,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2863,Z7003,Z2863,Z2863⟩,(R Z4376 u100 100)⟩,⟨⟨(R u71 Z1165 71),Z5275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z5741,Z2145,Z2145⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7300,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4654⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z4997 u100 100),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5503,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6745 u74 74),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3737,(R Z7649 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u30 Z669 30),(R Z5107 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1765,(R Z5587 u100 100),Z1765,Z1765⟩,⟨(R Z2713 u100 100),Z6875,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z4116⟩,⟨⟨(R Z968 u84 84),(R Z5223 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,(R Z5665 u100 100),Z1971,Z1971⟩,⟨Z2911,(R Z7075 u74 74),Z2911,Z2911⟩,Z4454⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z5298,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u108 Z2223 108),Z5777,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3337,Z7383,Z3337,Z3337⟩,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4932,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,Z5432,Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z5821,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3498,(R Z7447 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z458,Z5022,Z458,Z458⟩,⟨Z1637,(R Z5527 u100 100),Z1637,Z1637⟩,⟨(R u121 Z2544 121),Z6787,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3789,(R Z7741 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z758,(R (R Z5133 u84 84) u100 100),Z758,Z758⟩,⟨(R (R Z1843 u44 44) u52 52),Z5609,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2770 u125 125),(R Z6900 u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4208 u100 100)⟩,⟨⟨Z1070,Z5244,Z1070,Z1070⟩,⟨Z2047,(R Z5689 u100 100),Z2047,Z2047⟩,⟨(R u121 Z2962 121),(R Z7147 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4514⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4967 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1391,(R Z5450 u100 100),Z1391,Z1391⟩,⟨(R u126 Z2384 126),Z5855,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3611,(R Z7499 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5044,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u65 Z1698 65),Z5545,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,(R Z6827 u52 52),Z2602,Z2602⟩,⟨Z3835,(R Z7785 u52 52),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z840 65),(R Z5163 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,Z5627,Z1919,Z1919⟩,⟨(R (R (R Z2849 u23 23) u39 39) u63 63),(R Z6969 u52 52),(R (R (R Z2849 u23 23) u39 39) u63 63),(R (R (R Z2849 u23 23) u39 39) u63 63)⟩,Z4334⟩,⟨⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z5721,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7238 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4590⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4984,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1459,Z5482,Z1459,Z1459⟩,⟨Z2438,Z6725,Z2438,Z2438⟩,⟨Z3677,(R Z7590 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z650,(R Z5069 u84 84),Z650,Z650⟩,⟨Z1744,Z5567,Z1744,Z1744⟩,⟨Z2649,Z6850,Z2649,Z2649⟩,Z3881⟩,⟨⟨(R u90 Z908 90),Z5208,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1954,Z5648,Z1954,Z1954⟩,⟨(R u127 Z2868 127),(R Z7025 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4404⟩,⟨⟨(R u71 Z1172 71),Z5282,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2173 108),Z5757,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3257 127),(R Z7333 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4674⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z5002,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5510,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u108 Z2487 108),Z6751,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3758,(R Z7671 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z693,(R Z5112 u84 84),Z693,Z693⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5591 u100 100),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6883 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4146 u84 84)⟩,⟨⟨Z976,Z5227,Z976,Z976⟩,⟨Z1975,(R Z5669 u100 100),Z1975,Z1975⟩,⟨Z2920,(R Z7089 u74 74),Z2920,Z2920⟩,(R Z4470 u100 100)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),Z5304,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2232,Z5784,Z2232,Z2232⟩,⟨Z3355,Z7405,Z3355,Z3355⟩,(R Z4911 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4919 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5418,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2274 108),Z5799,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3418,Z7418,Z3418,Z3418⟩⟩,⟨⟨(R u8 (R u7 Z343 7) 8),Z5008,(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1585,Z5515,Z1585,Z1585⟩,⟨(R u108 Z2498 108),Z6758,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3763,(R Z7689 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z5118 u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1805,(R Z5596 u100 100),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6888 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4168 u84 84)⟩,⟨⟨Z1023,Z5232,Z1023,Z1023⟩,⟨(R u71 Z2013 71),(R Z5676 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2930 u128 128),(R (R Z7105 u52 52) u74 74),(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4480 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4953,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1364 u28 28),Z5437,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z5832,Z2334,Z2334⟩,⟨Z3515,Z7461,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5027,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5533,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2556,Z6800,Z2556,Z2556⟩,⟨Z3808,(R Z7748 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R u76 Z790 76),(R Z5141 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5614,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u126 Z2807 126),Z6925,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4220⟩,⟨⟨Z1076,(R Z5250 u100 100),Z1076,Z1076⟩,⟨Z2059,(R Z5696 u100 100),Z2059,Z2059⟩,⟨(R u57 Z3021 57),(R Z7164 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4530⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4972,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 Z1424 90),Z5460,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 Z2393 126),Z5866,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3644,(R Z7524 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z609,Z5052,Z609,Z609⟩,⟨Z1706,Z5551,Z1706,Z1706⟩,⟨(R Z2612 u122 122),Z6834,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3854,(R Z7810 u52 52),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z851 65),(R Z5170 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨Z2854,(R Z6992 u28 28),Z2854,Z2854⟩,Z4356⟩,⟨⟨(R Z1124 u94 94),Z5268,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z5730,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7270 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4610⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4989,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1490,Z5494,Z1490,Z1490⟩,⟨(R u127 Z2444 127),(R Z6733 u74 74),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3713,(R Z7596 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u30 Z655 30),(R Z5097 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1758,Z5574,Z1758,Z1758⟩,⟨Z2663,Z6863,Z2663,Z2663⟩,(R Z4076 u100 100)⟩,⟨⟨Z919,Z5213,Z919,Z919⟩,⟨Z1961,(R Z5657 u100 100),Z1961,Z1961⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7058 u28 28) u74 74),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4426⟩,⟨⟨Z1195,Z5288,Z1195,Z1195⟩,⟨Z2209,Z5768,Z2209,Z2209⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7359 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4925 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1280 121),Z5422,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5808,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3427,Z7436,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),Z5014,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1592 127),Z5519,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2512 57),Z6766,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,(R Z7694 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z740 71),(R Z5122 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1815 u100 100),Z5601,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,(R Z6892 u74 74),Z2755,Z2755⟩,(R Z4178 u84 84)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5237,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u71 Z2021 71),(R Z5681 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R (R Z7126 u52 52) u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4957,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1375,Z5441,Z1375,Z1375⟩,⟨(R Z2344 u125 125),Z5840,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,Z7468,Z3522,Z3522⟩⟩,⟨⟨Z545,Z5034,Z545,Z545⟩,⟨(R u1 Z1663 1),Z5537,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6811,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3825,(R Z7754 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u76 Z803 76),(R Z5146 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1900,Z5619,Z1900,Z1900⟩,⟨(R u126 Z2815 126),(R Z6936 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4238⟩,⟨⟨Z1082,(R Z5254 u100 100),Z1082,Z1082⟩,⟨(R (R Z2079 u72 72) u100 100),(R Z5702 u100 100),(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨(R u57 Z3034 57),Z7194,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4556⟩⟩,⟨⟨⟨Z247,Z4976,Z247,Z247⟩,⟨(R u90 Z1433 90),Z5469,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2402,Z6715,Z2402,Z2402⟩,⟨Z3653,Z7533,Z3653,Z3653⟩⟩,⟨⟨Z631,(R (R Z5061 u84 84) u100 100),Z631,Z631⟩,⟨Z1723,Z5557,Z1723,Z1723⟩,⟨(R Z2635 u52 52),(R Z6841 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3861,(R Z7825 u52 52),Z3861,Z3861⟩⟩,⟨⟨Z864,(R Z5175 u84 84),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),Z5638,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u127 Z2859 127),(R Z6996 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4364⟩,⟨⟨(R u71 Z1158 71),Z5272,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z5738,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3117 108),Z7294,(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4628⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4994 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5499,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,(R Z6741 u74 74),Z2463,Z2463⟩,⟨Z3722,(R Z7633 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z663,(R Z5104 u84 84),Z663,Z663⟩,⟨(R Z1762 u100 100),Z5581,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2694,Z6871,Z2694,Z2694⟩,Z4098⟩,⟨⟨(R Z964 u84 84),Z5218,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1966,(R Z5661 u100 100),Z1966,Z1966⟩,⟨Z2905,(R Z7069 u74 74),Z2905,Z2905⟩,Z4440⟩,⟨⟨Z1212,Z5294,Z1212,Z1212⟩,⟨(R u108 Z2217 108),Z5774,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3325,Z7372,Z3325,Z3325⟩,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4929,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),Z5427,(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2310,Z5817,Z2310,Z2310⟩,⟨Z3445,(R Z7444 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),Z5018,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,(R Z5524 u100 100),Z1606,Z1606⟩,⟨(R u121 Z2538 121),(R Z6783 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3784,(R Z7736 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5127 u84 84) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,Z5605,Z1825,Z1825⟩,⟨(R Z2766 u125 125),(R Z6896 u74 74),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4196⟩,⟨⟨Z1056,Z5241,Z1056,Z1056⟩,⟨Z2041,(R Z5685 u100 100),Z2041,Z2041⟩,⟨(R u121 Z2956 121),(R (R Z7132 u28 28) u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4962,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,(R Z5446 u100 100),Z1388,Z1388⟩,⟨(R u126 Z2377 126),Z5847,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,(R Z7477 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z580 76),Z5040,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1692 65),Z5542,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,(R Z6816 u52 52),Z2596,Z2596⟩,⟨Z3830,(R (R Z7768 u28 28) u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u1 Z823 1),(R Z5158 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1909,Z5623,Z1909,Z1909⟩,⟨Z2825,Z6941,Z2825,Z2825⟩,Z4248⟩,⟨⟨(R Z1099 u54 54),Z5259,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7209,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4570⟩⟩,⟨⟨⟨Z291,Z4981,Z291,Z291⟩,⟨(R u30 Z1450 30),Z5477,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2434,(R Z6721 u28 28),Z2434,Z2434⟩,⟨Z3668,(R Z7578 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z646,(R Z5065 u84 84),Z646,Z646⟩,⟨Z1731,Z5563,Z1731,Z1731⟩,⟨Z2645,(R (R Z6846 u28 28) u52 52),Z2645,Z2645⟩,⟨Z3866,(R Z7835 u52 52),Z3866,Z3866⟩⟩,⟨⟨(R u90 Z895 90),(R Z5187 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1951,Z5644,Z1951,Z1951⟩,⟨Z2864,Z7011,Z2864,Z2864⟩,Z4380⟩,⟨⟨(R u71 Z1167 71),Z5277,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5745,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3254 127),Z7301,(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4658⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z4998 u100 100),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5504,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u108 Z2481 108),(R (R Z6746 u52 52) u74 74),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3738,(R (R Z7650 u28 28) u52 52),Z3738,Z3738⟩⟩,⟨⟨Z680,(R Z5108 u84 84),Z680,Z680⟩,⟨Z1768,(R Z5588 u100 100),Z1768,Z1768⟩,⟨(R Z2714 u84 84),(R Z6876 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,(R Z4136 u84 84)⟩,⟨⟨Z969,Z5224,Z969,Z969⟩,⟨Z1972,(R Z5666 u100 100),Z1972,Z1972⟩,⟨Z2914,(R Z7076 u74 74),Z2914,Z2914⟩,Z4456⟩,⟨⟨(R (R Z1231 u72 72) u84 84),Z5299,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u108 Z2224 108),Z5779,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3339,(R Z7386 u52 52),Z3339,Z3339⟩,(R Z4907 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4933,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1355,Z5433,Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),Z5823,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,(R Z7448 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5023,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1640,(R Z5528 u100 100),Z1640,Z1640⟩,⟨(R u121 Z2547 121),Z6788,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3801,(R Z7742 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z774,(R (R Z5134 u84 84) u100 100),Z774,Z774⟩,⟨(R (R Z1844 u44 44) u52 52),Z5610,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2771 u125 125),Z6911,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4210⟩,⟨⟨Z1072,Z5245,Z1072,Z1072⟩,⟨(R u8 Z2048 8),(R Z5691 u100 100),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u121 Z2963 121),(R (R Z7150 u52 52) u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4520⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1392,(R Z5452 u100 100),Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z5857,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,Z7506,Z3613,Z3613⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5045,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u65 Z1700 65),Z5546,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,(R Z6829 u28 28),Z2605,Z2605⟩,⟨Z3837,(R Z7789 u52 52),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z843 65),(R Z5165 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1920,Z5628,Z1920,Z1920⟩,⟨(R (R (R Z2850 u23 23) u39 39) u63 63),Z6976,(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R (R Z2850 u23 23) u39 39) u63 63)⟩,Z4342⟩,⟨⟨Z1114,Z5263,Z1114,Z1114⟩,⟨(R u121 Z2112 121),Z5723,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),Z7243,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4592⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4985,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1461,Z5484,Z1461,Z1461⟩,⟨(R u127 Z2439 127),Z6726,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z651,(R Z5071 u84 84),Z651,Z651⟩,⟨Z1746,Z5568,Z1746,Z1746⟩,⟨Z2651,Z6856,Z2651,Z2651⟩,Z4056⟩,⟨⟨Z909,Z5209,Z909,Z909⟩,⟨Z1955,Z5650,Z1955,Z1955⟩,⟨(R u127 Z2869 127),Z7026,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4412⟩,⟨⟨(R u71 Z1174 71),Z5283,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5759,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7337,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,Z4676⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z5003,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1553,Z5511,Z1553,Z1553⟩,⟨Z2489,Z6753,Z2489,Z2489⟩,⟨Z3759,Z7673,Z3759,Z3759⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5113 u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5592 u100 100),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6884 u74 74),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,(R Z4150 u84 84)⟩,⟨⟨Z982,Z5228,Z982,Z982⟩,⟨Z1976,(R Z5670 u100 100),Z1976,Z1976⟩,⟨Z2923,(R Z7090 u74 74),Z2923,Z2923⟩,(R Z4472 u100 100)⟩,⟨⟨Z1235,Z5305,Z1235,Z1235⟩,⟨Z2241,Z5786,Z2241,Z2241⟩,⟨Z3378,Z7406,Z3378,Z3378⟩,(R Z4912 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4922,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5419 u100 100),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5802,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3422,(R Z7421 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u8 (R u7 Z344 7) 8),Z5010,(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u127 Z1586 127),Z5516,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2504 u128 128),Z6759,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3773,(R Z7690 u28 28),Z3773,Z3773⟩⟩,⟨⟨(R u71 Z733 71),(R Z5119 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1808,Z5598,Z1808,Z1808⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6889 u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4170 u84 84)⟩,⟨⟨Z1032,Z5233,Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z5677 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z7120 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4954 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1365 u28 28),Z5438,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z5833,Z2336,Z2336⟩,⟨Z3517,Z7462,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5030,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5534,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,(R Z6804 u52 52),Z2560,Z2560⟩,⟨Z3821,(R Z7749 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R u76 Z796 76),(R Z5142 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1894 u5 5) u39 39),Z5615,(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u126 Z2809 126),Z6926,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4222⟩,⟨⟨(R u30 Z1078 30),(R Z5251 u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2064,(R Z5698 u100 100),Z2064,Z2064⟩,⟨(R u57 Z3022 57),(R (R Z7165 u52 52) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4532⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4973,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u76 Z1426 76),Z5464,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2394 126),Z5869,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,(R Z7525 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5054,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1712,Z5553,Z1712,Z1712⟩,⟨Z2613,(R Z6837 u52 52),Z2613,Z2613⟩,⟨Z3858,(R Z7815 u52 52),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z853 65),(R Z5172 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z5634,Z1925,Z1925⟩,⟨Z2855,(R Z6993 u28 28),Z2855,Z2855⟩,Z4358⟩,⟨⟨(R Z1126 u94 94),Z5269,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2123 121),Z5732,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7272,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4612⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4991 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5495,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2446 127),(R Z6737 u74 74),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3716,(R Z7610 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z657,(R Z5098 u84 84),Z657,Z657⟩,⟨(R Z1759 u100 100),Z5575,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2664,Z6864,Z2664,Z2664⟩,Z4082⟩,⟨⟨Z926,Z5214,Z926,Z926⟩,⟨Z1962,(R Z5658 u100 100),Z1962,Z1962⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7060 u74 74),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4430⟩,⟨⟨Z1197,Z5289,Z1197,Z1197⟩,⟨(R Z2210 u44 44),Z5770,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,(R (R Z7360 u28 28) u52 52),Z3319,Z3319⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4926,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1316 90),Z5423,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5809,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3428,Z7437,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z402 1),Z5015,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u127 Z1594 127),(R Z5521 u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2518 57),(R Z6769 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,(R (R Z7695 u28 28) u52 52),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z742 71),(R Z5123 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1816 u100 100),Z5602,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2758,(R Z6893 u74 74),Z2758,Z2758⟩,(R Z4180 u84 84)⟩,⟨⟨Z1051,Z5238,Z1051,Z1051⟩,⟨(R u71 Z2022 71),(R Z5682 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R (R Z7129 u28 28) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4958,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1378,(R Z5443 u100 100),Z1378,Z1378⟩,⟨(R Z2345 u125 125),Z5841,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,Z7469,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z577 76),Z5036,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1666 1),Z5538,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6812,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3827,(R (R Z7757 u28 28) u52 52),Z3827,Z3827⟩⟩,⟨⟨(R Z808 u72 72),(R Z5151 u84 84),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1902,Z5620,Z1902,Z1902⟩,⟨(R u126 Z2816 126),Z6938,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4240⟩,⟨⟨(R u30 Z1084 30),(R Z5255 u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2080 u72 72),(R Z5703 u100 100),(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7196,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,Z4564⟩⟩,⟨⟨⟨Z267,Z4977,Z267,Z267⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5474,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u127 Z2430 127),Z6716,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3656,Z7552,Z3656,Z3656⟩⟩,⟨⟨Z632,(R Z5062 u84 84),Z632,Z632⟩,⟨Z1724,Z5559,Z1724,Z1724⟩,⟨(R Z2637 u52 52),(R Z6842 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3862,(R Z7830 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z868,(R Z5176 u84 84),Z868,Z868⟩,⟨(R (R Z1948 u46 46) u54 54),Z5639,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u127 Z2860 127),(R Z6998 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4372⟩,⟨⟨(R u71 Z1161 71),Z5273,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,Z5739,Z2131,Z2131⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7297 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩,Z4640⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4995 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1499 u125 125),Z5500,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6742 u74 74),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3733,(R Z7646 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u30 Z664 30),(R Z5105 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1763,Z5582,Z1763,Z1763⟩,⟨Z2697,(R Z6872 u52 52),Z2697,Z2697⟩,Z4102⟩,⟨⟨(R Z966 u84 84),Z5219,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,(R Z5663 u100 100),Z1968,Z1968⟩,⟨Z2908,(R (R Z7072 u28 28) u74 74),Z2908,Z2908⟩,Z4442⟩,⟨⟨Z1217,Z5295,Z1217,Z1217⟩,⟨(R u108 Z2220 108),Z5775,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3326,(R Z7375 u52 52),Z3326,Z3326⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4930,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5429,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2313,Z5818,Z2313,Z2313⟩,⟨Z3446,(R Z7445 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),Z5019,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1620 30),(R Z5525 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2541 121),Z6785,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3786,(R Z7738 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5128 u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,Z5606,Z1831,Z1831⟩,⟨(R Z2767 u125 125),(R Z6898 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4200⟩,⟨⟨Z1058,Z5242,Z1058,Z1058⟩,⟨Z2042,(R Z5687 u100 100),Z2042,Z2042⟩,⟨(R u121 Z2957 121),(R Z7139 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4964,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1389,(R Z5448 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2380 126),Z5848,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3574,(R Z7481 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5042,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u65 Z1694 65),Z5543,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z6822,Z2598,Z2598⟩,⟨Z3831,(R Z7774 u52 52),Z3831,Z3831⟩⟩,⟨⟨(R u1 Z825 1),(R Z5159 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1911,Z5625,Z1911,Z1911⟩,⟨Z2826,(R Z6949 u28 28),Z2826,Z2826⟩,Z4316⟩,⟨⟨Z1103,Z5260,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7217 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4576⟩⟩,⟨⟨⟨Z293,Z4982,Z293,Z293⟩,⟨(R u30 Z1453 30),Z5478,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u127 Z2435 127),Z6723,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3672,(R Z7586 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z647,(R Z5066 u84 84),Z647,Z647⟩,⟨Z1735,Z5564,Z1735,Z1735⟩,⟨Z2646,(R Z6847 u28 28),Z2646,Z2646⟩,⟨Z3868,(R Z7846 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R u90 Z899 90),(R Z5188 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1952,Z5645,Z1952,Z1952⟩,⟨(R u127 Z2865 127),(R Z7014 u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4396⟩,⟨⟨(R u71 Z1169 71),Z5279,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5747,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u127 Z3255 127),Z7314,(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4662⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R Z4999 u100 100),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5506,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2482,Z6749,Z2482,Z2482⟩,⟨Z3739,Z7654,Z3739,Z3739⟩⟩,⟨⟨Z682,(R Z5109 u84 84),Z682,Z682⟩,⟨Z1773,(R Z5589 u100 100),Z1773,Z1773⟩,⟨(R (R Z2715 u84 84) u100 100),Z6877,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,(R Z4138 u84 84)⟩,⟨⟨Z971,Z5225,Z971,Z971⟩,⟨Z1973,(R Z5667 u100 100),Z1973,Z1973⟩,⟨Z2916,(R Z7077 u74 74),Z2916,Z2916⟩,Z4462⟩,⟨⟨(R Z1232 u72 72),Z5300,(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z2226,Z5781,Z2226,Z2226⟩,⟨Z3351,(R Z7390 u52 52),Z3351,Z3351⟩,(R Z4908 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4934,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z5824,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R (R Z7451 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R Z462 u12 12),Z5024,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1649,(R Z5529 u100 100),Z1649,Z1649⟩,⟨(R u121 Z2548 121),Z6790,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3803,(R Z7743 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u8 Z778 8),(R (R Z5135 u84 84) u100 100),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1871,Z5611,Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6919,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4212⟩,⟨⟨Z1073,(R Z5247 u100 100),Z1073,Z1073⟩,⟨(R u8 Z2049 8),(R Z5693 u100 100),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7153 u74 74),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4524⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4969,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z5858,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3619,(R Z7512 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5047,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u65 Z1701 65),Z5547,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u122 122),Z6831,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3839,(R Z7801 u52 52),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z845 65),(R Z5166 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1921,Z5629,Z1921,Z1921⟩,⟨(R (R (R Z2851 u23 23) u39 39) u63 63),(R Z6982 u28 28),(R (R (R Z2851 u23 23) u39 39) u63 63),(R (R (R Z2851 u23 23) u39 39) u63 63)⟩,Z4348⟩,⟨⟨Z1115,Z5264,Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z5726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),(R Z7251 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4594⟩⟩,⟨⟨⟨Z298,Z4986,Z298,Z298⟩,⟨Z1484,Z5488,Z1484,Z1484⟩,⟨Z2440,(R Z6729 u52 52),Z2440,Z2440⟩,⟨Z3708,(R Z7592 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z652,(R Z5088 u84 84),Z652,Z652⟩,⟨Z1755,Z5570,Z1755,Z1755⟩,⟨Z2660,Z6858,Z2660,Z2660⟩,Z4064⟩,⟨⟨(R u90 Z910 90),(R Z5210 u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1957,(R Z5653 u100 100),Z1957,Z1957⟩,⟨Z2874,(R Z7029 u52 52),Z2874,Z2874⟩,Z4416⟩,⟨⟨(R u71 Z1175 71),Z5285,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7353 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,Z4682⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),Z5004,(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1554,Z5512,Z1554,Z1554⟩,⟨(R u108 Z2491 108),(R Z6754 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3760,(R Z7676 u52 52),Z3760,Z3760⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5115 u84 84) u100 100),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5593 u100 100),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2719,(R Z6885 u74 74),Z2719,Z2719⟩,(R Z4154 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z5229,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z5672 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2925 u128 128),(R (R Z7097 u28 28) u74 74),(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u57 Z1248 57),Z5307,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2269 108),Z5790,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3412,(R Z7413 u28 28),Z3412,Z3412⟩,(R Z4914 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4923,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1274 121),Z5420,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5803,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3424,Z7428,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),Z5012,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 Z1588 127),Z5517,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2507,(R Z6762 u52 52),Z2507,Z2507⟩,⟨Z3775,(R Z7691 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u71 Z736 71),(R Z5120 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1813 u100 100),Z5599,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6890 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4172 u84 84)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R Z5235 u100 100),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u71 Z2018 71),(R Z5678 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R Z7121 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4955,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1372,Z5439,Z1372,Z1372⟩,⟨Z2339,Z5835,Z2339,Z2339⟩,⟨Z3519,Z7463,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z523 76),Z5031,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5535,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6808 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3823,(R (R Z7752 u28 28) u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u76 Z797 76),(R Z5144 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1898,Z5617,Z1898,Z1898⟩,⟨(R u126 Z2812 126),Z6933,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4224⟩,⟨⟨Z1079,(R Z5252 u100 100),Z1079,Z1079⟩,⟨Z2070,(R Z5699 u100 100),Z2070,Z2070⟩,⟨(R u57 Z3032 57),(R (R Z7170 u52 52) u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4542⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4974,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1427,Z5467,Z1427,Z1427⟩,⟨Z2396,(R Z6713 u74 74),Z2396,Z2396⟩,⟨Z3649,(R Z7526 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z628,(R Z5059 u84 84),Z628,Z628⟩,⟨Z1717,Z5555,Z1717,Z1717⟩,⟨Z2632,(R Z6839 u28 28),Z2632,Z2632⟩,⟨Z3859,(R Z7817 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z854 65),(R Z5173 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z5635,Z1928,Z1928⟩,⟨(R u127 Z2856 127),(R Z6994 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4360⟩,⟨⟨(R Z1127 u94 94),Z5270,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2125 121),Z5734,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7278,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4616⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4992 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5496,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2449,(R (R Z6738 u28 28) u74 74),Z2449,Z2449⟩,⟨Z3718,(R Z7616 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u30 Z658 30),(R Z5102 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1760 u100 100),Z5578,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,(R Z6867 u52 52),Z2665,Z2665⟩,Z4086⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5215,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z1963,(R Z5659 u100 100),Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7061 u74 74),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4432⟩,⟨⟨Z1200,Z5290,Z1200,Z1200⟩,⟨(R Z2213 u44 44),Z5771,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,Z7364,Z3321,Z3321⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4927,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5424,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5811,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3430,Z7438,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z424 65),Z5016,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 Z1595 127),(R Z5522 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2530,Z6773,Z2530,Z2530⟩,⟨Z3782,(R Z7725 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u71 Z745 71),(R Z5124 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1819,Z5603,Z1819,Z1819⟩,⟨Z2761,(R Z6894 u74 74),Z2761,Z2761⟩,(R Z4182 u84 84)⟩,⟨⟨Z1053,Z5239,Z1053,Z1053⟩,⟨(R u71 Z2023 71),(R Z5683 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7130 u28 28) u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4959,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1379,(R Z5444 u100 100),Z1379,Z1379⟩,⟨(R Z2346 u125 125),Z5843,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3525,(R Z7472 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z578 76),Z5037,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u1 Z1672 1),Z5539,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,Z6813,Z2589,Z2589⟩,⟨Z3828,(R Z7760 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z811,(R Z5153 u84 84),Z811,Z811⟩,⟨Z1903,Z5621,Z1903,Z1903⟩,⟨(R u126 Z2818 126),Z6939,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4244⟩,⟨⟨(R u30 Z1087 30),(R Z5256 u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5705 u100 100),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u121 Z3046 121),Z7197,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4566⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4979 u100 100),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u76 Z1439 76),Z5475,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2432,Z6718,Z2432,Z2432⟩,⟨Z3663,(R Z7555 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z635,(R Z5063 u84 84),Z635,Z635⟩,⟨Z1726,Z5560,Z1726,Z1726⟩,⟨Z2640,(R Z6843 u28 28),Z2640,Z2640⟩,⟨Z3863,(R Z7832 u52 52),Z3863,Z3863⟩⟩,⟨⟨Z877,(R Z5181 u84 84),Z877,Z877⟩,⟨(R (R Z1949 u46 46) u54 54),Z5640,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),(R (R Z6999 u28 28) u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4374 u100 100)⟩,⟨⟨(R u71 Z1163 71),Z5274,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z5740,Z2136,Z2136⟩,⟨(R u126 Z3207 126),Z7299,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4650⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4996 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5501,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6743 u74 74),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3735,(R Z7647 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u30 Z666 30),(R Z5106 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1764 u100 100),Z5584,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2703,Z6873,Z2703,Z2703⟩,Z4114⟩,⟨⟨(R Z967 u84 84),Z5222,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,(R Z5664 u100 100),Z1969,Z1969⟩,⟨Z2910,(R Z7074 u74 74),Z2910,Z2910⟩,Z4448⟩,⟨⟨Z1223,Z5296,Z1223,Z1223⟩,⟨(R u108 Z2222 108),Z5776,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3335,Z7377,Z3335,Z3335⟩,Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4931,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5431 u100 100),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5819,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3495,(R Z7446 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z436 u74 74),Z5021,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5526 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),Z6786,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3787,(R (R Z7739 u28 28) u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5132 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5608,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2769 u125 125),(R (R Z6899 u52 52) u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4206 u100 100)⟩,⟨⟨Z1067,Z5243,Z1067,Z1067⟩,⟨Z2044,(R Z5688 u100 100),Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z7145 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1390,(R Z5449 u100 100),Z1390,Z1390⟩,⟨(R u126 Z2382 126),Z5850,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z589 76),Z5043,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1695 65),Z5544,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,Z6823,Z2599,Z2599⟩,⟨Z3833,Z7782,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z827 1),(R Z5161 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1914,Z5626,Z1914,Z1914⟩,⟨(R (R Z2848 u23 23) u39 39),(R Z6961 u28 28),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,(R Z4322 u100 100)⟩,⟨⟨Z1105,Z5261,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z5715,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7232,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,Z4578⟩⟩,⟨⟨⟨(R Z294 u72 72),Z4983,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u30 Z1455 30),Z5479,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u127 Z2437 127),Z6724,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3675,(R Z7589 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z649,(R Z5067 u84 84),Z649,Z649⟩,⟨Z1743,Z5566,Z1743,Z1743⟩,⟨Z2647,Z6849,Z2647,Z2647⟩,⟨Z3875,(R Z7848 u52 52),Z3875,Z3875⟩⟩,⟨⟨(R u90 Z907 90),(R Z5190 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1953,Z5647,Z1953,Z1953⟩,⟨(R u127 Z2866 127),Z7022,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4400⟩,⟨⟨(R u71 Z1171 71),Z5281,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2164 108),Z5748,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3256 127),(R Z7322 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4666⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R Z5000 u100 100),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5509 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u108 Z2485 108),Z6750,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3756,(R Z7665 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z687,(R Z5110 u84 84),Z687,Z687⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z5590 u100 100),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6881 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z973,Z5226,Z973,Z973⟩,⟨Z1974,(R Z5668 u100 100),Z1974,Z1974⟩,⟨Z2917,(R Z7079 u74 74),Z2917,Z2917⟩,Z4464⟩,⟨⟨(R (R Z1233 u72 72) u84 84),Z5301,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z2228,Z5783,Z2228,Z2228⟩,⟨Z3353,Z7404,Z3353,Z3353⟩,(R (R Z4909 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4935,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1361,Z5435,Z1361,Z1361⟩,⟨Z2323,Z5825,Z2323,Z2323⟩,⟨Z3505,(R Z7452 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z493,Z5025,Z493,Z493⟩,⟨(R Z1653 u94 94),(R Z5530 u100 100),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2550 121),(R Z6791 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3805,(R (R Z7746 u28 28) u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5136 u84 84) u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1876,Z5612,Z1876,Z1876⟩,⟨(R u126 Z2803 126),(R Z6922 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4214⟩,⟨⟨Z1074,(R Z5248 u100 100),Z1074,Z1074⟩,⟨(R u8 Z2050 8),(R Z5694 u100 100),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z3018,(R Z7155 u74 74),Z3018,Z3018⟩,Z4526⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z4970,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R u90 Z1421 90),Z5455,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2390 126),Z5860,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,(R Z7520 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z5049,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R u65 Z1703 65),Z5548,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),Z6832,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3840,Z7803,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z847 65),(R Z5167 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1922,Z5630,Z1922,Z1922⟩,⟨Z2852,Z6986,Z2852,Z2852⟩,Z4352⟩,⟨⟨Z1118,Z5265,Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z5728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7252 u28 28),Z3071,Z3071⟩,Z4596⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4987,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1485,Z5490,Z1485,Z1485⟩,⟨(R u127 Z2441 127),(R Z6731 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3710,(R Z7594 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z653,(R Z5093 u84 84),Z653,Z653⟩,⟨Z1756,Z5572,Z1756,Z1756⟩,⟨Z2661,(R Z6861 u52 52),Z2661,Z2661⟩,Z4068⟩,⟨⟨(R Z913 u84 84),Z5211,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,(R Z5654 u100 100),Z1959,Z1959⟩,⟨Z2878,(R Z7047 u74 74),Z2878,Z2878⟩,(R Z4422 u100 100)⟩,⟨⟨Z1182,Z5286,Z1182,Z1182⟩,⟨Z2204,Z5764,Z2204,Z2204⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7356 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,Z4696⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),Z5006,(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u63 63),Z5513,(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z1578 u15 15) u23 23) u63 63)⟩,⟨(R u108 Z2493 108),Z6756,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3761,(R Z7680 u52 52),Z3761,Z3761⟩⟩,⟨⟨(R Z702 u94 94),(R Z5116 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1802,(R Z5594 u100 100),Z1802,Z1802⟩,⟨Z2735,(R Z6886 u74 74),Z2735,Z2735⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z5230,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z5673 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2926 u128 128),(R Z7100 u74 74),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4476 u100 100)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),Z5308,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2271 108),Z5794,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3413,Z7416,Z3413,Z3413⟩,(R Z4915 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27779 ok27779)
