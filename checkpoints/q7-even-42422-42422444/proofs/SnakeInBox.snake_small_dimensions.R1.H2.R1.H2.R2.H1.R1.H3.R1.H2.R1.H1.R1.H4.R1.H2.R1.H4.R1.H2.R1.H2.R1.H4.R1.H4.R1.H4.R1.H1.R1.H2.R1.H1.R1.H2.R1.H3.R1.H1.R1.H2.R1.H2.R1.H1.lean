import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s31398 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963875879145439243) (lf 891820485338775620) (lf 155653)) (node (lf 88858040197222780681601030) (lf 8265060173910305767468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871749) (lf 9150620994035402981440) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 1130514568285077542) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 8855193845887406506012) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 8486457135990288580660) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307415701) (lf 9150666041026793046100) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 1103503967784779846) (lf 3227913) (lf 3227913))) (node (node (lf 12147925125) (lf 85769021243420) (lf 12147925125) (lf 12147925125)) (node (lf 3691421737) (lf 1008922871206674486) (lf 3691421737) (lf 3691421737)) (node (lf 1826911) (lf 1080990362862747750) (lf 1826911) (lf 1826911)) (node (lf 3260747) (lf 7453178237092054122508) (lf 3260747) (lf 3260747))) (node (node (lf 10671579287) (lf 8265060171711282511912) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 1008908577555562554) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720617126) (lf 1103496267847827476) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 963856091224653852) (lf 8191291202118238208026) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 1597575) (lf 1008918475777507404) (lf 7969930299621600002122) (lf 1597575)) (node (lf 26940786663433) (lf 1116987273641672748) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 963882476483821644) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 1130514568553513002) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 837755296490635292) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 8412724202890844700724) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881943) (lf 1035945570495938646) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227927) (lf 1103512764549021776) (lf 3227927) (lf 3227927))) (node (node (lf 14429708439) (lf 1116978477548781596) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 125351037190198) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122609909481630) (lf 1103475376321282056) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359079) (lf 7453376395475658784780) (lf 3359079) (lf 3359079))) (node (node (lf 15100780689) (lf 92367433187368) (lf 15100780689) (lf 15100780689)) (node (lf 1035945575865442438) (lf 1080966172667363386) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500738601) (lf 1130512368188047382) (lf 66527500738601) (lf 66527500738601)) (node (lf 1035920280117379083) (lf 7969930278730879074340) (lf 1035920280117379083) (lf 1035920280117379083)))) (node (node (node (lf 10000343173) (lf 123151745499147) (lf 10000343173) (lf 10000343173)) (node (lf 97318121824393) (lf 98962086740020) (lf 97318121824393) (lf 97318121824393)) (node (lf 6510223437) (lf 1026932873683042380) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 1130522265537675312) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 9150422815860589019164) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 918836583665713206) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 126452293746778) (lf 6510288981) (lf 6510288981)) (node (lf 3391789) (lf 8191029983444245594120) (lf 3391789) (lf 3391789))) (node (node (lf 50031738740763) (lf 8486313014205142695976) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886466746) (lf 125352782102582) (lf 12886466746) (lf 12886466746)) (node (lf 15504007363) (lf 137997836943368) (lf 15504007363) (lf 15504007363)) (node (lf 3482023) (lf 972858890352525332) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 810742494550982700) (lf 12013854883) (lf 12013854883)) (node (lf 5973254153) (lf 8265096213702441074752) (lf 5973254153) (lf 5973254153)) (node (lf 15906480301) (lf 1130514567479771162) (lf 15906480301) (lf 15906480301)) (node (lf 1035926877187244043) (lf 7969786166841337839658) (lf 1035926877187244043) (lf 1035926877187244043)))) (node (node (node (lf 1630343) (lf 1035953265466703883) (lf 1630343) (lf 1630343)) (node (lf 11544125602) (lf 864790090541957172) (lf 11544125602) (lf 11544125602)) (node (lf 1080987069898670224) (lf 1008922871877861460) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826438225983) (lf 1130512371275055172) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 1035933474257109046) (lf 12148170899) (lf 12148170899)) (node (lf 6376087627) (lf 1080987063388291168) (lf 6376087627) (lf 6376087627)) (node (lf 3473723) (lf 7674737322161552801800) (lf 3473723) (lf 3473723))) (node (node (lf 10537361557) (lf 92367432892456) (lf 10537361557) (lf 10537361557)) (node (lf 13624729795) (lf 8412580091001303466042) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1130517865075179532) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 8191246163922941165590) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 94566456148012) (lf 125905692598437) (lf 125905692598437)) (node (lf 113813212455107) (lf 1035933474257322048) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856913489) (lf 1130514568150859812) (lf 62129856913489) (lf 62129856913489)) (node (lf 9060565046) (lf 882809987549134910) (lf 9060565046) (lf 9060565046))))) (node (node (node (node (lf 155659) (lf 1026926277217255488) (lf 936856481612562500) (lf 155659)) (node (lf 88859811120685952352403462) (lf 8855355984270085161004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 105561572851776) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 1130522264866586662) (lf 2023669) (lf 2023669))) (node (node (lf 918820095555379332) (lf 8264916049926136627228) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1062946280693907596) (lf 954862085505450036) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098995421161226388) (lf 1026938369496268886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 1103512763877933126) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 8412724189696705167388) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623145) (lf 1080980466318344246) (lf 8120623145) (lf 8120623145)) (node (lf 52232909938767) (lf 1117024657439916144) (lf 52232909938767) (lf 52232909938767)) (node (lf 3473755) (lf 7453232280287582666764) (lf 3473755) (lf 3473755))) (node (node (lf 14966579351) (lf 8265096200508301541416) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 1080966172667232314) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274597) (lf 134700107366420) (lf 7047274597) (lf 7047274597)) (node (lf 1035913683047514123) (lf 7010510435711887654948) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 873787397950718084) (lf 1008922873824018516) (lf 972891875701358672) (lf 873787397950718084)) (node (lf 57727112241161) (lf 8855446056262632734764) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449862223) (lf 112157300310092) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 1130525563669954602) (lf 2040053) (lf 2040053))) (node (node (lf 1695903) (lf 963856087936057372) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 1008905281033994292) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191327264458147414166) (lf 1035951066443415642) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195163) (lf 134704670769240) (lf 3195163) (lf 3195163))) (node (node (lf 14563860629) (lf 7527046293573482151976) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244535) (lf 136347495645238) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025179345) (lf 1130507969201946632) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506535) (lf 8191291194421656813580) (lf 3506535) (lf 3506535))) (node (node (lf 1843393) (lf 9150593959243499175976) (lf 1843393) (lf 1843393)) (node (lf 7047012421) (lf 1116994970625966138) (lf 7047012421) (lf 7047012421)) (node (lf 7584161833) (lf 1130522263792844822) (lf 7584161833) (lf 7584161833)) (node (lf 864785690750451719) (lf 7305766428382346068006) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 11074117765) (lf 136348502523994) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 98963160481844) (lf 92919873962120) (lf 92919873962120)) (node (lf 7583965201) (lf 963886874530332756) (lf 7583965201) (lf 7583965201)) (node (lf 16712130775) (lf 138000521297968) (lf 16712130775) (lf 16712130775))) (node (node (lf 1450129) (lf 7896071240443822080028) (lf 1450129) (lf 1450129)) (node (lf 864788446778294416) (lf 1008908577555300406) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709622509781) (lf 1117024657037197402) (lf 123709622509781) (lf 123709622509781)) (node (lf 3178801) (lf 6494001586253917896712) (lf 3178801) (lf 3178801))) (node (node (lf 85232590957989897410068490) (lf 837761893560401960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 126452293746742) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339076) (lf 1130488178260787212) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3506547) (lf 738672809240461334) (lf 3506547) (lf 3506547))) (node (node (lf 1351717) (lf 810742496966901804) (lf 1351717) (lf 1351717)) (node (lf 7047094281) (lf 8855392024062220468288) (lf 7047094281) (lf 7047094281)) (node (lf 69826572574827) (lf 137999044902938) (lf 69826572574827) (lf 69826572574827)) (node (lf 102258474139655) (lf 8781505956480817807402) (lf 102258474139655) (lf 102258474139655)))) (node (node (node (lf 11342520453) (lf 1117019159478976523) (lf 11342520453) (lf 11342520453)) (node (lf 1417261) (lf 864790091615698996) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8486529211176512684116) (lf 6107603027) (lf 6107603027)) (node (lf 3187075) (lf 1103500669115629636) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 918820094346887196) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 105561572507702) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287405265141786) (lf 1080987064327864416) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244351) (lf 7969930263337716285448) (lf 3244351) (lf 3244351))) (node (node (lf 86321998758028) (lf 8412553059507934543912) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 864793391492759610) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 134699570495500) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506559) (lf 936831192845123606) (lf 3506559) (lf 3506559))) (node (node (lf 99517413499013) (lf 837764095804915756) (lf 99517413499013) (lf 99517413499013)) (node (lf 13691871426) (lf 105561572720704) (lf 13691871426) (lf 13691871426)) (node (lf 1657386792662138960) (lf 1103503965503078436) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 8456159243) (lf 8191246185913173721150) (lf 8456159243) (lf 8456159243))))) (node (node (node (node (lf 548899) (lf 105562176831552) (lf 1071964470836527172) (lf 548899)) (node (lf 126455112851590) (lf 8265096202707324796972) (lf 126455112851590) (lf 126455112851590)) (node (lf 1062962225558880396) (lf 7896161338824648720460) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007219) (lf 1103512761730449446) (lf 2007219) (lf 2007219))) (node (node (lf 139275) (lf 7084360458003596869660) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 9150548929844295155764) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 117656200626262) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244303) (lf 1130525565817438282) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 9150593952646429409308) (lf 1237015) (lf 1237015)) (node (lf 8120705065) (lf 1008923970718318646) (lf 8120705065) (lf 8120705065)) (node (lf 105785658223678075989245982) (lf 1130484879457419272) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277151) (lf 7969759128750899150860) (lf 3277151) (lf 3277151))) (node (node (lf 15100797085) (lf 954855488435683368) (lf 15100797085) (lf 15100797085)) (node (lf 6912925767) (lf 8855446063959214129210) (lf 6912925767) (lf 6912925767)) (node (lf 62129454243881) (lf 1130493676490096662) (lf 62129454243881) (lf 62129454243881)) (node (lf 810740300963545128) (lf 7969759141945038684196) (lf 810740300963545128) (lf 810740300963545128)))) (node (node (node (lf 2483101701) (lf 116557293273172) (lf 999917871512141912) (lf 2483101701)) (node (lf 2751766537) (lf 8855473077860397006892) (lf 2751766537) (lf 2751766537)) (node (lf 16040730831) (lf 8412724216084984234060) (lf 16040730831) (lf 16040730831)) (node (lf 2023543) (lf 1130507971886301232) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 1035913683047727132) (lf 3288473613) (lf 3288473613)) (node (lf 91882494582086001678942224) (lf 1026919679543509044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798001593970114710) (lf 123153758814298) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 138003608305758) (lf 3227943) (lf 3227943))) (node (node (lf 1220745) (lf 8264916056523206393896) (lf 1220745) (lf 1220745)) (node (lf 69823216705583) (lf 123152416636982) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709958062288) (lf 1103492968507588616) (lf 123709958062288) (lf 123709958062288)) (node (lf 3441003) (lf 8781505944386189901844) (lf 3441003) (lf 3441003))) (node (node (lf 2617548835) (lf 9150611973642008690728) (lf 2617548835) (lf 2617548835)) (node (lf 5436399625) (lf 8265060184905422045248) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098538) (lf 1130534358420930582) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 98959670804491) (lf 7969885243834116915238) (lf 98959670804491) (lf 98959670804491)))) (node (node (node (lf 13221798021) (lf 1026943869403299936) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 7084387492795500675124) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353743) (lf 1008922871206723668) (lf 132506252353743) (lf 132506252353743)) (node (lf 1693419988264484952) (lf 1130514569895690302) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1543675923) (lf 8486367050803601473564) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564830864) (lf 1116994970222805046) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272279) (lf 1026943867457142880) (lf 15101272279) (lf 15101272279)) (node (lf 3375413) (lf 792708308187611144) (lf 3375413) (lf 3375413))) (node (node (lf 102815008776339) (lf 963862685005824040) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953567408) (lf 1117024657037197366) (lf 12953567408) (lf 12953567408)) (node (lf 1603338648727093284) (lf 1130496974353940492) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3424633) (lf 8781397859094644441110) (lf 3424633) (lf 3424633))) (node (node (lf 55528894341157) (lf 864785690750533676) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 8265105220901695832128) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332299202606) (lf 1130496975964553252) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 116557292929078) (lf 855780693203468336) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 221195) (lf 8456585227) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 7822338320538517733428) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1026937271729553492) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 134703328591940) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 8486457122796149047324) (lf 10537312403) (lf 10537312403)) (node (lf 1098977826827436180) (lf 1008918473160097846) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 745501) (lf 1035953267077333092) (lf 745501) (lf 745501)) (node (lf 3547567) (lf 999873891047030792) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 864783493472190504) (lf 6375596059) (lf 6375596059)) (node (lf 5704884293) (lf 918836587021303866) (lf 5704884293) (lf 5704884293)) (node (lf 108203214782563297027211302) (lf 1130488178797658132) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 756690501989793803) (lf 8191120065332397817882) (lf 756690501989793803) (lf 756690501989793803))) (node (node (lf 6641602578041397330052) (lf 864785692495446060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436448843) (lf 8855446067257749012544) (lf 5436448843) (lf 5436448843)) (node (lf 132507192107185) (lf 1130534359360454692) (lf 132507192107185) (lf 132507192107185)) (node (lf 918836583665713163) (lf 909831585313407038) (lf 918836583665713163) (lf 918836583665713163))))) (node (node (node (node (lf 1335429) (lf 105562176995392) (lf 8191327255104513048646) (lf 1335429)) (node (lf 2751782949) (lf 954857687458938924) (lf 2751782949) (lf 2751782949)) (node (lf 5436465223) (lf 954875278302806092) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 1103489672254357546) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 8264952078723155656732) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 98963160776756) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 9150593984532266614870) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 1130522267685158992) (lf 3195157) (lf 3195157))) (node (node (lf 10256777044238822162438) (lf 1026906485403975708) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1414164371814629402) (lf 1080981565829988406) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1008928926440472734) (lf 1103472077786349576) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391845) (lf 7231979437793722482700) (lf 3391845) (lf 3391845))) (node (node (lf 1286289) (lf 1026913080728829992) (lf 1286289) (lf 1286289)) (node (lf 127008023109831) (lf 1035930175990972474) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 1130507970141470742) (lf 66528037642341) (lf 66528037642341)) (node (lf 864783496492089384) (lf 8781505953182282924068) (lf 864783496492089384) (lf 864783496492089384)))) (node (node (node (lf 4630618117) (lf 1117010364392734806) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 864790088797044788) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972615) (lf 9150593979034708475980) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 1130514568956166192) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 85770363125788) (lf 5436219409) (lf 5436219409)) (node (lf 97318390276241) (lf 98964503085108) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426882133) (lf 125352782102618) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244331) (lf 6124994647185017716744) (lf 3244331) (lf 3244331))) (node (node (lf 118757323341960) (lf 774711503340535848) (lf 118757323341960) (lf 118757323341960)) (node (lf 96114251527134608588390430) (lf 1035953265466703926) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 1103500665089097736) (lf 7181492323) (lf 7181492323)) (node (lf 3375473) (lf 7674755343157132083220) (lf 3375473) (lf 3375473))) (node (node (lf 11476967587) (lf 92367433318440) (lf 11476967587) (lf 11476967587)) (node (lf 5973352517) (lf 9150503900445091135552) (lf 5973352517) (lf 5973352517)) (node (lf 16175177933) (lf 1130500273828397082) (lf 16175177933) (lf 16175177933)) (node (lf 954862086109429812) (lf 936839988938145830) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 581639) (lf 1117015861950873696) (lf 581639) (lf 581639)) (node (lf 90068884532267570048622602) (lf 9150422829054728552500) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 132506252353681) (lf 1080980466318393428) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056379) (lf 1130525565012131902) (lf 2056379) (lf 2056379))) (node (node (lf 10403094675) (lf 864776898818342940) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 963875879145439286) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 1035951066711900256) (lf 16711885013) (lf 16711885013)) (node (lf 3178809) (lf 8781505937789120135176) (lf 3178809) (lf 3178809))) (node (node (lf 102265185853586) (lf 1035920280117493800) (lf 102265185853586) (lf 102265185853586)) (node (lf 13356277955) (lf 7822284280641524072506) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 1103490769752735756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3187075) (lf 855766399552307222) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 1008900880973873196) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 9150548936441364922432) (lf 58829979607107) (lf 58829979607107)) (node (lf 16108085454) (lf 1103489671851704356) (lf 16108085454) (lf 16108085454)) (node (lf 123154362794038) (lf 999895881279586352) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 24740152582149) (lf 7084306414808068325404) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351106279510409228) (lf 9150503893848021368884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973385237) (lf 1035944470984310868) (lf 5973385237) (lf 5973385237)) (node (lf 3482023) (lf 1103496271203270726) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670547) (lf 8855401011470265925660) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691307031) (lf 1117004865827602486) (lf 3691307031) (lf 3691307031)) (node (lf 696397) (lf 1117018060370149476) (lf 696397) (lf 696397)) (node (lf 3457353) (lf 6272568601973985820684) (lf 3457353) (lf 3457353))) (node (node (lf 1302683) (lf 864783494545932328) (lf 1302683) (lf 1302683)) (node (lf 125907840311491) (lf 9150539925943575281722) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846534) (lf 1130507970007253012) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 85765531074571) (lf 7969876230037792391194) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 8412526040113556504708) (lf 9150449846254446313516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5167996941) (lf 1026926275271098432) (lf 5167996941) (lf 5167996941)) (node (lf 132507124990128) (lf 1130507971215212582) (lf 132507124990128) (lf 132507124990128)) (node (lf 1116994971229945914) (lf 8781650082664010203198) (lf 1116994971229945914) (lf 1116994971229945914)))))) (node (node (node (node (node (lf 286725) (lf 105559156588555) (lf 7969903274725300846660) (lf 286725)) (node (lf 88859811084653856798556166) (lf 8412634126500250615852) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 1035933475868033088) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 1103496269055787046) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 9150341751067296202780) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 954862084163272756) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109380) (lf 1080980467258097748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293449) (lf 1130525565549002822) (lf 3293449) (lf 3293449))) (node (node (lf 14295408773) (lf 1080949679992815644) (lf 14295408773) (lf 14295408773)) (node (lf 8120623157) (lf 1026937269984591926) (lf 8120623157) (lf 8120623157)) (node (lf 53332690034775) (lf 1117019159881777254) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178833) (lf 8191048000041778364428) (lf 3178833) (lf 3178833))) (node (node (lf 12819095707) (lf 8412634124301227360296) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 1026922976333479994) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870067985174806694) (lf 1130517865612050452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85767946993675) (lf 8191327230915257237530) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1335443) (lf 1008918473160097803) (lf 972888577166475338) (lf 1335443)) (node (lf 57727649128487) (lf 94566456442924) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 8265105227498765598796) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 1130517867088445482) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 864776894657511452) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1008905279691817012) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1080981566769725526) (lf 119311441649815) (lf 119311441649815)) (node (lf 3277079) (lf 1130534362313244752) (lf 3277079) (lf 3277079))) (node (node (lf 963857191810515078) (lf 85770363551772) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1126004372998013082) (lf 126450683035702) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 1130496974085505032) (lf 1843297) (lf 1843297)) (node (lf 3408231) (lf 8191264172823892541452) (lf 3408231) (lf 3408231))) (node (node (lf 15101075613) (lf 8412724196293774934056) (lf 15101075613) (lf 15101075613)) (node (lf 8486466157489704943750) (lf 1116994970223198266) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258153) (lf 1130514567211335702) (lf 7047258153) (lf 7047258153)) (node (lf 1116985074618007563) (lf 999889284209819684) (lf 1116985074618007563) (lf 1116985074618007563)))) (node (node (node (lf 11074084997) (lf 126452897726554) (lf 11074084997) (lf 11074084997)) (node (lf 97318121808009) (lf 1008905279020384308) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965261) (lf 8855473095452583051340) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 1103503966308384816) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187977) (lf 837755301054070812) (lf 1187977) (lf 1187977)) (node (lf 132504104607913) (lf 954865381221548086) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769429) (lf 131948912394330) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440941) (lf 675614717875765256) (lf 3440941) (lf 3440941))) (node (node (lf 85231410240267290920763402) (lf 810740299017388072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583390) (lf 126450951569462) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504007331) (lf 1103512759717183496) (lf 15504007331) (lf 15504007331)) (node (lf 3359091) (lf 7231817313704694988822) (lf 3359091) (lf 3359091))) (node (node (lf 15235080355) (lf 7084360466799689891884) (lf 15235080355) (lf 15235080355)) (node (lf 7046995977) (lf 8412670166292385923136) (lf 7046995977) (lf 7046995977)) (node (lf 1080994217999302828) (lf 1130517866014703642) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1116991672695062580) (lf 7969849217236121141290) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 1122313) (lf 125352782102539) (lf 1122313) (lf 1122313)) (node (lf 12483657899) (lf 8265006135112823734324) (lf 12483657899) (lf 12483657899)) (node (lf 1080987069898653840) (lf 8855446078252865290324) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1720444884563640414) (lf 1130514570298343492) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12013756563) (lf 8486421093999130017820) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 105560230330422) (lf 12550824099) (lf 12550824099)) (node (lf 6376087579) (lf 1117015860944126048) (lf 6376087579) (lf 6376087579)) (node (lf 3506491) (lf 7969885227341442498568) (lf 3506491) (lf 3506491))) (node (node (lf 10537361549) (lf 7822257249148155150376) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 8486367067296275890234) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 1130522263121756172) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408255) (lf 891795196571336726) (lf 3408255) (lf 3408255))) (node (node (lf 99517145063557) (lf 7084387488397454164012) (lf 99517145063557) (lf 99517145063557)) (node (lf 113263389532354) (lf 105560230543424) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856913457) (lf 1103496268921569316) (lf 62129856913457) (lf 62129856913457)) (node (lf 136348502523958) (lf 8781532989073698357310) (lf 136348502523958) (lf 136348502523958))))) (node (node (node (node (lf 286731) (lf 1035933476472012864) (lf 8191327254005001420868) (lf 286731)) (node (lf 127004935774371) (lf 9150503889449974857772) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062963875027697860) (lf 9150666030031676768320) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056437) (lf 1130525563401519142) (lf 2056437) (lf 2056437))) (node (node (lf 918828891648401540) (lf 8855211860285916020764) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 963869282344288308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098997070629994644) (lf 117654858448982) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293453) (lf 1130534361642156102) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 8486511165991677591580) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362510377) (lf 1117009263874179126) (lf 4362510377) (lf 4362510377)) (node (lf 69825364451415) (lf 1103458883646619656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490139) (lf 7010528436916257636364) (lf 3490139) (lf 3490139))) (node (node (lf 14966841503) (lf 8412670153098246389800) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1116994970223067194) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498665) (lf 137998642249748) (lf 57731273498665) (lf 57731273498665)) (node (lf 1116978477548142599) (lf 7231871364596804927524) (lf 1116978477548142599) (lf 1116978477548142599)))) (node (node (node (lf 1089541) (lf 1035944471588290644) (lf 8781623070961850581072) (lf 1089541)) (node (lf 3288670245) (lf 9150593961442522431532) (lf 3288670245) (lf 3288670245)) (node (lf 14027448523) (lf 1080976068271882316) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 134701583761450) (lf 2007269) (lf 2007269))) (node (node (lf 113260302041222) (lf 85767947206684) (lf 113260302041222) (lf 113260302041222)) (node (lf 62125695672337) (lf 8486529193584326639668) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571222) (lf 123152416637018) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244315) (lf 1103512765085892696) (lf 3244315) (lf 3244315))) (node (node (lf 1237129) (lf 7822194198753371848744) (lf 1237129) (lf 1237129)) (node (lf 69823350956091) (lf 8456454198) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321433) (lf 1103489669972656136) (lf 15101321433) (lf 15101321433)) (node (lf 3539303) (lf 8191327223218675843084) (lf 3539303) (lf 3539303))) (node (node (lf 15101075601) (lf 8486529186987256873000) (lf 15101075601) (lf 15101075601)) (node (lf 4765294601) (lf 7822338327135587500096) (lf 4765294601) (lf 4765294601)) (node (lf 8121032745) (lf 1130525562327777302) (lf 8121032745) (lf 8121032745)) (node (lf 1035922479140667403) (lf 8191210143922015158310) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 13221601413) (lf 136347495645195) (lf 13221601413) (lf 13221601413)) (node (lf 96768366002312) (lf 1080962874132054068) (lf 96768366002312) (lf 96768366002312)) (node (lf 101553901350691461298487312) (lf 8265105231896812109908) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577781975) (lf 1130534360165761072) (lf 16577781975) (lf 16577781975))) (node (node (lf 1712273) (lf 864776896402423836) (lf 1712273) (lf 1712273)) (node (lf 1080969475564863656) (lf 1026922976333217846) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 136903762043093) (lf 131949851967578) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211569) (lf 7010510420318724866056) (lf 3211569) (lf 3211569))) (node (node (lf 87421711769747) (lf 864783491727278120) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592305) (lf 131948912394294) (lf 4362592305) (lf 4362592305)) (node (lf 1603338648727339044) (lf 1103472078054785036) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3252619) (lf 7305658333195195957270) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 810742498040643628) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159817) (lf 9150539929242110165056) (lf 7047159817) (lf 7047159817)) (node (lf 69826572574823) (lf 1130534358689366042) (lf 69826572574823) (lf 69826572574823)) (node (lf 102258474139659) (lf 882798992432857130) (lf 102258474139659) (lf 102258474139659)))) (node (node (node (lf 11342585993) (lf 126452897923174) (lf 11342585993) (lf 11342585993)) (node (lf 26941055131685) (lf 8855301945472603127860) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 1026937270387376212) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 1130522266879852612) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 954848888949997596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 954875276826345526) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 794715) (lf 1117015861346893920) (lf 794715) (lf 794715)) (node (lf 3277119) (lf 936823496263729160) (lf 3277119) (lf 3277119))) (node (node (lf 1302559) (lf 837761896781660200) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 918836584605384762) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 137998105378828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539327) (lf 8191327228716233981974) (lf 3539327) (lf 3539327))) (node (node (lf 125906229502117) (lf 837764097147093036) (lf 125906229502117) (lf 125906229502117)) (node (lf 13826089154) (lf 8412724209487914467392) (lf 13826089154) (lf 13826089154)) (node (lf 1657386792662138928) (lf 1130525563267301412) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 864793387331960839) (lf 891817186803892286) (lf 864793387331960839) (lf 864793387331960839))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080969472745799744) (lf 7969930297422576746566) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 8412670155297269645356) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062963875027648652) (lf 954875277229064268) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056439) (lf 1130534359494672422) (lf 2056439) (lf 2056439))) (node (node (lf 385041) (lf 7527082315773431414812) (lf 385041) (lf 385041)) (node (lf 4228259887) (lf 963869284760207412) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 8412724221582542372950) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260687) (lf 134703731245130) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 1008892086894460956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405158271735988264) (lf 1026938369496236086) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123710025162959) (lf 1103464381204840456) (lf 123710025162959) (lf 123710025162959)) (node (lf 3318163) (lf 8191120057635816423436) (lf 3318163) (lf 3318163))) (node (node (lf 1581215) (lf 963862685274521640) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768159698950) (lf 9150593969139103825978) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032807) (lf 1130494776001740822) (lf 8121032807) (lf 8121032807)) (node (lf 92368036872232) (lf 7969786163542802956324) (lf 92368036872232) (lf 92368036872232)))) (node (node (node (lf 4630585349) (lf 117656804606038) (lf 1071975465952804952) (lf 4630585349)) (node (lf 7046766629) (lf 1080958476085968940) (lf 7046766629) (lf 7046766629)) (node (lf 13893198023) (lf 8486511192379956658252) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 1103489672657010736) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 85769020948508) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191824) (lf 8855473082258443518004) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1777753) (lf 1035953265466703962) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 1130534363252768862) (lf 3260711) (lf 3260711))) (node (node (lf 1777813) (lf 8412490009113151242280) (lf 1777813) (lf 1777813)) (node (lf 69823216705567) (lf 1080987063388209206) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 1130514566271811592) (lf 1859683) (lf 1859683)) (node (lf 3457387) (lf 7674728321559367811092) (lf 3457387) (lf 3457387))) (node (node (lf 2885984291) (lf 1026913082473742376) (lf 2885984291) (lf 2885984291)) (node (lf 7047159879) (lf 8412634137495366893632) (lf 7047159879) (lf 7047159879)) (node (lf 1630363545428901930) (lf 1130493676758532122) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 837768490630152203) (lf 8191246172719034187814) (lf 837768490630152203) (lf 837768490630152203)))) (node (node (node (lf 73735) (lf 1035951068658057312) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 837768492777685044) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353741) (lf 1026937269984641108) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712122612) (lf 1130517868430622782) (lf 16712122612) (lf 16712122612))) (node (node (lf 1812111379) (lf 864776897476165660) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 102263037575222) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 8855464099248444571744) (lf 16711885015) (lf 16711885015)) (node (lf 3424565) (lf 7231979435594699227144) (lf 3424565) (lf 3424565))) (node (node (lf 86871888846994) (lf 92365016973352) (lf 86871888846994) (lf 86871888846994)) (node (lf 1597507) (lf 131949851967542) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 1130500272888872972) (lf 125909316706469) (lf 125909316706469)) (node (lf 3449251) (lf 792716004769005590) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063587) (lf 918828887084285996) (lf 99517145063587) (lf 99517145063587)) (node (lf 50032947060803) (lf 8412679173491640680512) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192058063) (lf 1103478676735262756) (lf 132507192058063) (lf 132507192058063)) (node (lf 117656804573238) (lf 7969876242132420296752) (lf 117656804573238) (lf 117656804573238)))) (node (node (node (lf 352267) (lf 131949851967499) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 918833286070501428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134467) (lf 1035944469642133588) (lf 14430134467) (lf 14430134467)) (node (lf 3285391) (lf 1103512763743715396) (lf 3285391) (lf 3285391))) (node (node (lf 12147925139) (lf 8855392004271011168284) (lf 12147925139) (lf 12147925139)) (node (lf 134152566636692) (lf 1035940071326974006) (lf 134152566636692) (lf 134152566636692)) (node (lf 794709) (lf 1117018059967381604) (lf 794709) (lf 794709)) (node (lf 3211591) (lf 8781650052977196253192) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 8265006128515753967656) (lf 4228112407) (lf 4228112407)) (node (lf 6778626117) (lf 954865381624414266) (lf 6778626117) (lf 6778626117)) (node (lf 127008828350631) (lf 1130494775867523092) (lf 127008828350631) (lf 127008828350631)) (node (lf 810733703893778460) (lf 8781415875692177211418) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 8412526040113757855906) (lf 8265006130714777223212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388921869) (lf 9150593972437638709312) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507191877809) (lf 1130496976098770982) (lf 132507191877809) (lf 132507191877809)) (node (lf 963872580610506763) (lf 936853183077679166) (lf 963872580610506763) (lf 963872580610506763))))) (node (node (node (node (lf 1597573) (lf 105561572507659) (lf 972886378143219782) (lf 1597573)) (node (lf 22542605918217) (lf 9150548925446248644652) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376005711) (lf 8855392030659290234956) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 1130511270018580522) (lf 2056419) (lf 2056419))) (node (node (lf 647179) (lf 8412526031313100505116) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 1080962874132348980) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1008923972731666518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227925) (lf 1130525566220091472) (lf 3227925) (lf 3227925))) (node (node (lf 10256777044239291965446) (lf 8855473069064303984668) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1414164371814563866) (lf 1117010363385823286) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123160269340830) (lf 1130493675550572552) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424613) (lf 7453340366678639755276) (lf 3424613) (lf 3424613))) (node (node (lf 1581213) (lf 92366091010088) (lf 1581213) (lf 1581213)) (node (lf 963883583311200390) (lf 8855473085556978401338) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161893) (lf 1103489670912180246) (lf 7584161893) (lf 7584161893)) (node (lf 864783491727163403) (lf 7969876235535350530084) (lf 864783491727163403) (lf 864783491727163403)))) (node (node (node (lf 2483200005) (lf 117656804900950) (lf 2483200005) (lf 2483200005)) (node (lf 7046766601) (lf 918833285130797108) (lf 7046766601) (lf 7046766601)) (node (lf 16040714439) (lf 1008918475173527628) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 1103496269726875696) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 7084387479601361141788) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833321) (lf 9150666023434607001652) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510288983) (lf 126450951569498) (lf 6510288983) (lf 6510288983)) (node (lf 3260715) (lf 7010438362724686807048) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 810740295527727144) (lf 1269787) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 125351439925302) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 1103503963624030216) (lf 15504023779) (lf 15504023779)) (node (lf 3408241) (lf 8191264177221939052564) (lf 3408241) (lf 3408241))) (node (node (lf 12013838499) (lf 9150666016837537234984) (lf 12013838499) (lf 12013838499)) (node (lf 7047094341) (lf 918839885556187200) (lf 7047094341) (lf 7047094341)) (node (lf 16175177901) (lf 1130507970409906202) (lf 16175177901) (lf 16175177901)) (node (lf 963869285364187188) (lf 8191327237512327004198) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 1122439) (lf 1117015860944044043) (lf 1122439) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 7527136372163099492404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670284) (lf 1117009263874228308) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056429) (lf 138001460822078) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 7822338307344378200092) (lf 12013707411) (lf 12013707411)) (node (lf 3959840787) (lf 105559156588598) (lf 3959840787) (lf 3959840787)) (node (lf 16711950553) (lf 8855473106447699329120) (lf 16711950553) (lf 16711950553)) (node (lf 3359035) (lf 7674728314962298044424) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 92366090715176) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 7896071256936496496698) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 1130512367516958732) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3219847) (lf 8781505945485701529622) (lf 3219847) (lf 3219847))) (node (node (lf 125906229436579) (lf 1026915279751790636) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 963875881829974080) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957436235982) (lf 1130511269615927332) (lf 131957436235982) (lf 131957436235982)) (node (lf 123151745204235) (lf 7305793463174249873470) (lf 123151745204235) (lf 123151745204235)))) (node (node (node (lf 80999653353768227677749252) (lf 7822176177757792567324) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 954862083089530932) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1080980466318524500) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 1130517868967493702) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283283) (lf 9150548916650155622428) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 112158642372662) (lf 34638307581975) (lf 34638307581975)) (node (lf 696349) (lf 1080990361923174502) (lf 696349) (lf 696349)) (node (lf 3490121) (lf 7453160222693544607756) (lf 3490121) (lf 3490121))) (node (node (lf 1302679) (lf 8855301938875533361192) (lf 1302679) (lf 1302679)) (node (lf 125908377182403) (lf 954865384040333370) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 1103489670777962516) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 864776899422322716) (lf 882790196339834906) (lf 864776899422322716) (lf 864776899422322716))) (node (node (lf 8412526040113757855876) (lf 864785694911365164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 8855464081656258527296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919390896) (lf 1103489671985922086) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 102263037575179) (lf 1071961172301643838) (lf 102263037575179) (lf 102263037575179)))))) (node (node (node (node (node (lf 548869) (lf 1008911878707740736) (lf 909834883848290372) (lf 548869)) (node (lf 88859811120682653817520134) (lf 8486421102795223040044) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 1080969471202246720) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 1130517866820010022) (lf 811059) (lf 811059))) (node (node (lf 112711552966797) (lf 7084324429206577840156) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577765) (lf 8855392017465150701620) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098997070630109332) (lf 1117009264277127252) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178765) (lf 134703462809670) (lf 3178765) (lf 3178765))) (node (node (lf 14295670933) (lf 1116978477548650524) (lf 14295670933) (lf 14295670933)) (node (lf 4362526761) (lf 1035944469373550646) (lf 4362526761) (lf 4362526761)) (node (lf 69825498701915) (lf 1117024657037197418) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408215) (lf 8781343810401557757964) (lf 3408215) (lf 3408215))) (node (node (lf 14966579355) (lf 9150503887250951602216) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 1035930175722438714) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129454243941) (lf 1103500665894404116) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008892087498440732) (lf 972862188887408666) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1597587) (lf 1035940071326973963) (lf 999910174930747466) (lf 1597587)) (node (lf 2751782921) (lf 8412724198492798189612) (lf 2751782921) (lf 2751782921)) (node (lf 6375989319) (lf 1008918473160212556) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 1103500667370799146) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 918820090991263772) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 8855446060660679245876) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 1117010363788755030) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 1103503968992739416) (lf 3293463) (lf 3293463))) (node (node (lf 1237141) (lf 9150666010240467468316) (lf 1237141) (lf 1237141)) (node (lf 1126002723126591642) (lf 7114276918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510338129) (lf 1103478674856214536) (lf 6510338129) (lf 6510338129)) (node (lf 3424615) (lf 8781559983183671934988) (lf 3424615) (lf 3424615))) (node (node (lf 1581201) (lf 1008898682622050344) (lf 1581201) (lf 1581201)) (node (lf 5436399685) (lf 102263037968442) (lf 5436399685) (lf 5436399685)) (node (lf 8121098345) (lf 1130517865746268182) (lf 8121098345) (lf 8121098345)) (node (lf 837764092583575559) (lf 8191147093527231856678) (lf 837764092583575559) (lf 837764092583575559)))) (node (node (node (lf 13221568645) (lf 126450683035659) (lf 13221568645) (lf 13221568645)) (node (lf 792726454291169416) (lf 1026919677798301748) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7584096337) (lf 9150621000632472748108) (lf 7584096337) (lf 7584096337)) (node (lf 7986667575) (lf 1130525564072607792) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 7527136358968959959068) (lf 11879456905) (lf 11879456905)) (node (lf 132503030800529) (lf 963872580610506806) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901717) (lf 136347495776346) (lf 8120901717) (lf 8120901717)) (node (lf 3457325) (lf 6125057697579801018376) (lf 3457325) (lf 3457325))) (node (node (lf 85232590831888008332066826) (lf 8855247895680004816936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886466718) (lf 1080990361923141686) (lf 12886466718) (lf 12886466718)) (node (lf 1876069) (lf 1130534357481406472) (lf 1876069) (lf 1876069)) (node (lf 3391859) (lf 6125057705276382412822) (lf 3391859) (lf 3391859))) (node (node (lf 12013887651) (lf 7527082324569524437036) (lf 12013887651) (lf 12013887651)) (node (lf 7047159889) (lf 8486457142587358347328) (lf 7047159889) (lf 7047159889)) (node (lf 1957999) (lf 1130522264061280282) (lf 1957999) (lf 1957999)) (node (lf 1116991671687872523) (lf 8191210146121038413866) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 2751602697) (lf 126450951569419) (lf 2751602697) (lf 2751602697)) (node (lf 102266125508770) (lf 8412580087702768582708) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 9150593983432754987092) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 1103496271069052996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14161240211) (lf 8855355975473992138780) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1080969471201902646) (lf 12550824083) (lf 12550824083)) (node (lf 6107521051) (lf 123153758896224) (lf 6107521051) (lf 6107521051)) (node (lf 3522875) (lf 8191246156226359771144) (lf 3522875) (lf 3522875))) (node (node (lf 86322065875085) (lf 837761895707918376) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 864793390150582330) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 1103503963892465676) (lf 61029942616103) (lf 61029942616103)) (node (lf 3441023) (lf 7969930271034297679894) (lf 3441023) (lf 3441023))) (node (node (lf 125906229469349) (lf 7527109346167288709164) (lf 125906229469349) (lf 125906229469349)) (node (lf 113263389532354) (lf 1080969471202115648) (lf 113263389532354) (lf 113263389532354)) (node (lf 62129856716849) (lf 1130517866685792292) (lf 62129856716849) (lf 62129856716849)) (node (lf 136347495350283) (lf 7674737351848366751806) (lf 136347495350283) (lf 136347495350283))))) (node (node (node (node (lf 286739) (lf 1035933474257109003) (lf 972885278631592004) (lf 286739)) (node (lf 92370185240710) (lf 918828890439909420) (lf 92370185240710) (lf 92370185240710)) (node (lf 936861435992506508) (lf 1080969472141819968) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007267) (lf 134701315325990) (lf 2007267) (lf 2007267))) (node (node (lf 918828892453732493) (lf 9150359765465805717532) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1062946280693858444) (lf 8265105214304626065460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1080981565830021206) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 1130517869235929162) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 1008892085552283676) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705077) (lf 116556688949302) (lf 8120705077) (lf 8120705077)) (node (lf 69825364418639) (lf 1130480481410842632) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178845) (lf 7305676342096147333132) (lf 3178845) (lf 3178845))) (node (node (lf 1302685) (lf 954855487093506088) (lf 1302685) (lf 1302685)) (node (lf 1026937276964839556) (lf 102263037837370) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 66528037642343) (lf 1130534358286712852) (lf 66528037642343) (lf 66528037642343)) (node (lf 1116978478555529244) (lf 8191102056431446442020) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 872488965) (lf 1035944469373550603) (lf 999913473465630800) (lf 872488965)) (node (lf 26940786647049) (lf 8486529189186280128556) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448519) (lf 1117004865827717196) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 138000118644778) (lf 2007253) (lf 2007253))) (node (node (lf 1187857) (lf 1008892084880850972) (lf 1187857) (lf 1187857)) (node (lf 62126769446953) (lf 8855464075059188760628) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076770979996205891734) (lf 1080987063388209242) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277083) (lf 1130534362850115672) (lf 3277083) (lf 3277083))) (node (node (lf 1777815) (lf 7895981175048344272936) (lf 1777815) (lf 1777815)) (node (lf 69823350956087) (lf 1026943867054456886) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321425) (lf 1103490769484300296) (lf 15101321425) (lf 15101321425)) (node (lf 3359083) (lf 972854492306014220) (lf 3359083) (lf 3359083))) (node (node (lf 1008911880251736208) (lf 1026913081131565096) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5973352519) (lf 7896125303430559924288) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 134700241584150) (lf 61030076604459) (lf 61030076604459)) (node (lf 94566456066059) (lf 855775195645329446) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 11074183301) (lf 9060728922) (lf 11074183301) (lf 11074183301)) (node (lf 96768365985928) (lf 1116991671687888948) (lf 96768365985928) (lf 96768365985928)) (node (lf 123709085573325) (lf 9150548947436481200212) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 1130511271360757822) (lf 2039929) (lf 2039929))) (node (node (lf 14027202705) (lf 8265006121918684200988) (lf 14027202705) (lf 14027202705)) (node (lf 1080961228892078224) (lf 1035930175722176566) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384981) (lf 136347898544218) (lf 14564384981) (lf 14564384981)) (node (lf 3244337) (lf 8191102041038283653128) (lf 3244337) (lf 3244337))) (node (node (lf 102815008792731) (lf 918826688061030440) (lf 102815008792731) (lf 102815008792731)) (node (lf 175926223028272) (lf 136347495776310) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134550210374361710628) (lf 1130493675819008012) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3375481) (lf 8191102048734865047574) (lf 3375481) (lf 3375481))) (node (node (lf 55528357437477) (lf 9150395803058917769260) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101532535098593296452) (lf 954868682575216704) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 69826438324327) (lf 1103473179177041956) (lf 69826438324327) (lf 69826438324327)) (node (lf 105562176487478) (lf 999892582744703018) (lf 105562176487478) (lf 105562176487478)))) (node (node (node (lf 756683911430455428) (lf 126452293746699) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055131661) (lf 9150449850652492824628) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 8855464092651374805076) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 1103503967650562116) (lf 3219847) (lf 3219847))) (node (node (lf 10182836931262867980292) (lf 8265096193911231774748) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566751396) (lf 963882476215304246) (lf 134152566751396) (lf 134152566751396)) (node (lf 745557) (lf 8855473108646722584676) (lf 745557) (lf 745557)) (node (lf 3375425) (lf 8191327221019652587528) (lf 3375425) (lf 3375425))) (node (node (lf 2080595991) (lf 7822284270745919422504) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8486421110491804434490) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1130534357749841932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 126452897726475) (lf 7010528444612839030810) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 125905692565637) (lf 7527136367765052981292) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 8486511185782886891584) (lf 1679437) (lf 1679437)) (node (lf 1657386792661942320) (lf 134701181108260) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 864793392096739386) (lf 8781541996272953114686) (lf 864793392096739386) (lf 864793392096739386))))) (node (node (node (node (lf 1106053) (lf 1116998269764829248) (lf 936857581124190278) (lf 1106053)) (node (lf 1384489) (lf 954857686116761644) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 8265096220299510841420) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 1130500274902138922) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 7822230220953321111580) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 1008905279020679220) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1008923971389489238) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 138002266128458) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 8855464061865049227292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1035945568885194806) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 1130485978969063432) (lf 123710025162911) (lf 123710025162911)) (node (lf 3514795) (lf 8781415867995595816972) (lf 3514795) (lf 3514795))) (node (node (lf 1843359) (lf 9150548923247225389096) (lf 1843359) (lf 1843359)) (node (lf 127007486173379) (lf 1026922976736215098) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500754985) (lf 1130496975025029142) (lf 66527500754985) (lf 66527500754985)) (node (lf 92362600939531) (lf 792723701350400036) (lf 92362600939531) (lf 92362600939531)))) (node (node (node (lf 1409392645) (lf 1008923973335646294) (lf 1409392645) (lf 1409392645)) (node (lf 3288670217) (lf 94566456573996) (lf 3288670217) (lf 3288670217)) (node (lf 14966972619) (lf 1008918473831350348) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 1103490772168654896) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1080949679992520732) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 9150620987438333214772) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 53332287348821) (lf 1080989262411497562) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309863) (lf 134706147213416) (lf 3309863) (lf 3309863))) (node (node (lf 14563844233) (lf 774711501998358568) (lf 14563844233) (lf 14563844233)) (node (lf 96111964126363120197550110) (lf 1117015860944044086) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1103496267042521096) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 7969876226739257507860) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 8855473075661373751336) (lf 2886000675) (lf 2886000675)) (node (lf 5973270537) (lf 918839884214009920) (lf 5973270537) (lf 5973270537)) (node (lf 1630361895557480490) (lf 1130494776270176282) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 864790093561856052) (lf 891803992664358950) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 188423) (lf 1035951066443415563) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 8264979113515059462196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556881) (lf 1035944469373599828) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905708437720) (lf 1103500668712976446) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812127763) (lf 8855301932278463594524) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 918839882200645686) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 9150612004428334268512) (lf 136904298930389) (lf 136904298930389)) (node (lf 3473717) (lf 7305766411889671651336) (lf 3473717) (lf 3473717))) (node (node (lf 102265185861787) (lf 1008898681950617640) (lf 102265185861787) (lf 102265185861787)) (node (lf 5033730115) (lf 136347898544182) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1130507969470382092) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473785) (lf 7305766419586253045782) (lf 3473785) (lf 3473785))) (node (node (lf 125905424130211) (lf 954857684640120876) (lf 125905424130211) (lf 125905424130211)) (node (lf 58829979623499) (lf 963875880487796800) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 1130500274499485732) (lf 131957436235982) (lf 131957436235982)) (node (lf 9060433974) (lf 7969930285327948841008) (lf 9060433974) (lf 9060433974)))) (node (node (node (lf 614411) (lf 136348502573176) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 8265060178308352278580) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134419) (lf 8855473099850629562452) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 14295408787) (lf 9150539909450900865052) (lf 14295408787) (lf 14295408787)) (node (lf 4228309031) (lf 112157300195382) (lf 4228309031) (lf 4228309031)) (node (lf 794701) (lf 125352782151780) (lf 794701) (lf 794701)) (node (lf 3227975) (lf 7453151215494289850380) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 8412580081105698816040) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 8265096210403906191418) (lf 6778691653) (lf 6778691653)) (node (lf 131407143297191) (lf 1130496974890811412) (lf 131407143297191) (lf 131407143297191)) (node (lf 810733698323546123) (lf 7231979445490303877146) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 8412490009117514285188) (lf 8412580083304722071596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5167996997) (lf 1008911878103760960) (lf 5167996997) (lf 5167996997)) (node (lf 132507057660081) (lf 1103478676869480486) (lf 132507057660081) (lf 132507057660081)) (node (lf 102263641817146) (lf 8191327250706466537534) (lf 102263641817146) (lf 102263641817146))))) (node (node (node (node (lf 1204359) (lf 112159246467148) (lf 999907975907491910) (lf 1204359)) (node (lf 57727112241189) (lf 963864886713696300) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 1103490771766001706) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 8855247889082935050268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1116991671688183860) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 9150611998930776129622) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 134704133898320) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 9150620974244193681436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414162721943142426) (lf 117656200593462) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269275294) (lf 1103473177297993736) (lf 123160269275294) (lf 123160269275294)) (node (lf 3457381) (lf 7969876222341210996748) (lf 3457381) (lf 3457381))) (node (node (lf 1843357) (lf 1080956277062582312) (lf 1843357) (lf 1843357)) (node (lf 1035941177349128326) (lf 9150620990736868098106) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129454227497) (lf 1130511268676403222) (lf 62129454227497) (lf 62129454227497)) (node (lf 92365016858635) (lf 8191246171619522560036) (lf 92365016858635) (lf 92365016858635)))) (node (node (node (lf 4630683653) (lf 117656200593419) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 954862082686631988) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040845519) (lf 8486529206778466173004) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 1130517867491098672) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187981) (lf 8264979100320919928860) (lf 1187981) (lf 1187981)) (node (lf 106114751766673) (lf 1116991672091082804) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1080990361923141722) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309867) (lf 7231799291609604079624) (lf 3309867) (lf 3309867))) (node (node (lf 50029725442067) (lf 7084360464600666636328) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 1080989262411497526) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789635) (lf 1130525561388253192) (lf 15369789635) (lf 15369789635)) (node (lf 3441009) (lf 7969930269934786052116) (lf 3441009) (lf 3441009))) (node (node (lf 15235063971) (lf 1080956278002286632) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 7896161332227578953792) (lf 5436383241) (lf 5436383241)) (node (lf 15906676941) (lf 1130511268944838682) (lf 15906676941) (lf 15906676941)) (node (lf 98965106933812) (lf 999890383721447462) (lf 98965106933812) (lf 98965106933812)))) (node (node (node (lf 1237127) (lf 123154363039840) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 7822284277342989189172) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322190992) (lf 116556688998484) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007277) (lf 1130534361105285182) (lf 2007277) (lf 2007277))) (node (node (lf 14161191059) (lf 918820091930968092) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1008911876090232886) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454570708) (lf 9150621011627589025888) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391803) (lf 7969876220142187741192) (lf 3391803) (lf 3391803))) (node (node (lf 15944730714125) (lf 1080956277062287400) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 864793389076840506) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1130514566540247052) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3416479) (lf 7674728322658879438870) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 94565113970732) (lf 99517413531813) (lf 99517413531813)) (node (lf 99740291233317385855918090) (lf 1008911876090445888) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040902862) (lf 1103490771363348516) (lf 16040902862) (lf 16040902862)) (node (lf 125353386082358) (lf 7674728344649111994430) (lf 125353386082358) (lf 125353386082358)))) (node (node (node (lf 81000833945388945089052676) (lf 756690505345335324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8265096207105371308084) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704818709) (lf 1117009263874359380) (lf 5704818709) (lf 5704818709)) (node (lf 3178761) (lf 1103500669249847366) (lf 3178761) (lf 3178761))) (node (node (lf 12147990677) (lf 1008892084881145884) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730988573316399126) (lf 963886874261880886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 630813) (lf 1117019159479009382) (lf 630813) (lf 630813)) (node (lf 3162443) (lf 6272586616372495335436) (lf 3162443) (lf 3162443))) (node (node (lf 1564831) (lf 9150449844055423057960) (lf 1564831) (lf 1564831)) (node (lf 125908377247941) (lf 963872580879171642) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 1130512368053829652) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 864776894657298443) (lf 8191264180520473935898) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 9150611986836148224064) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124760752) (lf 1103490771497566246) (lf 132507124760752) (lf 132507124760752)) (node (lf 954868683179196480) (lf 7674737355146901635140) (lf 954868683179196480) (lf 954868683179196480)))))) (node (node (node (node (node (lf 548871) (lf 1008911876090232843) (lf 7969930296323065118788) (lf 548871)) (node (lf 88859811120685952419553286) (lf 918828889097732140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724033677) (lf 1116998268758081600) (lf 114912724033677) (lf 114912724033677)) (node (lf 1666396739890462770) (lf 1103500667102363686) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 774704907479523460) (lf 7527046286976412385308) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1062946280693907620) (lf 9150539922645040398388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 1008923970718351446) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 138001997692998) (lf 3195149) (lf 3195149))) (node (node (lf 99516339626117) (lf 85770363420700) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120705079) (lf 116555346772022) (lf 8120705079) (lf 8120705079)) (node (lf 69825498701911) (lf 136347898544234) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490135) (lf 7969732107153134878732) (lf 3490135) (lf 3490135))) (node (node (lf 12819095703) (lf 954855486019764264) (lf 12819095703) (lf 12819095703)) (node (lf 954875284410613892) (lf 102261695660090) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 1130525562193559572) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026906486007955484) (lf 6494001601647080685604) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1597603) (lf 963886877550231636) (lf 8191327260602071187536) (lf 1597603)) (node (lf 7046766631) (lf 1008900881645305900) (lf 7046766631) (lf 7046766631)) (node (lf 7449731143) (lf 1035940071327088716) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 1130522265135022122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 954848888547098652) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 9150593965840568942644) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571270) (lf 1026943867054456922) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162395) (lf 1130525566756962392) (lf 3162395) (lf 3162395))) (node (node (lf 10134659209) (lf 1116978477951549468) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 131948912263222) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1130500272620437512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457383) (lf 7969930265536739541004) (lf 3457383) (lf 3457383))) (node (node (lf 1843345) (lf 8855446054063609479208) (lf 1843345) (lf 1843345)) (node (lf 5973270597) (lf 1080966173606936634) (lf 5973270597) (lf 5973270597)) (node (lf 66528037642281) (lf 1103500666028621846) (lf 66528037642281) (lf 66528037642281)) (node (lf 837764092583575563) (lf 792724800862027814) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 10000375941) (lf 9060565082) (lf 10000375941) (lf 10000375941)) (node (lf 96768366002340) (lf 1035926877187260468) (lf 96768366002340) (lf 96768366002340)) (node (lf 6510223377) (lf 1035940072937799756) (lf 6510223377) (lf 6510223377)) (node (lf 16712130791) (lf 134701986414640) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940553) (lf 7822284264148849655836) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 102260621656118) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967257) (lf 8456585306) (lf 8120967257) (lf 8120967257)) (node (lf 3522861) (lf 738665112659066888) (lf 3522861) (lf 3522861))) (node (node (lf 85232590957989897477251082) (lf 9150395800859894513704) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819316894) (lf 1117019159478976566) (lf 12819316894) (lf 12819316894)) (node (lf 57731139018789) (lf 1130485979237498892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424627) (lf 7010501420816051503126) (lf 3424627) (lf 3424627))) (node (node (lf 15235113123) (lf 7822230229749414133804) (lf 15235113123) (lf 15235113123)) (node (lf 5973352457) (lf 954868681233039424) (lf 5973352457) (lf 5973352457)) (node (lf 62129856929895) (lf 1130525562596212762) (lf 62129856929895) (lf 62129856929895)) (node (lf 98965107228724) (lf 855777394668585002) (lf 98965107228724) (lf 98965107228724)))) (node (node (node (lf 9740061023700435124228) (lf 1080990361923141643) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12483649698) (lf 8486367063997741006900) (lf 12483649698) (lf 12483649698)) (node (lf 5839167571) (lf 1008922873220038740) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563509310) (lf 1130517868833275972) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7748434236364146507923) (lf 9150503880653881835548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1116998268757737526) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 9150666047623862812768) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211583) (lf 891787499989942280) (lf 3211583) (lf 3211583))) (node (node (lf 10537312397) (lf 8264979106917989695528) (lf 10537312397) (lf 10537312397)) (node (lf 14161633475) (lf 9150449853951027707962) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1130525561656688652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473791) (lf 8191291199919214952470) (lf 3473791) (lf 3473791))) (node (node (lf 125905424130181) (lf 837764094731173932) (lf 125905424130181) (lf 125905424130181)) (node (lf 13826097355) (lf 1116998268757950528) (lf 13826097355) (lf 13826097355)) (node (lf 62129454063665) (lf 1103500666968145956) (lf 62129454063665) (lf 62129454063665)) (node (lf 9060728886) (lf 7969885257028256448574) (lf 9060728886) (lf 9060728886))))) (node (node (node (node (lf 548883) (lf 105560230330375) (lf 8781650085962545086532) (lf 548883)) (node (lf 1035920284480454790) (lf 954857685043019820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062963875027697804) (lf 1116998269160849472) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007251) (lf 137999850209318) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453707908) (lf 810733698457960476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3288719403) (lf 8412679166894570913844) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587159) (lf 1117010363385856086) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211535) (lf 1130522267282505802) (lf 3211535) (lf 3211535))) (node (node (lf 7822230220957683957892) (lf 8855446047466539712540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120606761) (lf 117653784674358) (lf 8120606761) (lf 8120606761)) (node (lf 105785658228184424664121374) (lf 1103463281693196296) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244383) (lf 7453250294686092181516) (lf 3244383) (lf 3244383))) (node (node (lf 12953313437) (lf 8855392010868080934952) (lf 12953313437) (lf 12953313437)) (node (lf 1630279) (lf 8412724206189379584058) (lf 1630279) (lf 1630279)) (node (lf 7584161895) (lf 1130488178931875862) (lf 7584161895) (lf 7584161895)) (node (lf 1116978477548142603) (lf 747687705076613156) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 8781650092559614853200) (lf 1409359877)) (node (lf 57727649128485) (lf 9150611975841031946284) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966989007) (lf 112158642487372) (lf 14966989007) (lf 14966989007)) (node (lf 2007221) (lf 1130534359763107882) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 1026906483658768412) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 9150611980239078457396) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061472918) (lf 1117015860944044122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162407) (lf 134705073422430) (lf 3162407) (lf 3162407))) (node (node (lf 14563860617) (lf 774711500924616744) (lf 14563860617) (lf 14563860617)) (node (lf 69823216705591) (lf 1035951066443415606) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 1130512367248523272) (lf 15101272273) (lf 15101272273)) (node (lf 3391851) (lf 8191120062033862934548) (lf 3391851) (lf 3391851))) (node (node (lf 1335331) (lf 8855464068462118993960) (lf 1335331) (lf 1335331)) (node (lf 7047094343) (lf 918839883140268096) (lf 7047094343) (lf 7047094343)) (node (lf 1630363545429098570) (lf 137998776467478) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 98965106638900) (lf 7305793449980110340134) (lf 98965106638900) (lf 98965106638900)))) (node (node (node (lf 13221666949) (lf 8456454155) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 98964502659124) (lf 1400875) (lf 1400875)) (node (lf 132505178595533) (lf 963886876946251860) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121032793) (lf 1130512370872401982) (lf 8121032793) (lf 8121032793))) (node (node (lf 1204243) (lf 8412580074508629049372) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 102261695397942) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 136904298930391) (lf 8486529217773582450784) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309873) (lf 747672311913824264) (lf 3309873) (lf 3309873))) (node (node (lf 102814874558611) (lf 954855485616865320) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575601) (lf 8456585270) (lf 12953575601) (lf 12953575601)) (node (lf 1603336999258325028) (lf 1130494775330652172) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408249) (lf 747680008495218710) (lf 3408249) (lf 3408249))) (node (node (lf 55528894308389) (lf 837764092583657516) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101532535098593296392) (lf 963875879414054976) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 69826438324303) (lf 1130494776941264932) (lf 69826438324303) (lf 69826438324303)) (node (lf 105557411676171) (lf 7453340386469849055280) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 106507) (lf 9060728938) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 864790092957876276) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 1130525565414785092) (lf 3227907) (lf 3227907))) (node (node (lf 10182981046450943836164) (lf 8412670146501176623132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134152566751380) (lf 112156226453558) (lf 134152566751380) (lf 134152566751380)) (node (lf 745549) (lf 9150621013826612281444) (lf 745549) (lf 745549)) (node (lf 3408193) (lf 972852293282758664) (lf 3408193) (lf 3408193))) (node (node (lf 4228112411) (lf 7896071247040891846696) (lf 4228112411) (lf 4228112411)) (node (lf 6778560579) (lf 918836585679126586) (lf 6778560579) (lf 6778560579)) (node (lf 108203214755541699262988326) (lf 1130485979774369812) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 756690508365234204) (lf 7674611231267590848538) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 125906229436549) (lf 7822284272944942678060) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921925) (lf 1008911876761583680) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792259289136) (lf 137999715991588) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 864793387331960843) (lf 8191264200311683235902) (lf 864793387331960843) (lf 864793387331960843))))) (node (node (node (node (lf 1204357) (lf 1116998268757737483) (lf 8781587036667273412678) (lf 1204357)) (node (lf 26940786663461) (lf 9150539918246993887276) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 8486457149184428113996) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130507971483648042) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 810733700873879580) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 1026919677798596660) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 8855446079352376918102) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 1130534361910591562) (lf 3178773) (lf 3178773))) (node (node (lf 10256777044239291965458) (lf 9150611967044938924060) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1414164371814629418) (lf 117654858416182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123160269340878) (lf 1130488177992351752) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375461) (lf 7969786150348663422988) (lf 3375461) (lf 3375461))) (node (node (lf 15101075615) (lf 1008898681950912552) (lf 15101075615) (lf 15101075615)) (node (lf 127008023044291) (lf 1026922978078392378) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274537) (lf 1130500273559961622) (lf 7047274537) (lf 7047274537)) (node (lf 837761893560287243) (lf 7231979450987862016036) (lf 837761893560287243) (lf 837761893560287243)))) (node (node (node (lf 2483134469) (lf 1035945568885194763) (lf 2483134469) (lf 2483134469)) (node (lf 7046832169) (lf 837768490630168628) (lf 7046832169) (lf 7046832169)) (node (lf 16040714443) (lf 8855446073854818779212) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 1130512369932877872) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 1116978477548355612) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766697) (lf 1116991671688314932) (lf 106114751766697) (lf 106114751766697)) (node (lf 5973401685) (lf 1117018059967332442) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 138004682096744) (lf 3195179) (lf 3195179))) (node (node (lf 1777801) (lf 9150359772062875484200) (lf 1777801) (lf 1777801)) (node (lf 96114251527134608856825886) (lf 123153758814262) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1130517864806744072) (lf 7181475939) (lf 7181475939)) (node (lf 3309935) (lf 882786897804951572) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 9150620980841263448104) (lf 11208532131) (lf 11208532131)) (node (lf 7047012361) (lf 8855355995265201438784) (lf 7047012361) (lf 7047012361)) (node (lf 16175177957) (lf 1130496975293464602) (lf 16175177957) (lf 16175177957)) (node (lf 864790088797028363) (lf 8191291208715307974694) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 319495) (lf 1080987064931844192) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 837768493851426868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132505178579089) (lf 116555346821204) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712106200) (lf 1130522266477199422) (lf 16712106200) (lf 16712106200))) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 954868679756480566) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 1026943868799320160) (lf 15101272277) (lf 15101272277)) (node (lf 3522871) (lf 855758702970912776) (lf 3522871) (lf 3522871))) (node (node (lf 102265051635858) (lf 1026913080728535080) (lf 102265051635858) (lf 102265051635858)) (node (lf 5033746499) (lf 7527136375461634375738) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 1103489670241091596) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3506553) (lf 8191210135125922136086) (lf 3506553) (lf 3506553))) (node (node (lf 99517413499043) (lf 94564040228908) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 8855401031261475225664) (lf 58829979639883) (lf 58829979639883)) (node (lf 16108085478) (lf 1130507971080994852) (lf 16108085478) (lf 16108085478)) (node (lf 6040240139) (lf 972874283515314224) (lf 6040240139) (lf 6040240139)))) (node (node (node (lf 1155085) (lf 756690502929416220) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 8486421107193269551156) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1130514570432561222) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626131) (lf 8265105201110486532124) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 1080976068271767606) (lf 4228309015) (lf 4228309015)) (node (lf 794653) (lf 9150666049822886068324) (lf 794653) (lf 794653)) (node (lf 3293511) (lf 7674512144379207122956) (lf 3293511) (lf 3293511))) (node (node (lf 6375858207) (lf 8486367057400671240232) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8412670162993851039802) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 1130500273425743892) (lf 135805189808295) (lf 135805189808295)) (node (lf 85770967105564) (lf 7453340374375221149722) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 8412526037914533249156) (lf 864785693569187884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 42336231399437) (lf 8486529200181396406336) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990160) (lf 1130500274633703462) (lf 132507124990160) (lf 132507124990160)) (node (lf 1080966172666970123) (lf 972881980096708670) (lf 1080966172666970123) (lf 1080966172666970123))))) (node (node (node (node (lf 1335431) (lf 112156226453515) (lf 8781650087062056714310) (lf 1335431)) (node (lf 3288670247) (lf 1008900880974168108) (lf 3288670247) (lf 3288670247)) (node (lf 5302214727) (lf 954875279644983372) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 1130512369530224682) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 9150395794262824747036) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 98964502954036) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 1026938371241181270) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211543) (lf 138002668781648) (lf 3211543) (lf 3211543))) (node (node (lf 14429642899) (lf 1080949679992946716) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078634) (lf 123151745499190) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926440472734) (lf 1130494775062216712) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3539301) (lf 8781532961585907662860) (lf 3539301) (lf 3539301))) (node (node (lf 12953297041) (lf 1116985074618417192) (lf 12953297041) (lf 12953297041)) (node (lf 1035945575395639430) (lf 1035930177333149754) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032805) (lf 1103490770423824406) (lf 8121032805) (lf 8121032805)) (node (lf 1008898684568207400) (lf 7969903257133114802212) (lf 1008898684568207400) (lf 1008898684568207400)))) (node (node (node (lf 9463472261) (lf 123154362794074) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 963869282075590708) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 9150611993433217990732) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 1103500667773452336) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 8855274910680699322396) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 864793387331960886) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120901719) (lf 1117019159478976602) (lf 8120901719) (lf 8120901719)) (node (lf 3375405) (lf 7674521149379438624776) (lf 3375405) (lf 3375405))) (node (node (lf 50031738724379) (lf 8264952085320225423400) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583390) (lf 1117018059967332406) (lf 105565935583390) (lf 105565935583390)) (node (lf 15369789603) (lf 134699302060040) (lf 15369789603) (lf 15369789603)) (node (lf 3457393) (lf 8191291198819703324692) (lf 3457393) (lf 3457393))) (node (node (lf 11476983971) (lf 1116985075021316136) (lf 11476983971) (lf 11476983971)) (node (lf 7047159877) (lf 954868680159297600) (lf 7047159877) (lf 7047159877)) (node (lf 15906676909) (lf 1130512368456482842) (lf 15906676909) (lf 15906676909)) (node (lf 1008905281637974068) (lf 1071947978162110502) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1368199) (lf 123153758814219) (lf 1368199) (lf 1368199)) (node (lf 102266125508770) (lf 7896071253637961613364) (lf 102266125508770) (lf 102266125508770)) (node (lf 1080978823360118928) (lf 8412724220483030745172) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16779215084) (lf 1103490773510832196) (lf 16779215084) (lf 16779215084))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 1026926274868150326) (lf 12148170915) (lf 12148170915)) (node (lf 6376087635) (lf 1035951068054077536) (lf 6376087635) (lf 6376087635)) (node (lf 3440955) (lf 882780300735184904) (lf 3440955) (lf 3440955))) (node (node (lf 1946378253) (lf 1116985074618122280) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 8265006138411358617658) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 1103496267310956556) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359103) (lf 7969885235038023893014) (lf 3359103) (lf 3359103))) (node (node (lf 95119098552453) (lf 1116987273641377836) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385788735498) (lf 1026926274868363328) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1130512369127571492) (lf 1974385) (lf 1974385)) (node (lf 126450682740747) (lf 7969876249829001691198) (lf 126450682740747) (lf 126450682740747)))) (node (node (node (lf 81000834017446539126980612) (lf 8264898035527627112476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 8412670159695316156468) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 116556689129556) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 1130522267014070342) (lf 3211529) (lf 3211529))) (node (node (lf 14295474325) (lf 1026906483659063324) (lf 14295474325) (lf 14295474325)) (node (lf 4362526773) (lf 116554273030198) (lf 4362526773) (lf 4362526773)) (node (lf 12839366270349736509468) (lf 9150666050922397696102) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3195211) (lf 7010456379322219577356) (lf 3195211) (lf 3195211))) (node (node (lf 1826975) (lf 864783495888109608) (lf 1826975) (lf 1826975)) (node (lf 117111747289221) (lf 963872583295090746) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108012517094375590) (lf 1130514567077117972) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 954848891969896476) (lf 7969930273233320935450) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 56628540153895) (lf 7896125292435443646508) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912724082829) (lf 1026926276613275712) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506990543024) (lf 1130512369261789222) (lf 132506990543024) (lf 132506990543024)) (node (lf 963875882433953856) (lf 7969885260326791331908) (lf 963875882433953856) (lf 963875882433953856)))))))
set_option maxRecDepth 524288 in
private def p31398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43dc6aa80af235d433e0c090cea35f46b4029826900ce19f433f87590eb61abc34c90c91bf2055c6aa826f04da375c11e8e3082af19648d58d7901da056c0aa81570142005c04351ab8cb246aa8d6c659005a00bc6aa8d79235703640b28156a18b19648d390c5235305f41a150c5869e09a46dc826d04d635246d980492189469e32c8183221605528d2c2d9065e0c62023c0bd008d1d7e3b0875f213d468e6db85ad1b81468610f8e00a0cb087c6da4a23a0ca345a50ec21f1c15283651a8a23143a283424c83d51ced467e32d905d087a46762ff85d8a33708dc75851998c36184c8cbc57f0bb9465621880aaa2fb1094210917ca32708b46e7519181764512876c0d921d9460e08980d501a235c28b6d18322da35428c7ce212106387a8c6c0572192081c2b48e1ea3171d2c3585189822636528c3c0b5016234328c2c2170442346a8c1c27104da3742340c74b0d0143d602b822121e946062d68e00a2ff108c213917d9c02420c6ff517b80aa0274887811ca2f3123424c85211c1545de05c809c8db71d8436d517586b6104a8b9c2f9168545c684183e71ab60ffc73d516f8926322a8b6c26b1a9945ae5a78b4b0b962d0a8b4ce010ad239da8b3c75b0d0d430686082b0a2cb15a42b28e86a2c7412438b51619cf6454474d515f9ab645446b350e58c0e439438b515d8b96171c663515b818245660248086a2af04ac6915155885a02aa8a9c12b1a6541fe83f86b0a2a310e4895514f8b9233028a6c68d0eb21a128a5c0c1080e4526025808aa28f02c413882b0a28b00fc04351438cb22e7c2e48b98a28300fc0208168a1c710ac871513f8846109c73b513d8d22027289dce2d0c9e389a89cc05700b237fa89bc1af04cd44d60da8202a26744cc10046778cee1aca899c6b301aa19da898c253173544be1ab8499072544b60118266a257129429051298aca3922893c12b1b2d449630d86130af5448e71c90831c6d44862d6835709ce0f7a88fd0831d0544766df90831b81446e033800102250ace159809ca233010c03651178d0e44563ad86caa227443c04e46cf8d9e0272888c05f00d9443e350907f8e961a42367c6930cef41fc08942b38d2a0acc33b86cea21b0edc72446d980e201cc6db404782ce011a189c05505d20c4c08986d90eb21a7285fc067013a42fc33e50c5817a4312885c19b068544260be80aa9bb7376c68d83ab1bbd441e32c9102a20b0a1c881c1bf04cd44062b08392a1ff420415750fd856e01b287dc215041919a633490c31d4642e40fd50f982da044a87bc16321dd43d60178066a1e708fc0364701851a1ab60dc82668ce73acc336c41721c1001e0a286a90d5a19b4339868f0e02027400383daa1e305f432c834f068543be32c8154a1db060c85550eb8d461cd435950e98226019c873c69d0eb219f2872c7610e85438e1ff83e6a1a305f486850e1a0ba3a8a86fc0550225437632c8346a1b71a940da820121b319dc35a50d7a10612c286ac7630e5f1d7439750d38d6a027433b8694a1a319641a150cf8cb2431a866c65904c5432e0ce851c83f7417475941f383e600640fd50c9836a0802863c0df02b143160cd8086a1870abc860c09d0d9242fe3ac868c8cd302e415786c90cd21a3404e8417083224e285ec659217705f41a34047808e021a85cc425084224e674590831d2d24c632c80a5068d24b630e8613127224bc2858505125a24c426884aaa16f017c85ac1b70419118e23186648e7f184c30586528cf319e439f50b38c661994825d04b0ca142c600d802703e142be022905ea15b079477150ab8cb20562854c3590a360e7421c8530a14f184c30586548daf19642ee80a9068519ee33d86d6a14b18b42658654838707040e18626a147136484850a18c5a197a84fc6330ccd42763208391093506ee0dd8028a137192431484d30ca9426631f8666a12f03f431482dd05dd4256316846d099a03fc24250938c5a0b7408282eea02f172c1c89016a12318a432a47478e8e181a847c6290c8e194a191c65906420c8c17182608da71d4c36942c7858e02aa846c5bd06fa102a845c66308c717a43af87610e71116e22d80a308c5422678e82711fa5421e192908583720982257c361095d420e219836107d53b8e31782ec9dc33b8477483af1dc53b867738eeb07663b82840c6af0eb21b22192c65906493b9e1e283ad1dcd41fe39a86a2a0fb0b7417641bd814e00a20ddc1bb037a189a83dc06108660e6a83cc43507d541de3248516a0eb17dc839c43d015541c682e9064a0df027c05281ac8caf18a432b506d8a5a10bc230506b8cb22e92834c05b018a090c036506781920b3a257c43307c512a625786170951419669984e71a79418e31781e50abd41661ad90588a3710b403083590739145e28d80a90a2d41862168460a0bf016c063806ca0bb05fc296842f0a39416e02d842d073941661fe905788560f8a82ac42d0735414e0f781db0051414630e860f0cbd413e3a787198eba1c62826c5c10cbd412e3a690498ec21d7a823c46f08e200a2822c2a90bdd410e16c8329062d3fa67fc8fe90ad23eaa820c1bf042540d625d8441206940fe25f84c717a140f625f84c7162140ee81d83070622255425e8950a07740ec1848ad9097a2b7281dc96f097a25ca81cc3070622257281bcbd909762fca81ac3910799) (ReplayFast.packedGroup 6 0x1d7436e49b983060d0a4d2c0c500d91a2e389868a92d736cc498c0bf05060b223f0c0bf0506456233ac60b0c3e0bba0aac6bd00261c4c33a41359b5619846d8411982aa24c409a832f0fc20464305861f05de0c0455c486f8c261874258812d094d055609a8b95221619645a78b2510de066c0c981a902aa2cc42828dc70a3a417421c89439b860ec46df486f90de04d45ca910b0cb246c468b486f8fc204d45ca910b0c16187c32c861d0336064c09b88b302aa0bbc2428d71149203ac58347e18cb246e409a81311a2e24c43f08119042a089411889428fc321bc19787e0928726946d94931926225ac6c781251285266e2f985d892d719644b5817902a925ae0b089438cb2182c30f894305de295a4a1c659159e0c0408c49318cb22b3c17b81358cb204d44988ace826b250c49887e102320854305861f0c26196430e896b14920bb417790ed216a36d41128d17068e04d4093818b1b8a12ac6c78dc709262c5a4b5c93102320b5c18c86e50de21dac1878b4d169e182c309865509a6136c58b82511661250e498894315c619648d88dba9263266c08c860b0c3e19644988dbb02f225ac0ac80d905dd24c610a893121ba060c0c38d8f05f2269685a8db49337182c30f82ed12d70464305861306120c048df495b89d62a8a4a1c1190cb20d241a0860b0c260c441828b4d169e2c9432a84d309b62c5c28b850b1cb10466305861f0cb204644cd897912d605e40ac80d912b60bfc177894292d704644dc865912d6266c4bc832b235236ea4cdc659180a266c85d8dba933704644cd865902f205540d184eb1349301632c811912d630144dc47518ea61d42602c32f12b527766dd90cf1b311b2e38387150ed1046608c8157217a1b2c60249cb8cb2099a365d06b0d9619640bc815921ee008c06c82670c16187c32d828913ee0bbc4ee82ff13951b2e7188659069205e40ac815521ee008c06c815b1aaa35e403780b1006a01ec343875b0d960abc14791b584ce385a835d1b5172b0d2432c8b95238241aa8dac3512217196488551838bca2e8251ac65913d228d419589f6a2172e545b24c0582ae42f41a881571b7242f46dd8659221642f45ca8dba9697015c32c90c9040244dc6db4157823243c40ab8b4b1b76301415b8b94980b2d2c6dd8157146a0cbc4ee4b95972a0ca41978c08972b2d3c1958ae29697433c32c91b102ae2d2c15d8a3513ba27dc1958b951b312d2e30981570c16186c32d8b4b15c63014604832f1b320be46fc823d0ca6156472d8c070b322fe25a5c15716960cac1948b4e9697184c3058d99172a27748c181e10ca6396c59d8b4d0b322d2a8c1c60b0c3e184c1768a49061a2d3432a84d909b6434658384f316612e56305861f0c260be417f83071bf208f417691be82af182c30f865920d627a415b8b6521a2055c8678acf065a366417c82ff1bf2295c11e82ec82af470c6dd4119a36a469c8da91830cb204645ca8157236d2e56305861f0c36196c32c823d1b660bb42ac8b9514ad46de6c786591b6a0be456751b5823246f46dd865904d2182c30f91c316ca098c6db91c5236a36cc176826f14ae46dc6a451c58cb22b3a8e1d06b0cb247061968acea37b182c3098659159e46cc5b283070ca62e8a8c1c119217a460c8de4b9583a22e528c1c269219a41ac32c835116ca2b3c1968e312306385a8dec119217a19646dd8db906a2442e1a58b6499eb114c2fd42db856a177c2ea42518c7a141c3334119a17a04620abc187068d04660ab8cf51b76433c6cc805504d2433470b8251221637e486486b50e261a945928b4f023242ac0b581851cb2142c08d411999ea055c6dd90cf1b32015413490cd1c2e09448858df921921ad438986a5169e0b6c37286f10ed6033c089811902ea18f4333510b84d2433470b910b1c62460e1369182a217182c30f861b0cb608f46eb82ed0ab229240e88b3a82af33d488590cf234e36648e091bd02ad47068d390cf05f2366234cce51084639720abd0cf234e366402a82690c16184c32c8df92382375c11f81b7047a34a413286531c6246b470b80b504da019c6aa867f23561d6c6bc869901a2055c17f8303180d47068e081792155470630f860b03920bb48d3861301b235e41748a69060e46fe3298ab6a37b469c134865905f20d446fc8179047a43dc1318dd71aaa09bc70b518382f243dc6aa510b99ea431685e8dba99eb09a432c8cf5218a442c1348659219e098c17b8d94a18b33d432c8b4f065643148c151bb835e099216dc2db19ea0c7416c82d72306182c30f865914920bbc8dcc17901b205628c1c2690cb2442e1318db699eb0c9c128910b19ea2d3c199832b2372182c30991bb048608f468b8db50ca6372402990c9169a1ad432787131b8a1a9409681332306363a8ddc35115c546e6134860b0c3e36cc1378d4905da46e28dbc269236d46e652491b785d2011c6b84cf5a2160cbc1948c0919ea46d61938351047a0bd46da4cf58c16187c30d865b1b663b8c55c81d10ab233d2885d10b065e0ca460491b38cb246c60bc819b02a9442e5a7832b0cb243165928ae302f205540d184eb16610b6e18c831b05b60b6416b8251218a46c48d38d17018609a48788db904da35248a2865902fa442a8d8c2691b7634a48d78d550176058c8a251af84de09b46eb82431c6143168628dbb02f2)) (q (ReplayFast.packedGroup 6 0x2a4748908307d63a0c1ad90d2a3db10a48f651f18cc20354273814509ee143a8f6c42702fe435a8f5d0831d21440688386d902d6436e0bf8dbb1cba385c72c817b21b6366404e80d50d1e1d6c35486ff220216b4273814523cf13f41ee510182d6436c04e86910e961bd4880513fa27e3a2c20f8e96a39b39640c48d98a3931a3404e51c7a1c639428e2d1db0526385a159c17b056544ce05485d90bba186c30985f30afe3a6c84184171d21447e36c8db7036a25aa88ec421084a447286dc421084a39448418e4e853f436c14f82a11bf1436e709829d1cb9435e88f8e90a1a70eac737508189ce38e2334ce171c4219842738cc08a1316b45c342b382fe0acc0bc816b00a619646c78d931b5601c428491c50cd2365413380270372364410d90811b620a7c869896b016a02bc8e38d96a1a702a405285610ad20e746d05081856605e46c7817f1b5602a432c86691b2a099c6c981b91b22086c8e2850900e205ac02985dd0bb21584862896b053a42024b5d0d3040519a6159817f1b5647146c9850902f2363c038816b0152014c14b896b1b6217742ec85610cd2080c35a87130d2a0274862c0b5016e365c2f98da492d70acc0bf8dab02f2363c4b58da309ce16b46638661210342f46cc496b8152420c1f58da106b60eac6ce46af844a080a334c2291b5d142632c81af036a099c6ca42b38566142486282fb044a1abc334896b015e05fc17d829d02d6014c8408e451ace46f487690db1c51420606a82fb053a02a4029865921ae0c543748207040215840d781b10bba099c6ea8dd11c5e354433087e1031e2ba2374c16b0d6a1ac4389874b0d4a1ba408e83390a0e142c5b48197163d25ae17d8225053a05ac34146698566142486282fb044a1abc14e8053016a25ac334817f1d6601c414e8659210238a418a8ac715a647b4567508182d602a432c826704c6009c13483eb2186108c748466980a60a7417d8225016a25ac357807102f205ac86b86690cc210a48e446698cb219a48df826904c525ae05485dd0bb215842ef9081040d1abe14e817902d602a48be8b4b0d5e1ac43ac874b0d921ba419c86611b9617642ef896b1b7202d415a496b815217640bc85f312d5435e32c90d7158d4316159822502f242f46dd91330565420684082b48a1305e428490c50566089428482b3217a44ce17c91328e8b1d743a28606a26747840b58053226602a432d865905220a5c14f8e311c2e39741338263237a17640138d550be60aec1f58e53081e39441f9894c8a130acc0bc816b053a0bec8e68b950a1245f40bf91e723d639148f7c0b50d0547b60b580a923da081c35a87130d2a02741eb85cf1d223acc8419198a3db02a48f751eba3ce0bec14e816b0152014c32c91eb15a647b438986b5040e47be2b085cd0bba3aca8f6c0530d4a43b28f5c071053a014c32c8315027e38a41338263237a06bc1348d67040202bc016868b80f61a2c35a51e98cb225841958948a3cf08a475851e5836a0c541348254a2fb05fc6e34509972a0bec8e6829d069204440bc86130cb21874280917d0a120cac282850b15922b14255852f12d737241e48dc28a1305e40b580530cb61fa48f384930932140c2848dc51b7e2cdc84191e50a5e370404e83d50d222bec3a5840f0d6225ac5a551e78fd21404088817902d6014c309865b0c3a2c7425584b12106370421083d515f6479404e917b0d2200343a586b1040208244b585610822146c20751e5a10605e405480a1016a02bc05b8db91a92370c8de852f234611842f98dcaa2fb473486b832b027e063445c50d78cb22b4c282819515910ace08881790152184c32c861d1b6a42f40bf8df91c160acc5ad84e71c02420c1f58dff0962009c24c82671be60c54562832d16fd2d6e32c91cd06520cb45c642b382fe382c8be90bd1bf205e46da807102d602a4029865923ca384c2ec85df16b637cc1338263004e09a41f58e0109ce2da415f8df7016a0a4c1594b698cb22b6c5f4832f16b92d6e0bf8e0b022242f46fc81791b6a184c32c861d062a064c5b48b5d09ce142c70090d716b547960bf8e0b217a37e40bc8db50cb219848f28df3062a064c5b451e582fe382c85e8df90cc205e46da80a90cb2099c01383eb1c02139c17b8b2aa3c7014c10d803100cd1b3618a83348d031a0436651e18cb206bc0da91b4a3bf15842ee51dd9c5e46c46f8496b82f20854110821b12d636e28edc299051e38c28ecc0a9083e108c7418eb323af15d42ee51ab8b5a3a426b9c02d005e353c8d58d72a3ab0a8471751d385ee39426edc0a900c6378484183eb06b6376a880c0a9014a394484183eb1c9e009c1a984992202084a8e8c49916fd446e17b8e16a1d30bdc72e468380a61a0c38986b50402003400190e88d07014c34186a52235473e21490b8a0ff41fc10351cd8cb22cac1958ac6a39746c471651c9813a0ce434987350dd5471e8de8d46a38b10842128da3210636828e1ce3105f6365a8e0cb9516c91af634a82550e261af26eac6591baa1ab470a51bfa37e372a8d8c1b9236146fe18a8e2ea37b196413e8262a373453404e51b79c2a0c5471851b18cb209ec132515981420b22885c6810d1143b606a8112a17701cc12a4c058ba6186c309865b180941ae0bc8158980b15e421685f6969b196c32c8ab984ce0a2a52bc7630dbb) (ReplayFast.packedGroup 6 0xe3c2588e171b2a38a471784990cc2324209ac1550c3a05fc309817b071e12c40be8111016e02bc05a82b3220e42d486291c7062a0ce43f084e7026a391219cc9310672359c8718e9a8673196419c49319ada438c75147e19d2e3a4433091fe826b0acc8838111015e02dc0bf90b502fa471c18a817b218a03540aa809302f21b641ab84e71d66359c2d681351bd608f43f0818f1261471e72c8e531aaa139c8e350c5a3e6351c8718da4a16b38a46a88e2309ce438c71041558c3a05fc309817b071e12c40be8111016e02d41599107015219642ec90c502aa42d490185f3236e479c72252038cb2394c74d831523cf12645be50b5822202d405485d902fe02bc85a90818be6354c72290e3210142d6088833b816e0cd61db8e9e82ab38542f98e22826b014c01881b302aa096a088c2b302f202a408881351b7e420c8eb91fc826b044419a81790566441c36c816b0152014c19d817b02fa05fc89090b5013a1a3c349875b0e6a1aa435b86ff0e2248248eb91e7028a480c09a51e7a412420c90692051d0e03540a483151ca216b48f352059b62481472e520d9c2e463c6ca8e2923e238ba904cda11c3e393c902c0d5062a0522901c145028e035418a8d989d0f36646d186eba1d20f7a19dc111066a05e415991070db205ac054805302f605f40bf8ddb2242367485a8315013a1a3c349875b0e6a1aa43758e870676420c8f984f101aa050a8f9cdab09ce368a8ecceb309ce24e219dd1071b3a0c547458e831b42198417b833a9d0f0acc0548111066a17648eb85f31d0e0f2473d51cd9b62108c6d15121a2420a6414d8e4f23ae3972890d1071c2e387c8eb90d28cdf1d2c3374187a1a6061a85ac0a9216a473c74191d923d542d62ec91d70be63a0c20d8e7a9bb7393c72c908309ce39426ced18f09ce38a2088c111240510962d68e50826b03546ca4111822204d48f9838f0566441c309861d02fa05fc86d8e171cba36746cc84b1093239442d684e71915061e70b829b1cb9044609a842523e605e415991070db205ac0298111030e473470b8e5d05360274347875b0dfe36748908e509b3b04d405483eb07560d6c72642598932045209ac42523e60cd40bc82b3220e1b640b580a500a6434c04e868f0d261d6c39a86a90d6e1c446ce920302f605fc09a82591bb6050c902800d01a6035412a8d6f04d242d40238d9104de351a6edc2b3220e0c546d7c3b11c4504d636c86591b5e2e340a480d5026936be8df83151b2a38a433084990a2109660ad81790566441c36c842502d6014c8f990d3013a480c0bf817b1b3a1a3c3ad86b70d520cd4052813f240a48246ed90b51b5e482c1348258a41702a4050865b010e023400d804b07d6102a6d7c61d0c260e3c25886591b5e35b419c8d469bb71874309838f0962196403b815d1b5e363419c8d6e84b305e415991070db2095412c81b31be216b46ed52099b3a0ed41d8920782663a62902c61d0c260e3c25886591c5e365419c8e28a16b08f485a5203a3e605e405491fd24030fac1d5835b1b7947461f683e69b5f36ac6c38d6701aa05740a14d9da3e636748fe81790566441c36c842502d6014c869809d0d221d2c35091d12402480c18a86591b5e06248808e909b5f0c5432c8daf2202368a6d7c1790566441c36c816b00a60274348874b0d4205ac0298daea40705ac0298eb3031236bc6d85201862a0e3c30986590c3a14040bd84b123fe19846d88e970932139c5be51ff8c3a1404309838f096219645c68b7f09ce12646d151fd8566441c0bc91fb8232468c6e551d59aba35b427383df8b5a0f7a8e8cd9d02f20acc88386d9084a05ac02991f321a6027434987350e2238bc6db8e2102d605ec0bf8d951c52126433084e70a21434e14c91d49b3b0acc88380a907a20f9c1fe8d9d0756386a6ced1f302f2434c1d58e751b7a198418a817b0a020e3c30986590c3a12c48e88d9ca1a705fc86951f9875636f2212d1f3084e10940bf8eb2a3ef12348fac0d5022947ce19a80a90bb217cc8f6c3b707623a7a86dc17f02fa396219ac33521b642f471850db8566441c19a8e1502f236e418a80a90cb2436c71b90831c72475c72591018b5a13945c350e985320c54007801102920f6412d50db866a44326d7c0d505ee044a19cc4990cc22dfa19ac1790566441c36c816b0152014c32d83350bba17642b085750bbe17fc21f8339052605ec0bf90db013a1a443a586f521d20edc7588daf225e126474a839306a60faa874c1790566441c36c829302d6014c04e868f0eb61aa40548dbf1d06387c6d08e87062a035411c81492182139c13691711ced436e32d85ff21b63a0c74384211cee41641e18e60a1b7109485cc3b71d610ce619a82b3015217742ba817d066f396c1db8e4e866b05e415991070db205ac02990bd238a436c88082b3220e42f48e290b9066a108c8f6433582fe05ec15990bd220e471488090b902f21b640b58053013a1a4c39a86eb066e19848be8e291b560c5417b8334866f05e415991070db242f48e2816b00a6027434987350dd605ec88083370672365418a8d8e867305e415991070db242f48e2816b00a6027434987350dd6440417b8338a17305e415991070db205ac02991bf02f605fc6d88eb32172027434987350dd643a419a510180a605e415990bd220e47141a59100a1a7))) (q (q (ReplayFast.packedGroup 6 0x173c1108e97247e38e25cac4e3027a04d418a83d7012a105428e8659172a06a45b25243a0ba39ea920c4530bfd48fe30d86130bba35342bf51f7871e107c20c913f21023a3209ac13d053205bc2718071012a014c04e86910e961a8409a84e51cee454421c91f71b4548ee04a92390a42123402991f5247545868b08da4a47b014c2b0896b044208a4724523b9d1645446d8519782de01c48cb516f80a617642ee85f30ac245bc74f5239887210f4745413589c6025427281350a3a48de1da83b11d1e14a4746413589ca138c2178134a46b0ed4756522b812a014c33685210a3a12341c983b50ac2177475185291d5919b6217843d1d4504f6271866d027936be04a83d1231e109c20c8e2f23ce388a336c43507d6009c32c8267086a0f446d7918e827b138c336813d083a108c90ad05d1d1904f633682a102de138c038809500a60274348874b0d4204f488383d31c3e454421c91f71b290f4e88383d31b5f025428e83b5076248521e9d107085e36ba09ec66d054201c40b78053013a1a443a586a109c60254914813d07a648cc2728e7722a210e49158da2a46702540298dff22a210e46c991f7a3ee148208dc0532386046c6cb43d3854201c40b78053013a1a443a586b10d1a1d6433e838f07a638048b48e390442080c001806687a701c4029809d07a648bc6fb52319c1214a4702522f8d1a1d6433e80530cb2099c0dc8dcf006208b403343d386ae014c04e86910e961bd404a86590ad20ec41c9848d0a4210bc1338e3d035e42d209ec07100a6027427180950cb246c48de826304ce09a400f81af027a35341e98e769a9b10e490643d38d1e1d6c335868d0eb21a1403880531bbe356c01883d2827b01c4029809d0d1e1d6c335868d0eb21a146a68031245a38046a78357027948b60298569043625aa6a6c68f0eb619ac34687590d0a01c40298de11a9a0d5c016813d827a01ea914c2a100e205bc029809d0d221d2c37a80951c4237cc9148e1f22a210e49158d94a453025402983570ad20e4c1d8848d1c4610bc290466d89c6477c74b866d1c5e441c7098327053e05bc038809524523a2c8a884391b6248ae29080d505f612348bd5229812a0ed41d88ead1d46489e21785290a39489634687590cfa38bc8838e1323c647728efc43d23be441c908d1d71c3e0edc71651df812a10f40b792112426477c90f9151243237cc70a8d9524470884910c2fb0d05487e90e8e771c3e105c0888e7aa43b0e3c20f84191c420444746521385260a746fb51df812a484421e816f00e2014c04e86910e961bd435892132436477c90b521b887a1484246816f00e2454490c8df3232e365290cc65b0bb21f842ff521780a619646ff8e1f1c6e099c11081af0405484e04a843d0a421234029921306ae477c1c952159c4614a47135213871e38840888134a42310f430d86130bba15fc907c061241b0324055519781aa0bec8bd44e389c6465c737d0831d060eac1d88e6f20b23a6a904c583240b15a45cc50dd812a43721e9cba500f60f4c09ec13d0025474613691d11749480e1ad91ff817e104a731c42b019a398c1f54e5da17a39725d3ce8b075639d25d2c02d00fd0a6e34a87130e6e3a5c14d91cf062a19842168e771d2e2e942ef85d10ac63a525d2c659174a186c3098ba70b8e15e45cf51fd85ea38028f3c43707d6008470dce1b0bb1465e27184e51d2145be114896aa18b02d40578d52a16b08844b55081812a10c406580ab00be01848cc47e18cb2099c00f87e09c37386c1f347e18cb619641318267015606e43f04e63804202aa70dc45701551f86060828c884b1964159c267004e055621b83ea826b0ec474641118862186c3099107232d02560548179022202d405780b7012a36e46a48dc321c6266c8fe4095822202dc05780b5056602a432c817d02fe04d48b88155067202542128e591d223acc18a8508884b02540aa8111015e02dc054813522e205f432c87e1170e2e3470d86610849386e0aa86590fc22e3405482b3022202d405b8135067205ec6d88ea31c362df424985071d5a14bc5c04e1b82d605e415991070db205540bd817d012a02a408880b5016e04d419c92050d561d2c3508db101aa014c5bfc48d02291f8604a80a90566044405a80b7026a0ce40aa80af22e205fc0be817b0c26187418a8d991cba39442d687e1095645bc72b47e182fa02a408880b7012a0c540578d551ca60284297845d080e1c3e72683c31cb5025605482b3026a441c0528e1f012a0e6c1ac8e1b078638b204ac0a90566044405a80b7026a0ce48838e2f02fa385c0bf8e290cc205ec6ca80d502aa02540b58053091a1444387874b0d42045219cc5d923ae38dc2f98e7a82ab044405780b7015204d48b8817f02fa05ec05a82b3220e184c32c861d1bb63674862831502aa476419c8e910cc21f842558e8f09262dfa3f0c1350152044405780b722e20ce46ae8e8d014214bc22e84071cc60f0c74a4339826a05fc05482b3022202d405780b702aa47648838d9d02fa376c18a86590b5a064c8e041558bb2475c8408e7a826b05fc0be817b022202dc05782b3220e184c32c861d071e12c40aa8135126242d418a8b8716fa2e348e385ad0cc21f8419c8daaa38f3acc24c8db0a16b1874309838f096239646cc8e5d1ca6355424c90e3084a322a498c61d0c26) (ReplayFast.packedGroup 6 0x381474685830ad232ec5c28cc10b5a0cac2e4922917c232f4288c2bf04c5057e0b78005026a01c404a85110d5e057c7058e051c261984066884d0155057e0b7807100a6001428886af053e027489b815ea3973a6c8b7c0cd015544de0308e99812a48320afc29f026a025430d86130cb2160c271815f0ad2210c65d8b8519820c5433085c91c520b0465e415f8d1e1d6c35b86a902de04d40389225062a06d40a3814904aa034c1348d8d02be011c6b646af812a46642ec80610be60b047028e23053a06d48b7451182de001409a807100a61964357829f013a1a343ac867d0a22377c2168e9b1c0a3a8c3308b8d062a388c8d891e31bc914460b7807100a6027434987350e2204d430d8613071e160c74c8e0b1c261984288839119813a660b7807100a60274348874b0d6204d432c8e990ad22e146608315065e1984714913704113a660b7807100a60274347875b0dfe1adc35481351d663a8c912842b053639fe18a8e61a1d237be0a38d6b89fa0f6a357c16f000a01c40298437086210ec7468e9b1c0a39ec14e809d0d221d2c37a8229225e36941da812d1d3108a62b38e9e800b08a400284150832107420b924712710016002822900e2025402986af0a42491c246829f07624932357c43906a70ec472740058452025400284150832107420b9245127100161148095000a491414f920f012a148424683b11bfe465c6d084a1078e39fa002c229087210f414f8005076237fa002c07102de014c04e868f0eb61bfc35b868d0eb21a1421a8439026a19641d892391cee39841ee83db0b5a00148f2422987620d4c11483c91cb50d4e20d841721ad08a61a983b1026a0254114920f09c7186c30986591d063a2c2c1866119822e34663884d0b8e0c5466582c11c3d08a68cc85dd00c2420c2b0822909c605bc09a8071012a014c14e809d0d1e1d6c37f83c91d2a0f6c1f98d6b017e02aa114c22909c70f2470742c18cb2098c16080aa845300440b7807100a60a7404e896b0d1e08a410d875b1d2a37bc35486b721d2472a1a9c3b1026a01c4029841506a639647278171210610ec728829f1cba0274346868f0eb21d6c34286ff09c600143578e17247f16b41f883dc8d5f19648de82631aaa09a41f9807e89c70f7c1ed8e1707e646f46aa4353882a0ec409a807100a619640b7923f053e027434786930eb61cd437f87111bbe420c927835309c60c541ef8b8d0cc23a42271c43f0cb6138c330850f08820f6c617918f237a103a271ce911c520f6c8de83f31acd0d4e1d88053026a48fc20a807102de0a7c04e924f1bbe1a3c3ad86a90d261cd4388908309c60f1c348874b0d62029c1a9801124a612341cf85610d5d494e0b78415232e14446d5812d1d4d493e347875b0d6e1aa40b7807112724894874924e89c705bc20a80711c16380470986610a1e149c8f884e2a49f1a3c3ad86ff0d5205bc20a80a3026a01c449c922507b60c541f683ef07e6051c73a8d6d02b6492602580888a2319842884ddf826a186c30986591d0637fc74585830cc22e346638cc1062a171c70f8ccb2362098c15d8ddf0436268291fc16f082a01c432c8437087639dc6ff829d013a1a3434787590eb61a1435486b70dfe39841ed800521d2479670f91bd04c6356c134807e9cc30a74051807107da0fbc1f98e611ab646f40258e1f23ca022a704cdf3237a353a5b7cd55237a385a271cd93025a382209ac4e3026a2dbc05a80b7246243c48ff4b6fa17a138c09a9231247e2dbc09a924924a6397420e9255217a38c414a924ea4ab43c409a8b6f247e49249298e5d083a44849275253812a19648eb83471c9d494626884aca49304d49248e5d083a42f414f924fa47e138c04a8b6f0a42123409a807100a6493672791511b3203540b6924b813a443c08a524989c62dbc923843f233b196c8ce5247812a49168cc80611a9948fe2718135076242f4918d05d1ca52db682e8b6c9737025428e8b9b06a60d5c1f592369737109c04a8521091a14740298393076a15a49184b6f826a138c21c8b6f217a393a5b7c13509c610bc1d890bd1ca52db68788e52867719648a18b9a827b196c03b83f3081e19645b78b710b9a2db209ac4e3012a04d405680b5015e02dc8ff91f7062a04f412d921522e2417419d520985f616b4567433b84b6140432c8e7b1d1a4584702806105f648fc56785ad1d45096e21784391cf504f62718135015e02dc90480b523fe47dc18a80ad012a0cec28e9215027a0f9c201825aa42b017c0555209a0ba358209ec38f233241747468ea30b5a04f28ffd05d1c7947de82e91e79ac246f47114b959c5e46f46b6433b826a138c217833a827b0e3c30d86130cb24824702413589c6025409a83d1210610d409e8b950d06490c735c65b087e10748ce8938972b04f42718095026a10d432d842708322e5434191e72339399e1da83ab1cd52e5687084e2827b138c04a8135086a14741f5835b07ce0fb4841813d053205bc0388053013a1a343ac868504b6398401986831c6e0ef48b8826d00fd1a0e1f5835b00420f9c32d8e6323fe02aa12dc3b1076a0eac73585291ccd04d609e831502de138c038809500a604d420a8521091a47dc5ca8e7700c245446d180d5022a1a8c39a86bb04b6475c74b841d2429096e6d184150532025432c8e01036a0bec12d8ad30d06)) (q (ReplayFast.packedGroup 6 0x9a48dd4e75a42e0a7c0388053013a1a443a586a10d1a1d64364850f087e001432d85fb076204d432c8e750bca45bc6658b8906560ad411092331c1539d690b829f026a0ec421f80050cb617ec2878dd500c2149c70983c7077a3ab473a83590736123425191971b61149e287843f000a196c90b85fb076204d48df9107030e1c440b785268e2339747278e170bca420c8e6452780e2014c04e86930e6a1c44347875b0dfe1adc3549107087e001432d92170bf60ec409a813b0cb2491c21c85090a4e43a2923c6591d16387c2f28315171146fe287843f000a196c90b85fb076204d46ea843921c204d41d89217087e001432d85fb0a1e3754841829f00e2014c32c91bf1cba37e472885e50442330c86085ad04d2098c70b51bf826a0ec490b843f000a196c2fd8dd5087219648df826304d248ec709916f1c1548ee0388053026a08845ad90c2a37f01c4029809d0d1e1d6c37f86b70d5210fc002865b242e17ec1d8813502761964284916f21d324e471791bf21d22e2422183daa2df17943308cca9bab186c3098e8b0b0648d2287c43f000a196c90b85fb076204d403880531c6238dc725916f02de0a84883809d1bee1a443a586a11baa046c72286612476143a08dc0950a421294246811a8a1f05bc03880530542027434a87130e6e1a4c39a8711026a198428784450ba1375600291071bee093c150816f026a01c402986590872099c6ea8e45035e086c330896b2477331c2e38ccaa42f025432c8347076210fc002813500e2014c91d9217220e46748e2843d086e10ec8708e771c9e387c04e868f0eb61aa435b86ff21d20fc41ed512ba256366290bc43f000a196c2ff9216a48b025490c5217876210fc91d85d9000a04d40388053087a10ec8708dff1c9e0a74110809d0d1a1a443ac874b0d921ac490b85610bae48fe2ef8b5b0569485e6ff8053226a485a91dc00500e2025432d8e311c6e05bc21d921923ae38546fb9213036a48f42ff85d4a29f453c65d52358bca2db2915c38f0c26186c2c18e311bee392c72291f18cc215a466051cd9ca216b4661516f8cb246dc7258b87171a44862e48b88a0ff391424c8d9696db332c66185cd19790a6e71891f51c9504a66cb8e41025235da002c0950546001402f9107053610545b6907f0672448472e842322de1a0a890d1cf026a02542848d4d248541fe5b68415071e107c3418e63133644fa341c6831d192db620a8419083a105c49c91d70d0639da14dd07f053605bc8788b6d21c10a6e878829b20fe0014883805f054604d4038809500a6096c19c9121013a1a443a586a1245247c48e69224a45345bc72951cd8cb24732912d16f1c45096e12d833507a635ac90791f50a11483e729842d1c9d47d632c83150cc22e326b5c3351d4610b474543d39c4610b470f4335886210ec73d429ba1e241fc0029107026a01c404a805305360cd40c3809d0d1e1a443ad874b0dfe1bd46b591f51cde147434183d3246e0d5c8f2922aa3eb01c40298005220e41fc14d8335030e027402f8135012a19648fa91cd862a2e3433080ab019a3a8a19ac99b06690a6e83f8005220e01c4029829b1bde061c04e868f0eb61bfc83f8def000a441c09a8071239a39bc21784350cda47947464def887a10c474d429ba0fe0014883813500e202540298def030e0274347875b0dfe0a6c6b5ce171ca6397473191e51ca10a6e0388053013a1a3c3ad86ff0d5241fc09a865923ea0c545c683ab0292051c3308e75001e3a8c82c8d6b053547d634987350e221a3c3ad86ff20fe0014883813500e202549128e230cc2398c2878e2106ae13d41ed4def80e210dc2188e8d1ca6388c1ab8299062a0274347875b0d521bfc6f751f1a20e017c09a80950cb21424290923b0d0647ac18a8b870b5a353473b51eb891a014c70f84a523ea3652284c6591d0638a47599083062a14247484e6f826a01c47598e291cde4794748507f800a41fc74cc05f1d3141fe878907ea3cb0d5c1ef4c8b998e32ac2838c8aa2ff19645c68b810a0e2df283fc3b120fe05bc87084391c9d41fe1d88005220e45fc0c3813500e2014c04e868f0eb61bfc83f8e171c9e3974841923f1ca141fe002910722fe061c0388053013a1a4c39a87110d1e1d6c35483b1087e04d432d8659249e149c83f8315170e2e342e485f7171141fe71484391c3d149e88380710cb219845c6850f062a149c8c791f120fe389a8e6d10707a638a28bfc005220e04d40388053087a10dc21d90e10762393c70f8e77062a0a6404e868f0eb61aa435b86ff1cc143860b781711cb141fe0968d94800b43c400246afa0fe02720afd2311cb10016002815f1ca6033409a80950d5e266c8708e4f22c3018405550e19cba37e430d8613071e15a42c1884301551abe002815f1ca610b419b415f800a04d404a815f082a1abc92291612486420c8a891cd21c245fc17d8b2b0b9e2c928b0c095071e109c89f8e631d451abe20a86af239e3acc213842323d6138a357c4152332176484185f31d361084746415f82de0014038809500a6057c3579245053e0274348874b0dea1a848f28b9b2466057c00286af02de01c40298095248a0a7c04e86910e961bd435091e5173614842468501232e41748b051e5812a1474751923b0a5248d2357c1350c36184c32c842f087210f421a866d04b6) (ReplayFast.packedGroup 6 0x46720a3cb5b16d1046e007811b239e04a40fd84270846417486b4129801e473c20c8ea31d36109c211924321063a3208dc00f000a02540888e170236463c1e8842123be38a208dcdaf2439044620a921880230ce471e400fa1ba044420c8005026a01c404a80530542046c88391c5013a1a3c3ad86a90d6e1bfc094833506aa051c7298e5d1c9e420c72885ad07be0f74007801107da051412b815b04d209b46aa80c10119051e12d91c5054201c432c8315170e05240a38337001a034c06a815b04aa09a4136826b22e2143c74391f50b5a14248a88e7686ab0cd40948419054201c40298111000a046c88391c5013a1a3c3ad86ff0d1a1d64342813506aa394c72e91e51ca2438c21591d11aa90d5619a812908320a8403880530222001408d9107238a0274348874b0dea1a3c3ad86ff0d6e1aa409a80950cb20c545c38b8d0292051c007800d01a6056c12a826904da09ac19b83550a1e47d42e68e6f07261234290450f9b1a35b46f8804d0dd50d5632c8135062a2e3403880a3085e10ac73791d50cc2021c6c6804d1be10cde32c8b8d170e196c2fd91211d450cd60948419054201c40298111000a046c88391c5013a1a343ac86c9026a38bc70b91c506a20d2c11a8be317d2172415a412988320a8403880530222001408d9107238a0274347875b0d6e1aa409483351ca610c48eb8336866b1064002813500e20c540a48147001a034c0ad825504d209b413590811b0635846f2919d009a028c0434129a20e388c2189210823710641508111026a01c40298129053e0274346868f0d221d643ad874b0cfa1aa435b86ff0d620cd408d850f1ca6393c6fc8e5d21060884728913507be15841aa851b1c99143e09a8419049e096c14f82a100e2196418a8b870292003412a826d22e2143c8c08e128a1f10641508071026a0c540a4800100a60884033411b866a106400280950236394c90787e11c2d046e19a8419000a025408d8dff1be6381421687e082371064150807100a604a414f8111000a04d4110850f02360cd420c8135012a387c12d80610e1f032c055450f8cb6388c2fd8ea30a1e15848ae8b6c8a1f027434687590d9219644b581af16b6099413482ae8237044432c811a866b1064150807100a604a414f809d0d221d2c358868f0eb61adc3548111000a04d41c783350a1e1c3c18a8df91cba08842b491348e1f184c30d8583026a01c432c8b87171a05240a38b85001a034c0ad85cd04aa36345d3826904da013c6b686eb8182021a287c6130252186c1c78583053e10641508111026a01c402986590a1e37e470b8e5d044215a465d896b198206bc2e4866984ca09a4860450f883204a4150807100a60a7c04e81110a1e48bc6f9450f826a001420c8129066a184c30d838f0b060a840388053053e0274348874b0d62044404a82210a1e1f841c786591c5e46342b48b85065e3302287c135000a106409483350c26186c1c78583054201c4029829f013a1a3c3ad86ff02221964217842b0a1e046e08d82628a1f38bc73785690cd10cd6309861b071e160c32d8e050bf63a8c2b4914f197904a620c82a1000a01c4094850f23b61c4419a8e4f1bf206d491e851b0e1d0cd60388053013a1a3c3ad86b70d52106419a8111000a04d432c8315171a05240a3800d02b60954134826d04d61bac16dc053013a1a443a586b10d1a1d643648221219248f419682da8e231064150807100a6001428791db013a1a343ac86c902520cd408881351c0a394c11081b5247a48fc2ea450f88320a840948335000a025428792191c2d143e20c82a102520cd40888005026a01c40298293013a1a343ac86c9248a37cc110923f08320cd42ec42a182de48c4870412982520a8400291db022204d40388053013a1a3c3ad86a90d6e143c6fc83150292051c006815b04aa09a4136826b0dd7353c8ad8dce8a1f1a443a586b10d1a1d64364843100a6088489a85610ace17542ef82b516b6396a150c005083204d432c8e53062a0d445ad8b5c82530e3c0948431233104a608884190cb238147118e53053a098c0b7811b84d248ea088d0dd0832001471e813500e2014c718816f0222392c150809d0d1e1a443ad874b0d521adc37f86a1025238dc891811b220e1bac70a411b885a38c40b78135012a37dc08d8e4505360ce63f08e1482530014718816f00e2014c0888e4b05420274348874b0dea1a3c3ad86ff083238f409a80950252441c70a829b076a39bc9138e408253392c71e922b085e2e6a088c005083238f42188111221a0ce2088c419000a38f42188e3102de04d4038809500a6484c04e868f0eb61aa435b86ff0222448c90c8e15236e3982088c0051c6205bc20c8e3d026a01c41c78111236e05241da80d301aa04a220cc005087e143c20a8419083a105c8ce89388a4f0c5417d8ac68a1f42f421f80050cb6485c2fd83b1026a01c404a80530cb2143c2938dd5220e061c388816f013a1a443a586a11cea17948b78b890a120c548f585209ceb485c6ea9107030e01c40298135076210fc002865b0bf6143c388816f013a1a3c3ad86ff0d6e1aa409d865921d13756293850f087e001432d92170bf60ec409a80951baa39d40b7816d2256438273ad217053e143c21f80050cb617ec1d8813500e2014c32c8e751cba37e438885e5246a08842b090c112d6)))) (q (q (q (ReplayFast.packedGroup 6 0x146e1f5802506b642ac8fc43d3823600c404a83b105420f4a287c659012a056406790cf000a00446d891c71c260bec8bd83dd815e0f721e9c6130c360e3c2c18005012a370c6e58db51b8e0334330856910d602aa150c659054102de00291fa8063001408c8095006202dc883851b1ad60f4c2d6850f1cee10b4746451b814e046c88384e30cb202540ac80230426186c309838f0af1138e0028119012a370c6e58e63234502de00280310452004408d8119012a196414f80b71ad60cd486781590046033c13383d30b5a138c287d0831cc639ea271c0ad026a10b473b43359b8610b46df4229800a046404a8659085e19b421a8dc31d1a05642d6802304ce388a05bc6130236186c1c785830062001404a861d016e398c7518dc31c0a3a6c2b490cf0cc236942588499194102de002801102360a7c08c80950cb202dc86781590046033c13380ad015e04a41ee85ad21ee3572094c6130c360e3c2c18e2906aa0cd205bc415000a046432c8dcb1b6a37048d18075236246f41338db31a9206bc057922c8063029c08d8005012a186c3098659076204a400884e3220e434c01881590046084c05b90830af102de2b0910721a6001400880b7082a0464029822900e6027434a87130e6e143c2d690d71d2a19842f085d08a1f0f2475b44e3800a0ec4094801102360a7c2714129814e001408c80952472353421a81290b5a39da271c0b7082a025402986590062433c0ac8023019e099c05683d12106463c6ff8da100e60bec36740ad882a001408c8053015a01cc04e86910e961a8424885ad1c020f7c6d1449180a636c41ef8e12815b105402980ad1be6365403a82fb013a443c8c44031816e1054002811900a619646df8dcb2106468c6e091b1237a098c03a8db31a9209a404e803107e6453403f442782e636c46d184198b5a36521efc2fb02250f7687b8d6c86ab38bc2b48df2866b38bc6f98d950663198417d8b488237001404a865905360cd41988e990662176408d80952332018416381468663046c14d8135000a025430986590c3a105421b843d087600441aa83b11b8637bc74690cf02b201d46d284b1019e12646488b7d06620f721aac005087a004421d8415014e0a6c09a809500a619640948dbf00e60a648678159013a3684067868d0d221d643a5867d0d42044c1aa82fb1bfd0f76197917a86a70a746f9411b8536001404a865902360cd66dd8e5302b20074906843b06a50a860ac801d2419046e14d81350236025419a829b026a046c89b9198826b001404a80af016e358487b8dc28237001421e801108761054053811b053201cc14d809500a6196404e868d0d221d643a5867d0d4204d41aa83b11b8637bc8678159054236921aac005012a014c32c8dbf02b2008c06c8d7d067300bc19bd0fb00cd0a860678258826b046c0398299000a10f4008841500a60274347875b0cd610ec21b829b05420ec470281351d190a8603980050232025402986591b7e37fc73b8159036a0f6406780d9002600bc6be411b8536025408d91071c460a8419ac0c924290a8621d83b102510a6e218899a84b7001404a86591b76019470b411b812a046c8cc85d900c20b047118229879238b208dc229000a10dc21e843b023604a40568011053a04d2114c0af016e479a09ac075082a0014029809d0d221d2c37a83b11b8637bc11490cf225e3692094c005012a19646df80651c3d046e00280950cb236d40328df2815b001404a86591b823884032d12d02b100460b981771b56433c6e3400f9c4246c46f04005a17a001405b80b5026a0044094800f23fe0a6c722400f8252025409a8005016a02bc05b80110236186c309800f00be398c0328e5d24523944216920f0b5a396c2bc85631975019604a8135000a02d405780b70022046c0078e63025202b432c8315170e4854217806523ea46aa032c095026a001405a80af016e004408d80ad001e196490a842d0c16186c309865b00ca259411e85591d6e15e43298b83170a161c5c5400f8252025409a8005016a02bc05b8011023602b40078d551cba438c72885ad108e45540fdcdf91cba186c30985831c9e15a465d400f812a00140568659026a04a418a87f5016e004405a80af023602ac32c8b8d170e186c309842d0b062e142e6800f1c2504a609a8005016a02dc008812923fe38c47258e151c8a441c3308df703f644a466041fb800a02d409480111c2a441c8924129812a04d400280b5015e02dc008811b172a47dc5b7812900be441c71492250cc210b412d89311c5221bc0968c910922389a094c005015e382405b91f700222e5404a8135015a04a40fd916109c507ee30d8613071e15a42c18843198219848e54129812a04d400280b5015e02dc008811b0c36184c21685831bbe15a466086612171046e32c8e3d1ca63a8c8f3831523ea2e1c74d85ad1d1a10d43414011812a046c218899b000a02dc05a80111c620c5432c8135015a1fd4055411b800a02dc05780b5026a182c30f86130cb238f472991e7062a046c0328965047a379417686531d3e294c5c582e90c9e481c6c1406580ca001208dce530cb23814007c2f5158d001685e800f026a196408d8005239e04a41508315170e2e342e781fa8543003c00291cf08321a6472e8e592106109c9214005a102001212bc351028d0016002800f082a) (ReplayFast.packedGroup 6 0x10d41f6809d1cf617ec86b84b10d1a17948b786610eb2328c3818503089502de04a80530cb202dc06b815909c6009406783eb082a10ac21a8201013a01cc037851a8403014c348874b0d420ec46d282591d3502de00290cf016d04d602f84371c364672056c02f2106001404a80ad0237004421a852107d61a0c1ad90cf0942399c6df40ad8062484c017908307a2001405691231b7e37fc05a90cf094902b601780ad2106025430986590c3a035c8678159004a0fac1d8842b086a36947028ea31d3612c417d866109322c7206bc005016f4804002842b0762370a056d083000a025421b83eb004a0d6c8558dbd075636fa017c0050232046c0569107016e433c213811b015a441c05b8659012a056406c80230062138c869813500a6035c6bf8e21005e01cc100809d082a39ac8e78e8d20ba3a42100c05f0363014c34687590cfa0cda06bc11b015a441c05b8659012a056406c80230062138c00281190726434c029807501ae08a404e40d7800a0464883805f00a61a343ac867d01ae16b419c8d7481af1a343ac867d00a63634017806704723ada056c135023600c40028095053e035c86790ef015a05cc0088da10872432a056c031023604d414f80d709c6433c0568695224502b608d829f006204d406b90cf09c6196404a81590046033c0568201036208a621084230ce506c6866826900ea196404a8159019e43bc0ad84e3219e014c04e868d0d221d643a586850cfa1a842488229036235cc03d8d4f00ce09fc8c941b180ea014c04e86910e961ac434687590d921a1413480050232088415890c30b8e2d6c4b5820707aa000c0d882fb00fe364413f8d468453014c6cb83df1bed080632c809502b2033c012801d219e173c2e840d7800a02546e580b71b7237046df8db500ea108c06b8173002245446c740d7844202d4002811900a6196404e868d0d221d643a5867d0d62035c6c782fb0d5e08042e381af0cd1035e11080b5000a08a406b90f51ae108a6030800500a6478c0338db3005600cc0dc802906b236f209ac11b0062001408c82db220e02dc86784e3084e02dc04a90d3071e44fc1e98135076248dc114851c826b196404a8159019e433c86980050232014c03a83dd013a1a443a586a1026a2dfc29043d3816e196404a8159019e433c1c7913f000a046402983d300ea0274348874b0d420f7420c85ad238e045220cc05304b238a21eec4191b610f4e0298e211b463a44039849924950e4e71c8e150b5a392a16dc38f023600c4002829f05b6433c1c98011026a1a0a1c9c03102360a7c16d8659012a056406780230c26433c271838f0c3a02b41c9811b053e00c416d90cf09c6196404a81590046033c056838f227e014c2ea809d0d221d2c350866d023600c414f82db219e175432c809502b2033c271838f227e0f4c1ee90cd04d2143a2eac61d0c260e3c258861b0b0601d474b8da31d2245a424c88368a1f08841c786130c36160c029850f218643042b4914306521aba1eece392386365c83f807522f50f4e16d90cf09c6196404a81590046033c056838f227e014c1e9812907ba38e403981b522d242d2056c65904ce02b216dc38f0c26186c2c1913f000a196c6e58db91b8236d42b482db002241742fd8dc3067617941998d0085b715a403a80051b72088405a805305ea1aba09ac3b10451046e0188095023604d402f86ce826b04d408d8031012a196416d8159003a025436744a5a446368216dd213000a02546dc8dc11b7e36d405a822105b614842528d8f02e6488216dc005012a48646db81b5023201d46dc8221016a014c32c80111b8e447491e82db0baa177c860825309c22e3209ac11b0062025432c813502b20074367c70f23391a5670092231b451a0e00280950c2618741c9801089c7025487b90c487a70d5c20f80752426196404a8159019e433c029809d0d1a1a3c34887590eb61d2c33e866b0d421ac41e984e30cdb364c8bc811489c7196404a815901b2033c8678053036a004c0178d771ade088417d90c887a7196404a815901b238546ba90f51be50e4e29092510a3904d600283b71b91046e0188005012a014c32c80a7082a10c421e843b026a004408d81590046036413382a1072638dc73b8d7d00ea00bc04e868d0eb219f487a806721f637fa1c9c43123d90a868ed91c51c29046e00284310876250a018c0050232025432c811b006236ec72e8159004a0a842d68e5121060fac727842b0762394a150c25b0063046c04a865b00620e4c88382a109c602dc21f83e707d6480c90a43938062001404a865907260f4c84183eb1b7e00940ac43d38726046c14f8031012a0a841e945d180a636c47178e131d1605cc17d81b509221a8c39a86b3041215841ce45cf8cb202540ac80cf219e001408c805300ea108c2d68df31b2a0bec08986a30e6a1a4c04e80af0a3743dc6a843dd800a004432c809502b2033c86780531c5e3acc2488073239e1a8c39a869307ba02721e9c0050232025402986591b7e372c6da8dc1016e018403a8423236246f413182c11a9a36cc6a480ab0022371c0d8821b015e0ae4330896b0b8e26f21c9c031000a025428d8031012a0f4c290848d0a3a0e3c08d829f0c2618741c990cf24a10e4e1c7913f000a014c6e58db51b8202dc2b4835723620e4c6d986f70362086c38986b50405)) (q (ReplayFast.packedGroup 6 0x4f632d91bd081e1964131826904ce184c30d8583227206bc127833107b20b6c32d840f05f636946a38da107e604f42b4832f188d0f668de824f06aa107c70483d91c090d561aa8b22883f15a473d8d5b07b30fcc57a85cd15f50d565a183d515e50cc60388db11d462e548ee8e8b01aa0d5208dc61300e205bc0fd802f0c36160c08d8e011b463a5c8b483311d21046e32c802b04ce007c8d891bd04c609a4017807102de046c06281fb0032106403c83d88833184c30d85830832384c6ff8e0b1c1e139c2b18b228833187430984b109ca2c8c5879165238e3a2a08dd13f22720014699818707a6046a0fdc02f227e44e432c802b04ce007c1318269237a46c40d883d3025607ea1e9c0cd058310bc05541b1805e196401582670362046e309861b0b06001468f8d451a5e288c8f88d3c805f19640158267237a0014309865b0c3a0a6c207811b087a10ec0178dc71b7e36ec6e08d171b6a370c6a481b107e6363c25882fb09322bb2017c02b023610ec21e865b237a0a6c207865904ce093c00286130c3a00bc6948e511ca62dbc72c8e4f03620fcc2738d9909621264610411b8cb2099c00f82c10bb100be038811b053600ac32c826304d2099c8de91b1049e44e4017921f03f606c41e98e011b4639dc7468d5d1d220a7417d80d507bf1264059917a87a700bc8cc80a3227201c48de829b0cb2099c0d7801f0032098c13491b106a603541e984e707b343f40a343d39d363a0c6f58d6706ab0d5c01b83f3016601fc009866f0d110d4e32d840f0cb247cc6d28d4706730fcc5b58c2f065e2bba0fdc005030e34ca0d8c023003e184c30e81350245061e0028d1f1a6e346c686829d006e0fcc0598149a37201fa015c61b0c261964015811b23f605bc0b690e11ca237e470b8e5d1b3245442d685831c9e07ec2b481411731046e0a48dbb02e6004408d8d8e829305bc0b690e11b32046e8a8802e805702b436c8005023605248fd8187036200ac6948e511bf239746cc80c50b5a0be406a8057000a34a41c780610cb22b3c592813f1bb622cc21c85212282123408e86a30e6a1acc864821500d900ae0568659062a00ac7008da31d2e015c0da80d505f62b4c56786610b9a3a4410484390a421ad424682978e261a9408e402b815a0e3c18a8297018a00ac19bc2f505b5080603c850923ea080203cc4e723e60bec705402b862a19643e48ac7159e0f5c27383dd0b5a0f6406a8e131d6648e40da8521091a465c08e86a30d421cd43a586710d761aac0098255028600ac03c826902b6021c6b641b1830e0524309811b0c36160c0d88e511bf2393c72e8d990ad216b48b941b18c26052430d8583030e47ec08d8659062a06c47008da31d2e45a417d8acc8363061c0a491fb023606c2158c8a1065a22ea0d8c3150362184c30d858305620b6e17b8d928563196417d8da11b620f7490241b18c26186c2c18659159e2b342d68e1303623a2a14bc0050cb2347c68a92091a89061e0a491fb023602b470b8e211be6365471782fb0846061c1c7827f08721484246919720ba10e4290849f0a3a0014691805b0c36184c32d8e230166354414b840b0af642a214bc03f018a0674044427f9c52367412cc6611655061e30d86131c3e160c1aa84e51645052608d8005029236ec6e08d1700b603140c38db51b1e0bec309861d005e36fc2588dc70932138458741498236052412c806108763534114825b818a02aa12cc6130c3a00bc258822904b239446fc8e4f1cb2366424c84e705f22c3a12cc61d0c2600bc2588659062a09648f9825b1c0239dc74882fb09322b1212cc1470352096212dc61d0c2612c432c91f309ce382c74182fb158a125409b8ea684b31964563917f1c160bec6d54229800a196468f8d151a52288c2934149800a348c70b8e211be6365402d80c505f605240c3c43b015505266ca86130c3a00bc70f84b11c5212642738b0e8237046c0a491fb0256061a100c2f51c2506c62b38eb6830f001430d86130cb2347c6948d331a8a0c542d68b87144645442c192051a5d052602e80c9015600140a4812b1a2d052621e8005030e05240958d3c830f00148a94149887644e420a811b015a1b640a4875b0d1e027409584e7087a0a6c00286591a5234dc18a8447170204b42984149882a04ac37f86b70d52139c0028e7f1a5104d609784a6823700148ab40d78bc22d12056c0ad05320a5c6fc40ad86a6385a04ac255001a06d40a48e0109ce382a018c43d233900be21e9198800b4374002809500a61964018802f1b762774867815909c6008c01280cf015a394484183eb1c9e105421b842b086a096c13381871cb201cc0ba8201013902b6002802f13ba36ec32c809502b20074011803109c646b408c8075015a37e48838e17054216b472e80b701ae05d48cf8e5881af014c0d8809c816f105420f91d71c9d02b603a8005005e27746dd8659012a056406c8d7921de056c01884e3235a38c487a867f0eb61a1c05681751cb248c487b8d5507e601f2056c031005e38c400289dd1b76196404a815901b235e427190f50cfa1d6434e868d052201d40678053013a045420a8421091a148472c402f8062001404a802f210602b488382a1026a046c84183d1000a025402986130cb6196430e80b71272448c6df918f016a433c0ac8073004a0fac1f484150856) (ReplayFast.packedGroup 6 0x3c0028a2304ad04f618a800f242605bc038865b0cb20a2409e826d0162279c3d289e909ce0f5c705809d036a1af208dd05d0055035e82e80d68057046c7224013801e484c0b780710c16184c32c8013005638146f98df7082e02e418a815f087a1474295816b036209a41a8865506961fac8618abf06122d9a0b5cdf71be6381432d86590512103c6a783f304da27920afc11b1c1500ae0078013005610f428e852b02d6057c0c481b08403105c8bb41b1818606748a24189836a0c5402b921302de01c430586130cb209a412a86b90d6e19543a5875b05ea1ac437386cd21920c44568415fa42638547118e270172057a0b5c43d0a42123428e852b0a02484c32d86590512103c0b58315031238f46b0826d13d2279c1ea89e48313105c0c48d531ac602e48cb8d47075a457a0c4c417062a196405983f3232e2794136912682d7484c70a8d511c46389c058815f882e486c1d68e1e8057015c909816f0056035c18a81b502363a6c20b80c300e2391405c809d0d1e1d6c35486b704aa050e1349145008e056c6c380d30285035e08d8e288057196c32c8289081e00ac18a813d01ae38f474d826d09ce279a09ecd670237139c12b40d78cb20fcc4f28b6b04da139c722402b8cb235447148e2309ce0ce2009d21302de01c40028d1f1a6e348c69380570172105c18a81b5013a1a3c3ad86a90d6e0954134826d04d6343468d8049008e02f4688808701a6056c0a1400f800a184c30e802b001e36ec68b8db50026372c8be85010cc205ec09b8d8f1b8a12ac17d84931639004e6da829d00ae370403a816b0152196414d85dd1b92370c2b08417002646c48de82671b6635240d7821d02bd004e6e0829b1b86105c05485dd0ac237246da80051a2e05ac00980b302363522009c29d00ae089c88f400f805605ac002861b0c2619640388013001e34a46fc805723c2035c14f8e5d0d3204f470b8b6f2362099c6eb80270af6396c82d8565043a394c0afc0b312d504f600780d71cba00ac6fc8e510026186c30985ad027a36642bd8e5b0aca45ca09ece5d1bf20e3c30d86130312376c2bd8e5b0aca32ea06bc00f000a34a401580a90142029432c85d901ae098c13382bb003201b206bc0ad001e00ac05485dd0ac2396c14d8e531bf239440028d2901ae355408dc18d007e02a42ec829b014202940af40d7882e478402b807102d602cc113896a801f004c002861b0c26196409e81b11a66380474b811b1b460bec1008e2104ce009c2bd8e9520b6159400780d71d19080674b861b0c26196418a8ad3159e17342bd8acc836300ac0bf81b083f716b48e041b18c26046c09e8013071e186c32c81b1049e46f4133802703f608042bd905a8403001468f8d151a8a288c69e82fb04b107ee1c7861b0c2615ec0fd41b184fe0c5410081b084ff38bc6f98d9505f609fa0d8c659159e2b1c2d691d8827b00ac0b580a90bba17642b0813d1c023a5402b829d02f6368c06a82fb001e06d433b8208801f1964710800f04c6087415f82bb23d2252a0c7c2fb01aa0a7402b8659062a06d45638ad30412142c14b86b4827b00ac05485d90cb2046c09e91b1237a098c15f814702fe139c05485dd0ac20a6c038816b1bd60d4c6b380792266382c74d8eb1043a015414e80b30d5d04f6015817f0279057e90582bb00d904f6309811b0536004c1c7802b01520294002865b0c3a04f40af81471446367403c8315005e102c1ac813709560e6a0afc0a90bb20a6c0c782bf241504f632d8353081e04f418a82f7005d04f67118df31aa236741f982fb15dd00be32c8acf158e0f54560401380e200ac0549139233244fc0178e511bf2397472791e106ae15a40bd8d9901aa04f42d68e1716de46c46eb8037002619ac3ad86f3225e436a09ec17b1b32184c6fc80a92332397472785690c36160c8b9402f8c2600ac05491990c36160c32c813d1c023a5c8b4817b005d04f6015817f023600ac0549199083201e40c98146823705ec015402f9b460bec5668b4316920c5419585c91c422b842888b448057001432d8659005646f4133801f005e046c6dd8dc11a2e36d46e58d49018a02ac09e838f1a9a061c89283351b8e103c6e483f30cc21594623413d80561964133801f000a046c68b80c5015600bc6e58db51b8236ec8de861b0c26196c2c18dbf0ad204f46c782fb06aa2d242078661085e371a09ec613005e186c2c1811b1b9636d46e08dbb0cb200ac133801f237a196c0d883d3081e0bd41ec411b805e19640158267003e001432d811b1a52397406280ab027a0e3c6a68187224a376c90785f71cb617845b6413d8056093c08d8b6f2362375c01b8df900ae00bc34c8e5d1ca201c414f865904ce06bc72783570ad204f46cc80d502da004c335875b0d1e1bcc04e912f0166057a09ec005025634a208dc071005e19640158267003e098c13491bd2362093c32d816f02360e3c6a68187027a04ac89285f703f63a547008e971d1a435c2f085650cc234020fdc65b0bee103c1a981fb05b601e417d8b6d1c0a178470742db86aa45ac2e685c716a507ee70982fb1d462e548ec83f315dd04f6002813d1a65061e0669154827b00146a284231a3e015c0c3411b82de01c401786590056099c00f91bd0c36184c32d858303f6046c1e9840f027a38046d18e9722d20bec59184ef15e5))) (q (q (ReplayFast.packedGroup 6 0x5cc089841d0166444a09ec65902b2033c00e813b0232433c32d829b0156103c20a843d0876004406b8e211b463a346ae8e911cee01cc1ef40d781ae051a017c19b028e001432d8d1f1a66345469182fb07aa16b40178d450536103a094c0c50237016c03641178252387a088c14707ba0f5401782fb1be616b470940d787aa00be0178ad480f3010c834403180aa015c6c9400f800a182c30f86130cb6003c88380311b82345c6db91fb00f236e406b823f233e194c1a88db3050e0bb46e3826b09c2045a06bcdb9000a345c6dd805f06a204ac1a58d8f05ee08344a581b7045636ca03cc031001e001468b860b0c3e184c1208dc902be36cc09b81311b8a19541768d710c9e08cc17489468063003c88380050c16187c309865b006234a47288e1701ae38c4088823f0ca60d446eb828705da09ac08b84e71cb2467c72e85ad00f1045e4e48a21061a27c2088c031001e035c71891071c2e39440028d290cb604ac0888e5d0b5a045c6eb828704d608ac49a4117800a34a4061805f2231044671891071c2e017c32d820d036e375c143919f04d608ac4968e5881af00140b58d288063003c883860b0c26196c08b81af062a035c018823f0ca60d44143811b022241742ff919f027a04ac0a1818e827b196472483931c9647fc2f08ba08237196471c813d1bc1044630f860b05da0c5408d81110cb237ac09ec34b04d6278a08dce450223139c0a040d7835e0c5408b800f220e1964018811b025604f4088818f0286035c6d1418f8cb236c41a582f7157d04f632c8147233e47cc09e8e3901af474c06b413d8cb2139c0c78e452336252208dc11706a100c60d78315022e003c88380050cb2349c08d835100620d2c5ae4031800a288c8388030823700146938d330cb6351408d905d0bf604f20d7c00f220e045c150816f0db20014305861f0c26196c6918e151c4206bc10a823f0ca60d441438dd105da0d2c0d880471aea0ba45368137227506c66a8916d016228d44f887a907ae430a0d7c005001e441c69181171c2a182c30f861306a20d2c0958d95026e04c488d865505de2b9c4a5830f1471045e007805f022e441c0b781b1036a09040af865b035e0a2c01f89a4835f090406482cd035e0b220dac315000a196469991011a8906c60079107000a182c30f86591a46057c6e8812b1b2a04c402a80d5223643b41768d750d3a00ec1748759146e290434b813f01d906be12080c900be064c1088c052429045e007816b022d063e17b91f282d7090402f816b003208320c4c17b015505ae12080c92221057e12090b6828319645ae8b8b061a294a08bc013000a34bc14d8d37075e350204ac0fd0ce901e672e91071c2e38c40028d290cb608fc2fc8e5b1bae0a1c2f1826b1465004e21d91d6801f003c0098dc1012a36e482e8dc3000a345c6da805700ea36ec9098079040205cc0958d8e812b004c6e08075001e371c0028d171b7236d46dd86130c3a02541a8825706960bd4574850b0a0a2b6456e852f025612aa04acdc71b7600446da8057242636e46e1809500f31a443a586b11b6a36ec83282f51695004e00780050cb601c40098d291ca237e47188057052201e408b817f20ba48c42fd814102d608020a0ce5d1bf2186c309816d1b3245442c18e4f246a15a40a0833a822f057c03ccdf91c620a4402b80051a5201c40c7821f00f205b40c44079887a05fc28e8523246202e420b80051a52030c100868d0eb21c0c03c90c10896067413483f3022d063e72c861309ce37e40028d290c1604dc72b86551cb6193c59482f9031304ac6cc416b8d221d2c350812b1b32035417c811282bf39642738e5d1c62186c309865b0bf215ec72d85e316d9045e8a28d5480f310f42ef85d8802701c4007800502de484c009811720ba01e46998e011c723a5c7468057083a02e404e86910e961a840958da323fa43b2017c02f06562bea0a1c659062a07ea09ec0050cb2348c69b83150b5a460a08bc013001e045c03c8e391d2e3a4433091fd06962ba208dc0051a46288c8fa8d3c822f003c1a841118cb20e4c8db91c080f3003c27282568057196c32c870104c5004e007921302de01c432d86590026098c1338269003e06e414680bd00f20444055802b086210ec7008e391bc23a3489c8217022d01e632d800f0026196413381b9035e009c00f92130c36184c30e80a902f605fc2ee85d90ac201e408d85ff0afe04dc2559054823705fc0bd80051a3e288c69e91851a2a015c5ad820301aa0bec374402b8cb6003c009865904c6099c0dc828d017a007c134921302de01c408880ab087a10ec89c802b04ae139c6f78a1d022f02e41a590c280f315840d78027003e484c0b7861b0c26196c6fb8d972386015c06a82090bfe15fc35a90550e2612343528116802705bc00980a90bba158403c8e011c4205ec0bf8da3031e3a4203cc0130152177400786130cb218740bd817f02360c541148137212212ac0c9814709ce01e47538ad1097e2b1208dc17f02f615849098e151be638a46ca805709ce035417d8e2d16b61ba411182068027003c32c80131c72388418a835123fa035e1a58abe812b02e420d809c8027003c009905d01ae046c09e815f04ae046c18a80cb20ba484c0b784e7012a1d6c373834b20ba05bc366812b00f1025603886a90d6e050c04a415fa0ba) (ReplayFast.packedGroup 6 0x20b41be81b48b6b21b431986510b7a16942d588670f42114c2ff82c3101a0c1c3ef45338406072410e853300ea01bc03981e10f5609dc2da82ef0d7d15762ae88448bab167c32845d186fa07ea2e7c4a510c9157627884ed0aba20b22d9c62f0cbd157e43285c90b65157607f87888ab714fc01441098212063a2acc53f0a7a00a22abc4f91059068641684ed108906460d081910155149e08582568a4303fc1144275855209d228dc4ef10891446315865e863b1b6c18e450fa14220b2284c2dd028513fe15f85fa89cb16f44328861094b01d403984a489c7042c0a444e18ea21cc2252c5370b6912861f3917507d505be0b6816e8847032c211416f82e205bc7ab42c182fe032c160449f8c5e18ac0fb44919e4a15a47904089807e0222245c5c1082112260f981f505be055a1b2c36506c6189a243d0eb21bd12162168222890711b40d7444b8876088a0c4c05d0311111e2fa865e884f0a1432f44238a5a06b2210c33d0155107e0c59072883b16e432f441980a20e1a076c043023500ee01d82e901d9105e1af838a87bf0d6408c407b80f603b419d8688840f0be406a90eb040d01f61fd807c87bb009c1c443db8c52197a16dc32105b50f6605d811a87af0d641c5435f86be0d7431343d380ce439c06a43a3819611721d0c3b11f6d001e03a8006873f0324168418780c2061a1cec06f174908161e38ee680cf014c033407f80de01fa0a2c071028901ee037807a80af015c102420980ae0822103c057040d047602a811c822b015408a439b80ea0f6a03ec06f00f90e4e3a9874686af1d4c39243558ea61c6a1a9c75d0d810cee3a5869a86731d648e443378eb21bf219ac6f10dc90cce37886c686631c5438543218e2a1c1a18fc7150df50c563a0873286271d0439342f38e821be2178c7410e390a863b082a085df1d8439642ed8ec21c8216dc7490c0d0a863a18606853f1c3427f40d581aa015487c429b8c92429214bc06120a90a4e063906084ff032c83642598c56156212bc62f05e1083602f820c8427017c109420f80be083a108c05f0421095632c8320845318b4242422380c20e72091c05d024508763158556840718ac2af42018c56156a0fdc62b0ab906d6316848a836318b424341af8c5a120a0c7c62d0911055e31782ee829318bc17941478c52194a0a1c659063d0506030839e827b01841d0411980c20e6a08bc6472121044e317907c82230d8483d40d780be410205bc0051a4502b60028d40813b16f432f406d8e821b1202cd1150d6d00c62e0840a805f01841d1402b844247ba009d0f1001d004634287590d4d003e002865b0cb2003c09d90cf005e0d4408c80111a66394471c8da323a6016c1a58abf0026441c7108253015a0a24143803f017643ca009c00f219e00bc1a886590022368c8e98e391ca20d2c55f8055052604ec08c8e01234205e487b8d5d0162004c0158e208027432412990fe8023003c09d8119005e001432c807502f243dc877815902b60584011801d002227746948e311aaa35e402a80c3016200d401891071c2e16b41368e5d00f6004c05b86890156084c727874b087a158437a912f1cb100c6007817921ee00446aa90ef02c235e401a813b13ba01540178e310cb20564011815b00ea37e417c821f236a0a4405890c904da1a2a008c00f02f243bc0b090f70276433c08c802f06a2196c036814707ae0f54008910705420a240188059013a08fc8b682f7015b19644e889cf0656278204ec00f219e00bc1a8817921ee43bc0b0813b0232051c1eb83d50022441c150803100da19640ac8017015a0bdc06b4059801e433c017835102f243dc8778161027604640a383d707aa004488382a1006201b4061865902b2007432d839305ee035c0558431081d00c632d9107051201d432c8d971ade351c6ca834b006a02c4136805913f6278c19981488023003c09d8613219e04640178351028e0f5c036865902f2056406790ef21ee01d4305865b0c3a00c419b921301ae103c82e813700221954255819d022e044c35187350d26027409e80b10222358a09ece451c82124c81e8b1a822f184c30586551b2e36a4088c34b207a40da056c65b20be103a036c07502f243bc0b0815b21ee433c0028d271a2a461c6868d11052601540b9803500da01ec343875b0d1e080404e8d370842417469e406d800a09a413690cd1a4501668838059101e368400983dc805f003c867813b000a1964017910700da08540ab823d048234a46998d151a46346c0b982990b5a0bdc0bc90f7019235148778159027a0584067834906263442036c02f00be003c32c817902b2008c106402f801e04ec002860b0c3e19640bc90f721de05640b08023139602b4036802f13ba34a46fc8d551af2385c12191af05de375c5a682f9028500be32c817902b2008c4e580cf004a43bc0b080c921ee04ec08c90cf0c16186c309865b0c3a00bc19b8243169a15648d9813d0af6050482e813720b612ac242811702be10440888e971b4635746f08e9104de1984506415f804a005c1c54141866e05020a1c2e9138101b6007817921ee04ec08c865b00da27747288df91aaa385c2d68e5d05360be4729840f07e6396c113894c80db19640bc8159002e007487780c921ee04ec08c90cf00da00ba0a0c0310cb6103c0888e211d2e368c7468d5d00e6)) (q (ReplayFast.packedGroup 6 0x84012835b02f20204210c6590cbe104c308845708420952040c2bf134a196404080ab0cbe0cf4308825482f305e40a949a5889e266e21b85fa92d70c344b2c2ff0fc5181e30387b492930dd47f049438b8e31e249cc3910ad524d62e485990ebd24c62e490b2925b14dc3a248dd97fa0bfc59f480f861a203a450c3150ece1992437c307148921b62e5868690d70e04209486999c60c345f748678b26333a432c30316592186671885586062cc2423c5670ebd21161ba867c90870c0c56f4837857e0d42416c303157d20ae1818b06904f1d44328482594d6292c1838aba903f295c332480f86062b8a390c7b50f86181e18387ae85230c1c52740ef8b0a181a059c63b0e4100ae148802a80ff034c0774037806e01fa03ec0b300f914ae0bf852a830b06143ac45838b0a19a2211c17f08450e76057839c884b01c403a8dc1210636fc0398db7220e36d42128dcb0c36184c2c1480d8042029c3fac3eb0fd742f400747e1830a1d6a1ecc03f07b11f7e27584f5103d0a0620282810fbe022c00c82608fbf028c130802707c9160e2b4858303411f2684781a08f831cec2f547ab8b16073433447a9836e083a3d2c23d216d1e8627684fb09f223723c4c59b0ed11db62cd858f0b4a33ba388c7111dc11c6e06282d0840b1c4477582051ddd1c4638d87108ed316a42d289b0811302ec044435f8c4e0d7c3b0c54300511d7e319904b0cc51d761ac82968eb703940ac4759886a14723a9c1b70425181e29a86690b96181a3a5c04b010d1d263a48829097a209a3a4c4c3097220d2396c05d0e5a0eac1d88f5c8e8f183c30484b08e870e44429474180ba018425480a7014a1472355c3c31cbd03be01a815d01dd00f619d86aa802300f400847378b82021a39ac21d0e6718840c7472d80ba016c75e83a51d7d01fe138807e8e4f14ec10e472584a6410a390c5cb0ad51c36030805d0c42185425843cd8e1a0f3238ec6250c3212c238dc3b507620edc81447158c5a18ac1c5471387623d9a388c711078e0f2480d4711a0260f2c80a470f8a760962386c31f0ead160629a85488afb160430a857c8e17170404284128e1316dc10e470787620ebc77847038d6a07da380c13901fa41ba37fc7d910a607fc3cf46fd80c2017402d8eed1d82125477246d98db2195a08ec20921d6047237ac0a7013e11842dc845c8db3136437a80a5014e134c28f86fb09b2051c32386d907221b9237dc06100be01747b082f91f651be613d82c88abb16fc0f5855d1dc51bde030805f0b2e0e447da46f58fb21bce27987d08de3018402f86e98a7615fa373c3751f5d1b9642984f310551b6641a86d589e6209a16dc64105b64272008c0b302e20574273807d00220512111c1bd04450516069815d02891b3e0e1820c8d9b0da4313427d84fa1b260df82608d8f18bc82646c58cb2197a361c6350ca11b061ba86bf8a6e152235ec6330ca1143e2e485370a1e16ba35dc2e101f6095a35cc5c70a7216ba35bc5c1010a0a2235ac5bf0cbd1ace1aa873c8d630bdc7c446af9eb60bd47a846a99eae0be47d5455f89b64242267c4cf0abd1a9e82486648d470cbc33646a18b8a199234ec1e50d37188c771469985e21b5234bc4c90bc11a5629b854a8d2700b40334691862a1b82347c1bf041d1a362db865e838f06dc11e820e838b07140e386268a5714ac28f468b82020522343c63b0cc91a16064817f01551a0e21d813c846b08d476882251f4d08d611b821f046a3b3a33fc75f0e9919ce02e86728cfb14dc2a7441780a2105a33bc5eb0ceb19e43aa467380c212a2157c0e302b10a3e02a924a80b30a3c1578059217519c600c811a8cdf0cc43b48709062a17242d786010cc519b612985c91f9119ae26d86568cd314d42a546078ada181617687168b9f03f40ab4533820a055a28dc61902ad13962e486648343068442284e509d62152272c53310d2211426a8606834314cc43490910342185c30981af09ca20b20d0c51b03421eac2e0853310d218a4853865e8a1f15241aa87308343146c28781a1009e0db4074876d06fa0ddc43086050f8203ec01482df0cd21afc17785ce8cd301bc03982770cb70724771460580de01cc0e882770d861b4c1aa82eb0c0a153a28dc51b10490e362db85fe870b0e1400d838c8cab0304045461d8096100c1ad83868bab185412c455d8c4607ea287c55d0341139627c88250a1e16e427285bd10ce219439888610a6e0d542cd83750a91157e32490908abb08a430b8533212221a2299c55d0abe20b429984b3045211b425f88368abf1314299c53310c2157c3a7886d0c6617522afc53310c21cbc2e7450f908a13b428745338aba14cc3a7851b104a1874397855f0a21187630e884506fa181a329c32b0635157e436807500e616dc2af88668c3b18740c781a08c0f13b4416455785ba055a299c86d0c66155c42a84c70ca216942d588670f4216dc29984f509e620941be882c8beb0b0c2fc45338a6621922dac1e50291155e2da886d0c6617d432885a50b56219c3d085b70bea209430384d70aad181e2ae876d0c0e195412c865304391956315861b0cbd194e315807500a20e1c1ad8e8f0cbd182e3108259043a01441ae83868c0f08a40da862108de11c41c1825903aa00a22fac55d0966131425f882d106e178623682288b6b15742da84b3098a) (q (ReplayFast.packedGroup 6 0x2041f481ab09ff16dc69b41ab91fe06ac60c84ff142a2a0c1f4835b06d2006c01383e7086e420c63581f903a220ac63e8abf160e31cc10982ff178e2a244c6837314e120ae0d588ff10562a0a27fc8ff03560f9c21b842b150616ec27f89dd178d06ae0d580818b7234f404041ab810223fc84183d107ce0fa42158437004e006c1b48abf120222546d981f9132206aa544c2c3048d264684183e707d200941ad843706d22afc0138213085636cc130890101520f442fe82c313222dbc29c863b1a82363c4cd8731064e0c8c0a1815305a6068c5444b6f98aa13bc60b4a898726137c5b7499198e2307c50c8b0d18f226441b981d114e307fc7c5499b8b9a350486a8686835729fc5408589035524062db85f6912b0f9c04080a907d20da41a2843721062afc01388ff112a09840a186191202266c5388bbf18aa336c62485cd07223fb2538c4ef182e294c608499b98ba13bc60f48958c5235d20d5ca8914fe29c45408d4106e625aa0c8c5b71a6e0fa2040c19111fe22542dc899b010206ac6d485b9010206ac47f830315832bfc2758b00829b283c2758a10810316e404085b90299266e44a85b9032223fc53d899b03562b024cdc8ff14f616e41a482bf1336358c5604895832223fc6d888950606353e57584ef15fd225653d8d4f112a068c5604db38b7613fa475c8eb09d613c447648eb98a213dc4754dab977e13ac5e0419191fe36ac0c88bbf09e206744634bab89de2eaa0c8cdab11fe064462d84f1033a23d26d8cc5b09de30726d7c3450285064618681909b5723fc0c88dab179623fc5d04dab861a36a662d84eb18c9368e15d828c96df304c27a8c50832323fc5b789a514f636a42dc8da30942064404284f11129368e2dc8da29b5323fc6ceca7b09de29c25b7c8ff16dd363e6a090d51b4136362dc83da9aeb16ec36245118b6e1442480c367120126f627d8d8c91ff23fc6ce89bd0b720f9c2158d74937b26f447f85b91b1e36724dec8ff0b7226f26cec8ff0b72361a5b5c30315dd23fe69e88fe9203134c25348ff89f623fc6ce84ed1532331448081a316d5369627589009b3b23fc6cac4ed09e632aa6c6c4ed09e623f247fcd3d11fd06ae0d181aa91ff14446c689a511fe36524d2c42b134936566d181909b1f13b427c87a1185a068c6ce419188e60fac250801b017a064404349bd89da365247fcd8d09f60f444de8d8f08a617dc2e284370942021427688ff120a14dc2d7873106aa1b026c7c3e7085610dc27f84ed09f236746c749bd9b1a13ec27684f9112e29cc0428453137a368e21b85f69b43173431d86629b3b0c345d74d8d9b1a364c2768d9c93b30c0c4ec4d9d89e636661818b1e9b2f0c0c4eb4d9589f229ca6c8cd8d1b22364e27984ed195d364627984ed061a2f726c7c4f91859363627684f31529361e27684f909e630926c1c4ed09e632c26bfc4ed19992fd61868bf49afb009c13049a588a60f9a0d5c1ab0d8a02a44d28611069e0c8c0a18153004609820d5c3eb003626f40d580869af3182430685789aef1cc41aa86689aeb136c2984d7389e622b26b8c30d116d35be29c85cd1271156e10182590702156a6b1c7b91ac629726b6c2c306a135ae2798ce29acf13cc44c4d638356065c0554d6188a614c26adcabd0b9a2ad26aac4530bed354e16280aa8d83167c3604d4f89fa29c26a6c4f9118935261838a649a8f18640a346cd86ce1b326a2c30d13e5350629c85cd0b5d1a8635085f69a7b18a43624d3786d20d6c10e48db9a6634dc46d84f511d934de27b84fd182934ce27c84f309f6237a688cbab09fa231a5d2cb95150e34445e54b95974a2e5234cc69905d534be17f8b348d87161c3614d29887e14c257cc2ff15f124f6184893c933710ac4cd4d279a3e1992691c5cd0d0e347e19383509a37192c2bc4d17886e177268ac30d1615344617f8b0a9a1b0bfc5944d01928e0c145264cdb95fe0cb462e44a9824a12a2660c0a307d532f62d58593135532ee31686c494a717345294ca386060c3c4ae4ca187d610ac20948dd9086237263ac02507d5311e2838c8882130dfc0844c0586062cf24b5c73106aa1afa390c72112d62e9e40a83030f992df60548b7c974b0c345d0c30315ad210e186884297372fec1838b3c97130c0c56d447380422e22210c473005105360a682bf0842269401083ea97330c1c5334b9594ba0c1c51e486f90de2992521ca4314c52e361838a4088af0634055414d8cb210dc1f5802106b61c2c22b80ab0cbe0534308817d04a92e2605383ea8a2319642884421810a0afc27f89a507fa115c210814d01552e1e32484a6970b0c0c5924b83843215b25bfc6130cbd2df6133802707d52dbe5608a7a96db13442534b6b861a2f8a5b4c58d0d852d762d2865096b7032c2304a43860e290a5a9c5990bd52d3621b85d8969714ec55f4b43874e15aa57ac72f15e71cec2f44ad3888a17a2529c50b14a52b1631d85cb0cc52b062758a7c946b28d463d4abf8c8e15e2529c391203d28d62e58c72946717242e68cda944717242e68c74943b14142838c489393142c4e44a0d80520b9423a86268e23047c25842058e2208124f4c3091485279e6668d03194a0e44281901893cb01441c549cb9396338a4eec2ff160d272e2828cc493930cb47f449c1861225e24dec4530941020615f89a507d6) (ReplayFast.packedGroup 6 0x55a549cc49153e140c549408188e602046134c498a0e14145454c339a0229b2386c0a50a3a1c32613c9c913b92d2e2e4875e939313d42758a7284ab208412a49a58c721cc2410c2e305ca00a240ec44520891cc627a84eb15dd1a364af830b15cd1446650841087eb18ac34640818102425428b40f989b2195a040c3f510420df404087311392144422d84eb09ea03e223fd095191d03e61c1837b06fa18ac32c8c2d1856207407c85c9088a308428384bb205e409c2eb847f0a76191c4d2835e939320841be84d50101208639884731b8e051c30b86190c2a063c1008161210d1cc6040851108e613ac26a84cb0b92208427a87310b4a1d7a398c4bd0e61208628384f50e63425461044cb89ea30aa21ac303164d0fe62838bce810302041fac4731129020604083f503362f721fac2ff163d088e1fc83f51e3d020621a8731010214445a585c906fa13bc6e38821184e03e61c1837b0c56196423689c90996178407c82230c9200a41718626844714fc29d822296970df45a544358e6202042888473169617242778dc7086a309e611850b0c7a11ac331876515e20b541c98539211e30ca5b5c43108c10206040837d033636da5a5c4ef186d02060408b4b06061c9a5a5c5bd0822020c181830f12aa1f6407f818f0c42411c0ea85d08e631cc465549a585ca189a398c473134910d623684cb035d10062e5858d0bd10d9e6978303061a2b72191c57f0af6059621d81188103020421a81850a3a062c191408185ce0204841840107a205944e4836707ce10dc5a5889509d613d46108dc9184d05960b280808cdf0c0c595416589ea13ac0b28b6b1b8d137e2de837d043910ae28586628103100404090830cb20f44624866f07b627242de83e7112a10ac21b908f0e4e0b5431f84df190e30946548443202d137e27784df18651c9e58f84ef15e119be3378ceb06062cda337d0950cde3664657466f8802020462483d109de1c9c1938165184611ac28583230cde04ec27441658b7a0df40b2821c89bf1ae429c8d8f0e62137c1c9472789de1c9c6398dc68e4f16f41be8727133637141818b2e9893196465684ef186e16f41ed8ce706062cca0b2c62102c92e1e2de837d04050da61b4821c88031004547cab1151d11ce3158472956313cc2758c56951f3654630435f8cb200a4171835e9323111431d85cb0b1e141c84544018802215626a89a5195510064c8840110aa196455883db151d2ac632c83db19c52a3e2758cc4932321544c88a8f035e13ac26c8cc4951f185c27590a31989264665589911b7621546718a538c2e428a513c35b07d127262368b86934b13bc61a499189e2243242ac8550606256e2758b2488e716f4362416586fa063c2de84730c4614fc1b48dbd07d60364054842b02ca054a1b3c5bd197506461a9874e810302044c8819106ce256c54c43679a6e0fa41b48367004e0f9c21b842b210606440408a271b66269426a80a919562fbc6718b87157e32546728cd9068a2cc410989c8944f34dc1f4836906ce006c01383e7086e420c0c8808109fe07e44d284d51956338c5138cd119ca2e1c55f81d1192a336428583911f39269669b819110aa135627a84eb18510b6e27b8da4832302040c882db09aa269429842db8102064466d83e707d20d9c1ad81af085610dc48084b306d2420c55f8b8707a20b6c44a8dcb156213bc6548c49190d0b6e54782db14a6311c6c78cb309de30f2529cc93199e294c65342db9972327c6788b4119ae140c235853905aa0b6a6e5c4f509d630846248c26988f14146234ab1984631246194a8f95622a845558dc9151d2e1e2658b869b93141c6c74191810206444c8c9a5132106460c88d371b8f371c27784eb1871371e65784f5185937166e284eb19d6266c66e4dc5997e266c6664dc3996e13ac66a4d2f9a5e2fca6e0c50b0a0a3262686cd0d17cd29d653a8caf09e2244253ac4eb09ee24124eeca7509de2a520c8cd3707ce02044ee8081032234dc1f4836706b636ec0d54dbf953e13ac5544165821200a41ad841302ca063a6dec261064936e654b84eb154136d6183903c85230a445374d3d9a7a22642788a949a7b13ac27b8896832302046dc81a919b60fa41ad83671b76064244acdb509d613d4617488786062cb42758b208323336c0c883e7085610dc6d983e9004e09841b480250152420c1e88153064a18642bc88e1112a34f44434dbb81fe063a6dccd3707ce02044ee8d371b6f0c346d84db5987613bc6584db19b622ec42778bdc9b6313ac27a8bae9aef167c263854b1aeb413c3284d6381fe1cd26a0c8cb09d6233269ec4f109ee366269bc08119b718b4489c5b90d891b4e1e283bf07663ff22a7c6d306aa0bac489854e98f30db40c74c498c7a14dc2e68d410722162439883570ad5221e44384f511123124485488791c6221c624c1d1189131ce1818af09893161c6bb8d40988313dc3c64c1f97e613dc46b4c118a7e075412c4b6f8b6e1c9a541c103005129c617f89de942b192c31349dd8856264626b853092270db4074818e91ff23fc47384f5122123fe27e84f7187123a621b85fc91c323a427a84f711c123164628bb109fa2332462c4f509ee2312474cc3109fa242244ac895187613f4489489589ea13dc474482b99ae13d462041ab835629d427e8898835713d427b88928103)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ca551cc85098233aa54dc63b168d2a665e684ed17d12a565ac832f15ad2a36196832b15a12a1e5f3850517e529a62768b8a846b08d411d8237044e3b2206dc0db01ba189a4a5c6470afd24ee0cc84568d1b12843468c328943252c49d43e1881e12841f0907894931d8c38c86be946712fc5de49dd81420d120e7c1d1039e24da4ecc359028127262cd8aba92cb14dc2d749398b1233fa49ac4ed17c51a8631987630d41203e4078307061a2922407c80f14d1221e2768a7090df13b454d486992e23b8a432c30717c521861838b2688d311a42338bce8cef172433b86bc90932f241838b08908713b454345218b8e24e2232c71915e511561e48d18889b42247cd414d829a1f0a172cd7f19090a860ce8080829b259440a410988aa1134055408182120204150814d19aa0b940408109029a0a8466a846515420c340cd8bea88cb309c08482a101020e4c62f42e585ba219455042a185ca0b7415081090102221c6dc42e5821202042758b210542042404082e5060636e2172cc270212020462942e389e62f0a16ac84310dd0a86084814d0102370a084c14d05aa0b74232810910c22a8a084c2d50c4a0a8408484b30a4104261718109054211944ec81d106062cdc393863319b61a9c2cc8b3285c70424150846505aa0b7449a8aa88213053423282d50c4a0a8442c82e505c604246e342a1854211944248303143e2c02424c46505aa0b74497469983a21a6433e44658336119416a82dd093b13ac5384465829a0b54150862505ca0b8c2758dc710920426084802906ee36ea16ac19b08ca0b540a68869093a42544e4846505aa35144e4846513ba07441868a32951718842378322946740fc319859f0d4d27764e4846505aa2fd23b0c64b0c4e15043b049c985aa05346978464893b066c150846505aa0c34519446585aa2a2c2328c2715451196545846505aa2a644e48a8b05aa2a64232849d126b425454a8a8d0a1624d45528cdb13b9272684a89c89533309c545c5cf05aa24ba4e4c4bf1519127624e82d5184e2aa2365c377031d127616a8c5488cb0b540a68465154d11fe365849c88cb309c15042d589d60b5484a846485ab0b542e7814d08ca11fc4e48a8b097a0c0c5874a8b970a18cc6cb81d106061a9c2cc8b2719b61cc24e4c14d0b9e0b54232866f08ff2a2c54c8a9f152624d454d8cdb1391119616a85cf1b8a29ec5c28d970c6614dc0e88d7685ab13ac150814d08fe0a840a685cf144233146478d15153a07442838b290c7a14dc31682d508ca36dc6e38913199111fe246847e88cb1d8c3b284650e8934560a68ccc92e3074c0f1802892a725c4183895298cf25b4183894e85230a44181830d15d12af655e8c0f05fe2d5253cca7917710a861508c669a1b16e42094c67829a36a262cccd509e631ba5c6d0e50cd12e266978aa694e329c457cc30d171929c65c48a6093f327e453889cc94f32be453c4c519a1a2a72625c307178d2e865d083071a2a28f25d0cba114b925ae4b58de094fb0a548604a1f89da2c7a368c24f04e51a9e328904f0d290a866c9814d8102053415086a718e6317a353c2a1029a02041c9c4ed194d0bae3538738854305341508d9518e63182150d09b054231cc51c42a1829a425c62c82a109da0bac6398c4a85d7053432c8d8d212e14dc62c82a109da11ac28582eb18e6318c1c98b0085d7053484b8c59054213b46398a7c85432a5450f8c87163e074431e82d5054231cc62842a18a6e119c15087170da219f423e82ea87270e4c3b28db698b331cc62acd8318cd2b4e50f84ed142128ce5ee84ed178126064c084ef132d28763128de4907f13b441f4473946611cc674414da13602040a68c7318a505360a68c7315610536639814c88cb11942a7414d95a637dc27584f30cb228e40a68a1d1b1a074462c8df10ec61c64847858318a937de6398dc487270b5432283929b7f13cc63f4ad38cb236fc84b8a9315a636344e44ad389d62a6454d8df10b921d9c33c8ad29b7f36fc16e8157021637126f8cdb71be137ce0e4825695a7166c5694df1961e18f433185c9164937be28285071919283e27584f3141d37ae279814c9bcb03fc26c822887f314141fc48a19142378629b85b098b313cc62c4c5389e6314a53dc4f314f5314e2758c5294f713ac53d4ddf89d629826edc5c30cbd147625584ad087214721f9c371200e400c1f98f1c9baf028c28f4dd5815211726e8c3071665373e16e85ce9b970aa41538970925f29f42768a94855b0ab44974dc985fe2fa26e2c4eb09e6317266fc2a90bd511ce2e38cde810302042398a389b6f172431f86629b4b0bfc5ec4d998a7608026c3c5b70e1d30562db82029473361c51c4c138032009c1c34a39947213d42758c12947330542778c50927b079c101493b92760c1c49e493b92760c4451c4d378c7218d45824d018a7e07540fd486ba106129a041c5bd010621aa678c4c718cd333e2608b3499770c0c4aa4cb3898e2f02650c4c51601319627984ed17b925f64a5868d8d1a0bfc180897c92970c3418783031295313663284c1098e313262cc4eb18b1319663284c51941319662584bf18c932a602e805b0271328625b8c98993f0c0c3ec4c4d89763132639c0ff14a71364529822898af06648a4816895172a7425e8a8a989314e42e385b08103020416e8c278216) (ReplayFast.packedGroup 6 0x1b0c42980610afa171435788590c6e0be418388050586215c2cc8b531f6a1cf424a88268d871bfc3ec86f70f3e017c02d86c304911bfe35788590dee1e7c02f805b0b0e214437787bf03ca0922377c7d90d5e0c0c42c46c3839216d435788590c6e1bdc3cf82f906061efc0f288510a6a152c38b82f105da1d542b784950d851816302856e8b6b1abc42c86ed0dde1bfc35788590dee1e7c09987d9060e0bd440285b502ae214430c86230e85154e3a7836d0aa51d0e35788590dee1e7c030805f00ba016c125857f069e214c2c38f588ddf017402d81390e8620a43c280fd0ddd1e163578859003a00543df810f061a066c402474380ba016c09c86af10b20414376cc9f0f7d1b9e1a7824a8d5f1abc37386ec8e5b20fc41446af8d5e1bfe030805f00ba016c75c8f4b076e3d3a373c6af0db21bdc3cf80a500c2017c02d849909263ec426c87d905ee3ea4373878510a6092c7da83450b1e0b0c42b46e79052018402f8021002a21441c586e68d5f1f6417c86ff0dee1e7c3ec805f00b6092c05380a5013e018402e82f50e5a118416185f3068a15f43578f590ac6214a396c06100b6008400a82050e5a1364269838b106a1e143a146ff8dee1e7c3ec805f00b6092c052806100ba3d8c17a8f55068a423c16188530b1e215a37bc8eb10b2085484d8835127a191c42986ff0ded24f6475814710b123ae18487d8849f37840e4824f050d22ce2dd82bf0bf121761f789648f0b14ec030805f12951d2615183508e0f173c41486ef89f61e12376d09b106919fe2468749105e12d442c46678d8a0d1a077c63b01dd00ae17c802a89170214245461d937a23aa2e8c5bd0ba100de05880368bbb16fc5d54043808606ea15ec2bd015517660f0870e8aa71c642a8451d83ba3b8a27fc8b309f62c1a22bc0cb2329113e0e4855087cf135c11442e583ba044a13cc8b309e22c920cfc5dd0bed052e26284c718c1047e33f86bc81bf02a42ec40958b6e025406f81e50d35037e04a85b7033e037c04281e11b45037e0ce819f0b6e037c1be8d6281bf066c39085b7012a037c10e853d0c4618845b78c0f1822067c0cd893d005203c40a5827901ce047c26e814105ca0a444f342e58a2e13741a0844f06ce2a4c80590310752406213cc5b7043a14f40b1851081bf037c2a9819f06f2303c2db8095182209940cd893d0ab603c40a5853b06820b940cc8cb314562a341f3827908ae2e8c5b384dd1fe9115e29d844b16ce13fa1f3c3e70cce35aa13ccfc91e623e641748a58833312741b3414b81e2185431186210966313408f851d0296039a06fc095033e24f42db8c1106f200a407882590392303c0cd80df02d201dc13c84dd189a145c1a08c550332113e5d18cb3151a3fd213cc18d005203c423a811f0c3a147409b844f04f20b92227c93b07d30e642e98d1a84f306645158cb3151a09e4151834d8426092a13cc34d0dde0d4c13c4199974213cc1b340df812a067c49e85b718220de4014825907d2137406f819902c6103c227845687d316dc09d8c0f033618ac1f4885c8ccf17346ad82ff168d0fa62db809504b2067c1bc8c0f03360f441f483fd07d6420c83c82a3048610dc68d866705cb2a6452782e48ccf1c1c5158a87151a0d3437786ed0dba412453486670ca6094c4e54707974213b457c8be119e2164c3834cf199e20c0c530461d8c2e186407340df81e218741f481690486037c09c493d8b6e0e0449e4c0f833e18ac489419f833a16dc04a819f1b8e2aa6554836695272a4c1fc40bb8176022a0cfc2c3033d2ebe29e837b04392aa66d883070e6121761a0885c91d323a45d784f9177d0d9e1b38a42949f0c1c1868a4e88bb084c124419f833e117254dca9b15511aee1c186ba975714fc0ec825895270c345494ba39b822e8c65747118e22303a1f3cc770b9a31f20f7c3e7001d02560cd80950d1903de0f780f684e7094c1394a33898a28ca474c4ed17551c361bd846f031d13fe29f870c87d313fc1f483eb089e23a2136c26d1f823c5c1378f9284db09b413582711e2109b6783826d1f21273e196832b139d20b64168a508593027c1644d978142375203ec0a3059100e601c807c837306e41324d8f86b600a208ac4c7098a2dd2068c0d1022902562db862b012a197a534ca6916f1360e1f5800e9aff042c0c78d778c4a055a650c4d703692a6e2638ca08ccf199c84c8a9a9a8b114c32a4d2f829634560bd80e68e232ea41948b548e1b185431087110e19333e184896d09e625ca603c311060e2582543ca87199e301a678cadb0a0a2b7266dc341001d1c360de870d0051279e28b89e6999f363c60046f18c321bc44104bf58b6e18ac5fa445d8bfe11742fc40f7a0a6309c07b4ae7951a2b9a659cbcb09e62fca62acdc518a92ade050834294b329641298ab681ef03dc0ab4707a03a1c1c816469b8d360962619c0f70051309e16f82e100511aee1bd86ba97eb2fd432f4a2b9bd628aa22ec43108b92fd636b800e96cf10f42ee46bb82161aea573cb67065e2b9a5d1c507191d0c6e195866714ae0c6a35dc6bb04ae0b7c0144b9d974617345ce485d801e197a426c85d109a140c41d49418b2625025c2c169031a0562551caa3098a33c24f3c9e719d52cce042840e95e703f40a44ad18656207c18d4aa9999e2c2a260caa5179613045f94aa5898a)) (q (ReplayFast.packedGroup 6 0xbb415185cb028e195c4568619079e1a1c193832f117a04dc0a180d704910f3e3b187670e5e19e435c83f10bd90bb632b813704990076178890b10fe07f404788cd05da243c00e85bd121a237c1e782a306a20c9c436899b0ece19e41f88400879f16342e585eb0e761cbc35c83d511f90076178890b10fe23340fe808f05da193400e43cd820a0522176c5bb0b6e2224484890d0b0e1734111876305d90bc643f81fd011e2334847891105e235b40be8347115a044c1e642f190fe423c48881fd011e0bc42de88ad060622640a481051a6623b2178c87f119a07f4047908f00390b0630c8ee2803b244448789090b3218cc48685c9003a170444482230e761d8c5a983cf09c9088e38c872f0d2a37840e882531132044c45e401d921e24342e489111212166431988df0b860adc1a8832709ca1d8c3b387190e5e19e400e408f85e22264047908f0975023e46681c91216023c48782c30b6e24241e989110cae04dc3a9824a811f242c0e485df0b960f6c19382c110da24243b185bf03ce16f42aa872f121a175c46f808f04461ae21edc8cd05e2226425d8351056e07242b883db028e22f448486190286075413042f185e2244422bc1470cae1864099815685e30794484859f05e218cc0f28909039215aa1e9c5870cd21c5c82482ed121e0b041e7858285db0b0c691890c83fb233443f81fd0ada2264176849707a617e448743d390fe079448481c9092e115c1e989110b3216ba2e2c59906ea13142a8904f16b9125e17681e51212072415182c3047a243c1ed891108ae16643198fbf16a61ce482484970cc9160e2e585830d662d4a1edd08f121622b407782f505810bb62e281e512120724176890b211e2444319908f12220f6c178856b8d4e2432178c4b3098a12fc47688f7020a1782176c3db05da243c1618d6d07a60c9c2ea891085db18ec1ed85350cd21c5c176856b0e321cec17887550bd217ac1d682a316d20f4c48845d58a6a18cc33290b30ec61d9438c8357168615322b6c56d097712ec48845af8c66349c3b187650ece1c643a886790aa219441dc85e88ae3423c48585cb054622b4197886d0ece19e42c785ea8adb18a45bf814683fb233443f88ad03fa244418188990292041430e451f8b8a42ca25dc303115912561898766879f0c9c3a443cd8606226218fc3cd0ca107f60fe89090baa051a0fed08f121618ec29a8495121e0b0c2ff81fd028e195c126843f0e5219242598063063e23dc1ed8391079d1256847890b0a6a18ec2c285cb092a0a8c2f5873d0e720d5c824856d10da125e17a88ac892b423c48584950ece347c43644958b96161429a82f1062602ce33c854901660e942f441fda11e242c1618a890bf2051c0fe85c50c9215c41c888f688af172448643db8b12167c485908f12210f4e2da908f12160d44193817d0582243c2ff84570bf10b0643691630b05091e06b8246849f0c0c4ac42078a6e0bc418a824f0a95059e36d831882a72bd42d7414da0f221aa06acb4718020bfc55a4093858210b4253402d89e616d200ec5e910ba1afa001c01d0006029c052851f0b6a1bfc016405789ee1dba016c05f00ba016c3e385070d86181c3d783090d521b9c3c8401d80061eec18187d28007007441c85b50006136436a401d8b6a00740a6819b1881007600185b50db2136428386ae8007017402d8139003a000c41d811f0b6a00b425e90a310e900b600180a7014a147c02f805d07b63eec7b582f90fcd007637b8003814e029428f85b5003a0054001810f00ae141c37e86d90cfe01747b5805f1f76089417c816102ce3e0c79580af005a0f4a02bc01d002a000c08785b5023e1eec04980570ccd024e36c883900af0c340cd87fe8007000c41980ff09e21e02001c3db0db2029c052851f0b6a017c00186ef00ae12547dd82f90fc5015e02e84bb1ed5000e38386fd0c7a16d4052806100be017400e84bd20323eec7b586f5092e1bcc389815b02a63e0c06a86a521b20c3c10380570126000c1e947138c7a16d425e805f1f7601747b580612032125c37980ff0eed1c1e31e86d90b6a017c3e187bd097a11ac7dd86f30f5d199e8488666874316d440a86d90c921ffc2838818823f047c1d086ff860616d427587d48df713cc27b877e8def16d4357c4f31061047e2da86af0f76029c052851f0f8e141c08f805f00c23ecc02e8f6105f21eba08fc5b50d5e1eec3e38507014e029428f83a1097a017c02d86f7023e3b32361c6c30f5d1bde318805d00b61ebc37984971d82047e1db87af0d86047a37ac569108d1bce361909f05f211fa282c2f71f510f6e28285b487431abc2da83db0dea0e84282c84d0a0e1414419466790ea141c41c43a1814e029428f85b500be016c36c887510721bbc3f1866705f20e84766466780ba016c3898ec087b7029c052851f0b6a0f6c43a88390a0e1824052805f00ba1f8c36186670d511bbe28386fb0fc50f6e40683da8ddb1b7418b46c380be017417b82f51e991abe2da86490d5e1b0c84a8c408d871abc36185b50606425427b87768d8716d484a84f70ee51abe32485b50d5e13cc41746af8d5e16d427987b88d5f16d418186f28b6b1abc42c86ed0b6a20d4030805d0dde1b0c31284ad099a1cb2377c6190d8714cc38345b58fb21bdc3cf86ef0f7e017c02d85b504920794428824b0546) (ReplayFast.packedGroup 6 0x1d221b2c60d06c9071606681c48cab192c4234595819a1952111c5b90b290586325822281b3058406c41b380de06ca2d7c46d0b5d06060c090c69337032c40689288c0f030430344039c9e420c007404380b6010a1b1c59f197906ee1ac8363031d0516088875d081d01fe5388c50807b051401e807e809b01340dd438980960d6c20183888307060c05543658c2a188c30d83649297041441c4947927202022b7c5a30c8a0e4429a81ff0add118e2e58462927b170485049398b821b12494c431221124462cb81ff1f692096412891115ca0c345a8491185fe0c0c605490d86062d12485c90b19fe1734682490b8b92172c67e429185222af22e3cd031a12171c68341c5886207122a1c54304cd11962e484650d7d023e2e5808e85470a8c2ff48f78a5e0e8a477c183068923b616c874491d7072457948df86da1ca242ec32b04a1216642e8858918f009c19148bd990213cc67345f18be2197a44cc58907224072444c023004e304c2ad838a841f0904107442184a6312206ec0dd084116c608282290c4a11bc238897104ad05e62d88691062d036606c817886cb0d940a0488789b233aa1b3c367171121fe5738b5490eb11142208c2a90d72e8c675485d844e08c22a2c76d0a8a167c2c98cec8a8b1db42a28cf690b308c411282191d8d15162a2876d127120c6418859f1ae9097e013825e83bf16ec0ef8da290af16ec15f85fe90a7309c12b48518402188c12b484d86fe063a423c541072e15e241fc5c105191ad66568def1995161631586b4811f161429a808e907711b42904839899a17821e8c36d07a2122a2d3c2530b4d20d612b844f86da113a419c6190b9d20c62cf8550905331042da441b9b2636a219cc5c1166505de20d8177067119562f982ce87ff0ffc32a801b20ad209e25e84c3177920160df87a505150476063811c81cb03348ca40e381c603943ecc5730aee189a0e2c5f308c105ce0e28266823b416c00d811a801b05cc02a82fb023a44f48bd918b001a082208ec0090016047212dc05b04b51f5606186708deb16ec15d86f48b1b16345cf832916911f1e5a08bff06522e5a3e1c7c315be0cbc5b047c3865a0cac56547c18b1a0cb41958acc8f7f1efc4e889e3065e27ea3dfc9cf13c20ca44f5471195ce1c423dec30716810fee6f18dd907f6352a3ddc5750d050fde3dd8f3907ee3bda3ddc3fb07de3bd224bc2970036125a3dcceb51d0a15a470646a58c5618b4352410f809e043a2b2c6290c5a114462645638ac615942b38e888ac738442b18dfc8f3f011408d4791857618a431782bf0d191e1609b8ea88f03012c333477f8db20ebc1e48d2c8ee704dc734423184623e3c11d8ec4846308c41198ece864b0c940c181428edf2c345bd832917991d4e1dd901289a7136c26985168ea313ec27e8c168e9311b450a47438c32188c2bc455b8b7a156a39cc5bd04391cce0ee8af28e5b0df439985d08e53167c31b86fe8e272f0427b88c68e0f201427b877a8dff35d435f45c38b3e170a287c4f709e623ba209c413081e0db41e8850e8dfb350427b84f117b91bde29f81d90ba10b6e16d890d09e232aa37ac1dd050d1bce279893e8db334fc36c8e9c873b442c1ce46ef910e2e92373c30316711ace1d883bd0d663a1236cc3b11d091b5618789e88d8718a4317868c8d7343942a4447988f21abe0cd81a90d5d1ace73880510ccd1abe316861c8d5306a409584ad189911e623c86290c5a18bc5d246a5880e0e12303c407249112d60cd861c8127181c25a86090c1e024c055469d8cba17dc25a86090c1e41d4055843b094d1a1e315862d1cca34d473c8685808a0f5a33fc4b50c0e02aa333c62b0c5a0f5a217c0a90cba10bc83a46078c12183c09085ed82fe12aa25ac6090c1e017403084ac854712d42fb42078546081a2f4d0b7041a070477140db81b600a21eec01907b917662df81eb0e1d14861be81ae896b10f4342447f8b1e148205dc4670c7a094428384b508fd00fe01f80ba8bab360c1ad800e8b871b042628d748b5f1a5c264804f035d169e19782d9062d16862df85d88b2b114c205458d98062d8c1978ae08b0f10b409e45838b0608dc11982271f0d160e2c1821904563e9a2c1cf95043e3e3a2b8c025024515ae2b585548adb26c44a381d1126d072e0e581cd155d15ae2b5856d135e16344d5456d8b0e16644da456b8b2a16842d38cec8aab15544d8859b137515562d485a319ed1416066845e86330284054845e81c30384091426b85b20c620d9c07300e23bf202cc1b304d6016225dc2f51e890d8617c8504837f06fc106402f88660d840174497819a090408d44018b6e17d21f8cc7109ae335a176c2ed15aa0c3451d42ed860e0c0c52d41fd85da282c0fe89c50606274a176c65705da13644fe42ed8cae13cc26d8a0083fb0bb40fe8a0b07b6280c0a386470b1228121edc1e507ab351c77141fd85da07f450285870b1a280c50482f183ca16dc34e825883fb0bc40fe43cf984e00a4079815685e30bb40f28d870b4a2822176c9d312520bb41848a0a85db423c49485971409088e2a083970afd07f62cf8a02811f17a43598548803b21fc46681fd011e0bc400e891105da088c48742ed85860bb2111c90b0b960bb415182b711120f3c46f85bd121224342c282230f810f3e1e7890c87a70dcc2a443cf9216))) (q (q (ReplayFast.packedGroup 6 0x3cca008c0111ef211347e98f351e3a3e6c17480348023004479383bb1e5900460088f8507763dfa008c03900220eec7a0403980de3d947ea902920563e84069805502da02c41388a7c8023057401c86890676004401d8f9e802300441dd90308bab22742cd889a8aab18b400e90470fb10fce3ea820c84db15542cf87690b5626ba0e1cce7098a318a073c26d138e0fcc4e240e1847e01141ac80e70baa242c0e18119024e04bc05480e10451070e07385d5008a08fc02d839903851756022823f00b62764093821310722222073c045047e016c07389d904262224098883881cf01143338359047e016c48581c3014610cc08d820b005226ac82385d50fb2039c8d3800e8bab411c4d5801d0451070e1ac890b0aee199c08c846d099a24a407a85d5038600a22ead0bd0ba924a62f0890b87160e1c47ec5bd0e1d08fe11f87048ea70ea43a948e5a01a406c1d2902891b301bc03a8f00919b249c482850b11f521fe17b887e807b18dc01e4887910e23ca461d047031d22e645c88c317b20c244b748c3860e0c144ca48b992a22c6c1888ad8836326ac0d8488388d62efa43cc879167e255c1888ade90f321e44d8830517f921e6184830712e901ee03d887911460c2446b4879860a0c4445b407b90ee220c1838878806b02c401a807a910f1e8427e8c1a90eb07740a4485588e63382265c4cb11ca13dc61b4443982e0dd461e42b18562110c461482d86a2069488444e196d2138462446b185f21ac2410d0111f9616b480240db85f23d62020c05b0082036a402c5570681034e81585e31fa901ee069815d00f51f1e06684608b8f242c2e347c380e601bc786474b88a617fc20780bf0e951d7e312846f08e225c4293474b881e1d2c2054757810a170428843d38b1214d41e947378a4218842e84713806e445c8a34705818603b2303c1e1057630541c6860705191ad62cf89748d272ba4184897e89ab35c4447413f85222b9c158813f09aa20b2158c44305611356196830d146d110e22188d9065e228a057c0af0d25132e27a84fd121d126e2cf89c888870cac19488b888831c4c27d84f311990fc61768a7886431f0c3e3431f955a301467b41738c3218440b941df980a2ab20e0c61902e7187c3128172803b188c30c84cd028200740e0832282df0cbc128404b865e426201ec6390c662c7200ec03d09d600f426b84cd09b201844d5816f03be1104235863709660c7c0a08165052e0444169862508ee0e3c00e818f06da012c1f885370b3e1ae2025c625071e42340258c3b088633a200ec46b0c6e0d24285849b06421d5c32885ab09e2066c00e444189660c7c0a08165052e0444312838f09d6326c3198441192642340258c23192e110e2d2844313c511062cf8c790dfd0c7e18f84eb19290c7e0a08165052e0e3c31b846b09d63394285849b06421d5c3288b5d0b3e33840258cd083bf077c2758ce283bf044414b84b305a60e3c18f846b09d621ac443863d09de126c61c8705211a24b466a416f8c4a01840b7884d184e077a18fc4eb1931077e275836682df13ac0b784ef187105be42a814102ca0a5c0b78bd1060e2c420b7c4b305a60e3c31b846b09de30ec285849b0e0a0c843a287570a6e2d746188c370097188c30c8736807b1ad403084cd023226ac08884390282059414b84d909ae12cc47e803d195e32ac0258cad0b4a2d2a025ccab00961d7c31186190af617f481285ad1f9a099c130827d104216ec0ef88048097188c30c859f0b5615ec4e585fc807b135c26684d902220a5c0b28141023210e403089ab0d6a23f405184b30c46186418f84cb007a40bc3af83bb0792403c779857b0bfa09043cf403d899a044408c843900c212cc26b84d9052e05944d586b5028223f418f84cb0152028c01e85b90bed00f64d5862d09aa099c220862d09aa0abc43a862508ee0d1c0b7803d1252264c6d98a71184e012c0c7416f825a05ba4c9d1491b760232220cf3f1e5e110479d49299e463ca42208f1290eb3dc47be8f81088316b42208c2889ab188c30c861f0c4a0b74538857b0bfa0b0c36744cb8c4a132c26a884d1b8d13566628821137a099c5c58b29065e3fbc2d68fc4899718948178441185a213441089bd17162ca41978ff8863f046421c8165052e0c7c6628cc9088a1724817431f8222046421c8165052e18941c789e7099642340c7836d063e330c646872919690c7e2d28445063d132e43a902f09aa172426548fd8c4a0e3c6488ccd196218dc47e8ccb0b4a11144f148fd8966188c30c8625198e063c1b6872919721cde6c3857b0f4a17f235ac061099a04644d58111014605040b2829709b2135c3118619071e1cdc4e988fd0b3e16ac2d2857b0d6a17f44e58993197224a44d049938a0e311c49489929397329c4cb8929847a361a47ec9d313ce12cc31289cf0d6a27a447e8c2f088232c247ec9eb184a272c494809509fa23f24e5c36d16de272a4f5c507088230824f4c9e713c5273e4e789e293cf18dc3198c9093c712cc63c831e93a72e8c66649cf888a110c61249cb994e0dcc61249bd815220841a349ab81ea2a0a39bc4d9099a135c2598625211a1cdc0c7836d191624a44d58c91161e323c644863f0b3e1bfa4d5c50719721ca46664929994e21ac643872919551cde240810301fe103439b840a908f032c49447498c5a) (ReplayFast.packedGroup 6 0x5240f2804080b7007c070801f020a000a00fc0210336017437d85b4802b017c02d8235042a203404f805f00b6005400f80a70b66029442c40a7842a017c02d80a710b1038626687408113042c04485268163085c68e40a5850a029416640a7802a007c0f8880d002a007c24f8702814b0fd40fa406184a625aa02ec1a90041010e2c58580805b021441f40218042010c030830701c60c443c980a70fba0db41ba805d0fa100860218061060e008402e87d1005a13ec3bb402d833a00b202ec05d01c6029404f84d701c218946dd81ac8043010c030830701c6017425983110f26029c3ee80a5013e008400a838b09ae13340d680e715e6072441840a783ca2bcc3bb83cd027d018602180a701c602943f1811f067e1fe4194806102320edc058411f85ba424c2e7815c80bb047c071805d00b604e40ce81050086056c053815d8f1a13ec417415b860e1ddc09fc4fb0fa1047e071805d00b61c02071c0a70e410186030805f00ba047a053c0a5068a018402f805d014e038c0588119076e047e1b08f548233017c02e805b1d960be475d40e380c2017c02e805b01c60bdc17a8eb9076e3d2a053c043014a0d14053805f00b61f7408c87930616216411a87af03d60b2208cc3db0cae426c26d8002814f195c0a386470c92029c26c84db0dc9029e05380610b12046407187e70fa614ac44c84db0a0e16d208cc06101623fac1c887d28087029404f805f00b6010c409811f0232092c16781e11012166c3e6834501c602c208fc043013e017c02d879905a208d208cc05f00b6092442c879881c7017c02e80db85ee0bd47a740b180be017402ac0db1f59010e021864d014a017402a880b0b261f345d387b501621fb419f8819065e3d640218055101619345d387b50f9a02c43f68819065e029419f859300be0be47d640b185ba424c2e787fd09f61dea02ac7cd00aa010c030805f00b618e418487990492092c2be86e9039217cc4048811040a167c25986a680ab010c326805f00b6186431880551016192c3e68ba70ffe0c243da84bf0f3242b412488090392167c353881080ab015405840e1814a027c2e781ac8163047c30c85cf0e0d015630c80430c9a018402d80550ffe2e9c3da84d10b9e19cc211820480ab0e4402184bf0c321934030805f0f9a2e9c3da85cf0ef602c402a8fb08163010c1c884bf00c2017417c8f5f00ab135c27d87fc80870294030805f00ba205402184cf0ffe0154323834510161f341c883611eaa0bd47a54055902a157c021c8150742051a020c01d195206a42668002803b18b429981490162189430f86190c460b840e484b309ae1364266804112e2010c00e819b0b6a20a402f805501ce194407180e081cf18dc31c87d281c71d3c38c8c790aa1038627b878680ab092c2bf82c30a89010605884d70a661894365819b0082038402a84cb0b32238202ac0b109b2135c29986250d960152070d09301a7034c6b640418a661894365819b0162136426b88ff0a661894365819b0162133402086370c722bb427e88a8808305240f185330c4a1b2c0cd80210162135c25981c9008223843288553118502e605c853305c2189402081050292063c02880290e1a1222067c0cf0b2e168c67740cf936216244db40b98a660b840208105029207a401481bb0171030e2e38ffa817304140a485330c3e02e414290a0817318b429986250c32428c0588105029207ac43a80c301721ea4170804103d212cc1f3819b0e0a08d4459826d0c4a00a436581c9019d030e08288750a66424c06180d383260d1a067cdc705b623844c089a50d4d030e31680b9106e175a05cc6230c32187c31286cf0afd02c60828533011318941144055833623fa020c2df0a6500ee2de837d0e6900e606181370f3e06d201acffb1fe216b47e340318cba17e2003c00700720e6409b80310256031c2bb805b07e601a410580348073001c14b80318aea05ac2fe40118cba17da003c57501c208fc02d83f300d209041058011005200ec0888119052e105421c80310c5e197431686290816022401f815b01e2067414384dd2206053c00340318076046421c84150aea0fcc12081110fd60a5c02d80690416004401485730aee038411f804101c60154018815b15e6001c2aa814709b9001e01480cf1b32045c01c8c4d000e02c48038fd31e6a3e6c17485e709362ab2058c3bb1e7a409c8108fa105d2151c54b84e71efd001e8068fd71f0a40a48199031204602e414a84e702e20fbc003403182220a5c070803080ab0674018c0890062464201dc05b07e601a410580110052090403585730aee03841cc87f50156420c02a803b141a016c49d823f011246442e09104807711d432e8611032a34bc01d4055808203c432e819500770224149840a802315dc1f9806900220464105806b00b604ac09b8035805202ac23a85ec80230fcc105824100d208542ba80e1047e016c216843308720e640de87eb081a033c0988137022e00e400880e30c5e1974298828d189a1b246c28de705d2039a008c137026204ac21c8433085a105401a80108073411c0d84035826e045c098812b085a10cc20683990152366402d8c4d035206741a2814904aa00d45d2847b07ee0fc201ac03b006a00e478c813f00fd00ee7bd8f751e86193c43f403982ba0ac47f08f9705d2175201acf37078a)) (q (ReplayFast.packedGroup 6 0xbb427e8890891313f417643f384a2058405b853b09be2dbc1a08a27001e0fd21c6c30d11450d1e27e8af082c309440b08d87016e0cf43268095060634f20b0c2510b56058219ec1e50171058605b8b6f070616dc5d78d870a760d1c32c86f10e9205842e9908502860cf42444347816e14ec26f864d012a0fcc1618d6d071a365c1a343f392aa13dc43b425187e606741f980f3010202dc26a859f0642425428785fd060e27d45fc8beb17a62d841288a570b4d143e040832113b62cec5968b4116262b2c2e7825104a60b4c376876289ab167c16a43f3816e107c1f9859f0b56135c145842f130613bc4cc43f381e6167c1f98483915e13dc596441f8b3e0b54079c0b7003a03ca1c3c99b0bfd03ce0cd81a90b3e03cc181889b09ee107a079c59f115e13dc0d48b2c816f03cc1c385ab016e16944c7848303ca2bcc2d285ab131e079438785bd110d120e1c380b70b4a2c241818a8488f725ec183895c870f11ec1c385a50b5602dc0798af303ca13b44ce447b816e169427d84ed120511660f288fc886b37445f84387816e169443784ed086902de0798d87016e0e1c3268ba503ca16ac633438781e6361c1c381e5016e193404a842389f601ea1cbc50911de421a1c3c0b70c9a03cc04a84fb042e0c0c1838890842f135445141b995b20c3451f41618bf21e942fb875d0af902de27380f30b6e18ac36280f316de361c2d58161016e0b0c0f2864d012a18741ed8d4f0606367205bc1b90a1e2634495896304a602dc1fa416189ce03cc326809502c20b0c24183db0f4107c627d8d7282c316ac0b080f31b0e2dbc2db81f103b608342b986130b6507c607985b70c9a02545b78d8708460584028853b0c5642c40f8847b042e06dc3a584750222174c8cc865e82c3139c079864d012a0584161861d071a14ec32583991b0e2dbc02885b707b611641c3860b01560e5c28a8b6c82c303cc29d864b0732361c5b780510c9a025424185d5070e42dc0b045d58b6e0de41f5874a890703cc32680950c3911ee18186f2884713ec43b40f381e6167c2d28b3d0c4203cc2cf85a518da16942cf84f30352334a20ac7bd17fd03ce079859f09ce193420a869b0ce510563278adf061a070452240f38b3e03cc2ea8423082a067430d441588460c1c206c4fb119d0fce183840c81e7105407982dd02261a8484340f38b3e03cc2d580d3131611ec24185ed09e60cbc36e89a307e613e44c145ed926626b42d3848281e703cc58144158b3e0b542cf819b0bda17bc20a46a181b2155a226c307089917562ea8b028d3721e40e0c62f03ba0b9437a81c11dc51a262628bc28ceb1314581467386063522327c5ab12ad18861838bfa81e7066c0d480f288470c1c211461b860e13cc5f5461598da13cc66945fd860e2ffa2f7c4fb113517b61818b0309f622ba2eac4ed164116d61a8819302b516c653184f514b516665078ad28aef0de439c45738a761ba41ac83228ab716ac4a0416d8b7a05b22a9c5a50aa508060f28200807716f401d455988e214fa2aac4fd1885154e2c98ab28a7f079c0ea80288403080442885338a7a14fc07d420389e6263a0e1c5ab0b4a164c4da404d898e070a00bc01707060134101452b9822149e08f82b107cd01365d7862b043a188430d8615009910662c9875088030b0c2008d6d05460e3212cc82717a212e45e042178b6e1c2420c82588407080c12c8383042d05b6101837902d9143e85780790719139e4598857054620da01dcbaf06fa00ec10e853f0561133e27c88e2899b164c5fb44bb88ea16e468b874a893f167c433449b832602aa244c1a501550e662e983990af10dfe0508dd6821b19742ff40fb821a03ea144c46f023e0ac41bf81b483ef0a1c0fb82888907167c4b4447b8b5611ea23fc4ed09e62e0223dc59f136511d62dc8d548867144c28a8432889b16ac35a4433834e02aa217c5b908a60a846b044238b3e2f0a026c04d031d107e2cf8aa0882b167c53f440d97d613dc46743f789f6359a07dc0fb005109565fc84e517fd03ce28784fb121103762ab82dd1dc6074c0f1862f0cb2037407982548517135c14543f38b72114c35043db8b7249021e7c4c909050e862e4836184a622821afc6250b9d02962e480a4867f0c1c519433b833a13720fbc04903ed0ba6028811e803b041400e80b885730ae405542db879a055c0f481d70c4a1b2c10242c986ce13ac03f40bf80a21222046c0bf0119000e00188c2858f000c41640b9800602e2026c00300990af6001875e8563000c4d542a38006211a0c1c00303050a8600182a28527000c6a9428b800616c2142c00310a50976001888881bb000c06e425580061d82072c00301c9085e00185588417000c217420780060af2102c003079d07d6001893a837b000c6c740f7800603da0d8c003184d06be00186ba8213000c08441ad800625c20b8c00306bd05b6001855a82bb000c20f415b80060b1a09fc00320a502ae00180aa8053000c014411f8006411a08cc9390541039e0e4869481c70b6429b825302f10386314904c814f1704042828a814b19e410385ea813f02fc167405f800621a202ec377035d016e00181071865015e011825d20d5010629c847e804317bc33a8650803f1ac425d8f46802b07ac2df869a8007017400f80e100b6007c00a8021033616d400180570042) (q (ReplayFast.packedGroup 6 0x67424f427784ee2122155c28b2126106400b82ab173619443a787190dba0cfc24f835f95e6113c6bf433f89ee10d2155c105096608a41af844281c701644a5884909da038a13bc4b908f5037600b80dc84ab020420f414b98da13ec48a4115886a13cc42440e390c22f9206ec8310d2a0dd463d405981ba016400e81a9096901660d58115007a085400b814b00b2038c14582ab01c60a2c01e825518960dd42e281c915e60c1c26740e3802e00f4328874d2092038c5678b3115c6217458b414b897e131419f8552822b00f400b83610296007413b86510e9e1c640d48017022a18740b780e715e50d8600b82dd2126044c2e781c904ee19443a7871909be1a5463884fb123109de25f84c5189d052e01e8277082a0d84145814b161a170c5a74361802e19443aa867906c215540a54361966e278440e8ae884ef12fc26285530516313a0b7cdbf19c9045663884f319ad038e1838bef17aa05bc5b240dd842a005c07180dd097606a41b082770c66045402c82ab89fe2c1c59d8af30392171202cc6bd0e9e1cbc31989310b9219dc19087bf1bc20aac35382a904a6016208ac0170d7a1d3c25d8255022a312c276886484ef06a425d80dd082a143c0a5827686c306a425d80dd098a143c31983610cea2b0c4ea8b0715ae0cac1d04361989618cc2e48599060e2d644f78a9506c1166618386888a1f12ec586830703522f3213bc4ed1655095600b86bd0e9a4124319830704a9052e00b86390ca21d3c08a83071811045636e87190d82143a071c0dd1296038c13b861c81c7193455184c5098e045454d814b0b920cbc62f80e3142116362c684fb09da22aa2c6caff09e2229a2bec1051aee0f9a19fc33f05162bf219fc28b067d15ce31286cb0a55156e5d984f517d5155618386fd1b62016c1bb8d7e8aa736d481f453f915e13c4590453b960613cc59642778b9e03f457982e10392064600b847f170a149c2cc80770c7209dc0c8865081f703ec0d681488a570b7c07d884d0361143e183844c88ff16642878d9504a611fa287c50f04a62dcc2758b748a4f2b042798a1e8a2b314c62f450f9562318226fcc7f09f6248a26ac4d51779133e26780170d7e1bfc38b86db089a12e426ac4fb1191133e46984cd89f62f1a265c883177909561908254804706c4011405f8612017a25ecc7f16f62f343928a1880bf328c5254023840a008c02f44bb820a1a5a24fc8b5123e222c46a8725117d11ee58c830717ad078e0f1868a889b077c5e644438886243c2788cac888712f427b88f8883f107c47984f718c5107e27984fb121d106631b8639163109ee13d850888031f042c642e3860e0b8c5f543f78c6a10021f9c24f060e02da0a8c15111890e1e1c3830317310e1e570830d148d0e0e3b784f915f62eec1948b7080b7041c0f181d300b50d1e6c88ba4820f3b8c0a481070361016e0d8805b02ad0aee1868ad882a30c1c0a884f7068d093e68884fb1a99091e220830703e307c458084f7114d0806603869283bf077c4f741ab85ba06ac08941df96b2169c5e341db96ae169c5da41c38036021a0a8c8a509ea22b205bc0b715d613f445340b789f613e44524017802e02dc0a8864d0a8a070c12885a5002e164c05b891b02a219342a281c30aaa07940ed816c802f02dc0a881df0c9a005c04a820102a202dc0ef80170b26167c59c8c3d09ea127c0d1824e8403054405b81df002e164c2cf864d0b7202541b18b39049e35b416185f5070e16ca0efc1df002a0d8a0efc6f503ba0aec12340178706164c2d58151016e08042db8baf002e06c41fb81df03ca30441f944018c6e18e458a43f7a15a02e21f9c0fb04ad08061c185930b3e054405b8b39003a08021c1c593016e0e0c20c84cf11e10e0e30e80b70975076e17090ac82a302dc0ed85930b4a02dc486838302a1077e4ac830712ed054605b815103be0fcc18185b7002e2ebc2c985ab0a5625621f9c0b70606164c45884f7165d0e5e2dd86068707193404a81df8b26167c05b86e683b7156c2a98593148e167c55583070802299a0d7c371088505460ed8593035e054405b85531502291c1838a6705860f6c27c8a7683b7076c0ef424f8b3e02dc100c3070999077e05b83030b262c1427d88b0835f164c05b81af03b6291c183819b14cd076e2c980b70606066c1868ae0835f164c05b81af07ee2a020d7c0b70b260c0c0f88b0482a302dc2ad80b70b56164c12740f388e204fa05bc0b70b4a05440d785ab08f603cc14582b0835f06a4079c15103b6169421a81db01e602dc29d84df02a216942d5847b0706077c0f281af04010e0e2d2815103b60ac6326882484a3079457941df8b4a077c1838bb709fa23520efc4f515ed076e0a880f3016e14ec26f85a50336132a079c59f02a2169459e80f30c4107062d281de82a305440e085a10bb2076c25041c182a2107c0ed81c10b3e113432741db89ce054605b82510b6e2dbc6c38baf07060544158839703b6149a1cbc4a10b6e2ebc5b783830a550ac60d4815082c313f42788aee82a3058412880b716de0e0c2db8baf1b0e0fcc3788151035742141cb415184a214ec05b864d09be02540a8830303550546128853b016e0fcc2db8baf16de0e0c378864d02c2137c6c380950b561354608853f0562047c0a890851b5d05460a88d1489ab21dc27e894c85db) (ReplayFast.packedGroup 6 0x3ca0a8c251138100f6183803c81bb091c27c84f3186900f60208bf901ba00f2091c32f10d90376020863901ba27dc0528123126a2f1a091c1051296135c1458bd5036a25e41b681cd097e20c201ec04117de00f40208bef024613dc4694123814a039c0208bb5014a048c0a884f9178d0546020828b1381048e27a8bee81bb0c1c02080dd014a054409188d3099a041426b83e702aa00641444155820a135c1f3810704b20a220a8c3070082048c46984f717dd04fe08282da81bb0c1c091804101b900e634b803882470c1c02080a50e662702052c80f00830c1c020864d02aa252c0528123035604fc18481c3084601040aa894b014a048c0d5813f0612070c01184fb11aa221445d88d104a61314270413f824602940d58041027e05544a581a70881048e0ce815502460944020894b199d048e0528041027e05544a58639024605440d581a70612070c2e1840c838725b4011844d0d22082a0d3c4d10c5e16e42298d610682069c32f851307c2070c6c141ab814a06ac0aa4151824601040fd8154824706740aa8af30392005c31c80411296193426086a705c5029609f81550246005c020813f02aa076c2e0894b049e095c052840d002e0554020813f12961704127825703c6029631c8bc9014a2f343b384e50612054454a425789a210cc6b0424f802e010409f815503b607ee4a5844083c718e42e141db83b6048e0f5812283b719340ce90950e6618e4184887915e625cc4b681c909861a9a0aac1550606076a0d8c5c3174902960528bc282ab010484a819d0c9a0d1a09fc30711d204fc020909509760aaa09fc307118a0c1c09f8041212a2a920a8c2e512d904fe18388c5027e010484a815104a2333a0a8c041212a2e5427984f9176104fe09f855b118a18e400b88eb0d4d04fe3268aa880830c1c02041238b7a3b8c31182e105be07ec1bc83810051040628a8c530725039e08281070376173a023c5bd02aa1cdc15e837d216206d4023851081a7224c2778896808319340698151050a078c09f830904ee18e40698151050a048c0f1813f03ca044c5198023002e19443aa81010626135407384fb0081040643a851d0aba04040d88379049d04fe26b810504521c343128471027e095a15ec6f705121482155c30305d905562de837d0a423404144404191aa0104468412382460a140aa82f101a61934184827780f613ec4b6412384ee055201cc03902450556142815101a61934181868d11220e5c0aa8488850b034c14282ab119e13ec5e142ab802e18e40f1828505560af43a78a330ca10af629b87190e8a1a54169865a814b2f240528bcc855711a4265428583c609de2be815084b3075c14241e38606034c0edc891027313c4538412389ae08a409c8471032a048a0c7c5370d71054606986fc81e70df40ed810701e6063a069c19d01a5039e0f1884909c22f12069c639002e19340698259061209dc328874f0e32054407384f3174a09444b64277802e19345e08bd106ce25cc23380fd02ae0524011825105a607245f68beb0a722e32073c64d09e62e945e180e70291054607e830309e62972069d03f01fe005c326830904ee0d9c4b98d7f01a6055c849887502a2315c1b68beb05a62d7c4f9813b0d7e094c18e871684ef0c0c00b863901fe1934328874f0eaa0bcc13b870d01a61a342d8837d0e5a15646dd42778e3203fc00b8277020e0af41b686bf05550af66bf849c855719cc14ec1bb02ad09de181827706da35fc6ef4277802e193435f8bd30ce621e45d98023206a2fda05fc0d3017d099e089850903921b42069cd7f06f6034a12ec70b037a0ce205fc4e3021602fc6bf41558b6e1d2c23a814b02a9095612985cd1bc1091e60c84f518c1082e4f78bc9178a10845ac41e396b2094c4f741df8b6e418a0b0c161114a13bc45541db8ba214cc39641bb8c4a14aa067c363019d007619e801c835b114c68641918146082a0a5c53d0aed045603888d8820f11bc365405380a642fa07bc01904b9003614e800c81c70f2435940d9897e1ca2049c0cb012503561c380d48083190402040d381ee041a05bc4f114e500f62798bc68047008c01e851d0c3e1b1a01ec02303ba0f34399803d004607741e6873307e501667f58ed707563f82012c267014d008e01181e50e1e16f412883cd004a00f60d488da804b1c3c2de83f28047009401e81e30046009c06982dd0aae03646de403d8356009401e819d0516038c259805908ea0f6c2e98195052501661c28059016d038e21783f2807b0d0400b864d01c6045401e824701fa2bcc0e48c4d09ba19447a08ff70e9e0c8438c85510d4e11f462590d0822b038c012864b048e173c311839903e9038e082894b01c6154c00b803d0ca21d3c38c81510296120c08a862508e211bc0d68256822b063c365811482a30af4365805a82970c1c37e41158a5620d2071c0171296154c0a8894b007a19443a78719020a173c57982bd1b76016c0e4836d037615443a1882b0642147a02cc0170c7219443a786dd01c60c1c0ef84f900b1038e1a08017082a0e0c4a484bc81bb2ed427e88d280b3076c4f6404d897e237a012c0dd0352037400e8059083e2bcc0e480fd04aa078c01180250322193402640dd80b2005c07184190556045413b86510e9e1c6436e833f05ba044c2e781c901ba052a19fc84909f6))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc538816106060c1c278889082c306bc538816109e20e320d7c01d035e0c0c0d48d3c835f06a407340ef843e03ba073c0e709ee13ac455417382e60c0c15d417394be0c1c51f416f8a6a0d541ab8b830cd103f629a80fc80bb11bc02e4101898a04020a1c4f31479017e02f814282cf1b5465d893e82c3223c2788a40828725741818944816f04ec0b08303016d02be1ce80ae82772bcc09d407d80fa17ea09dc01d0c9a02e605c802500f613ec09d40b9804a02e4011413b98ce0c441848ad6823f0c145a340bf804a02fa07ec64303fe162c30287aa81f7261c279899681e707ac77140a5814a13c427d898681bb0e4448840d983c613f4277890481a71bac20540c38a0234a2060c143064a0d12044c42d0a0901361a0871100990186278891680b708a42f086171515016634185870bed013602c804d1da60edc7ed404d87860ea476a4035820e091c2c981ae804b00940ce80fa804b03ec6e780fb00b6009401a851d02e61bd201ac01d01f6009412c80950112013438880270682099406c835b06b20d7406e806118b2030407e81670b1200d46b540c19ff63f242c48167018101860858229023e055c62b82d3027604dc07980d30186162403040f39ff63fb41db8ed881b3009c132801d009a0d046bf81df04b21c4462c80f301b2195407e837502ce16247f040d9989a13747ef80d91f85059e2798cdc81fb31f463b85cd190903ce7f18fc901b30dd406040d399f233bc2e68cf28187030c1af81670e2d030e5ce8ba880c3311427a8cdc804b009c044801d01f6036407e802504be052c061836d01e601840b783411ff63f2406981c280c31004190858900c1030e04480d901f603f40e980c281a716242cd80d319f5030e00e83410296013412c80c283a703ec6bf808901b2052c07e801d0642085c1ba81f1202205be08084f310aa11cc0f3816e818331f40608b78838718540e184f316ee31c4635866d142504061278a23146900960ee802480c3085c08084f300c103f6044865501b2116407d801d009a0d04847871101ba0d646bf8c4d09ba22f462c859b1fed03763a185ce81b303ec06c835904ad036607d825101f600741a081d3001e0364317820a81b3074c013808901f600746bf80d90a3a3b8c13281e501fa116c1a081fb0642085c0f883751042037207ec541157e03f42bc420b870a042c43a8dda81b3189406c41fb841607ec7ed83bb1fc9082e7f5820b1fe5074e1ad825701f503f632584dd03a5022607d8089087607d2044c01d068209cc00780fb011216cc13b84090b9e03f41708b8484ef03ec13b85ce84e702245a682730e7e3632139c0fb00b60074026835b1afe106a12cc833028d028e05185da8113096407d85cf04a218943118279011209ca13cc01d01f6096413c83410b9e0b7c007862f0be204dc12582130ba607d20e9c45b0112074a13cc01d01f61ccc128834104b2003c3178dda84ef188c312827386d6016a12cc0fb00b60d6c12bcd7f1471093e641894318fd091e2c9859f18d1074e12386d303a640241d69000848f23943a99007075e3ffa0e9c3b9074e4052061c5450185041e08381d318dd03ee07d857d0cd6007401180498092316c27888f4842f1dbc54a832b065a2b0a07dc0fb0c39074e1b88375187d041e1b98375183903ee08283cd02ae074c30c82e1042e428c07d810711fd085e00e802284170e947f041fb875e0ea47ee41f18802162419041e78b9633620f1c8e709e230b20edc63b08c507565d1886b13a6140c65241c3965a2e3c6688a250d46335a080c10108fe315454785c912d501866698855172228a40308ce08357070c0d583cb077e0f1476d41c38356070c1e083b91dd5070e76f83c7201106ee4d484eb133d03ce08580f281130e141ee810b01120ba411441ab835606ec1dd83bd1ddd06ee77483c3205100760cd801c83730a8c1a84151926e168c517401d803a05420dac92109e233120d8cef1044a3ef20d5d00d200e0f2476e4067856a1a0403341a7885a1f1a0aac0c9059905460d4861c8273327465b850b19f1047e24080f386ee0a7206cc62306d5034e8988a308183094c50b404989f613b4482401d803a0f32001c72d06fa16f438685110092000c37b8087014603041f5908c816f034c27e80b6814b21f4276887a807b0a7c19b839a804700f40118279009b067401e802312b62cc2011c03d00460362023c34b0bd5008e0268023007a067402380f302c1011e011804d033a135c01e864d008e085c27e83f0809b00f4011804d014a03662c6819d0045029626b84bb020a06d41b6819d0a7e036458784f11151013616a803d0c9a0134377864d212a0292026c023007a19340dc86370362193402680a58272085a026c4d7212a03fc0dc804d0369008e01e864d014a008c29380f306fa2e1c1b3868d03ce075427b811f1b76085a073c8ad09e22c7a011c03d0c9a069c01181ab1535008e0d3803d002e039c0f8853b15e60724353863502a213cc56e8b2f0622008c4aa4151807a2b5c188815481cf069c052803d002e252c0828151020e039c24186a7037637ca0d5c94b2079069e326819882ab00f44a780231a6d054631b864d1172008c1fb40a5807a1cc43934041869609ca01ec307007a02940aa80f300822f1c27d815111a505560208307176a13bc5f140f3820a) (ReplayFast.packedGroup 6 0x2c0c2807100e600341a087cb065a3db2006c07100e60cac032400b80e6003402b800b00de058c789400d8f92426c040800d010a068441e408580e201cc283863b0fe62b44400408180ae002c0b1806f00e60a8c4dc8f0a80af0a74005c009010201c40398f71001601cc0388f7300ae217c330806586823db202bc07100e606cc00483ff0a4a3dba005c0090c52002a006c07100e6201c42f81e315a218ec3e4400b886e06cc21280bd0cbe1014045801b07c90026032808500ae04540378075014e002478d8ab70305002603a805700de02140048f25001a05fc79186611129002612e808500de01d402b80a7022a26e478d81811df605fc79182ab09323c84341806f00ea002c0048097013215842ba8f0905f6121c104400d80ca01d402b806f010a029c08a81811df605fc7918d5d001e17046c6840f091646a478d818d1e4a04f400682ab0eba1264790400d8c8e158403a806f1df6357431480910136123414d800d1e1215d438e841704a10636042807500de015c05391a91e3605fc791825d05410196053808500ae045403a806f00e63c3c054806480af05fc0538085031a0abc0d9806f00e635444dc8f0b048e363402b424780e601bc0d981811df23c4c6a884af048e1f0c24c82aa855f02140d980a7137202140bf82b110be13ac427418d814e0acc0c68343053a05fc053808500e201bc7818f051dfe0a8e330881b0ff60ca43f442a18cc20aac42f81a18a06213a0bfc17f014e02143ac90770c5201d40378d5d022a0abc3f086270342097428c41a180de01d40398f0f087a10e42a182a30341029e05382a0856301bc0398f151e26198478542ab900220f419587f28547124406b8f08810b0214150c7df0541091e0c084af0c52192438e84b1048e02a43ad42a1904613bc420429d96fa0192145c63f06350a163f787cb060a1e5a0efc1df0cd60a14144c78f09e2212a142c1a303bf077c0f784eb1095077e0f7885a833300a40e981610c6602e484a8199004a138c6bf903b0392077a0ccc64d03a6066213cc5b919e908ae27b877482130424264883b079e289c1018584821304242e08697079e1324115838907fa0f8484184a88457042449e82038cb2336a084c839020a0fc4277807e82070b5446e8aae81c3074c50d40c3821214c2047c0c3011d021e070845a80070af4115805d00060df42de8103010d07ee08f81d301a9042e2cd80b310d9017e13c89a703f6017c13c89a701fe080a02fc05f021626ea13bc05f1375042e529828880bf017c13b828513760a240858a1d02ad0a2613c8028850b40e400e897a84f3067413bc88109e22672138c6370b8509960e984a081a7034c55d422584ca3b5c1128fac84c703745e840b38a6a172c3b187650ece1c641ab80b284bb0a6c014425384a607bc55342539a7a066c5214083865e020a0fcc0ed0225078e0fc8a5504a6078c4b341f983f22b22129cac9004a29540fcc1ef06062e4a0f7c1e10cad07960f0909083c700745af83051591078626c8028839b34fc0e1ce85035f0eac7384179802e047a0b4c16913bd03ae1808a9c819303ac52640138b6e004c29785ff019217dc0ca81a90156174c21b8bf4802716dc009852d0541004e2db8d610a62098c2db862b0cbe05e44cd80130bf105e631585b708a611440f74173860a095a0b6c1470d1905a60e68b3e81e317242e080f081a7074c15840878a22021c66080d282b30e4447d4153804e006c0fc414f8df205ca0a5c271015d03ee6c58d890cbd03c629b8085082610fc0a940a78c52251a041c2530b920c5c0bc83350c021dac272402d857e00b2014c4b503c600a417f852680af06bc016c02d0d5a1ada014c1c3004a03ec1828526801f066c04285bf031a003c041870b081e0de4078816900ae0784014814f02b244b421b86b712020e7a02bc08502d2029c02b8ab9029e0972078c00f0e160de4078816c801f052c0b6814b031a066c042862b01e205a40a783430eae4164007809c823f079406a811f004a26da08fc1e5023e30020f7c1ef0cbd079665f81e509e224720f2c1a303c907b631f81ec84e718f42e4842a82e70b7406040eb916e03ac58540db82e62a446d28b1a80ab036c02a41cf83e637b40e5c56d04e6072c0e789cc84e726c40e58a2e827707ac09d41ed8b4e0cbc40f41d993ba0b42014c1ed03b200a2132c22704763b2a131d05720b20da2040c08104c5097e0e9802283ab074c0ea4259889612142fb425784ae2ca20e6c1d1039a2934012895e84af13ac59a84f1033a22da020c1d105ae094c33e87170e3e1b6c1998041062d094614684470f8d028605082d0849f00940df80c0848f1b341f1413d8862176a03ec587027a1a0c03e416d8bba00a40f6816c845703fc1be8ca0845303143cf421d899220ea017c02f0b0e276420542178c7a368424a8d6e84170d944ec821c840306f4207416f843e3f620a9c46507a2054a077c59d0c76172c0b7873d0bd608ac07741fb89ee2202023c73b0ec6011a0f8c5c90cca166c52441e785d6337a0a2c111028a1042023c5cb008e21b2069c0d30821079666e84eb197d03ee07d84eb09da26220f1cc651b55077e1b6883083bb0dd473841d3833602e20e1ca7b125d056663a81588147028c5b541af81be03945a6833882c319341008025052102e632681af0172)) (q (ReplayFast.packedGroup 6 0x3ae40238039002600841828099042a0b2c0508085010f16a4535408583ae07a484d85710409011e0218225042a08d4118801300420c241828099008e0b2c536827b0e21011e00e8013013201f2021c0130132010c023807d8b52034a023c235042a02640108305061208c4021801d005e29b2021c235002608540ec803980260264847801d0b2e16a45594013802600740218013042a011c082803900420c241828bf309ea2ee409f80bf183d011e021802106120c140438bca8087115c009402f868227740a74013804202640098309060a011c5328a6d14de18a4847909b0c7e299c52f81ff0a6a0e442b780fd0e461cac4e187190cf616ec1e98a5b0086297426c86c5005e0d0452882d9065e23b417e848f1fcd010e1ba804280e3011c346401590b2160c010834f02560154119801e802700841848305013208542db807b002629b4847909b14ce084452f820b01b9004e010830900f60c1400a801301222fca00ac07b0b6e004c0108305042a423c0a3809b2136084400a861300e201f4042808b04c62fb2045c62b0a0e2ef427c809d1759021660180dd17b501ee00e80468043008403d82570103067405c407b8cd60082038c215211e195c10884d300c900860f78071042a095c0cc831100422b9443c8add012a13dc03d4071803a022a010c21503de008400e8085010213dc0cd888e804307bc03885a9042a1a3412b8161062204ec3198add13a2111426382a7004101c610a8071003a099404c8a4d01f2027a038c21500e221e40cc8256813f050c129409ba146041428d4071805201c459b8b2d214603bc3238b2e813301d4040c215010225f2038c4eb00e102061738047808e020432b808b06020c2404c84f1113d026604583010346025a048c4eb008d022e04580810346195c023809109e222da048c1a3061e13c4447408b8102195c048408789da011a040c08b0102021c1808091808e08542758084810f02041878301010e011a040c047012e135c0488309010102460238091012f011c27582528123135c421408789ae13b4585408582ce2cd2040c4ed147901960328227043202147d140659f7a08cc11d82371f1a3b3403c8fa4808f01c41848047003a01d40324071808e01d4594830f003a2902023c07115b60c440b980471642020458f80910abd02060388adb062205cc1858a41010e18640ab81050101021e29181e4810313cc57f404780e22b6c1888173211e01c456d830b148201bc10a831102e6020404b81eb0f52275c0238b270026195c84d8b1f09a6021c2cb8084808f01c456d82a506162904037863b0b22172c0f38047064e0cac1a98267158d025e0388adb0616290418883d502e501c6182807106022984160809680e30c241828be700e2051a04bc309060a051c5f34071860a0c04530830917ce085430c86490c8e2f3c3d48081012e2f7c079839100e216dc02c891080e3165c0ff821517ca0b2c0388fa6812f0c241828be70c8e02042c585350c9218640e48091060a0c045e78a610ade1c8c38c854d02ae0dd40828bbe812301bc323808101de18643098629164e2b6c1858a410b9e22ac27e841d15dd022e26d81e0810f0fe42838305161d02160d88fbd00f205ba040cbe1060a2c8a038cdcb055a27c2037c07113422cac0378301153d01be03889a1003a01ba03ac0f900e719ac014407180e233340128a9f01f2317459584fb120e066c6e44071804a19bc54f406f860a2fa2036c24b046a139c02f858f00da092c11a806f0ac2139c02f81a900e226a44df84450b963ee40518fbe80e306a40f7406f80da092c11a84e700be06a4037895f12aa426c4b0899112a101be125823500da139c02f81a905ea0be403781ef137e042c4d8406f849608d4036856109ce017c0d4806f0b7e02b40d484e70cae426c105812d1ec63b0c04383b11ed101be4d489bf088a076a036c01d04960992032c0eb1651015e08183751749012e16180d4801b035c060400b924a24842e48926801300340058009061a0c443d880250f29003600483070017002c0e980088017002400587cf0f6e0c24012879a8017002418187ce8013002400681df00c90026005804b004a002402b822b04a5015e005805705fe1f6a005c66b0015012e025800d09e21e72025c00d09e20c143eb400d83be00243be800d0012077c025877c80cb13c44014057801213dc275878280970bfc3bc400d8eea00943b883050ef1002e144800980121f940ef8009102e002c3e2802502e61e8a005c1df00120bfc40b400983be0674053800b001201d403782030682003402581e30f4e1fec3e5832d1e36015c3fb82a9013e3f3a02bcd8d09ea1fc2025c00900160034101807100de01cc02587ad0fd20ca413586e100da0c5413a887307ea218c25288708097002c006834100e201d4037832b1eee058c78d400d900e13ac401400b80e2002c280800d00ae1fbc3e791a514ae012a02bc00d00161404038807500e6015c01282850ca60c6c37186030c7e0cc427487d680af0034005850100e201cc02b87b305161ec202bc00b0a020034038807305fe1f2c18d8631028d0036006800b030a1fec40d84250c5201c403783410fd20ca477f82810cbd0036005818500e201cc006881b0ff60d043f483291ed900360058185001a1fbc038807306821f3c1978f6c801b) (ReplayFast.packedGroup 6 0xe1431781f3007201dc02183fa80f70084006862b0c5218b44fe8a0b1406281c13889fe807f001403180210c5618b401a838507da00fc36c8407015e35a201fc62b0c5a0e141f6802107920edc73c8407015e356201ac063011a070a010c00d0c561834304862d0c5e09a4010815303e601e44f2823d0646050404e402184d200340108035007e01ec05182970eba006c05b8d0b1a3234ac006862b0c5218b43178d3f0a8e0efc69c84dd0a52351469d81c1027102de00680a30eba18a431680ad0116029a056c3cb078239c2053ce6907863aa2051c07b00fa452c04ec1cd011b02343558d2c811b0ea41db8d2a80fb35a46ac83b71a1501ee120804b0c1218342bf862b0c5201ec2a285f30ac605e203dc00d0c5218b46b48e8522960272025c241001a1834304858700fa15ea01fc035004209a4006865d00f6029c0468241007e028c7018e9d0c56183430486290c5e39e42bf856700961512046c0a7004201ec134808d1a6a02a673c83b71d39029e010803500f609a4048877f011b003432e81110f02102c046800d0c5218b40ce84dd03550246006865d232200fc04880a38222027e3c0840a81230904315860d0c1218a4317857f01223a142a282c301aa16240814091801a18a431683af075a0cec75440878722035203dc00d0c5618b432e8d5f00f6355c1c28145081e35641ad83b107160114685407b877635a201ac02104d200d401cc0391d3a35a41ec86d91a7e011e3c0802e807318ac314862f002e072c6a58de307b2115201ac02104d20034315860d0c1218a43178035007209b42f980171af215ec0e5875d092e011a01cc269007100d6006862b0c52161c0678e851ad20f648a581af1a7d0086134807b004200d401cc62f04ca00e201ac00d0c5618343048629019e098436488c6804301ec03b8269001a18ac316865d0122027c0438097028a0e1401a80a1004234aa050c3c3077634d201ac62b0c5a003432e807704d201ec048809f010e025c0a283850c1a18243148241014200d40838323016e0e540fa40a19cca0f143b940978c5618b432e8e7907760f2472f80971a59021e006862b0c1a1824314862d0142021c72f83c3077e34b473e824109ba15fc2a281ad0069027e048809f1d0a02860068d7d052d027e0488077001a18ac316865d1d3a3a140a283851ce20ef41dc87851a7d024604883b70756021c738409180ee0034314862d01220264043809d9ce20e9c0458ea8813318ac316865d1d3a34fc1d280971ce1024603b862b0c5a19741d483af0122399469a8097870a057c07b8045040102461d983a9001a18a431680871cd2022e29784dc810f18b407b826080fb03942ca8197038901ee03b800d0c56183430486290c5a197403d838502be051403e8087076e03dc0458229048201142bf81bd0a8a005c207811f0be6158a045cd2104de3462042cba509da01fa03dc077001a197403d808b028a021403e408b8c5618a4316825f020d021e6f6826f1c5502161d383ab010a09bc6f381371a31021671281371a4101f66ee826f1c3901ee6ec826f1c3101c601c879105a10196317826480ab18a40ea400d8d5e0032029c62d0051011e68c83c31bb10036006860d0d86011c16283e9015618b40ca8028809b18a431789f8808f419c314862f0c5a2e94361804709e60d9c0ca85130571011e3178629104a18a4317862d174a18ac08183750b3613cc7388367070a065426880c2807318ac314862f039d004631485d70b8e3ad2006c0110c5218bc12f811f001a1abc14888250b96175c75a40118c5200343158544801b1824317800d0072011c008804c808f0a4c008c19100221d1a01cc00d00720314304860f00a60a4c02381910269014e01c812f001a00e406286090c5e183c34e811d094e0644026c15b02d9003601c8791001a45640bd80a90cba16d40c58747023a067a006c2c3001a18ac314862f020606540cc400d801a00e412182c30f2218ac314862f023e040c09085891bda38346d682f902d100460c3843b0021011e25181870d3900e63c8862b0c5218bc01c82c303e6033c6f6804384ca072a01cc00d0f2218ac314862d0c5e2e94346810301aa09240a989e50b120772017c3bd1ce100861e48e64801b008410882c3038e1844314862d0cba084c01380f704b20034011804c8043083c12080c50ce100560ba8014801300240bb401f8012014a00ac009051d004e0dd80058026001410a85e88027026404b866b042a01c2002c021000a0be410c8227002621640958f488027008400282f905ea07fc1828099042a01ec009868d14ce426c335811714de297c12984d901762972009c07b0042001417c821f044e0854009802f100a08d40938f52802701ec010800505ea087c1138013042a089438d8fd0800b00540318005047608c411a8e0d084e00540098063046a08540aa401580420c1404c8215003e005401c868d213619ac5378a5f04a6141c28b8fbc8073007c767812b002a007c7678021042a01541a089dd03f100560d2801f042a3b3c0768014803f004c04c8043003e01f400f801d00420c2400983050b52302a00fc01300420c1404c8039010e00e41198021008e044c1a0801f024e0522023c039002600841828215213619ac07685a906fe2f5c6068bf10a0e0192021c021046208d4021822505ee))) (q (q (ReplayFast.packedGroup 6 0x38fc73e802b1c0e1eec2fc40358c5218b426e86290c5a18bc22981a907e213e45d2402f805e18a4317805501b500be0d486290c5e036a013c6090c5218b4317860f1a76009c689802f1a7212ac2498c4d0352036a017c019005e18a4316808a805f009c69d80190e8e1344216848d1a2605d431586290c5a18bc09983a31a1e0fb4068869f22ce00bc69580570196126a017c0071a4a18ac316878106b2279468580371a31009e01381251a1d009e09684791a71006600b80070219005e0138019000e0914315862d005e00d469580171a6a27941ac8d2d075e34fa01ac017005e34d41dd8d3e805f005c01780351cca028474e4035802e00bc054862b0c5a0064013800706b22794122402f81c6009c00c8038804f001c3158629000a09dc01387891c8d009e314800504ee005c3158027005e038c3c48e9c805f18a40028277002e00d2013c6290032009c13b8017005e00d669a85e71a7d00be3148019004e09dc00b862b0f12012c74e8047005d009e01380351a3208846e64035845a02c2013c0071a4a374c10d8df48033001c31586290cba18bc01380350ad61a3c00c8ded050e010a00cc0070c56197431781b7003100d600380350499008601082a91049008631586290c5e00845fe4035836e009c003834c804f00fc10a8035004e005c028804f0aea3a7475a805901c637b202cc5e5052a18ac31683bd1ce20e143c083ed0e2635a2028c0271a7d00fe0278035004e005c2ba8e9d007e3ad2027c0270097005c36c403f8bca001402f4035804e001c7234027802e001c0138d25079238ea013c017004e00d42f185e71d4215d41db8e78806b009c00b82390c5618b405083b7079239e473283d70aea0e143c080511d420fb46af80351bc5009e00b862b0c5a34d42f38027042a02841d78d2b1a5a0e143c083d70aea0fb468580511a86346401ac2950e25009e00b8d350bce001c315865d0c5e017c1178d19036e07cc0df81f6802f009c00b80070c5618a4126826c805f37b4003862b0c521974317828d0085009e00b80351a7e37b47548027005d00e60038244806b04b4314862d019609fc297846109ba10b43a3402f800e18ac31683c1076a397c71a8385080e08b41f6814b1ab1009e32e80ad0cce013c23c80fa80430744536401b8ac61ee200cc1f703e5005e00b801b1a5600d421680190c5218b431780848037006c01080510cce18ac314862f1a7e35e4006802e804318ac31485451a7d006e315862d070a18ac317801b02a609a40288667000a0fb420380af00f9006e0288714802f005c315862f03e6001c30686090c521a3485b800d00da15ec0fd40178c5618a4316862f00ae001c1a8817d0196005c00d81b7042635e421680aa8037001c125401983522d6a00bc00d002318ac314862d0c5e015a006c1b9000f18ac32e862f001a009c0038011002e006c010843b02ca0f7c00c8d2b0142061c2f98319028a092414181528033005c010801900960adc00385f3002218ac314862f005f20942cd81028033005c03c8021001a001c21d83df02220e3c00880270c5618a4316865d0c5e102c01786871bc6151c0838019038100be0068007004210ec1ef8011078a0eec3b940218036005c0088007004e18ac30686090c5215fc2a287910be600846968e7900f2024404b40218c5618a40088545002e0b0c017401b802e00440038027001a1eec1208d2d075e0ecc69a8d390a5e071200bc011004218ac314826d0f22005c0a840118022009c0b58d3e8023001c010800d0c5218bc008801b0d063a1401782b701c20e440fd402f801a18a4317808701b5006e0088007004e0034315860d0c1218a4316862f0afe0c8c69f843b06b2096c738801900360adc02b401b804e34fc0628193059d006601087910586008c0264011804e0034306860900220c8c69f801b025100460038027001a1a0c7428d3f07b201e404c85f30279001e013800d0c5618a431780070022033c69f8eb5018a046c00c801b041e05047068e850ad2099408f4011800e009c3168011038e09040178d3f011a03dc22e4011800e003431586290cba00e402c854504be004201cc007004218ac31480390a8a158c3c8811f0b3e28b201cc0070c5218bc7428eb51c1a15a40fd4007804e18ac30686090c5218bc2bd8d79005e001c69f826d002e1e440f981cb1a31001e062811b0036001a017c65d001a009c31586290c5a090411e8d431a7e346400b802f028a0e140838d2a805f005c013800d022234c431586290f0209f46958d210a8e16b46794027807e003432e802f028a1e040888039004e102c21682b90f2206540d34039807e003432e8111005e05143c0840b00ee02dc013402f8c5618b41c2803f00c600e4044802f0792028473240398c5a009c01086290f220b0c03d802309f2285a013c03f001a18343048039019a0a5c2c3842d004e019422f85f3041a15ea032c62d001a18a401f80390eba02b405384dd019a044411182cd0c5600fc0068039052e18a4088862d0eba02b405384dd044609b43068027085a161c066860900ca01c4103820d01be15ea01cc00d007e044432e8039013e051201cc039004218ac314862d070a00bc136879103f900be0178e9c8073003401f81110c5618a431683ed070a00e43c8826d1d263a741f78e70807318b4314862b07da) (ReplayFast.packedGroup 5 0x460088be716520bfc1828a9d004a267a008c06f00222e2c59482d9001e33242dc800d20a2331429b802d1442169c36f8355003a2a740e8854f108a316a007c001002a32dc2de86c500de33142e4800d002a32dc0078a21171607b459440158b3601bc00680150022001c5c58a9d05ae28840378b290106331200ac0f1198900460008119001b0054008800d0cd601fa00bc00112250056008800d01ce00545ee82ff04a5005627b8011001a225c46582ff1155004e0008938802302e40d4807514e9001e0128006801b003401280070136009400280a4801b0074012800512a5001e002899e8003003400a8001000e18ac314862d0cba00442fd8017002601141eb8d790a8a3a141d68e9c802f00440068001077204c423c8d808023003425980010c5218b431780c7002210b43578ba5096e19fc06d4011801a12cc00086090c5218b4307801700321aa400840178002003400a80070c56183430486290c5a197400b823f0af617e400d8545023e040475a4017801a001c00f80171c6a0ecc723401f801a37741d98dec8033003472f83b31ce1005e00a80070c5618a4316865d0c5e0e14352828d00a606a413c802300420132006c0150002001c315860d0c1218a431780171d5638fc00c8ea90a8a178c2bc857b001a08fc7348de70a8e0c7a00cc015000e00c200bc13700010056029808100a6067402986290c5e18b40d48ba500021a3403580690c561824307801502be0f5c0878137025612b406d84b71b0a39f46d380c909320bdc752815d1ca9005602981a90022004e00081370262007a006c0010c5618b434240018032417400c8017000e1974000800d0bf1000631680170032009c00080130c5600541c2812d024a007e73484791af5005600c80170c5e18a422983670c5a13cc5d24013802200cc00285df06920694006812d002a004c14a8189012615947554015800e0f0471f40018032001c0178747085a00041638010802702d403340018032009c304860f005e12ac3a38035085a123400380131c6602d40028d9b02ea00ac6fd91d71ce60a5421480150002007a009c02f0c12183c255874709a2001c31586290c5a18bc1ac89e5049a09940094035885a001c315862d1c86001447b83ed006a39b43c0835913ca35940a58de8806b0f0c757402f804e006400b802f006a3a9401b8e810c5618a431684dd0756114c1c28e6c806f18ac314862d0eba137473684530352008c0834035805e009c00c83b51d021d741e08e6c805f009c00c802f006a00dc1da8d9e806f1d741e08d9a806b00bc00c8017006a369a017c0270032005c003865d02ea00bc2498499006a)) (q (ReplayFast.packedGroup 4 0x4325846d0299004e01381a905fe00c2006c043007e0f3c1be80448003011400680430002011c01f8013043a0f3c00f836d000e16242c084f10e2e00d4017802d05de09540074013808e013400f85890092003a006c0430076010c023803f003e004c26483cf06da001c278802d0096162401f808f0019012600384f1005a012410b80228027007c0238013000e13c4011800709e21624285800d0097005c01b4013802200b2000c045002601140238043007e001c278802f005a013c01b800109ce11d408480310dae012c1958402809f001c278802d008e01343b6801f0166048c010404d8076010a019c4f50065007e12f801e802b097c00a400b84be002a025c25f02b1012612f88cc808f097c08f404584be0362021c25f009100fe12f8a748073097c3c5403784be249201ac25f111900ce12f89a88063097c46b402f84be2302016c25f124d00ae12f8984804f097c44f402384be23ea010c25f116d003e12f81b5033a097c0078ce2803f001c0308dc3003e068c5fe401f869221e401281028003000420e401b8002413200cc00102e1005645b864511f500462788006801f13ac003400d81662b12003c007001a31cc0398007801a066c002800700fe00944a94007801e371c003800d034601fa007c00d001e33240088095196d) (q (ReplayFast.packedGroup 3 0x4140094001802e010c000803f00120b7400e824f09ae041402d40098022009c01b80430076007c2cd800f0a6e003401180390cb20fb423b803f0a4600b4005800906de006438b854b03a2006c01a40198c7a412417782730cc62594286803c801318f42cd85370a9211944b581f10e2e112414c904904e6198c004829e801b0004021803f0d2e13242d7846d079e192c022805d001a03d400c400d808600fc00384f1001a007c1e7836d005e003c0238109006200d4020894b004d011e01f8043008a001c278802f008e003c006801f079e0db434b80e9003a009c16b8699006a1fac00d4047808600fc02284c900ba) (ReplayFast.packedGroup 2 0x40018028800303e400040038cd6000600080090016001c07f8005004a173c0ce85730005002e0ce82c88013066c0004007800206740144003806600aa000c045000e00fc02184d70006007c000800d09e2008c017846b00420b64004859b085e00da004c00f003e003400a8021008600fc0c7836d1942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31398 : (runProg 6 (evenMask 217) (s31398,get4 s31398 0) p31398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h69 h76 h80 h87 h91 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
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
  have good : Claims4 f s31398 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4435,(R Z7801 u116 116),(R u1 Z5 1)⟩,⟨Z938,Z5261,Z938,Z938⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z6428,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,Z4918,Z289,Z289⟩,⟨Z1112,Z5377,Z1112,Z1112⟩,⟨Z2177,Z5786,Z2177,Z2177⟩,⟨Z3353,Z6642,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z5032 u109 109) u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1396 28),(R Z5466 u91 91),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2401,(R Z5867 u127 127),Z2401,Z2401⟩,⟨Z3666,Z6926,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z742 71),Z5141,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R Z5559 u109 109),Z1757,Z1757⟩,⟨(R Z2664 u116 116),Z6150,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4086,Z7389,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4526,Z7833,(R u65 Z27 65)⟩,⟨Z976,(R Z5290 u109 109),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z5717 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z6472,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4952 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5397,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2222,(R Z5810 u127 127),Z2222,Z2222⟩,⟨Z3425,Z6686,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z526 76),(R Z5052 u117 117),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1496 u94 94),(R (R Z5482 u91 91) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5982,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3784,Z7016,Z3784,Z3784⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5171 u109 109) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R Z1816 u100 100),(R Z5581 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2681,Z6208,Z2681,Z2681⟩,⟨Z4171,Z7557,Z4171,Z4171⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4623 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R (R Z5319 u91 91) u109 109),Z1002,Z1002⟩,⟨(R u36 Z2041 36),(R Z5742 u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3032 57),Z6520,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4977,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R Z5420 u91 91),Z1224,Z1224⟩,⟨(R u36 Z2253 36),(R (R Z5831 u109 109) u127 127),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3528,Z6761,Z3528,Z3528⟩⟩,⟨⟨Z615,Z5083,Z615,Z615⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5498 u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6024 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3830,(R Z7168 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),(R Z5193 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1833 36),Z5610,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2818 126),Z6272,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4295,Z7639,Z4295,Z4295⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4675,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5344 u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2081 u100 100),(R Z5770 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3231,Z6604,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z428 65),Z5006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R Z5438 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2297 46),(R Z5847 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3594,Z6864,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5101 u91 91) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1698 65),Z5515,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6084,Z2613,Z2613⟩,⟨Z3881,Z7275,Z3881,Z3881⟩⟩,⟨⟨Z903,(R (R Z5221 u91 91) u127 127),Z903,Z903⟩,⟨Z1898,(R Z5627 u109 109),Z1898,Z1898⟩,⟨Z2884,Z6380,Z2884,Z2884⟩,⟨(R (R Z4354 u91 91) u117 117),(R Z7774 u116 116),(R (R Z4354 u91 91) u117 117),(R (R Z4354 u91 91) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4446,(R Z7810 u116 116),(R u1 Z12 1)⟩,⟨Z943,Z5265,Z943,Z943⟩,⟨Z1969,(R (R Z5649 u117 117) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6436,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4930,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1126 u94 94),(R Z5381 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2187 u110 110),(R Z5790 u109 109),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3375,Z6650,Z3375,Z3375⟩⟩,⟨⟨Z484,Z5036,Z484,Z484⟩,⟨(R u28 Z1403 28),(R Z5470 u91 91),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2412,(R Z5872 u127 127),Z2412,Z2412⟩,⟨Z3738,Z6965,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z749 71),Z5150,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1761 u100 100),(R Z5563 u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2669 36),(R Z6162 u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z4103,Z7492,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4562,(R Z7844 u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨Z980,Z5295,Z980,Z980⟩,⟨(R u7 Z1997 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6484,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4957 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R Z5402 u127 127),Z1197,Z1197⟩,⟨Z2237,(R Z5818 u109 109),Z2237,Z2237⟩,⟨Z3443,(R Z6694 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z576 76),Z5062,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1554,(R (R Z5486 u91 91) u109 109),Z1554,Z1554⟩,⟨Z2485,Z5996,Z2485,Z2485⟩,⟨Z3791,Z7028,Z3791,Z3791⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5176,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1821 36),(R Z5586 u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2685 36),Z6220,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z4201,Z7598,Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4642 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5323 u91 91) u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u36 Z2049 36),(R Z5753 u109 109),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z3047 121),(R Z6528 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4982,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1229 u87 87),(R Z5424 u91 91),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2269,(R Z5835 u109 109),Z2269,Z2269⟩,⟨Z3545,Z6807,Z3545,Z3545⟩⟩,⟨⟨Z625,(R Z5088 u91 91),Z625,Z625⟩,⟨Z1606,(R (R Z5502 u91 91) u127 127),Z1606,Z1606⟩,⟨(R (R Z2581 u54 54) u58 58),Z6040,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3840,(R Z7213 u116 116),Z3840,Z3840⟩⟩,⟨⟨Z864,(R Z5200 u109 109),Z864,Z864⟩,⟨(R u36 Z1837 36),Z5614,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2827,(R Z6288 u116 116),Z2827,Z2827⟩,⟨(R Z4313 u91 91),Z7659,(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4703,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1076,(R Z5348 u117 117),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z5774,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3318,Z6614,Z3318,Z3318⟩⟩,⟨⟨Z440,(R Z5011 u127 127),Z440,Z440⟩,⟨(R u28 Z1302 28),(R (R Z5442 u91 91) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2321 u61 61),(R Z5851 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3609,Z6874,Z3609,Z3609⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5109,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R Z5520 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R Z6094 u116 116),Z2632,Z2632⟩,⟨Z3885,(R Z7285 u116 116),Z3885,Z3885⟩⟩,⟨⟨Z907,(R Z5231 u117 117),Z907,Z907⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R Z5631 u109 109) u127 127),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6390,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R (R Z4367 u91 91) u127 127),Z7779,(R (R Z4367 u91 91) u127 127),(R (R Z4367 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4454 u117 117),(R Z7817 u116 116),(R u1 Z17 1)⟩,⟨(R (R Z968 u87 87) u91 91),Z5270,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z1975 u110 110),Z5708,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2953 121),Z6446,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4939,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5388,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R (R Z5795 u109 109) u127 127),Z2194,Z2194⟩,⟨Z3385,Z6664,Z3385,Z3385⟩⟩,⟨⟨Z493,Z5040,Z493,Z493⟩,⟨(R u28 Z1412 28),(R Z5474 u91 91),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2427,Z5960,Z2427,Z2427⟩,⟨Z3754,Z6978,Z3754,Z3754⟩⟩,⟨⟨(R u80 Z788 80),(R Z5156 u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u36 Z1773 36),Z5569,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2673,Z6180,Z2673,Z2673⟩,⟨Z4126,Z7508,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4586 u127 127),(R Z7849 u116 116),(R u1 Z38 1)⟩,⟨(R u28 Z984 28),Z5304,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2013 71),Z5732,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4961 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1205,(R Z5407 u127 127),Z1205,Z1205⟩,⟨Z2241,(R (R Z5822 u109 109) u127 127),Z2241,Z2241⟩,⟨Z3501,(R Z6704 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5066,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1568,(R (R Z5490 u91 91) u117 117),Z1568,Z1568⟩,⟨(R (R Z2501 u110 110) u128 128),Z6006,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3805,Z7144,Z3805,Z3805⟩⟩,⟨⟨(R u1 Z814 1),Z5181,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1825 36),Z5601,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6232,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4255 u91 91),Z7614,(R Z4255 u91 91),(R Z4255 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4650,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z5327,Z1025,Z1025⟩,⟨Z2064,(R Z5761 u109 109),Z2064,Z2064⟩,⟨(R (R Z3092 u58 58) u64 64),Z6580,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4986,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u87 87),(R Z5429 u91 91),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u76 Z2275 76),(R Z5839 u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3563,(R Z6837 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z637,(R Z5093 u91 91),Z637,Z637⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5506 u91 91),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6056,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3860,Z7226,Z3860,Z3860⟩⟩,⟨⟨Z882,(R Z5209 u91 91),Z882,Z882⟩,⟨Z1871,Z5618,Z1871,Z1871⟩,⟨Z2850,Z6356,Z2850,Z2850⟩,⟨(R Z4330 u91 91),(R Z7703 u116 116),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4719 u117 117) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5363,Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z5778 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z6622 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z467 76),Z5016,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1339 u94 94),(R Z5457 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5856 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3620,(R Z6881 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z720 7),(R Z5119 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1723 36),(R Z5541 u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2639,Z6108,Z2639,Z2639⟩,⟨Z4051,Z7340,Z4051,Z4051⟩⟩,⟨⟨Z911,(R Z5239 u109 109),Z911,Z911⟩,⟨(R u46 Z1926 46),Z5635,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2908,Z6400,Z2908,Z2908⟩,⟨Z4379,(R Z7785 u116 116),Z4379,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4466 u127 127),Z7827,(R u65 Z22 65)⟩,⟨(R u28 Z972 28),(R Z5276 u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1984 7),(R Z5713 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z6462,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4945,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),(R (R Z5393 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z5800,Z2207,Z2207⟩,⟨Z3413,Z6676,Z3413,Z3413⟩⟩,⟨⟨(R Z517 u12 12),(R Z5046 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5478 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2449 u109 109),Z5974,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3776,Z7001,Z3776,Z3776⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5166 u109 109),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1808,(R Z5577 u117 117),Z1808,Z1808⟩,⟨Z2677,Z6200,Z2677,Z2677⟩,⟨Z4138,Z7538,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z5314 u91 91),Z989,Z989⟩,⟨(R u71 Z2021 71),Z5736,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4965 u91 91) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1220,(R (R Z5414 u117 117) u127 127),Z1220,Z1220⟩,⟨Z2245,(R (R Z5827 u109 109) u127 127),Z2245,Z2245⟩,⟨Z3521,Z6751,Z3521,Z3521⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5072 u127 127),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1578,(R Z5494 u91 91),Z1578,Z1578⟩,⟨(R u57 Z2518 57),Z6014,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3826,Z7158,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5189 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1829 36),Z5606,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2812 126),Z6252,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4274,(R Z7625 u116 116),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1047,Z5338,Z1047,Z1047⟩,⟨Z2076,(R Z5765 u109 109),Z2076,Z2076⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6592,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4990 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5434 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),(R Z5843 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3581,Z6855,Z3581,Z3581⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5097 u91 91),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u65 Z1689 65),Z5511,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),Z6074,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3866,(R Z7263 u116 116),Z3866,Z3866⟩⟩,⟨⟨Z897,(R Z5215 u91 91),Z897,Z897⟩,⟨Z1888,Z5623,Z1888,Z1888⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6370,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨(R Z4342 u91 91),(R Z7730 u116 116),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨Z259,Z4908,Z259,Z259⟩,⟨(R (R Z1102 u30 30) u54 54),Z5371,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u46 Z2149 46),(R Z5782 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3335,Z6634,Z3335,Z3335⟩⟩,⟨⟨Z473,Z5026,Z473,Z473⟩,⟨(R u28 Z1349 28),(R Z5462 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5862 u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3656,Z6905,Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5123 u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1744,Z5549,Z1744,Z1744⟩,⟨(R Z2660 u116 116),Z6136,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨(R Z4063 u91 91),Z7373,(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨Z915,Z5245,Z915,Z915⟩,⟨(R u46 Z1933 46),(R Z5639 u117 117),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6416,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4414,Z7795,Z4414,Z4414⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4439 u109 109),Z7804,(R u1 Z6 1)⟩,⟨Z940,Z5262,Z940,Z940⟩,⟨Z1957,(R Z5646 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6430,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,Z4919,Z291,Z291⟩,⟨Z1114,(R Z5378 u117 117),Z1114,Z1114⟩,⟨(R Z2183 u110 110),(R Z5787 u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3357,Z6644,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z481 76),(R Z5033 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1398 28),(R Z5467 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2402,(R Z5868 u127 127),Z2402,Z2402⟩,⟨Z3689,Z6929,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z745 71),Z5142,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R Z5560 u109 109),Z1758,Z1758⟩,⟨Z2665,Z6152,Z2665,Z2665⟩,⟨(R Z4091 u109 109),Z7392,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4527,(R Z7838 u116 116),(R u65 Z31 65)⟩,⟨Z977,(R (R Z5291 u109 109) u127 127),Z977,Z977⟩,⟨(R u7 Z1993 7),Z5718,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z6476,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4953 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5399 u117 117),Z1182,Z1182⟩,⟨Z2224,(R Z5815 u127 127),Z2224,Z2224⟩,⟨Z3427,Z6688,Z3427,Z3427⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5053 u117 117) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1497 u94 94),(R (R Z5483 u91 91) u109 109),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z5984,Z2454,Z2454⟩,⟨Z3786,Z7024,Z3786,Z3786⟩⟩,⟨⟨(R u80 Z800 80),Z5172,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1817,(R Z5582 u117 117),Z1817,Z1817⟩,⟨(R u36 Z2682 36),Z6212,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z4183,(R Z7564 u116 116),Z4183,Z4183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4630 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R Z5320 u91 91),Z1008,Z1008⟩,⟨(R u36 Z2042 36),Z5744,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3033 57),Z6522,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4978 u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1226,(R Z5421 u91 91),Z1226,Z1226⟩,⟨Z2254,(R (R Z5832 u109 109) u117 117),Z2254,Z2254⟩,⟨Z3530,(R Z6762 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z620,(R Z5084 u117 117),Z620,Z620⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5499 u91 91) u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u121 Z2548 121),Z6026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3833,Z7180,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z853 65),Z5195,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1834 36),Z5611,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2821 u117 117),Z6276,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4306,Z7656,Z4306,Z4306⟩⟩⟩,⟨⟨⟨Z141,(R Z4691 u127 127),Z141,Z141⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5345,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2082 u100 100),Z5771,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6608,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z5007,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R (R Z5439 u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2299 46),(R Z5848 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3595,Z6865,Z3595,Z3595⟩⟩,⟨⟨(R u80 Z680 80),Z5105,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1700 65),Z5516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z6088,Z2619,Z2619⟩,⟨Z3882,(R Z7276 u116 116),Z3882,Z3882⟩⟩,⟨⟨Z904,Z5222,Z904,Z904⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z5628 u109 109) u117 117),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2885,Z6382,Z2885,Z2885⟩,⟨(R Z4362 u91 91),Z7775,(R Z4362 u91 91),(R Z4362 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4450,Z7812,(R u1 Z13 1)⟩,⟨Z947,Z5266,Z947,Z947⟩,⟨(R Z1971 u110 110),Z5650,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2950 121),Z6440,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4934,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1127 u94 94),(R Z5382 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2188 u110 110),(R (R Z5792 u109 109) u117 117),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3378,Z6652,Z3378,Z3378⟩⟩,⟨⟨Z485,Z5037,Z485,Z485⟩,⟨(R u28 Z1405 28),(R Z5471 u91 91),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2413,Z5954,Z2413,Z2413⟩,⟨Z3739,Z6973,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z751 71),Z5151,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),(R Z5564 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2670,(R Z6164 u116 116),Z2670,Z2670⟩,⟨Z4113,Z7493,Z4113,Z4113⟩⟩⟩,⟨⟨⟨Z35,Z4570,Z7845,Z35⟩,⟨(R u28 Z981 28),Z5296,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2007 71),(R Z5729 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6486 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z4958 u91 91) u109 109),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨Z1198,Z5403,Z1198,Z1198⟩,⟨Z2238,(R (R Z5819 u109 109) u117 117),Z2238,Z2238⟩,⟨Z3445,Z6698,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5063,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1557,(R (R (R Z5487 u91 91) u109 109) u127 127),Z1557,Z1557⟩,⟨(R u80 Z2487 80),Z5998,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3792,Z7031,Z3792,Z3792⟩⟩,⟨⟨(R u80 Z804 80),Z5178,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u36 Z1822 36),Z5598,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2686 36),Z6224,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z4235,Z7602,Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4643 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5324 u91 91),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2054,Z5754,Z2054,Z2054⟩,⟨(R u121 Z3058 121),Z6532,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4983 u109 109),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1230 u87 87),(R Z5425 u91 91),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2271,(R (R Z5836 u109 109) u127 127),Z2271,Z2271⟩,⟨Z3546,Z6809,Z3546,Z3546⟩⟩,⟨⟨Z626,(R Z5089 u91 91),Z626,Z626⟩,⟨(R u28 Z1611 28),(R (R Z5503 u91 91) u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6046,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3854,Z7220,Z3854,Z3854⟩⟩,⟨⟨Z875,(R Z5204 u117 117),Z875,Z875⟩,⟨(R u36 Z1838 36),Z5615,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2830,Z6292,Z2830,Z2830⟩,⟨(R Z4315 u91 91),(R Z7665 u116 116),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4706 u127 127),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1077,Z5349,Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z5775 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,Z6616,Z3319,Z3319⟩⟩,⟨⟨Z459,(R Z5013 u109 109),Z459,Z459⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5454 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5852 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3610,(R Z6876 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z705,(R Z5111 u117 117),Z705,Z705⟩,⟨Z1706,(R Z5534 u109 109),Z1706,Z1706⟩,⟨Z2634,(R Z6096 u116 116),Z2634,Z2634⟩,⟨Z3886,Z7287,Z3886,Z3886⟩⟩,⟨⟨Z908,(R Z5234 u127 127),Z908,Z908⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z5632,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6392,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4369,(R Z7780 u116 116),Z4369,Z4369⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4458,Z7823,(R u1 Z18 1)⟩,⟨(R (R Z969 u87 87) u91 91),Z5271,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1976 u110 110),(R Z5709 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2954 121),Z6448,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4941,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5389 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z5796,Z2196,Z2196⟩,⟨Z3386,(R Z6666 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),(R Z5041 u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5475 u91 91),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2432,Z5962,Z2432,Z2432⟩,⟨Z3756,Z6979,Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5157 u109 109),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1791,Z5570,Z1791,Z1791⟩,⟨(R u36 Z2674 36),Z6184,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨(R Z4130 u91 91),Z7518,(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4590 u109 109),(R Z7851 u116 116),(R u1 Z39 1)⟩,⟨(R u28 Z985 28),(R Z5307 u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2016 71),Z5733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),Z6502,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4962 u91 91) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1206,Z5409,Z1206,Z1206⟩,⟨Z2242,(R Z5823 u109 109),Z2242,Z2242⟩,⟨Z3503,Z6708,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5067,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1569,(R Z5491 u91 91),Z1569,Z1569⟩,⟨Z2507,Z6008,Z2507,Z2507⟩,⟨Z3806,Z7147,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z817 1),(R Z5182 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1826 36),Z5602,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6240,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4259,Z7615,Z4259,Z4259⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5332 u109 109),Z1032,Z1032⟩,⟨Z2070,(R Z5762 u109 109),Z2070,Z2070⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6584,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4987 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R (R Z5430 u91 91) u127 127),Z1235,Z1235⟩,⟨(R u76 Z2278 76),Z5840,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3566,Z6848,Z3566,Z3566⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5094 u91 91) u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1659,(R (R Z5507 u91 91) u127 127),Z1659,Z1659⟩,⟨Z2596,Z6060,Z2596,Z2596⟩,⟨Z3861,(R Z7246 u116 116),Z3861,Z3861⟩⟩,⟨⟨Z892,(R Z5211 u91 91),Z892,Z892⟩,⟨Z1876,Z5619,Z1876,Z1876⟩,⟨Z2857,Z6358,Z2857,Z2857⟩,⟨(R Z4334 u91 91),Z7708,(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4727 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5365 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z5779 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3324,Z6626,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z469 76),Z5018,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5459 u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5858 u117 117),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3644,Z6882,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),Z5120,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1724 36),(R Z5543 u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2655,Z6120,Z2655,Z2655⟩,⟨Z4058,Z7342,Z4058,Z4058⟩⟩,⟨⟨Z912,Z5240,Z912,Z912⟩,⟨Z1928,Z5636,Z1928,Z1928⟩,⟨Z2914,Z6404,Z2914,Z2914⟩,⟨Z4387,(R Z7789 u116 116),Z4387,Z4387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4467 u127 127),(R Z7828 u116 116),(R u65 Z23 65)⟩,⟨Z973,Z5283,Z973,Z973⟩,⟨(R u7 Z1986 7),Z5714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z6464,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4946,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R Z5394 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,(R Z5801 u127 127),Z2210,Z2210⟩,⟨Z3415,Z6680,Z3415,Z3415⟩⟩,⟨⟨(R Z518 u12 12),Z5048,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5479 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5976,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3778,Z7003,Z3778,Z3778⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5168 u109 109) u117 117),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1813 u100 100),Z5578,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2678 36),Z6202,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z4139,Z7542,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4618 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z990 28),(R Z5316 u91 91),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2022 71),(R Z5737 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),Z6514,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4966,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1221,Z5415,Z1221,Z1221⟩,⟨(R u36 Z2247 36),(R (R Z5828 u109 109) u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3522,Z6755,Z3522,Z3522⟩⟩,⟨⟨Z599,(R Z5073 u91 91),Z599,Z599⟩,⟨Z1579,(R (R Z5495 u91 91) u117 117),Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z6018,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3827,Z7160,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z845 65),Z5190,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1830 36),(R Z5607 u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u126 Z2813 126),Z6260,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4278,Z7627,Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4667,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,Z5341,Z1049,Z1049⟩,⟨(R Z2077 u100 100),(R Z5766 u109 109),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3197 126),(R Z6596 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5002,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1254 57),(R (R Z5435 u91 91) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u76 Z2287 76),Z5844,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3589,Z6858,Z3589,Z3589⟩⟩,⟨⟨Z652,(R (R Z5098 u91 91) u117 117),Z652,Z652⟩,⟨(R u65 Z1692 65),Z5512,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6076,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3868,Z7264,Z3868,Z3868⟩⟩,⟨⟨Z899,(R Z5216 u91 91),Z899,Z899⟩,⟨Z1893,(R Z5624 u127 127),Z1893,Z1893⟩,⟨(R (R Z2876 u87 87) u127 127),Z6372,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4343 u91 91),Z7769,(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨Z268,Z4911,Z268,Z268⟩,⟨Z1103,(R Z5374 u109 109),Z1103,Z1103⟩,⟨Z2151,(R Z5783 u117 117),Z2151,Z2151⟩,⟨Z3339,Z6636,Z3339,Z3339⟩⟩,⟨⟨Z476,Z5027,Z476,Z476⟩,⟨Z1358,(R (R Z5463 u91 91) u127 127),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5863 u117 117),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3658,Z6911,Z3658,Z3658⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5124,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1746,(R Z5550 u127 127),Z1746,Z1746⟩,⟨(R Z2661 u116 116),Z6138,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4070,(R Z7375 u116 116),Z4070,Z4070⟩⟩,⟨⟨Z916,(R Z5246 u127 127),Z916,Z916⟩,⟨Z1937,Z5640,Z1937,Z1937⟩,⟨(R Z2928 u128 128),Z6418,(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R Z4419 u127 127),(R Z7796 u116 116),(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4442,(R Z7806 u116 116),(R u1 Z7 1)⟩,⟨Z941,Z5263,Z941,Z941⟩,⟨Z1960,(R Z5647 u117 117),Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6432,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z293,Z4924,Z293,Z293⟩,⟨Z1115,Z5379,Z1115,Z1115⟩,⟨(R Z2185 u110 110),(R Z5788 u127 127),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3372,(R Z6646 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z482 76),(R Z5034 u109 109),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1399 28),(R Z5468 u91 91),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2404,(R Z5869 u117 117),Z2404,Z2404⟩,⟨Z3718,Z6931,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z746 71),Z5146,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u100 100),(R Z5561 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2667,Z6154,Z2667,Z2667⟩,⟨Z4094,(R Z7393 u116 116),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4535,(R Z7840 u116 116),(R u65 Z32 65)⟩,⟨(R u28 Z978 28),Z5292,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1995 7),(R Z5725 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z6478,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4955 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,Z5400,Z1193,Z1193⟩,⟨Z2233,(R Z5816 u127 127),Z2233,Z2233⟩,⟨Z3428,Z6690,Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5054,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1498 u94 94),(R (R (R Z5484 u91 91) u109 109) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u46 Z2456 46),Z5986,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3787,Z7026,Z3787,Z3787⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z5174 u117 117),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u36 Z1819 36),(R (R Z5583 u117 117) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2683 36),Z6216,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z4197,Z7585,Z4197,Z4197⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4631 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1017 u92 92),(R Z5321 u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2047 36),Z5745,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3034 57),Z6524,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4980,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1227,(R Z5422 u91 91),Z1227,Z1227⟩,⟨(R u36 Z2256 36),(R (R Z5833 u109 109) u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3531,Z6793,Z3531,Z3531⟩⟩,⟨⟨Z621,Z5085,Z621,Z621⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5500 u91 91),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2560,Z6028,Z2560,Z2560⟩,⟨Z3835,Z7202,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z854 65),Z5197,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1835 36),Z5612,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2825,Z6280,Z2825,Z2825⟩,⟨Z4307,Z7657,Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4695 u117 117),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5346,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),Z6610,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z5009,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5440 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2304 46),(R (R Z5849 u117 117) u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3596,Z6866,Z3596,Z3596⟩⟩,⟨⟨Z683,(R Z5107 u109 109),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5517 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z6090,Z2620,Z2620⟩,⟨Z3883,Z7283,Z3883,Z3883⟩⟩,⟨⟨Z905,Z5224,Z905,Z905⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5629 u109 109),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2888,Z6384,Z2888,Z2888⟩,⟨(R Z4363 u91 91),Z7777,(R Z4363 u91 91),(R Z4363 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4451,(R Z7813 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5267 u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z1972 u110 110),(R Z5651 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2951 121),(R Z6442 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4935,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1128 u94 94),Z5383,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z5793 u109 109),Z2189,Z2189⟩,⟨Z3382,Z6656,Z3382,Z3382⟩⟩,⟨⟨Z486,(R Z5038 u117 117),Z486,Z486⟩,⟨(R u28 Z1407 28),(R (R Z5472 u91 91) u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2418,Z5956,Z2418,Z2418⟩,⟨Z3742,Z6975,Z3742,Z3742⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5153 u117 117),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1764 u100 100),(R (R Z5565 u109 109) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2671,Z6168,Z2671,Z2671⟩,⟨Z4114,Z7498,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4571,(R Z7846 u116 116),(R u1 Z36 1)⟩,⟨Z982,Z5298,Z982,Z982⟩,⟨(R u71 Z2010 71),(R Z5730 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6488 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z334,(R Z4959 u91 91),Z334,Z334⟩,⟨Z1200,Z5405,Z1200,Z1200⟩,⟨Z2239,(R Z5820 u109 109),Z2239,Z2239⟩,⟨Z3446,Z6700,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5064,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1560,(R Z5488 u91 91),Z1560,Z1560⟩,⟨(R u80 Z2489 80),Z6002,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3801,(R Z7032 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u80 Z808 80),(R Z5179 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1823 36),Z5599,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,(R Z6226 u116 116),Z2735,Z2735⟩,⟨(R Z4251 u127 127),(R Z7603 u116 116),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4646 u109 109) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5325 u91 91),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2058,Z5759,Z2058,Z2058⟩,⟨Z3071,Z6572,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z370 71),Z4984,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1231 u87 87),(R Z5426 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u76 Z2272 76),(R (R Z5837 u109 109) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3547,Z6815,Z3547,Z3547⟩⟩,⟨⟨Z628,(R Z5091 u91 91),Z628,Z628⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5504 u91 91) u117 117),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),Z6048,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3858,Z7224,Z3858,Z3858⟩⟩,⟨⟨Z877,Z5206,Z877,Z877⟩,⟨(R u36 Z1839 36),(R Z5616 u127 127),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2836,Z6350,Z2836,Z2836⟩,⟨(R Z4318 u91 91),(R Z7685 u116 116),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4707 u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1079,Z5350,Z1079,Z1079⟩,⟨(R u121 Z2112 121),Z5776,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,Z6618,Z3320,Z3320⟩⟩,⟨⟨(R Z461 u12 12),Z5014,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5455 u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5854,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3614,Z6878,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z716 7),Z5117,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5537,Z1712,Z1712⟩,⟨Z2635,Z6100,Z2635,Z2635⟩,⟨Z3955,Z7334,Z3955,Z3955⟩⟩,⟨⟨Z909,Z5236,Z909,Z909⟩,⟨Z1924,Z5633,Z1924,Z1924⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6394 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4370,Z7781,Z4370,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4462,(R Z7825 u116 116),(R u65 Z19 65)⟩,⟨Z970,(R Z5273 u117 117),Z970,Z970⟩,⟨Z1977,Z5710,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6452,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4942,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R Z5390 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R Z5798 u117 117),Z2198,Z2198⟩,⟨Z3388,(R Z6668 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u12 12),Z5044,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,(R Z5476 u91 91),Z1461,Z1461⟩,⟨Z2434,Z5964,Z2434,Z2434⟩,⟨Z3763,Z6981,Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5163,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1803,(R Z5573 u117 117),Z1803,Z1803⟩,⟨Z2675,Z6188,Z2675,Z2675⟩,⟨(R Z4131 u91 91),(R Z7520 u116 116),(R Z4131 u91 91),(R Z4131 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z987 28),(R (R Z5309 u117 117) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2018 71),(R Z5734 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4963 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,Z5410,Z1207,Z1207⟩,⟨Z2243,(R Z5825 u109 109),Z2243,Z2243⟩,⟨Z3505,(R Z6710 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z587 76),(R Z5069 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1574,(R Z5492 u91 91),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6010,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,Z7148,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),Z5184,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1827 36),(R Z5604 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6244,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4262,(R Z7616 u116 116),Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4655,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,Z5333,Z1044,Z1044⟩,⟨Z2071,(R Z5763 u109 109),Z2071,Z2071⟩,⟨(R (R Z3120 u92 92) u128 128),Z6586,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4988,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z5432 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,Z5841,Z2280,Z2280⟩,⟨Z3568,Z6849,Z3568,Z3568⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5095 u91 91),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5508 u91 91) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,Z6068,Z2605,Z2605⟩,⟨Z3862,Z7258,Z3862,Z3862⟩⟩,⟨⟨Z894,(R Z5212 u91 91),Z894,Z894⟩,⟨Z1879,(R Z5621 u117 117),Z1879,Z1879⟩,⟨(R (R Z2872 u117 117) u127 127),Z6360,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4338 u91 91) u109 109),Z7723,(R (R Z4338 u91 91) u109 109),(R (R Z4338 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4730 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5366,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z5780,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z470 76),Z5019,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1346 28),(R (R Z5460 u91 91) u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5859 u117 117) u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3645,Z6895,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),Z5121,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),Z5544,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2658,Z6124,Z2658,Z2658⟩,⟨Z4059,Z7362,Z4059,Z4059⟩⟩,⟨⟨Z913,Z5241,Z913,Z913⟩,⟨(R u46 Z1929 46),(R Z5637 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2920,Z6406,Z2920,Z2920⟩,⟨(R Z4390 u109 109),Z7791,(R Z4390 u109 109),(R Z4390 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4522 u109 109),(R Z7830 u116 116),(R u65 Z25 65)⟩,⟨Z974,(R Z5284 u127 127),Z974,Z974⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z6466,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4949,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5395 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z5805,Z2212,Z2212⟩,⟨Z3422,(R Z6682 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z519,Z5049,Z519,Z519⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5480 u91 91) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5978,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3780,Z7012,Z3780,Z3780⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5169 u109 109),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1814 u100 100),Z5579,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2679,Z6204,Z2679,Z2679⟩,⟨(R Z4159 u109 109),Z7549,(R Z4159 u109 109),(R Z4159 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4619 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z5317 u91 91),Z997,Z997⟩,⟨(R u71 Z2023 71),Z5738,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z6516,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4972,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1222,(R Z5417 u127 127),Z1222,Z1222⟩,⟨Z2248,(R Z5829 u109 109),Z2248,Z2248⟩,⟨Z3524,Z6756,Z3524,Z3524⟩⟩,⟨⟨Z606,Z5075,Z606,Z606⟩,⟨Z1582,(R Z5496 u91 91),Z1582,Z1582⟩,⟨(R u121 Z2541 121),Z6020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3828,Z7163,Z3828,Z3828⟩⟩,⟨⟨(R u65 Z847 65),(R Z5191 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),Z5608,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2815 126),Z6264,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4282 u109 109),(R Z7630 u116 116),(R Z4282 u109 109),(R Z4282 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5342,Z1054,Z1054⟩,⟨(R Z2078 u100 100),(R (R Z5767 u109 109) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3204 126),Z6600,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5004 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5436 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2289 u100 100),Z5845,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3591,Z6859,Z3591,Z3591⟩⟩,⟨⟨Z657,(R Z5099 u91 91),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5513 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6080,Z2611,Z2611⟩,⟨Z3875,Z7267,Z3875,Z3875⟩⟩,⟨⟨Z901,(R (R Z5218 u91 91) u117 117),Z901,Z901⟩,⟨Z1895,(R Z5625 u109 109),Z1895,Z1895⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6374,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4346 u91 91),Z7771,(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨Z269,(R Z4913 u109 109),Z269,Z269⟩,⟨Z1105,Z5375,Z1105,Z1105⟩,⟨(R u46 Z2154 46),(R Z5784 u117 117),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3351,Z6638,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z478 76),(R Z5029 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1367,(R Z5464 u91 91),Z1367,Z1367⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5864 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3661,Z6920,Z3661,Z3661⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5125,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1755,(R Z5551 u109 109),Z1755,Z1755⟩,⟨(R Z2662 u116 116),Z6144,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4071,Z7385,Z4071,Z4071⟩⟩,⟨⟨Z917,Z5258,Z917,Z917⟩,⟨Z1951,Z5641,Z1951,Z1951⟩,⟨(R (R Z2929 u116 116) u128 128),Z6422,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,⟨Z4430,Z7798,Z4430,Z4430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4443,Z7808,(R u1 Z11 1)⟩,⟨Z942,(R Z5264 u117 117),Z942,Z942⟩,⟨Z1963,(R Z5648 u117 117),Z1963,Z1963⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6434,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z294 u69 69),Z4926,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1124 u94 94),Z5380,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R Z5789 u109 109),Z2186,Z2186⟩,⟨Z3373,(R Z6648 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z483,(R (R Z5035 u109 109) u127 127),Z483,Z483⟩,⟨(R u28 Z1401 28),(R (R Z5469 u91 91) u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2407,(R (R Z5871 u117 117) u127 127),Z2407,Z2407⟩,⟨Z3722,Z6955,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z748 71),(R Z5149 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1760 u100 100),(R (R Z5562 u109 109) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2668,Z6160,Z2668,Z2668⟩,⟨Z4098,Z7490,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4554,Z7843,(R u65 Z33 65)⟩,⟨(R u28 Z979 28),(R Z5294 u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1996 7),(R Z5727 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z6480,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4956 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1195,Z5401,Z1195,Z1195⟩,⟨Z2236,(R Z5817 u109 109),Z2236,Z2236⟩,⟨Z3441,Z6692,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z574 76),(R Z5056 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R (R Z5485 u91 91) u109 109),Z1553,Z1553⟩,⟨Z2459,Z5988,Z2459,Z2459⟩,⟨Z3789,Z7027,Z3789,Z3789⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5175,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u36 Z1820 36),(R Z5585 u127 127),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2684,Z6218,Z2684,Z2684⟩,⟨Z4199,(R Z7586 u116 116),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4634 u109 109) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5322 u91 91),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u36 Z2048 36),(R Z5746 u127 127),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z3046 121),(R Z6526 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4981,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,(R (R Z5423 u91 91) u109 109),Z1228,Z1228⟩,⟨(R u36 Z2259 36),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3534,(R Z6804 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z623,Z5086,Z623,Z623⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5501 u91 91),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2576,Z6036,Z2576,Z2576⟩,⟨Z3837,Z7206,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z856 65),Z5198,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1836 36),(R Z5613 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2826,Z6284,Z2826,Z2826⟩,⟨(R Z4310 u127 127),(R Z7658 u116 116),(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4699,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5347,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u57 Z2086 57),(R Z5773 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6612,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z436,Z5010,Z436,Z436⟩,⟨Z1288,(R Z5441 u91 91),Z1288,Z1288⟩,⟨Z2310,Z5850,Z2310,Z2310⟩,⟨Z3608,(R Z6867 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u80 Z689 80),Z5108,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1703 65),Z5519,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z6092,Z2623,Z2623⟩,⟨Z3884,Z7284,Z3884,Z3884⟩⟩,⟨⟨Z906,(R Z5227 u109 109),Z906,Z906⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z5630 u109 109),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z2897,Z6386,Z2897,Z2897⟩,⟨(R (R Z4366 u91 91) u127 127),Z7778,(R (R Z4366 u91 91) u127 127),(R (R Z4366 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4453 u117 117),Z7816,(R u1 Z16 1)⟩,⟨(R Z966 u87 87),(R Z5269 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1974 u110 110),(R Z5652 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2952 121),(R Z6444 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4937 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u7 Z1132 7),Z5384,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2193,(R Z5794 u109 109),Z2193,Z2193⟩,⟨Z3384,Z6660,Z3384,Z3384⟩⟩,⟨⟨Z491,Z5039,Z491,Z491⟩,⟨(R u28 Z1409 28),(R (R Z5473 u91 91) u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2425,Z5958,Z2425,Z2425⟩,⟨Z3753,Z6976,Z3753,Z3753⟩⟩,⟨⟨(R u80 Z787 80),Z5154,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨(R u36 Z2672 36),Z6172,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z4115,(R Z7499 u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,Z7847,(R u1 Z37 1)⟩,⟨Z983,Z5301,Z983,Z983⟩,⟨(R u71 Z2012 71),(R (R Z5731 u109 109) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6492,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4960 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5406,Z1203,Z1203⟩,⟨Z2240,(R Z5821 u109 109),Z2240,Z2240⟩,⟨Z3498,(R Z6702 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z581 76),(R Z5065 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1566,(R Z5489 u91 91),Z1566,Z1566⟩,⟨(R u80 Z2498 80),Z6004,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3803,Z7115,Z3803,Z3803⟩⟩,⟨⟨Z811,Z5180,Z811,Z811⟩,⟨(R u36 Z1824 36),(R Z5600 u109 109),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6228 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4254 u91 91),Z7605,(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4647 u109 109) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5326 u91 91) u127 127),Z1023,Z1023⟩,⟨Z2059,(R Z5760 u127 127),Z2059,Z2059⟩,⟨(R u28 Z3091 28),Z6576,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z387,Z4985,Z387,Z387⟩,⟨(R Z1232 u87 87),(R (R Z5427 u91 91) u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2274,Z5838,Z2274,Z2274⟩,⟨Z3550,(R Z6816 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z631,(R Z5092 u91 91),Z631,Z631⟩,⟨(R u80 Z1640 80),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6052,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3859,(R Z7225 u116 116),Z3859,Z3859⟩⟩,⟨⟨Z879,(R Z5208 u91 91),Z879,Z879⟩,⟨(R u36 Z1843 36),(R Z5617 u109 109),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2839,Z6352,Z2839,Z2839⟩,⟨(R Z4319 u91 91),Z7699,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4718 u117 117) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5351 u127 127),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6620,Z3321,Z3321⟩⟩,⟨⟨(R Z462 u12 12),Z5015,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5456 u91 91) u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5855,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3615,(R Z6879 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z719 7),Z5118,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1715 36),(R Z5538 u117 117),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2637,Z6104,Z2637,Z2637⟩,⟨Z4050,Z7338,Z4050,Z4050⟩⟩,⟨⟨Z910,Z5237,Z910,Z910⟩,⟨Z1925,(R Z5634 u117 117),Z1925,Z1925⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6396 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4371,Z7784,Z4371,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4463,Z7826,(R u65 Z21 65)⟩,⟨Z971,Z5275,Z971,Z971⟩,⟨(R u7 Z1981 7),Z5712,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6460,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4944 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5391 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,Z5799,Z2204,Z2204⟩,⟨Z3412,Z6672,Z3412,Z3412⟩⟩,⟨⟨(R Z516 u12 12),Z5045,(R Z516 u12 12),(R Z516 u12 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5477 u91 91) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5968,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3775,Z6988,Z3775,Z3775⟩⟩,⟨⟨(R u80 Z794 80),(R Z5165 u109 109),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1805,(R Z5576 u127 127),Z1805,Z1805⟩,⟨(R u36 Z2676 36),Z6192,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z4135,Z7531,Z4135,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4603,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z988 28),(R Z5313 u91 91),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2019 71),Z5735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6508,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4964 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1219,(R Z5413 u117 117),Z1219,Z1219⟩,⟨(R u36 Z2244 36),(R Z5826 u109 109),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3519,(R Z6712 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5071,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1577,(R (R Z5493 u91 91) u127 127),Z1577,Z1577⟩,⟨(R u57 Z2512 57),Z6012,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3824,(R Z7150 u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),Z5185,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1828 36),Z5605,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u126 Z2809 126),Z6248,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4263,Z7624,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4662,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,(R Z5336 u117 117),Z1046,Z1046⟩,⟨Z2072,(R (R Z5764 u109 109) u117 117),Z2072,Z2072⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6588,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5433 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2281 76),(R Z5842 u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3579,(R Z6854 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5096 u91 91),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u1 Z1672 1),Z5510,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),Z6070,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3863,Z7262,Z3863,Z3863⟩⟩,⟨⟨Z895,(R (R Z5214 u91 91) u109 109),Z895,Z895⟩,⟨Z1885,Z5622,Z1885,Z1885⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6368,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4339 u91 91) u109 109),(R Z7728 u116 116),(R (R Z4339 u91 91) u109 109),(R (R Z4339 u91 91) u109 109)⟩⟩⟩,⟨⟨⟨Z247,(R Z4906 u91 91),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),Z5368,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨Z3326,Z6632,Z3326,Z3326⟩⟩,⟨⟨Z472,Z5022,Z472,Z472⟩,⟨(R u28 Z1347 28),(R Z5461 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5860,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3649,Z6896,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z725 7),Z5122,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5545,Z1743,Z1743⟩,⟨Z2659,Z6128,Z2659,Z2659⟩,⟨(R Z4062 u91 91),Z7364,(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨Z914,(R Z5243 u117 117),Z914,Z914⟩,⟨Z1931,Z5638,Z1931,Z1931⟩,⟨(R (R Z2925 u116 116) u128 128),Z6408,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,⟨Z4411,(R Z7792 u116 116),Z4411,Z4411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4523 u109 109),Z7831,(R u65 Z26 65)⟩,⟨(R u28 Z975 28),(R Z5285 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1990 7),(R Z5716 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z6468,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4950,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5396 u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,(R Z5806 u127 127),Z2220,Z2220⟩,⟨Z3424,(R Z6684 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z523 76),(R Z5051 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1495 u94 94),(R (R Z5481 u91 91) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2452 u127 127),Z5980,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3783,Z7015,Z3783,Z3783⟩⟩,⟨⟨(R u80 Z798 80),(R Z5170 u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1815 u100 100),(R Z5580 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2680 36),Z6206,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z4162,Z7553,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4622 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R Z5318 u91 91),Z999,Z999⟩,⟨Z2030,Z5741,Z2030,Z2030⟩,⟨(R u57 Z3031 57),Z6518,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4976,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R Z5418 u91 91),Z1223,Z1223⟩,⟨(R u36 Z2250 36),(R Z5830 u109 109),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3527,Z6759,Z3527,Z3527⟩⟩,⟨⟨Z609,Z5081,Z609,Z609⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5497 u91 91),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u121 Z2542 121),(R Z6022 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3829,Z7164,Z3829,Z3829⟩⟩,⟨⟨(R u65 Z849 65),(R Z5192 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1832 36),(R Z5609 u109 109),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2816 126),Z6268,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4286,(R Z7632 u116 116),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5343,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2079 u100 100),Z5768,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6602,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5005,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5437 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2296 46),(R Z5846 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3593,(R Z6861 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u46 Z661 46),(R Z5100 u91 91),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u65 Z1695 65),Z5514,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z6082,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3880,Z7274,Z3880,Z3880⟩⟩,⟨⟨Z902,(R Z5220 u91 91),Z902,Z902⟩,⟨Z1897,(R Z5626 u109 109),Z1897,Z1897⟩,⟨Z2878,Z6376,Z2878,Z2878⟩,⟨(R Z4351 u91 91),Z7772,(R Z4351 u91 91),(R Z4351 u91 91)⟩⟩⟩,⟨⟨⟨Z270,Z4914,Z270,Z270⟩,⟨Z1108,Z5376,Z1108,Z1108⟩,⟨Z2164,(R (R Z5785 u117 117) u127 127),Z2164,Z2164⟩,⟨Z3352,Z6640,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z479 76),(R Z5030 u109 109),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1395 28),(R (R Z5465 u91 91) u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u46 Z2370 46),Z5866,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3663,Z6923,Z3663,Z3663⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5126 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1756,(R Z5558 u127 127),Z1756,Z1756⟩,⟨(R Z2663 u116 116),Z6148,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4082,Z7388,Z4082,Z4082⟩⟩,⟨⟨Z926,Z5259,Z926,Z926⟩,⟨Z1954,(R Z5642 u127 127),Z1954,Z1954⟩,⟨(R (R Z2930 u116 116) u128 128),Z6424,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,⟨Z4434,Z7799,Z4434,Z4434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31398 ok31398)
