import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s37185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 7453151215494289850380) (lf 90117)) (node (lf 11476983971) (lf 954848888546983964) (lf 8191327257303536304202) (lf 11476983971)) (node (lf 1035941177349128326) (lf 8412724198492798189612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 14227783764) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 10469212171) (lf 7305793440084505690132) (lf 106507)) (node (lf 59926403915789) (lf 954848888681562140) (lf 59926403915789) (lf 59926403915789)) (node (lf 981901281160872082) (lf 126450683002932) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114800375) (lf 9371972930014716657754) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812127763) (lf 116553870114827) (lf 7231871364596804927524) (lf 1812127763)) (node (lf 12282388627) (lf 126450682773544) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 8265123229802647207990) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 1103500667102363686) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 14227767307) (lf 999900283755282474) (lf 8043492070650799079562)) (node (lf 1144019871287656622) (lf 981879282806980652) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101272273) (lf 981890277923422272) (lf 15101272273) (lf 15101272273)) (node (lf 3522871) (lf 7969687068957837836296) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3244399) (lf 7969732107153134878732) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 85766739230748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 1026920777309929524) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 136354072559706) (lf 17114718415) (lf 17114718415))) (node (node (lf 774698310208405636) (lf 3489988619) (lf 7010510428015306260502) (lf 774698310208405636)) (node (lf 846773498580123812) (lf 9150593952646429409308) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834406084) (lf 100060390441014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040507) (lf 1103489669972656136) (lf 1040507) (lf 1040507))) (node (node (lf 46732801187861) (lf 100064886964278) (lf 891813892295540772) (lf 46732801187861)) (node (lf 105015777091735) (lf 123151745351720) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820701) (lf 105558888153146) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 118759604838488) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186381) (lf 17046683659) (lf 8191246178216592326704) (lf 103914386186381)) (node (lf 106115557171377) (lf 9371765739143089799212) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930162520101) (lf 8265096213702441074752) (lf 59930162520101) (lf 59930162520101)) (node (lf 3547567) (lf 7969741112153366380552) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 936849886958714892) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 8264961085922410414108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027448523) (lf 105558888153140) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 1144030862041071700) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 125351036780551) (lf 7305793441184017317910) (lf 1695889)) (node (lf 11879702699) (lf 1116987273641295912) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 8486367065097252634678) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1103500665357533196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777044239291965446) (lf 116553870163979) (lf 8191327236412815376420) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 1026937269984591912) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 704570) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407))) (node (node (lf 1826975) (lf 125351037157387) (lf 909835988728627270) (lf 1826975)) (node (lf 14161633475) (lf 954857684640268332) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 9371972915721065496640) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457353) (lf 909828288926007304) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 3506559) (lf 828752501322055700) (lf 188423)) (node (lf 1400875) (lf 8486367050803601473564) (lf 1400875) (lf 1400875)) (node (lf 15101206735) (lf 704564) (lf 15101206735) (lf 15101206735)) (node (lf 958549) (lf 1117012562409111638) (lf 958549) (lf 958549))) (node (node (lf 5435957257) (lf 94563771711499) (lf 882806692369694746) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 100060390408232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 126456051843126) (lf 15101272277) (lf 15101272277)) (node (lf 3285391) (lf 1103496267982045206) (lf 3285391) (lf 3285391))) (node (node (lf 1777813) (lf 1008911876090232843) (lf 7674701309857208188966) (lf 1777813)) (node (lf 35738356244511) (lf 1035951066443415592) (lf 35738356244511) (lf 35738356244511)) (node (lf 1144037465621381278) (lf 126450683002938) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506477) (lf 7969660047360073564168) (lf 3506477) (lf 3506477))) (node (node (lf 15100780689) (lf 1117015861950873696) (lf 7969885257028256448574) (lf 15100780689)) (node (lf 1026937276495052932) (lf 8043735273822407524396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870067985174806694) (lf 1144030862041055304) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 8191246156226359771144) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 8781316788803793485836) (lf 155659)) (node (lf 15235113123) (lf 1035913683047612444) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 8486529189186280128556) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648386740299874350) (lf 126458065109076) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1155211) (lf 85770967367708) (lf 7969885233938512265236) (lf 1155211)) (node (lf 11068532857727317475340) (lf 9150539909450900865052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1026940568519524404) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 9150612004428334268512) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 125353386082356) (lf 6494019616045590200356) (lf 10403094675)) (node (lf 1387172460461703188) (lf 12885426216) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410684874907) (lf 9371927874227233570870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 1103500667370799146) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 1138774) (lf 855785096081817648) (lf 1286173)) (node (lf 1144019320927797406) (lf 1144008871808237612) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6778806339) (lf 1116998268757803072) (lf 6778806339) (lf 6778806339)) (node (lf 3473723) (lf 828752500516749320) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3482023) (lf 828755799320117260) (lf 1335435)) (node (lf 125355869642914) (lf 981870486713958428) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982089117834) (lf 105557411708980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958065) (lf 136354475212896) (lf 1958065) (lf 1958065))) (node (node (lf 253969) (lf 105557411561483) (lf 8191102048734865047574) (lf 253969)) (node (lf 846773498580074636) (lf 9371981903129110954012) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002018649834291348) (lf 981884780365168694) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007709) (lf 1103503963624030216) (lf 1007709) (lf 1007709))) (node (node (lf 10537312403) (lf 1008906378532012043) (lf 999900283352629284) (lf 10537312403)) (node (lf 105015642841239) (lf 139646433034280) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 1035933474257109050) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 1103512763341062206) (lf 3195163) (lf 3195163))) (node (node (lf 14832345229) (lf 116557561380948) (lf 882809992917844030) (lf 14832345229)) (node (lf 869299194305118384) (lf 954857684640153644) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134604253569890156580) (lf 981890277923536960) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3227973) (lf 7231889363602151653384) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 7453340366678639755276) (lf 9463472261)) (node (lf 1035923583015338118) (lf 864776894657544220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 1116998268757737524) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 9371927890719907987540) (lf 2007267) (lf 2007267))) (node (node (lf 1302663) (lf 126450682626055) (lf 7969930271034297679894) (lf 1302663)) (node (lf 11745452199) (lf 105557411659816) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348809) (lf 100061330079798) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773386943) (lf 1103472078591655956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12282224791) (lf 125351036928011) (lf 7231916401692590342182) (lf 12282224791)) (node (lf 34638576050203) (lf 119852807929896) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 15435874362) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 828739306377019400) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 139647037456470) (lf 1071965575314260038) (lf 12819095703)) (node (lf 55530236715075) (lf 1026915279751938092) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007335) (lf 704584) (lf 15504007335) (lf 15504007335)) (node (lf 3293515) (lf 1071957875511640072) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 9060286475) (lf 7305658332095684329492) (lf 1237127)) (node (lf 11745468587) (lf 981870486714122268) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 15435874356) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 1117015860944044118) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 1026915279751708683) (lf 999900282681540634) (lf 11879456909)) (node (lf 12953460909) (lf 1008906378532012072) (lf 12953460909) (lf 12953460909)) (node (lf 1794139) (lf 8043735279319965663286) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1103500666297057306) (lf 3449251) (lf 3449251))) (node (node (lf 1515657) (lf 589831) (lf 7969876236634862157862) (lf 1515657)) (node (lf 69823350956063) (lf 1117018059967332392) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 1026940568519524410) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 6124994647185017716744) (lf 3244337) (lf 3244337))) (node (node (lf 1843393) (lf 1144037459983581280) (lf 8191327250706466537534) (lf 1843393)) (node (lf 47833655337027) (lf 9150539918246993887276) (lf 47833655337027) (lf 47833655337027)) (node (lf 2040037) (lf 136347495612488) (lf 2040037) (lf 2040037)) (node (lf 3490135) (lf 8191327221019652587528) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 6493947545257412608012) (lf 548883)) (node (lf 55528088969251) (lf 774704901707366428) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 9372062976718496792620) (lf 44535120437257) (lf 44535120437257)) (node (lf 2089199) (lf 15033172054) (lf 2089199) (lf 2089199))) (node (node (lf 1155085) (lf 1026906483658555403) (lf 6272586621870053474326) (lf 1155085)) (node (lf 97318390292621) (lf 1026906483659030556) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 1026943867054456884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693419988264583256) (lf 9372063005305799114848) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161207443) (lf 139646432870411) (lf 828759099465662500) (lf 14161207443)) (node (lf 30239992635415) (lf 1026926274868150312) (lf 30239992635415) (lf 30239992635415)) (node (lf 990912328639266970) (lf 9371954895824997842998) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178773) (lf 134702926594110) (lf 3178773) (lf 3178773))) (node (node (lf 1279072873654468620) (lf 15033171979) (lf 972878686393663536) (lf 1279072873654468620)) (node (lf 175926223028272) (lf 100067101294636) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876195) (lf 119859653066816) (lf 1876195) (lf 1876195)) (node (lf 3309887) (lf 7969732104954111623176) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597603) (lf 3473779) (lf 7969759128750899150860) (lf 1597603)) (node (lf 125355869642884) (lf 1116978477548339228) (lf 125355869642884) (lf 125355869642884)) (node (lf 6376005711) (lf 5771837492) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 139653278580836) (lf 1007735) (lf 1007735))) (node (node (lf 647179) (lf 116557292929064) (lf 8191147084731138834454) (lf 647179)) (node (lf 4228259887) (lf 864785690750451752) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470535) (lf 1116992771199549494) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 666609718919331852) (lf 2007261) (lf 2007261))) (node (node (lf 14295408773) (lf 1035927978913873974) (lf 7305793448880598712356) (lf 14295408773)) (node (lf 135802505322647) (lf 15033172008) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 5771952186) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1103512763743715396) (lf 3375389) (lf 3375389))) (node (node (lf 4228112411) (lf 1026937269984591883) (lf 999903583229689918) (lf 4228112411)) (node (lf 97322144410151951708749891) (lf 1116987273641410604) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789605) (lf 8412697187890150195264) (lf 15369789605) (lf 15369789605)) (node (lf 3162439) (lf 7231916385199915925512) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 7969885229540465754124) (lf 10000375941)) (node (lf 26940786663461) (lf 981870486714007580) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 5771952180) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 8486529211176512684116) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 139646432772107) (lf 828753601236353050) (lf 1695903)) (node (lf 16040452263) (lf 119852807651368) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 1035927976699035702) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203706269886) (lf 1103486372243030036) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12416376981) (lf 105562176553024) (lf 882806693175001126) (lf 12416376981)) (node (lf 11585104749883086422042) (lf 136347495612456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140202833862863) (lf 981901273039798330) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522857) (lf 7969624018563054534664) (lf 3522857) (lf 3522857))) (node (node (lf 15100797085) (lf 1117012563415990362) (lf 999917876880851032) (lf 15100797085)) (node (lf 11953868501719538221060) (lf 11543429164) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781959) (lf 15435874376) (lf 16577781959) (lf 16577781959)) (node (lf 3244369) (lf 7969849198544423469064) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40134925950981) (lf 85764591550475) (lf 7305703368091958116372) (lf 40134925950981)) (node (lf 26941055131685) (lf 116558702215196) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 981901273039798324) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 1144040757645852758) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940553) (lf 100064618266676) (lf 7969885237237047148570) (lf 14026940553)) (node (lf 1466419) (lf 105557411708968) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 9150539923744552026166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 1103489671851704356) (lf 3178761) (lf 3178761))) (node (node (lf 972878684649324680) (lf 9060401224) (lf 7969930279830390702118) (lf 972878684649324680)) (node (lf 96114251522628260181950494) (lf 1144050653250650152) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315920) (lf 1117015860944044090) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 7231799291609604079624) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 1117019160485757030) (lf 8191246189211708604484) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1026915279752052780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040681643) (lf 1144034160575987784) (lf 16040681643) (lf 16040681643)) (node (lf 3359067) (lf 6051198665889813790732) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 8781343810401557757964) (lf 1138821)) (node (lf 29139809902597) (lf 8412490002516081475612) (lf 29139809902597) (lf 29139809902597)) (node (lf 12101460469257547055112) (lf 12214255668) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 17114718415) (lf 17046683734) (lf 17114718415) (lf 17114718415))) (node (node (lf 95118293082253) (lf 1144000076588236828) (lf 828752501456273430) (lf 95118293082253)) (node (lf 103915728511141) (lf 8412697168098940895260) (lf 103915728511141) (lf 103915728511141)) (node (lf 117112149942421) (lf 1117018059967332404) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130777) (lf 1103463281693196296) (lf 16712130777) (lf 16712130777))) (node (node (lf 1220629) (lf 12214951990) (lf 7674638258362913259556) (lf 1220629)) (node (lf 11437512780695877238806) (lf 589864) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 9372062982216054931510) (lf 6241869909) (lf 6241869909)) (node (lf 3293461) (lf 114361558278224) (lf 3293461) (lf 3293461))) (node (node (lf 10537361549) (lf 15435874315) (lf 7305793455477668479024) (lf 10537361549)) (node (lf 12953575613) (lf 8264961094718503436332) (lf 12953575613) (lf 12953575613)) (node (lf 1859779) (lf 136352327729216) (lf 1859779) (lf 1859779)) (node (lf 3440961) (lf 7010510420318724866056) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 7969786150348663422988) (lf 1409359877)) (node (lf 56628540137507) (lf 819740898920677404) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 139646432919604) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 981901273039814740) (lf 1007715) (lf 1007715))) (node (node (lf 1187979) (lf 5771689995) (lf 999900282413105174) (lf 1187979)) (node (lf 7449468971) (lf 94563771711528) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 864791189785149494) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 1103473177566429196) (lf 2089087) (lf 2089087))) (node (node (lf 47832447049751) (lf 4832313355) (lf 7969885242734605287460) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 17046683688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 126450682888250) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522845) (lf 1103496271471706186) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 119855827861590) (lf 936856486981271620) (lf 6375858207)) (node (lf 15235326147) (lf 8412580083304722071596) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 8412724209487914467392) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293511) (lf 8191147077034557440008) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 8781650055176219508748) (lf 13221666949)) (node (lf 1333091880732508196) (lf 1144000075715264540) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 53331750363153) (lf 126450682888244) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 9372062998708729348180) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 7305676349792728727578) (lf 1140957193)) (node (lf 35737416605737) (lf 136347495333928) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900407449987498068) (lf 12214517814) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3195139) (lf 1103478675795738646) (lf 3195139) (lf 3195139))) (node (node (lf 1777815) (lf 105562176667712) (lf 972878685722574886) (lf 1777815)) (node (lf 105565801250972) (lf 1035947767908483112) (lf 105565801250972) (lf 105565801250972)) (node (lf 1144037465621479630) (lf 1144030862041055290) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309867) (lf 7010429355525432049672) (lf 3309867) (lf 3309867))) (node (node (lf 1286289) (lf 1026943867054456843) (lf 7674728344649111994430) (lf 1286289)) (node (lf 125908377182341) (lf 126455380754476) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 1008922871206674504) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 7969876220142187741192) (lf 3391829) (lf 3391829)))) (node (node (node (lf 79791760605864921497911300) (lf 819740897712504843) (lf 891813891221798932) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 125354795368476) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916739) (lf 1144030862041055284) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 9150593986731289870426) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 9060286516) (lf 8781650062872800903194) (lf 1204243)) (node (lf 3557187603) (lf 5771837480) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350227) (lf 1026920777310191670) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293449) (lf 101166210834470) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 126452897726536) (lf 828759099868315690) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 94562832252972) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321433) (lf 1144050653250650170) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 8191029983444245594120) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 85765799608348) (lf 8781623064364780814404) (lf 11208532131)) (node (lf 113263053914246) (lf 8265123224305089069100) (lf 113263053914246) (lf 113263053914246)) (node (lf 15973564586) (lf 1035953265466703944) (lf 15973564586) (lf 15973564586)) (node (lf 3539291) (lf 828743704692031500) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 7674512144379207122956) (lf 155653)) (node (lf 12013854883) (lf 85767678656540) (lf 8191327260602071187536) (lf 12013854883)) (node (lf 44535120453701) (lf 8486511174787770613804) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438291535) (lf 119860995244116) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 221195) (lf 10470121500) (lf 7674728321559367811092) (lf 221195)) (node (lf 11068262641749675245580) (lf 8265096193911231774748) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1744981) (lf 136347495612468) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 9371981937213971415130) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 9060401204) (lf 7305658340891777351716) (lf 3422740499)) (node (lf 100067571941522) (lf 136347495383080) (lf 100067571941522) (lf 100067571941522)) (node (lf 122610245066955) (lf 8412697182392592056374) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326221) (lf 1103503965637296166) (lf 3326221) (lf 3326221))) (node (node (lf 981871590655615114) (lf 14228217940) (lf 7305793452179133595690) (lf 981871590655615114)) (node (lf 1144019871287656606) (lf 1008900880973856812) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764496) (lf 1008911876090298432) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359035) (lf 6125057697579801018376) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3285391) (lf 6272640659568023879692) (lf 1335431)) (node (lf 125905692565667) (lf 10469408796) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 1035927976698888244) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 139652607492186) (lf 17114718383) (lf 17114718383))) (node (node (lf 774704907479523466) (lf 100064618266664) (lf 7305658333195195957270) (lf 774704907479523466)) (node (lf 792728653582860428) (lf 9371954881531346681884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 12214288438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 1103490769484300296) (lf 1007707) (lf 1007707))) (node (node (lf 46732801122309) (lf 981884780365135883) (lf 909828290805055524) (lf 46732801122309)) (node (lf 101717107859607) (lf 125351037042728) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 981890277923356730) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 134705074077790) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230797) (lf 17046790270) (lf 7969930285327948841008) (lf 121506572230797)) (node (lf 12953559225) (lf 864785690750566444) (lf 12953559225) (lf 12953559225)) (node (lf 59930162274341) (lf 8486457142587358347328) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457347) (lf 8191102041038283653128) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 972878683977744396) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 8412535038512355262492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 981890277923356724) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 8412697198885266473044) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 125353386082344) (lf 7969876227838769135638) (lf 1302667)) (node (lf 11879702695) (lf 1144008871808172072) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 9150449851752004452406) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544365527102) (lf 1103512759985618956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 84023517546408279781031942) (lf 5771837451) (lf 6494019617145101828134) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 1035944469373550632) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451407) (lf 14630469690) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 6051162634893771505672) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 125353654517846) (lf 936857586492899398) (lf 10671579287)) (node (lf 15235375299) (lf 94563771940908) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 9371981922920320254016) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162443) (lf 936849886690279432) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3539327) (lf 7305649324896429572116) (lf 319495)) (node (lf 90067113590792198824411146) (lf 9371810766343270563868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101206673) (lf 14630469684) (lf 15101206673) (lf 15101206673)) (node (lf 958517) (lf 1144034160575987798) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 981879286095626284) (lf 891813891624452122) (lf 5436219409)) (node (lf 11215908654132681310224) (lf 12214255656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711885013) (lf 136351656640566) (lf 16711885013) (lf 16711885013)) (node (lf 3293443) (lf 1103500666028621846) (lf 3293443) (lf 3293443))) (node (node (lf 12416360585) (lf 1026926274868150283) (lf 7969849215037097885734) (lf 12416360585)) (node (lf 69823350956091) (lf 1117015860944044072) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144036915530023070) (lf 136347495612474) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522861) (lf 8191020976244990836744) (lf 3522861) (lf 3522861))) (node (node (lf 15101075613) (lf 1117015860944044043) (lf 8191246185913173721150) (lf 15101075613)) (node (lf 1026937276495052932) (lf 8265096202707324796972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 119852807929928) (lf 1892581) (lf 1892581)) (node (lf 3359063) (lf 8781541966586139164680) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 6051225687487578062860) (lf 286731)) (node (lf 8338730055520019054755) (lf 1116978477548240924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 9150611975841031946284) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584176538181550126) (lf 136353669906516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 85767678558219) (lf 8191246162823429537812) (lf 1269899)) (node (lf 11068532859376786243596) (lf 9371900838335818137628) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132995510293) (lf 1035947767908483124) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 9371972933313251541088) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 125351036878859) (lf 828755800930730020) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 954868679756480552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253867210) (lf 8412724203990356328502) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260687) (lf 1103512761998884906) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 14630469643) (lf 882806693846089776) (lf 15944730714125)) (node (lf 1581121) (lf 819749694074175532) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 1144019866924679232) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 7231862342004387381256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7010528436916257636364) (lf 1597579)) (node (lf 1026915284114751620) (lf 1008892084880834588) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 4832313396) (lf 1695823) (lf 1695823)) (node (lf 16040730801) (lf 139653010145376) (lf 16040730801) (lf 16040730801))) (node (node (lf 647185) (lf 9060286504) (lf 8191120063133374562326) (lf 647185)) (node (lf 1433647) (lf 9372062967922403770396) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1008906378532044854) (lf 52232775721031) (lf 52232775721031)) (node (lf 958573) (lf 1103512759717183496) (lf 958573) (lf 958573))) (node (node (lf 14295408787) (lf 1026920779659116598) (lf 1071957877390688292) (lf 14295408787)) (node (lf 100617327796375) (lf 14227767336) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1116998268757737530) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 1103490773510832196) (lf 3244315) (lf 3244315))) (node (node (lf 8117414155484147122316) (lf 981901273039798283) (lf 891817192172601406) (lf 8117414155484147122316)) (node (lf 4765294659) (lf 94563771826220) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 1008911876090413120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260741) (lf 7305676339897124077576) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 7305793435686459179020) (lf 10000343173)) (node (lf 1035927981061849222) (lf 85766739279900) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 1144019866924613684) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 8412724220483030745172) (lf 2007251) (lf 2007251))) (node (node (lf 1433735) (lf 126452897726504) (lf 6272631660065350516762) (lf 1433735)) (node (lf 12819226795) (lf 4832264232) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769431) (lf 981884780365283382) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204243271902) (lf 1103473178103300116) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 819742003734659206) (lf 136348502523962) (lf 7305703377987562766374) (lf 819742003734659206)) (node (lf 11585104751532957909034) (lf 123151745466408) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658223678075989245982) (lf 16643981370) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 7231754255613330292744) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 139646433148939) (lf 972891881070067792) (lf 14966579351)) (node (lf 55531042021443) (lf 1035922479140896812) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577847527) (lf 14630469704) (lf 16577847527) (lf 16577847527)) (node (lf 3342667) (lf 7231979435594699227144) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 1105931) (lf 7674593213570546450452) (lf 1368199)) (node (lf 11611234467) (lf 1008892084880998428) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 16643981364) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 1144037459110920278) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 1116987274648551468) (lf 7453340374375221149722) (lf 14026940557)) (node (lf 11879686289) (lf 1026920777309929512) (lf 11879686289) (lf 11879686289)) (node (lf 52232909905947) (lf 8265096208204882935862) (lf 52232909905947) (lf 52232909905947)) (node (lf 3514795) (lf 1103478676735262756) (lf 3514795) (lf 3514795))) (node (node (lf 1777801) (lf 1105992) (lf 7674737338654227218470) (lf 1777801)) (node (lf 69823216705591) (lf 1144039658134208552) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 1144034160575987770) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309873) (lf 6493929528659879837704) (lf 3309873) (lf 3309873))) (node (node (lf 15101075601) (lf 1035953267681312868) (lf 8781650082664010203198) (lf 15101075601)) (node (lf 56629748359235) (lf 9371900847131911159852) (lf 56629748359235) (lf 56629748359235)) (node (lf 16644882660) (lf 139646433149000) (lf 16644882660) (lf 16644882660)) (node (lf 3178841) (lf 8781623031379431981064) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 828747003226963980) (lf 548899)) (node (lf 55528894275619) (lf 774704902646890524) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933166948361) (lf 100059450884148) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958095) (lf 15301640278) (lf 1958095) (lf 1958095))) (node (node (lf 80999653353768227677749252) (lf 1116978478555529244) (lf 828747003898052630) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 1116978477548617756) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400518164) (lf 1035951066443415604) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 206716307161204) (lf 9371981942711529554020) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 100059450884107) (lf 7010555471708161441828) (lf 12013756563)) (node (lf 34638307581975) (lf 1035933474257109032) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 8486529194683838267446) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195157) (lf 134703329247300) (lf 3195157) (lf 3195157))) (node (node (lf 10478164980977407000588) (lf 15033524320) (lf 999900284157935664) (lf 10478164980977407000588)) (node (lf 21475369008) (lf 7822239236948668891180) (lf 21475369008) (lf 21475369008)) (node (lf 15369789635) (lf 123158187999296) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 8191093033839028895752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 8191120057635816423436) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1144000075715215388) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 119852807700532) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 136354877866086) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 116553870016523) (lf 891813891356016662) (lf 385055)) (node (lf 7449485359) (lf 94562832187432) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 864791188845625398) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007229) (lf 1103464381473275916) (lf 2007229) (lf 2007229))) (node (node (lf 117108525670533) (lf 1144014369366392843) (lf 7674728330355460833316) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 15301640232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 119852807815226) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391773) (lf 1103496271203270726) (lf 3391773) (lf 3391773))) (node (node (lf 6375596059) (lf 1035944471588290644) (lf 1071961177267748926) (lf 6375596059)) (node (lf 13356277955) (lf 1144008871808286764) (lf 13356277955) (lf 13356277955)) (node (lf 15369543845) (lf 8486484164185122619456) (lf 15369543845) (lf 15369543845)) (node (lf 3211591) (lf 7305703361494888349704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 8191246158425383026700) (lf 11074117765)) (node (lf 22542605918217) (lf 1008892084880883740) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 119852807815220) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 9150611997831264501844) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 94561490010123) (lf 8191102050933888303130) (lf 1695919)) (node (lf 16040583343) (lf 123151745187880) (lf 16040583343) (lf 16040583343)) (node (lf 66526426865737) (lf 1116992771199664182) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148553160883421374) (lf 1103496267847827476) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14563860629) (lf 12885426187) (lf 891813892429758502) (lf 14563860629)) (node (lf 12953559213) (lf 139646433148968) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862815) (lf 1026937269984591930) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 5534689829625983565832) (lf 3195179) (lf 3195179))) (node (node (lf 1581215) (lf 1117012563684425818) (lf 1071975470918910040) (lf 1581215)) (node (lf 11953940559313576148996) (lf 119858310889516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 16643981384) (lf 16577781927) (lf 16577781927)) (node (lf 3293521) (lf 8191210127429340741640) (lf 3293521) (lf 3293521)))) (node (node (node (lf 40134926016521) (lf 774704900767711243) (lf 7969786154746709934100) (lf 40134926016521)) (node (lf 26941055131661) (lf 10469687324) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 1008922871206674484) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 1144050653250650198) (lf 8121147447) (lf 8121147447))) (node (node (lf 1450129) (lf 100059182432267) (lf 8191246166121964421146) (lf 1450129)) (node (lf 3691421747) (lf 4832313384) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357895706) (lf 9371900852629469298742) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 1103496268921569316) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 123154362794056) (lf 8191291208715307974694) (lf 1269787)) (node (lf 106115691372703) (lf 819749693805723692) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401323098192) (lf 1144037459110920250) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473717) (lf 7305586267904576503816) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 774704900767809564) (lf 7969930296323065118788) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 1035922479141011500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15235375275) (lf 1035951066443415624) (lf 15235375275) (lf 15235375275)) (node (lf 3391835) (lf 6124985642184786214924) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 6125057699778824273932) (lf 1204357)) (node (lf 55528894308389) (lf 9150359765465805717532) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039095304) (lf 100061329932340) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114718383) (lf 123159932829786) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049477) (lf 94560953106443) (lf 7969732112650693017622) (lf 95118293049477)) (node (lf 97318390243469) (lf 8486484144393913319452) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237829) (lf 1144039658134208564) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130745) (lf 1103464381204840456) (lf 16712130745) (lf 16712130745))) (node (node (lf 29139004465171) (lf 954863182198259723) (lf 7969786163542802956324) (lf 29139004465171)) (node (lf 105015777091763) (lf 116553870278696) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869853) (lf 105557948629050) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 134704134553680) (lf 3162391) (lf 3162391))) (node (node (lf 12684861595) (lf 16643981323) (lf 7969876242132420296752) (lf 12684861595)) (node (lf 106115691389105) (lf 8412535047308448284716) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859747) (lf 139650862661696) (lf 1859747) (lf 1859747)) (node (lf 3473729) (lf 7231871349203642138632) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 855785093665898508) (lf 2483101701)) (node (lf 56628540203047) (lf 100066027552796) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 105557948629044) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 1008922871206690900) (lf 1007699) (lf 1007699))) (node (node (lf 1187975) (lf 119852807553035) (lf 7305766419586253045782) (lf 1187975)) (node (lf 4228243495) (lf 981879282806915112) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 8043645207327418089526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438225983) (lf 134702523580428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856606773254) (lf 475143) (lf 8191246171619522560036) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 116554004594728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690001951) (lf 136347495497786) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359011) (lf 1103500669920936016) (lf 3359011) (lf 3359011))) (node (node (lf 1302683) (lf 119856096297046) (lf 972885284000301124) (lf 1302683)) (node (lf 13624729795) (lf 9150449846254446313516) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365607) (lf 8486511185782886891584) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 855785093397463048) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 7305586274501646270484) (lf 13221798021)) (node (lf 1333088032240467976) (lf 105563585773596) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12396644407632502259728) (lf 136347495497780) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1108019663920054450) (lf 1008926169741606998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288473613) (lf 11543085067) (lf 7453250302382673575962) (lf 3288473613)) (node (lf 35737416572945) (lf 139646432870440) (lf 35737416572945) (lf 35737416572945)) (node (lf 12691900403601495457864) (lf 119858981978166) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3227907) (lf 134702523662358) (lf 3227907) (lf 3227907))) (node (node (lf 14563860617) (lf 105558888153099) (lf 999900283486847014) (lf 14563860617)) (node (lf 1564735) (lf 1117012562409111592) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 119852807929914) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326251) (lf 7231790284410349322248) (lf 3326251) (lf 3326251))) (node (node (lf 1581213) (lf 1026943869671735392) (lf 7969876249829001691198) (lf 1581213)) (node (lf 125358554259650) (lf 136350985551916) (lf 125358554259650) (lf 125358554259650)) (node (lf 135805726941383) (lf 1026937269984591944) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 8191237149027105013768) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205152083120300038) (lf 85765799510027) (lf 936849887495585812) (lf 9740205152083120300038)) (node (lf 26941055082509) (lf 126454307012636) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 119852807929908) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 9371954915616207143002) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 4832264203) (lf 6272640672762163413028) (lf 1543675923)) (node (lf 3959873587) (lf 119852807700520) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350219) (lf 1035927976699150390) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 1103489671985922086) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 136348502523976) (lf 7969786166841337839658) (lf 85232590831888008332066826)) (node (lf 140200551833775) (lf 11543150636) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321425) (lf 12885491776) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 828747002958528520) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 864776894657396764) (lf 7969930297422576746566) (lf 11476967587)) (node (lf 1035941177349128326) (lf 8412697176895033917484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15168258218) (lf 1117018059967332424) (lf 15168258218) (lf 15168258218)) (node (lf 3318163) (lf 7010429357724455305228) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 7969660049559096819724) (lf 286725)) (node (lf 15235080355) (lf 1008892084880736284) (lf 8781623070961850581072) (lf 15235080355)) (node (lf 48933166964805) (lf 9150593961442522431532) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291503) (lf 123159530176596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 352267) (lf 954848888546885643) (lf 8191237155624174780436) (lf 352267)) (node (lf 11068532859376786292772) (lf 8412670146501176623132) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51132995624981) (lf 139646433148980) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130743) (lf 9372063002007264231514) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570224147) (lf 5771788299) (lf 7969741127546529169444) (lf 5570224147)) (node (lf 29140480991253) (lf 139646432919592) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 8486484158687564480566) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 1103512761730449446) (lf 3162383) (lf 3162383))) (node (node (lf 981870491076804746) (lf 1106006) (lf 7969876238833885413418) (lf 981870491076804746)) (node (lf 1144019871287591070) (lf 1026915279751774252) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1859683) (lf 1026926274868215872) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 6272631650169745866760) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3309935) (lf 828753600296828940) (lf 1597575)) (node (lf 125905692565637) (lf 954848888547082268) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698537163) (lf 1116992771199516724) (lf 14698537163) (lf 14698537163)) (node (lf 140203773452463) (lf 125359358771296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 774704907278172292) (lf 100059182333963) (lf 7674593214670058078230) (lf 774704907278172292)) (node (lf 846773498580123788) (lf 8486529180390187106332) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9002984002601856041108) (lf 954863182198292534) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 1103496267042521096) (lf 1007675) (lf 1007675))) (node (node (lf 10182981046450943836164) (lf 981884783653765174) (lf 936849888569327652) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 126450682888232) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 1008911876090232890) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 134706147819630) (lf 3326231) (lf 3326231))) (node (node (lf 10537312397) (lf 116557292945492) (lf 8191291214212866113584) (lf 10537312397)) (node (lf 12953559217) (lf 94562832302124) (lf 12953559217) (lf 12953559217)) (node (lf 13134604257418382426180) (lf 9150539929242110165056) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178821) (lf 6494019600652427411464) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 999900281742016524) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8486322014807327686684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1026926274868150324) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 8486484175180238897236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433739) (lf 125351036780555) (lf 7969885235038023893014) (lf 1433739)) (node (lf 12819243183) (lf 100059182432296) (lf 12819243183) (lf 12819243183)) (node (lf 48934106603593) (lf 12214403126) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310388959) (lf 1103464382010146836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10671546515) (lf 119852807700491) (lf 828755801064947750) (lf 10671546515)) (node (lf 16711688377) (lf 1117009263874179112) (lf 16711688377) (lf 16711688377)) (node (lf 69825364418591) (lf 15033172026) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227943) (lf 6272523563778688778248) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 126452897726550) (lf 972886383511928902) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 981879282807144492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012120989734) (lf 9372062987713613070400) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195211) (lf 972878683709308936) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 9060024331) (lf 7674584206371291693076) (lf 581639)) (node (lf 10994466657705893576714) (lf 10469572636) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329751184) (lf 15033172020) (lf 123159329751184) (lf 123159329751184)) (node (lf 2040053) (lf 1026943867054456918) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 1008900880973791243) (lf 909828290133966874) (lf 9731940489)) (node (lf 11879702701) (lf 100061329932328) (lf 11879702701) (lf 11879702701)) (node (lf 16711950553) (lf 139650191573046) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 1103512760656707606) (lf 3318163) (lf 3318163))) (node (node (lf 14563844233) (lf 1116998269764829248) (lf 8191210143922015158310) (lf 14563844233)) (node (lf 69823350956087) (lf 1144037459110920232) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 139646433148986) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 8781316786604770230280) (lf 3178801) (lf 3178801))) (node (node (lf 1581201) (lf 1144037459715145824) (lf 7969903271426765963326) (lf 1581201)) (node (lf 125358554259588) (lf 8412670155297269645356) (lf 125358554259588) (lf 125358554259588)) (node (lf 16711999717) (lf 123151745466440) (lf 16711999717) (lf 16711999717)) (node (lf 3408215) (lf 7969930263337716285448) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 6125012663782550487052) (lf 548875)) (node (lf 1351717) (lf 1144000075715117084) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 9371972904725949218860) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538181550126) (lf 139652204838996) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1400971) (lf 981870486713761803) (lf 7969930269934786052116) (lf 1400971)) (node (lf 97318390292645) (lf 981870486714236956) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632900) (lf 1117012562409111604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144050661371723958) (lf 9150621011627589025888) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14161191059) (lf 126452897726516) (lf 7305676355290286866468) (lf 14161191059)) (node (lf 1387172460461588500) (lf 105558888153128) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253867162) (lf 8486511180285328752694) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293455) (lf 134702523875376) (lf 3293455) (lf 3293455))) (node (node (lf 51129237069845) (lf 14630871130) (lf 891813893100847152) (lf 51129237069845)) (node (lf 175926223028272) (lf 7084369473998944649260) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024035) (lf 116561118134336) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 7305649318299359805448) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3391859) (lf 7305676342096147333132) (lf 1335443)) (node (lf 125355399856260) (lf 1026906483658752028) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465227) (lf 475188) (lf 5436465227) (lf 5436465227)) (node (lf 1712305) (lf 126459138850916) (lf 1712305) (lf 1712305))) (node (node (lf 253963) (lf 1105960) (lf 828759098526138390) (lf 253963)) (node (lf 3288719403) (lf 819749693805658152) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 1026920777309962294) (lf 52232775720983) (lf 52232775720983)) (node (lf 893021) (lf 666609718516678668) (lf 893021) (lf 893021))) (node (node (lf 117108525670547) (lf 1026920777309929483) (lf 7231979450987862016036) (lf 117108525670547)) (node (lf 105015642742935) (lf 704552) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 589882) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 1103496271069052996) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 981901276328181844) (lf 936853188446388286) (lf 1302559)) (node (lf 5033730115) (lf 1008900880973905964) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382180388) (lf 1026926274868330560) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3293509) (lf 7969759126551875895304) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 7969876222341210996748) (lf 11074084997)) (node (lf 1035927981531652230) (lf 10469457948) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 589876) (lf 16040714443) (lf 16040714443)) (node (lf 2007219) (lf 9150593983432754987092) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 126453166161960) (lf 6493992588950267789338) (lf 1695879)) (node (lf 16040452267) (lf 426024) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 1008906378532159542) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243271870) (lf 1103475377126588436) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1237141) (lf 136347495383051) (lf 7969786164642314584102) (lf 1237141)) (node (lf 11585104751532957909018) (lf 125351037157416) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195727) (lf 17046683706) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408169) (lf 7305541231908302716936) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 1008926169741606923) (lf 999913478834339920) (lf 14966841503)) (node (lf 55531042054213) (lf 1144008871808401452) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 15033172040) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 7305766411889671651336) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 9060401163) (lf 7969741118750436147220) (lf 1630343)) (node (lf 783720904639398026) (lf 1035913683047874588) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 17046683700) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 1035953265466703958) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187977) (lf 1116987273641295883) (lf 7969849208440028119066) (lf 1187977)) (node (lf 12953460881) (lf 1035927976698888232) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 8412670160794827784246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 134702523777060) (lf 3547567) (lf 3547567))) (node (node (lf 1777849) (lf 116557292929096) (lf 7969885243834116915238) (lf 1777849)) (node (lf 69823216705567) (lf 1117019159478976552) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 1026943867054456890) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375413) (lf 828744803935240200) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880251736208) (lf 1117018059967332363) (lf 7674737355146901635140) (lf 1008911880251736208)) (node (lf 56630687899719) (lf 981879282807259180) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040878283) (lf 1008926169741606984) (lf 16040878283) (lf 16040878283)) (node (lf 3277145) (lf 5534689831825006821388) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 7305604284502109274124) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 94568469331996) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 864791188308672564) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958063) (lf 15435874390) (lf 1958063) (lf 1958063))) (node (node (lf 9887580933094851559428) (lf 1116978477548142603) (lf 6125057705276382412822) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 1144000075715493916) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1117015860944044084) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264583256) (lf 9372063008604333998182) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14161240211) (lf 864791188308672523) (lf 7231916400593078714404) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1116998268757737512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 9371972910223507357750) (lf 1810525) (lf 1810525)) (node (lf 3227925) (lf 134703463465030) (lf 3227925) (lf 3227925))) (node (node (lf 1279072873654419468) (lf 15301959780) (lf 1071957878195994672) (lf 1279072873654419468)) (node (lf 106115691421881) (lf 819749695953223724) (lf 106115691421881) (lf 106115691421881)) (node (lf 15369789603) (lf 125357211287616) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 6272640657369000624136) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3539315) (lf 828759097855049740) (lf 1089541)) (node (lf 56627600613411) (lf 819740897981153308) (lf 56627600613411) (lf 56627600613411)) (node (lf 5302214727) (lf 125351036928052) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 139653412798566) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 116557561364520) (lf 936849887629803542) (lf 647199)) (node (lf 3154468903) (lf 11543085096) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 105565330604086) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 1103466580496564236) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 105557411708939) (lf 7969876235535350530084) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 15435874344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 123151745351738) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440925) (lf 1103500669249847366) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 1117009263874179083) (lf 891820490707484740) (lf 4228112407)) (node (lf 13624713411) (lf 105564659515436) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 9150566950839874437184) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 7674638242969750470664) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 7969930265536739541004) (lf 13221601413)) (node (lf 26940786663433) (lf 1026906483658801180) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 123151745351732) (lf 1712209) (lf 1712209)) (node (lf 1859795) (lf 9371972926716181774420) (lf 1859795) (lf 1859795))) (node (node (lf 7600842271574581133446) (lf 819749693805658123) (lf 828755800259641370) (lf 7600842271574581133446)) (node (lf 1450033) (lf 125351036878888) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 1144014369366540342) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 1103500665894404116) (lf 3162371) (lf 3162371))) (node (node (lf 1237129) (lf 12886040640) (lf 909828290939273254) (lf 1237129)) (node (lf 12953559197) (lf 1008926169741606952) (lf 12953559197) (lf 12953559197)) (node (lf 140202699612367) (lf 1035944469373550650) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244331) (lf 6124985639985762959368) (lf 3244331) (lf 3244331))) (node (node (lf 1843359) (lf 1144034160575987723) (lf 1071978769453793374) (lf 1843359)) (node (lf 11953940565910645915652) (lf 123156845821996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 17046683720) (lf 15503777959) (lf 15503777959)) (node (lf 3342673) (lf 7305793433487435923464) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740061023700435124228) (lf 774704907143184412) (lf 855785094202769428) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 119857237147676) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 1026937269984591924) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 8412724223781565628506) (lf 8523800679) (lf 8523800679))) (node (node (lf 1712273) (lf 3892740107) (lf 7969930273233320935450) (lf 1712273)) (node (lf 3959857203) (lf 475176) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 981884780365398070) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 1103500666968145956) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 123154631229512) (lf 8191327237512327004198) (lf 50031738724379)) (node (lf 140200686117047) (lf 94561892728876) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321437) (lf 1144039658134208570) (lf 15101321437) (lf 15101321437)) (node (lf 3506485) (lf 7674521149379438624776) (lf 3506485) (lf 3506485))) (node (node (lf 2886000675) (lf 85765396955164) (lf 8191291225207982391364) (lf 2886000675)) (node (lf 98531217821735768226848774) (lf 1116987273641639980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15973761226) (lf 1117015860944044104) (lf 15973761226) (lf 15973761226)) (node (lf 3440987) (lf 6272559594774731063308) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 828752500785184780) (lf 1335429)) (node (lf 55528894341157) (lf 819740897712701468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 981884780365135924) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 125358956118106) (lf 17114718439) (lf 17114718439))) (node (node (lf 6346382602072256233604) (lf 94567328481320) (lf 6494001593950499291158) (lf 6346382602072256233604)) (node (lf 103915728511117) (lf 8412724189696705167388) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307415701) (lf 1144040757645852724) (lf 119311307415701) (lf 119311307415701)) (node (lf 16711884985) (lf 1103466580228128776) (lf 16711884985) (lf 16711884985))) (node (node (lf 46732801122323) (lf 954863185889493046) (lf 855785095276511268) (lf 46732801122323)) (node (lf 101717107957927) (lf 5771952168) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 12885426234) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 114361558327376) (lf 3211543) (lf 3211543))) (node (node (lf 14832345243) (lf 16644137080) (lf 7674737344151785357360) (lf 14832345243)) (node (lf 12953575609) (lf 8486322023603420708908) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 954868679890862144) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 7305658325498614562824) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 891813890684928012) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 7822239228152575868956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 12885426228) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 1026937269984608340) (lf 1007667) (lf 1007667))) (node (node (lf 1302673) (lf 123154362794024) (lf 7969849206241004863510) (lf 1302673)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 1103490769752735756) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256777031044682629126) (lf 475147) (lf 7969930278730879074340) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 981901273039798312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 139646433034298) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 1103503968455868496) (lf 3195173) (lf 3195173))) (node (node (lf 1302679) (lf 123154362794070) (lf 999906881764573252) (lf 1302679)) (node (lf 14161600707) (lf 9371810775139363586092) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 9150593972437638709312) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408201) (lf 882806691161735176) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1105927) (lf 3408255) (lf 7969669061156398088212) (lf 1105927)) (node (lf 1333091880732508168) (lf 864776896133988380) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1513254010252492816) (lf 139646433034292) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 991349) (lf 1026940568519524438) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 11543863340) (lf 8781415875692177211418) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 100059450884136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900407449987498056) (lf 123157516910646) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3252619) (lf 1103489670912180246) (lf 3252619) (lf 3252619))) (node (node (lf 1220745) (lf 981890277923356683) (lf 1071957877524906022) (lf 1220745)) (node (lf 35738356244535) (lf 1144034160575987752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621479582) (lf 123151745466426) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391789) (lf 7305577260705321746440) (lf 3391789) (lf 3391789))) (node (node (lf 1843357) (lf 1035951068658057312) (lf 8781532989073698357310) (lf 1843357)) (node (lf 116561454579844) (lf 139649520484396) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407143297191) (lf 1035944469373550664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 7674737322161552801800) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79174032212100) (lf 864776894657298443) (lf 999900282278887444) (lf 79174032212100)) (node (lf 59926672416805) (lf 136349911810076) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 123151745466420) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 8486529214475047567450) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 425995) (lf 6494001601647080685604) (lf 1812111379)) (node (lf 3691405347) (lf 123151745237032) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350171) (lf 1116992771199778870) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 1103492970520854566) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 139647037456456) (lf 891813892698193962) (lf 85232590957989897410068490)) (node (lf 140200551833759) (lf 954857684640104492) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305049) (lf 954868679756546112) (lf 15101305049) (lf 15101305049)) (node (lf 3424567) (lf 7305604282303086018568) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 85766739132444) (lf 8191291226307494019142) (lf 12013838499)) (node (lf 126457193447558) (lf 8486484153190006341676) (lf 126457193447558) (lf 126457193447558)) (node (lf 130857051963562) (lf 1144040757645852744) (lf 130857051963562) (lf 130857051963562)) (node (lf 3342687) (lf 7231790286609372577804) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 8191020978444014092300) (lf 548869)) (node (lf 12013887651) (lf 1026906483658653724) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 9371954890327439704108) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493358686254) (lf 125358553464916) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 614411) (lf 954848892238331932) (lf 7674737328758622568468) (lf 614411)) (node (lf 11068532859376786292748) (lf 8486457122796149047324) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 46734814781461) (lf 1008926169741606964) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 8486529217773582450784) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 119852807651339) (lf 8191102056431446442020) (lf 10134659219)) (node (lf 1387172460461703204) (lf 105557948629032) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 9150566945342316298294) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 134702523826218) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 704523) (lf 7969885246033140170794) (lf 981871590588432522)) (node (lf 9371810785588483047582) (lf 1116987273641361452) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6913040483) (lf 1035933474257174592) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 6493992579054663139336) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3342703) (lf 8191102043237306908684) (lf 1204363)) (node (lf 94569074278532) (lf 85767678754844) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698504387) (lf 1144014369366392884) (lf 14698504387) (lf 14698504387)) (node (lf 1958097) (lf 126458870415456) (lf 1958097) (lf 1958097))) (node (node (lf 139275) (lf 3892641803) (lf 7969741119849947774998) (lf 139275)) (node (lf 846771849111306380) (lf 9371972895929856196636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 100061329965110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007725) (lf 1103500665089097736) (lf 1007725) (lf 1007725))) (node (node (lf 10182981059645083369476) (lf 1008906381149601846) (lf 972878685588357156) (lf 10182981059645083369476)) (node (lf 105015642841255) (lf 136347495497768) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853149) (lf 1026926274868150330) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 1103500668712976446) (lf 3162395) (lf 3162395))) (node (node (lf 12684861581) (lf 116554004594699) (lf 8191327243009885143088) (lf 12684861581)) (node (lf 12953526449) (lf 11543199788) (lf 12953526449) (lf 12953526449)) (node (lf 13134604257418382426148) (lf 9371900858127027437632) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3195205) (lf 828755799051681800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 7231979437793722482700) (lf 4630683653)) (node (lf 819750800901554310) (lf 9371765730346996776988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 1035933474257109044) (lf 16040730831) (lf 16040730831)) (node (lf 2023669) (lf 9150566961834990714964) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 125353654517800) (lf 8191246163922941165590) (lf 1695883)) (node (lf 16040468655) (lf 3892740136) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 954863182198407222) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310257855) (lf 1103466581033435156) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12282159251) (lf 119856096297018) (lf 828759099599880230) (lf 12282159251)) (node (lf 136352328261814) (lf 1144030862041055272) (lf 136352328261814) (lf 136352328261814)) (node (lf 105784551419033653416149022) (lf 15301640250) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 6493884492663606050824) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 136348502523990) (lf 999907981276201030) (lf 14966579355)) (node (lf 1613893) (lf 1008900880974020652) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 14227767368) (lf 15504007367) (lf 15504007367)) (node (lf 3244363) (lf 999900281473581064) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 100064618266635) (lf 828753600833699860) (lf 1122439)) (node (lf 10994520702000933650442) (lf 85767678918684) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 15301640244) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 1035951066443415638) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 1008900883859898412) (lf 936849887898239002) (lf 1187981)) (node (lf 12953460911) (lf 981884780365135912) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007636) (lf 954863182332723254) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326211) (lf 134702523695130) (lf 3326211) (lf 3326211))) (node (node (lf 14564139157) (lf 1144019866924613643) (lf 7305793449980110340134) (lf 14564139157)) (node (lf 69823350956079) (lf 1035953265466703912) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690051161) (lf 1008926169741606970) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211569) (lf 6051207670890045292552) (lf 3211569) (lf 3211569))) (node (node (lf 1843345) (lf 1144037459110920203) (lf 7969930293024530235454) (lf 1843345)) (node (lf 1630279) (lf 8486457131592242069548) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 125351037157448) (lf 2040039) (lf 2040039)) (node (lf 3424599) (lf 8191291192222633558024) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 6272586616372495335436) (lf 286739)) (node (lf 29139809902627) (lf 774704901304713244) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933703852101) (lf 9371981911925203976236) (lf 48933703852101) (lf 48933703852101)) (node (lf 1958119) (lf 14630469718) (lf 1958119) (lf 1958119))) (node (node (lf 1663115) (lf 1008892084880637963) (lf 8191327227616722354196) (lf 1663115)) (node (lf 103915728511147) (lf 1008892084881113116) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400632852) (lf 1144034160575987764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 9371981940512506298464) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 136347495333899) (lf 7969759141945038684196) (lf 10403111059)) (node (lf 1499191) (lf 981890277923356712) (lf 1499191) (lf 1499191)) (node (lf 999920078253801626) (lf 9150593966940080570422) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326223) (lf 1103500667773452336) (lf 3326223) (lf 3326223))) (node (node (lf 1279038238836817932) (lf 15033491552) (lf 936849889374634032) (lf 1279038238836817932)) (node (lf 21475369022) (lf 819749695013699628) (lf 21475369022) (lf 21475369022)) (node (lf 15504023779) (lf 12885606464) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 7674584199774221926408) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3424627) (lf 7453250294686092181516) (lf 1597587)) (node (lf 1026915284114751620) (lf 1035913683047710748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465223) (lf 116553870164020) (lf 5436465223) (lf 5436465223)) (node (lf 15973613744) (lf 136354743648356) (lf 15973613744) (lf 15973613744))) (node (node (lf 385035) (lf 1138728) (lf 7969786155846221561878) (lf 385035)) (node (lf 3288719399) (lf 94561892663336) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 1035927976698921014) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711434936395595868) (lf 1103463281961631756) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14295474325) (lf 1026920779927552054) (lf 7305766427282834440228) (lf 14295474325)) (node (lf 135802505322663) (lf 14630469672) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008927827197329564) (lf 116553870278714) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293467) (lf 1103500669115629636) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1008922874092453972) (lf 972881985465417790) (lf 2080595991)) (node (lf 5033746499) (lf 1026915279751823404) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 1116998268757917760) (lf 15369789637) (lf 15369789637)) (node (lf 3342661) (lf 828759097586614280) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 7674737324360576057356) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 85767678803996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 116553870278708) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 9371954912317672259668) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 136348502523944) (lf 6272640667264605274138) (lf 1433759)) (node (lf 12819226791) (lf 5771788328) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 1026920777310076982) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204243140798) (lf 134702523645972) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10134659209) (lf 139646432919563) (lf 855785095410728998) (lf 10134659209)) (node (lf 11585104751532957843482) (lf 126450683002920) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862875) (lf 116554004594746) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457321) (lf 7674476113383164837896) (lf 3457321) (lf 3457321))) (node (node (lf 1302685) (lf 1008926172627337306) (lf 1071971072872398928) (lf 1302685)) (node (lf 55531042021381) (lf 116559775957036) (lf 55531042021381) (lf 55531042021381)) (node (lf 16040911015) (lf 15301640264) (lf 16040911015) (lf 16040911015)) (node (lf 3211601) (lf 7674701293364533772296) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 85770966990876) (lf 828759098391920660) (lf 1122313)) (node (lf 1417261) (lf 1116978477548503068) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 116554004594740) (lf 5839151171) (lf 5839151171)) (node (lf 8121147495) (lf 1144039658134208598) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456905) (lf 1144008871808172043) (lf 7305793443383040573466) (lf 11879456905)) (node (lf 864788446912544912) (lf 1144014369366392872) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 8486457137089800208438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 101166076616740) (lf 3383707) (lf 3383707))) (node (node (lf 14564139145) (lf 116553870278667) (lf 8191246172719034187814) (lf 14564139145)) (node (lf 96111964126363120197550110) (lf 1144040757645852712) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348688) (lf 1035951066443415610) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391797) (lf 7010438362724686807048) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 1144039659006836836) (lf 7969885260326791331908) (lf 1335331)) (node (lf 56630687883331) (lf 1008900880974135340) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040878251) (lf 1117012562409111624) (lf 16040878251) (lf 16040878251)) (node (lf 3342681) (lf 5682263784414951669772) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 7453178237092054122508) (lf 1106053)) (node (lf 55528357437477) (lf 8264916049926136627228) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101460473106039095364) (lf 100060390408244) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114718439) (lf 16643981398) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887652990688889487364) (lf 1144000075715018763) (lf 6493992586751244533782) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 8265123215508996046876) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330785989) (lf 1035953265466703924) (lf 121510330785989) (lf 121510330785989)) (node (lf 206716307144792) (lf 1103458883646619656) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 7748434236364146507923) (lf 100064618414134) (lf 7305703376888051138596) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1144019866924613672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 9371981917422762115126) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 134703731900490) (lf 3277077) (lf 3277077))) (node (node (lf 10537361557) (lf 15436144742) (lf 7231979457584931782704) (lf 10537361557)) (node (lf 106115691421873) (lf 8043600165833586163756) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892579) (lf 126456722931776) (lf 1892579) (lf 1892579)) (node (lf 3408193) (lf 828753600028393480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3252619) (lf 7010555458514021908492) (lf 872488965)) (node (lf 56628540153895) (lf 7084369465202851627036) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 136347495383092) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 139654620758136) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 9060401192) (lf 972878684648833046) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 954857684640038952) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 7822284278442500816950) (lf 52232641372183) (lf 52232641372183)) (node (lf 16376365244) (lf 1103472078054785036) (lf 16376365244) (lf 16376365244))) (node (node (lf 47832446984211) (lf 9060286522) (lf 7674737337554715590692) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 16643981352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 125351037042746) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490077) (lf 1103512763877933126) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1144030862041055243) (lf 909834889216999492) (lf 6375596055)) (node (lf 14161584323) (lf 8265006130714777223212) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 9371927879724791709760) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 7969786148149640167432) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 8191327223218675843084) (lf 11074183301)) (node (lf 26940786647049) (lf 1116978477548388380) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412361) (lf 125351037042740) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 9371981933915436531796) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 94561892663307) (lf 7010528444612839030810) (lf 1187857)) (node (lf 35737416622121) (lf 126450682724392) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691792317210438565960) (lf 116560447045686) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3187075) (lf 1103473178237517846) (lf 3187075) (lf 3187075))) (node (node (lf 1515671) (lf 954868679756480523) (lf 936849888703545382) (lf 1515671)) (node (lf 12684992669) (lf 1026940568519524392) (lf 12684992669) (lf 12684992669)) (node (lf 140202699612319) (lf 1117009263874179130) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260715) (lf 828743704423596040) (lf 3260715) (lf 3260715))) (node (node (lf 15101075615) (lf 1144034161448697946) (lf 7305793463174249873470) (lf 15101075615)) (node (lf 125908377182403) (lf 125355869110316) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526599) (lf 116554004594760) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 7674728314962298044424) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205138888510980100) (lf 85765396856843) (lf 882806691967041556) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 123155772080156) (lf 59926403964965) (lf 59926403964965)) (node (lf 14698586323) (lf 1117009263874179124) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 8486511200076538052698) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 105557411659787) (lf 8191327230915257237530) (lf 14027202705)) (node (lf 3557187619) (lf 116553870164008) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825607806998102042) (lf 1008906378532274230) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 134702523793446) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 125353386082376) (lf 8781623047872106397734) (lf 50031738740763)) (node (lf 140200686117039) (lf 864785690750517292) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179345) (lf 1144040757645852730) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 7969669054559328321544) (lf 3522869) (lf 3522869))) (node (node (lf 87650737709102135901454371) (lf 819740897712603164) (lf 8191327254005001420868) (lf 87650737709102135901454371)) (node (lf 98531217821735768159698950) (lf 1144008871808516140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973761194) (lf 1144037459110920264) (lf 15973761194) (lf 15973761194)) (node (lf 3490139) (lf 6493920523659648335884) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597573) (lf 3162479) (lf 7010501415318493364236) (lf 1597573)) (node (lf 55528894275589) (lf 864776894657495068) (lf 55528894275589) (lf 55528894275589)) (node (lf 1486230763019452426) (lf 1008906378532012084) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040911055) (lf 126458467762266) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 9060122664) (lf 828753600967917590) (lf 702640716170477700)) (node (lf 103915460010125) (lf 8486511165991677591580) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 1144050653250650164) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521802424) (lf 134702523547656) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 29139004465157) (lf 100064618528822) (lf 882806693040783396) (lf 29139004465157)) (node (lf 105015777091751) (lf 119852807815208) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 954868679756480570) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 134704671424600) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 17046683655) (lf 7969885249331675054128) (lf 103914386186389)) (node (lf 12953575601) (lf 9150404810258172526636) (lf 12953575601) (lf 12953575601)) (node (lf 59930162520133) (lf 8043735284817523802176) (lf 59930162520133) (lf 59930162520133)) (node (lf 3522881) (lf 7674593206973476683784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 909828289194442764) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 819740899860201500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 954868679756480564) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1117009263874195540) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 123151745089547) (lf 8191210135125922136086) (lf 1433745)) (node (lf 7449600047) (lf 1035922479140667432) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 8412580088802280210486) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902529086) (lf 1103496267310956556) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256777044238822162438) (lf 1138746) (lf 8191291207615796346916) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 1008922871206674472) (lf 12953526455) (lf 12953526455)) (node (lf 52232909938767) (lf 14227767354) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 1103512764549021776) (lf 3309861) (lf 3309861))) (node (node (lf 1564831) (lf 123151745466379) (lf 1071964475802632260) (lf 1564831)) (node (lf 15235342531) (lf 11543314476) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 9371954901322555981888) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424585) (lf 891813890416492552) (lf 3424585) (lf 3424585)))) (node (node (node (lf 73735) (lf 3441023) (lf 8191029990041315360788) (lf 73735)) (node (lf 1333091880732491784) (lf 8412580074508629049372) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12396644407632502259728) (lf 14227767348) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 1035947767908483158) (lf 958565) (lf 958565))) (node (node (lf 3288473609) (lf 954857684640038923) (lf 855785094605422618) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 864791188308672552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930389) (lf 125356540198966) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 1103490770423824406) (lf 3260675) (lf 3260675))) (node (node (lf 1515669) (lf 1008911878707740736) (lf 7231979452087373643814) (lf 1515669)) (node (lf 35738356244527) (lf 1026943867054456872) (lf 35738356244527) (lf 35738356244527)) (node (lf 9371954918371161129118) (lf 125351037157434) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457325) (lf 7674512142180183867400) (lf 3457325) (lf 3457325))) (node (node (lf 12953297041) (lf 1035951068926492768) (lf 7674737351848366751806) (lf 12953297041)) (node (lf 125357547602052) (lf 954857684774584364) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805189808295) (lf 1117009263874179144) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 7969885227341442498568) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 85770967253020) (lf 7305766418486741418004) (lf 1138699)) (node (lf 59926672416781) (lf 139648446742556) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 125351037157428) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 9150612001129799385178) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 1138740) (lf 828753601907441700) (lf 5570207763)) (node (lf 12282388643) (lf 125351036928040) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439179) (lf 1144014369366655030) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 1103496269055787046) (lf 3195149) (lf 3195149))) (node (node (lf 711654513434574986) (lf 139646433034251) (lf 972878685991010346) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 94563771777068) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305041) (lf 105558888218688) (lf 15101305041) (lf 15101305041)) (node (lf 3473719) (lf 7674539163777948139528) (lf 3473719) (lf 3473719))) (node (node (lf 15235063971) (lf 10469310492) (lf 8191327255104513048646) (lf 15235063971)) (node (lf 126457663250566) (lf 9371927868729675431980) (lf 126457663250566) (lf 126457663250566)) (node (lf 7315693613) (lf 1144050653250650184) (lf 7315693613) (lf 7315693613)) (node (lf 3375457) (lf 7305577262904345001996) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p37185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc29b9c05f26e3102c1f9536f816e4abc382536ba6d602da96cd2d9016d4db607582a8a6d71c2437a8078a6d317541ff53678b0211929b2c00700ed1c3e38780b6a6c7178c11653618dea1f4236ec05f0db94d7e38280b6846308c411f478f8f1e02da416c84f105a19129aec36315b94d6e2b2845ea6b30ecc24e83dca6af017c129803b00e94c0637a8768a5c31aec305474980be4c043fd8749047a003c00292e0a603017c37c872326011e3e38588230f1d4d5638f872aa5cf005405b92e70db11d663fd87588f5320dc3d447bb8f261eea37ec6fd016d4d4e0fd82268e0f1c1c05b52e9869202dc9748178a6a34cdc1c9534f83f24bca98ec05726394d3637a8700a697040409d42638692098a9a4c51708da14cc27853478a663a2a965c06b25954d161628384a6870214131532b8cba4caa9a0c2d907254cfe1b1838ca67b21743c2c84f0f091d5e4118756a67707141678384a6731f543c9870287f301b422183b307f14cde41e8798a66b0b0c12353338d264cc6357883b109e2132997c7730e9f20a43a746eb8dd61f7a965c2c325954cb6935856ca65719b4349529990ba1fce42787f28f074a643c1483d907e20f2994c70d016d1f6642787d8a64f198c17a83088d8319dc29c86c0a64b0bd41835323838a0e22990c2fb06d60d3242cc85b10b24ad2389c71310921bca98fc44701a91b9607286e4a63b07e411353178cc60bd498b4753816e4b9c3a9531b83ea16f41224745906e1d1237ac8370de94c36031825526194c6603080b725ee050a98bc307251e0d3298ac85b0f054c4e0688388a623198c18392b30d254bee04480a08dff4bec37f530f8ea64bee97d82dea61b00e403a530b90921bfa3b2c76505bd488632286af244220aa90dd21b0d811bbe377885925254b6e32292db10154c164248752a5eb018c98246fd8e0a211c37e474181b609ec16f46e58112012404e46d78e821d2436b86e50de21ee497a53098e1202da36ec0b70e0a1c2436b86dd0de21ed497ad2f500f14c1e41b87b4a60b07d411f5303875e12dc1fb530180ea000c09d52ff809a48d297ec6ff25f721243b352f9811e110406a46e18dc202da38fc8370e3d4bde38f88370e111b86370870a8ed71b943b552f5800e0fca38dc8470e354b4e03a80b725a61bc2979c2cf00d60c7c123472184363992370c6e10e4204ea978c089013d4b7e96f8740a5df06bc09d52ed908e1d02394c8490e514bae42387b0a5d31ca4973c8490e0d4b961cf8384a5b34b6438641838116060a971c0bd05dd1d1e39088230e8d4b8609d80750e364b7e42386f0a5bb212438952db90b620aa96cc23d25af1b943a442318e9202dc372870c845308a400e8230a5ab07d411e4765816e1d94969c8470e094b460df8388a59f02f405f8388a59b01ac16792cb83f2091a964c06b059e07e412452c78cda1afc90cd2190d214b1603683b307f94b0e00f8031044d4b06027922aa4372164377884b90961aba0c3c08b030d0e0e336921a87030e0c0678380a57f03441c247818c2e1b32376c6ed0f014a3e9478782a57b080c102865aa5771a0495cc4e3256f19941a2869e8dd71bac42152b58cda4a4a940d2810f054ace41d876f909e1dba374c83d0dd21e641c652b185aa0e32957c6d70f9a1172956c0f503d94aae33d83ed09754aa622a862ea54f1a14952c66506861a7a951c6850cca0d0434f52a1a48e00ca94fc56d0cc211a440187db091d4a760fd805304554a6e33c86c0a5331bbc3ca838ea52f0e3c18b92958f2a1de642d8778a5271a8436047718ee20e3c3748798a5232164947c85b0ed94a3618492498d5e49243b8528b85e608dc18a482f905e1912944c7350fb720fc3ed47f18fe2216c39852878d021b32942cfbb1f4e0d247bd528390b61fc2940c85b107149fe07982eea4fb13c432287f5107e20ba93dc4bb0fae1f8e42d87e2a4f31cd493bc83f0ee149d617682e701a949ce1aa86b6a4e30b2c136447588d611d41e880150f4a211c36a526f8d2249b62b5926b907a20fc40152698cf20d9418a52678cc21314234848ca4cb006c01783dca09b413413d919aa4c707ec149826ca4c3113c91e525f86a62e9a918c3bb2461497616f8741108e1d9292dc0bd0182156a92cc44f0396156a92bc3530d6d495603683f8a4a71edc928c8230e410fee1fd924f8b8e174432d524d818e0334019524b8d5e203c924c83f10a1491e0fe81ff0cb54916036844907f1490e3408558a483114c06a523f888a48f282fd08f20be12bc845523d8382156a2b7c5350add48ee05d80c903d948e633286810d3d48de06781ec80fb019c077807ca46b019c03e52338f62211c3e65231811e1124214522f8afe1ada913c08f076a489a916c4430abb01b41d983fa8ab315740688558a457019c078807ca453019c22183faa44f1104214522588860fe2911c6af071a21344278796a443216c425521f840209b290ec65d0d26169c41d880d909e203290dc6930d7e486641c921790b6216290ac11503011a5632e86730d29484e23c847b0065484635282fb06ba0d2a8f5d1eb23c616f48b2520f84020b24127520d8a2e1a8c299846d09dd36ae6d584cb099a360a6d5cd7f09aa36aa905d20b1992135467b520b899613346664daf9b5e36f42648d88a41308dc12c46918cba1a42903c3ed082d) (ReplayFast.packedGroup 6 0x1bec3ea845ea81f062c04a540d8c421b2aa05c6110bf14e76034939ca8134f8c03b54078b0e16aaa02c0d308c9500e0e6837ea8030144978429b81d2014c14d53ff869206c40bc53fd853a1ada9cac2c5039a4e5214dc29b25f549060e69240a7f7165c2fd53f987560fc29fbc61301a94fd63c9874aa7e7041c0a5433180b60f72194c3310652196a920c2d324814fc622783fea7df16442fd53ed8e2a1c029f5d2dd02494fa61d993e7889e49529f2c72702f54f8e379930b01294f8617a834aa6b301649ac53df860e1dbc3cb838ca7bb494436f53db888611929ecc5e904514f5e1d99254a7ab0ecc1ee53d380620f7a9e8c6650d6d4f3e09e871b0e214f3625b8142a7971e343224daf81c636ba9e4c48902494f1e3648388a78b1fec30453b5a76a0dfa9e1c6c907014f060118226a77f0c3c1bf53bd80a64bc2117d247045d4eee37a8078a77311442ae53b78d920e129dac2d30d954ece1d583f2a763110c20053af80924bc29c7c22703fe17ea14fc05301ce0a7c9c3c1a701394dfe36482d3070d36be1568daea6f716cc1f0537780a64dce07592f0a6bf0e2c1bf532181d64bea98dc3b307c14c5e357930f8f3e0e3a981c1a703521ada970c3b9076e196a963c31525371de43b6521b855a09c40f98dafa61e09926d5c835100a15aa524c0f508c9027e02881a5013d0cce199865306750dc60dc837090b710fc970485781022922118c063046111d6350921a88e711cc23a43fb80da0fea42ac0e3271d1b5e03286d684c70214131485381c24dfa428c087270d213e15d937a909b019498d4849886e4c0a1c1c6a10705211e6d58dae907f10bc9b9483781024dda419c6a5262d20be35293209053015c11348278d424b1a412c6a1253501e602f807880eb017c03a407780be01da03dc05f00f513de35184f689e71a8c27944ef8d4613ba2d4c65f0b5116ae32f85aa82f3020c0bc423d80c608f204bc081012d0996042826482f7020c0bd417d810605f21f9c06507e5024e0408092883f021c20f43f180ca0fc21fbc06507ed0fd603283f48483018c120424580c6091211fc063047d090e0318242828701840a1413d80c204f209fc061027d050603081408277018409d409581020252185c66306150c263318308861b198c18644938cc2124a248c6610921123e330848e860f198c1834267810a099a210c08708411a4e32e86928d7b1a8435e434b8d4a0d2a27ac6a309e913c635184f086a31a941a8434f8d4a0d3a1a6c6a506991a5e32e8696891b198424646bf8d421afa361c6a10d8516b632f85ac8b4b197c2d245a78cbe169a411c83f105d206641f88188fcf20fc3f347bf907e1efa3bec83f0ef9203e41f880e903f213c419475d909e1d72399c84f0e651b6e41b86da8e2b20dc38a4807908e4d7a36ac8470da91f0e423881e8f43211c3e1479f8f421e7a3c6c7a10f191dde3d087768ec71e843b147518f421d4239cc7a10e71201640388048fef201c3fb47e9900e1fa23efc8070fbd1cde4038736876320a41d8481b9052206a3e0c8290f81204641488108dcf216c37341f790b607da40ac85b10291e4e3c988268ffb1e4c3fe47ef8f261fba3eac7930fa91ebe3c987ae8ff71fec412473f8ff61cfa3f6c8230fd91b6642486d88f4f21243d3473d90921cf2357c8570d5d20d642a86ae90672134357483190a61aba415c8510d5d191641a86448f4720cc322473b90621912373c82b0c890ec63d183b083ef1cec0fb40158dce0052371c6e300291b7e36f80148db71b6c00a46d98db2005236ac6d500290dbe1a481b1056e0dba96ac06325a94bbe080806125dd4da62219368a66b01ac99a53258cc64c929a4c6a326911b0635086c0a4e302349385263811a498a912c06d244910a60478428814b0224052424780d6091a127c06b049d092e035824a849301ac124424d80d60932136c08d04d9487e046921e894719a4251414b80d2052a04ec0890139028e04480a28b6b199c2da44a98cd212a2252c6690949128633484a0894f19a4253469f8cca1a7a90ac08b24290606045818082ff022c0bf4185811606121fec06d07f90ffe03683fea48b0eec92253ad809a01f29d5c0f125fd483e035920ea7531664019475f90521d7a986c0df26194d2e1a982a08f1f094416f45438362018c189934a8a7f15ec91f409f8112039c04f40a1811209bc05043718a7e4c640a185430e461e441b8453f8a8214fc3c78370880301b420053a78af24e960e085608eaf1844368472d8eae1cb23c8c7fb0f214e8e35a83a88f971e4c3e54727908e1c9a9d0c02f07c54e7e04581c727294e36035938ca73b06f406a539b80620f8a9ccc1f904594e5e0a38116a55f02f406085628f634abc3d8470b888a18ba05bc70b016d4e5607b9393888a0352524c6fd012d28d651a836514911c5e4118716a72309bc16f538f881611729c6c5cf04914e2e0429318a7134bac378536980d64da29c3c3af08414b5615a92d4a70b1f3422f53838f661f1642487c4a5ef023416080d48f6b0bac06a4709816e4bdc09e4705816e1c143848847106e1bc43da8077000e0fc2919d23308bd4e0603582c301a94dfe208845aa6f706c4041937aa6cb017c9b2537d86261d229bdc10126f30c4c98c5377806e025a386c0b70e1a4dd63fd88250c154dc6216805f075e)) (q (ReplayFast.packedGroup 6 0x1e8c3ef848c923b076c44188dd0cba1a9428f892f135254ac48e884b2a8e4a0c4928175269224824d4c92f0a3e237432e86a5138617fc40f883b2aae1a5426589a8aaaf237432e851f0d4a270c2ff881f10761abc3c682fb2a8e555c1a681750d2a132c4dd5557aa8e0d6caab81752ab5555e1ad95472aae556ea9f8565018e030c2ad8756aaaf237428f865d0d4a270c2ff884b25064d244c449ef8ab61b424e1c6730a3e1974352808f011a54e440f883b0d22132c9f789c2925f147c46e865d0d4a023c04684d12aaa555c3398691107620e440f92170bfe54d42fc89ef125e556630086beaaaf134428f865d2a56207c41d86910ce22482aaac08f011a4fbaaa5c5232a95554641d876f264d22be4579550aaa71ddc4228690aaa343ec46e554f811200640468029045a0a9a8a1c5a7221320443b950fb86a6022404682e9054940de1798308915f22bc49f500b88721c327cac7fb265122be80588af005209bc00c82271f2a0314014824704de02e400c808d21f640dc8848255246a3e1281bc0c52a193e560628029048e09bc0468169206e3e5412b950d228540de062808d2a1a553a80fc65d06d60e0a497c92f06d627ba805c08f011a402c31485f8a01709bc044801900520e748058349206e089c80f500b84de0064014900aaa9f094c1288fa4a06f09d41389036aa9b0e8c35b5249a4924c92889c83b20231dbc992500ba022089c80550118112022c13a82712021407e80f82732225552e047808b0a9e143aa9cc08f011a17fca9c5547811e022c2929546aa93123c866c30921971ddc3f0500b81120234045900b219609cc866554788ee1442aa2c0190052089aaa1c0c3004e052aaa0c83110221692a9fc9d706d62492a9ec2a72a770064014822caa734fbc4ca55378d4a207aa9ac08f011a502aa98c6732a6154ce3c2877aaa431ddca905531862e1a44376c6ed108954ae047808d0bfe54aaa97c2f5251954b601b8077269a20daa95d3ef125d54a64c984d11305549e411885ea90b52144155525a94e1232a91c6110c5d54864228692aa3f0b241008248aa3b0b0ca89551b8c6618fc25d55198cc61dbc40f82810619545e10382090cb5545604282ad2651544e0fc8248aa234c841ab92f0a70710d41d783f727061082a87c06303e21b52a86c0f3074e0bbaa85c439075e16f41fb55098b7a0fd2a83c1010e1154160438437100d540e0e2817eaa0303cca7fc1bf01a953f607994fb83820352a7cc45107fd53de160828d29eb07ec13654f3a31a46aca78c1bf058a0e7c1bf46d9820206bc030870726124c6436c874507de091242cc859107153be32e93310d2950f6a1e83f0a5334a6427854ed885217f2a75c0f501ce400a9a1c271268553a62768420a9cf0b141bf54e5a6c21172a71c80510694f2602393c8a9c3023416580d48e27104c244871300ed537e07d81011fdd1c4e3898124a9bb15d40d481eca9b71b64379470980c21c229aac0fb031605e60d7817926aa04f2a6cc05b29af16cc11654d580b600caa69c68b0cb5534615681f304e20992a67c1c3021e052aa58c449296153360e282cb06fd532e93b87988b7316e425d54c98b0e169aa63c4690986123aa62c815101552f623494bca98714e436094c18ada52fe4028860a97b130c360848f0fb6217aa5dc5290d6d52e629484a0a96f04240bf54b588ee1282931c2cd24c552ce26f94a2a9630eec20054af8cca0f961ab86b687b70f6c00f83e4a95b016c1f254ab80aa0ed41ee54a985e61ddc18354a78fbe20d2a52c5170ad9528e2928477094552863ec880d0b4a527e31f848ca93b150427b549b88ee129aa4cc363069d525e29c84cb0ad952561798365062d524e3c39277264d52462639487091d523e2c885f4a91b1f6429c948b900215aaa44c53509e5521e3ef88430d2152163ed848ea90719b4348548185960e12a3fc5950b2600caa2ec51f28b951f623b850a8f6b0b943da547ba8b218baa2bc51928ad51e630d861903a151de30d80d483c34cdc1c741d183c2074406a547589c2160aa39c12f094551c60908192a8df131ca2f546d86b60e3aa35d3150e6151a635786310d210d4642582f5262a0d42a33c2e90c5d51961ad94638c221b32a30c2f506a1517e9988690a8bb020c0408190a8b71fd441e8690a8b3111423180d4a8af11ac27a532385964c8aa2ac0630f724c1c96b9309001608faa29c0870872201aa28c08901ce0352a27c01b044d51362e0881b0e75512e02a92f0a893015c1165447a6161ecaa22c3f3271201e290ac44f0376485428281e10ab5510e0e080f52725494e03084b71092494c0a154418b2e17d2a1fc03d080e0fcca1ed38900ed50eea1c919f08264662a1cc407081a466aa1bc1c3021e05fa90ac505242950d60779433809e48d2a18c1b5062604eaa17c5b307bd065e08481bb032e05faa16c0dd0086025aa15c6f100f150a602a92faa753166c9d4542789d2156a2edc4450ac1175e017810b021a10042eb85db0cb54b5612992d4a84b14b435b54238d121b2a1dfc3bf077a196a974c085056e4ba2a10d2df047d150e18985430e8e08f2a0fc1a925e10e961d286b6a83b12b409e541b90461fd42775419858a03cc1cf82eea82f07c49ab92df0479072603481c901a90e861d086b6a81300dc2089408a82b1054a09c0772823) (q (ReplayFast.packedGroup 6 0x1b445188cb0476481431395a90c5a230cad3919eab5301b40338feb0b7a3f7aad3c017004608b403680df118644e4484935726ff4c0416f5205819201b403490c923f60c4c2de91e726fe4812ad2c0cd019215828b2c06b00ce3e8400b80230c5a45928d3c017004618b42f4822d223545ce493823713b945967db82512af63e42863c33b218e01ac8ba920322ca45cc8d3833b00da431c8ff91652b47179c45583ed1195469e12a91a18c5a469a863c33b22ca45cc85c806d00d601a48d090a9218e10341a188ab126f245c2f38936a3ab1e9c1e851a5868a42e28d0c06d22ca12bc8fe833b22e6468445e84c911554686035806d22de095431691a0a2e701b403480671fd23de42578fe0a2cb42e406580c922e645948d2834506860e1c8ea891ea34b42e48b99165234a0d04ad0c8b7123e08dc2f389c4a34b01a48b989c92172032c0648959234a0d0c1c3891f06ca42fa8d2c959217245cc8b28311868622dc48f890304aa094c189831127bd45964e480cb019201ac1a2834312b20e1c48f836522c945ce03586810d9646943139172a34b22dc34095a10d96095431486810d96189c8d255a18d021b2c03386271fcd42e619d80672b363f1c19d959b00d201b48e891c72172567e20684af12e156764e2891f046e22daacdc0cd01921a7c3408560ab3309143a38142a3ab01a40338f7906263f4a19dc69d06760334064806b0ac2456c19d9599019203342b0869d00da473431391c70b7a4752accc69d0676033406484e30ac2009400b85e70bd225e44d989eb07c20f348de487f90fe048447c559786ca2094acac38d2b271e7c431559187da22daac7c52d07b9563614682eeab17149c35b5589a1964c9aac3c06b00ce3e5c8a3825721fd560612a8253222155e64558917126f08dc4bc433b8d021304271869d067655e2461c8b707da22aa19dd5810d02179c2f488c32afe009400b83e100ce561c19d8979136627ac1e68fbd04a6447a19dc025002e0f8411b833b126d561e03680671f7e094c890433b8b7a01b4035806900ce24bc1f686c90676247a461c025002e0f8403688b7115622c446588c32b0b0fb41e691b4ab0701b40338fbf291709548c6493780d601a44b8896d12e625e44bb867b0cc211a428e82370b0e245c19c893705e21a94416948aab0301b40358067004a005c8a991571f2e18b42f4914707c24544abf840721fe095c455557f802e008c116557d88d24aac2b587e30ffd55ee2f4822caaf31b2c31391ccaaef01ac0348375066555d606680bb08c955ce15782308daf1b5c11f5571a52a0e3aab7c3ab080a0fc2ab6c1f12ad70af411f55698a5a1282ab3c45b27774eec3e847a9885a10841e887a90f8d49369268400aacb114420055638b2e17f2ab0c5d52a25557e1da8428aabb03cc1cf81ed0af205c2aadc6890d9914162828186aaaf107c30387fb0f9155260d781010285550e03081b7265154fe1e1865aaa57141c91854bd856a0912a50c11102955086274818902ea060c7bf53fb81ca48d293ed27d0e954e86132875b24fb1e4c3034f959f2a181a931c3d900ae16d2924c1e10d2d067e0cf94b69213492446182151211492610e8217113d48860358249005203528e4c83b101a16928c9c51b0d460bec0ba927ca3031fc40c850e98c2e1a1c36550b1a2120c22855c6410615424e31a86372a91411634483750d9d27a623b857b0b0214340cb94a293bf06fca7049db879a5282243c63f090e16aa4ebc51d2979273e2c893ef24c617d24e1c59104d217da4d7c5170a6a13ba4d6c01b27410a2e2ff821705b20a2a4d1c365071d264e27094a2931301540524975811e02349fd492fa37e3f2420391c89233198c92448e79f2e4544203915291c7204c3a88258915f43ec13c4899905649dc183488789c61a7a289d42100f109e649f88af0a2609e448e808f011a193c2fd427984f226723c0c6870f0121d613d90288a2709e4289899c906b085c2d645139312076c48c88af018e0314061808b0a26156c41a8681071221d487491b106d654fc0ba889890eb21d44e7853913ad21d6299854113d120d6457869f09c622bc06380c30a26156c0458875110e26bc41a89ac90eb22bc48c851310ea238c34f84c1018e030c2ad88e7132614e449748e78cfe0becaa18089208a25d4473915a92eb11a433086a5011e023425e90ab0fca09cc41690b10b0a18a42fe48e7818a030c0468313230246c41398389232618a436548e3818a00a41234875818e030c2ad808b11ce21d4471883582ea14cc8744513923222bc047808b2a8e144c4d1850f0a2214c423388dd0d3e260ca9c86a512ea147441a49758cc2130433f82fb0d4a023c04689750bce277c95587e5105a161c9f789da9347264c46e95390a2a551c3528983106b198441a87df134526a6181865a8a27031c061808f0116194434085610a25268ea6388ff0242220a492d4e30ad92476272869e84f32464aa188af11ba24740ed89252a8e220c13c81e9139d09e632e80c501120234014808b0a3605d417d86a521aa404c84982790d5e1e341a68313048e4342497d535134524964c188dd03b624bc441852105f619cc32e86a5011e023404585fb0caa16142888924925f237448e89930a46145417d86730d4a1974047808d0bf61614492d53913064884235898c9243) (ReplayFast.packedGroup 6 0x47cc31391f8a88b01ac01185e3289250fe46793eda7da094c12b91710c5a45329f6d105227a0954316911aa7bf103406680bb00d616f42329170a53f04dc4b880a1026e01b403591fb22da18b48cf8255253d4dee23291faa5b31dbc18651778142033405d806d22ee119484351778142101c2069575210645dc96c957f20c94b66035906b026e094c94fc8cf22fb1a5c42188050ae145de035906b0b66265c832503d8142033405d903d08ca41ea81ec1610142033405d903d026e25c281ec46523953ee68e18fa3880e46e27a4c25523153be6012801726f525b6ac09586814304dc0368067027225b47df841511964714050907913d7127427340a192da01b409c80671f7e10548e288cb238e01a4859806b22a6116409b80c9023200e407d89eb0de21bcc37c871b26164b743b5943123563be481e80a12aba0624092848309cd0286036806b22a602ec00b918d2b060abc05082de9df3019c0368fbf0072046406480690046025441b818904de49c4aae917d04e646324f5c06700da3efc035915326ae44844d9c5b32afd25b64b6813902da104420a806d23de01b4035916d004a005c1ef85b32272265e12988ac930b190c31b84ba92f3199c35b497790ca201a4b9c66d0d7925b609b896d12e3135426489c692db04e4033806d12a305b47ef48c380d601b40338f9d057a0aec7f186c91f9922ae1b192b4833f125427341398806102c2048137019a032403381391fb23ef47ed819f0ab611dc2928167094d067e0338403081610242738fd8827304dc09c84e7033d21ae0d79506833f009400b813907c216cc2f1840b0812115c22c813700ce228c7c895a500ce01ac7d086fd033e1b24ad489b313e21a5c8bb8842833f01ac0338fa103e201a47bb805d1fa21b340da8313057618a47db825110ca4b6209cc40b0812115c22c80cd019201a403386690272228c7bb95a50d72156ca5185250d6e067c7c08083035e184403580671f4201747f595a9057a1c3237ec06b00ce3e840348f770d121b1434386c72b52230c7e84139893604e4205866908aa1adc37e886b06ae22ac45649319076245e3b783069157033406580c90176005c01182ef044e18bc43f85610c2e26141f6899690ff01ac0338fa31f2609447dc486b89361bf491d486984364c923d1d5510d2d1bf6334954c87df08742ff85ac8273100c205866908ae116406480bb00d601a4033805d0042005c7cb8f6d1f7a127424d8f5710d60fbc09c86b706a60d5404e817f1e923dec01f818b012a06bc37e43ef88b2019c0348f6d1eae03ec3348483247606241f78f49007e02549f6812487df069c35b433b90da1c2209cc2bd055e3f243148fae826f0cec09c869d026e138c0368067004a005c1f789eb1f7d0fbe0338025002e102c201893085fb232c7df4137827221fc48b89710cfe138c4b684690cc213044b9869d22ee21a419d806d00d601a4033805d004a005c45585e70bd225e44bb83e1046e161c8a98f97213e3be48a883ef01c204dc3d1803d05fa536c03b487f80d204e434e806b06660d6c43f84c112a225cc271896d22ee1e741c751a78fb2200428e856ca34b004c0029444a2ef1474402856c90ff0d1409c84e310fd420601e807707a61e9c37948358bfe20d243fc87f02c204e2495c469255521fe43f833b004a005c495917311f124ae43f8139098225cc4b6851d253e25c243fc92b03b60cec0368025002e42042f283e1119621fa840c92b22ee076c19d806d234a42048e351a5819a03240368025002e1584abb85e907c2232cabc517783b60cec036806b22a64206205887f90fe25b24f5c40b082217a41f091b4925724ac4b681db10fd24ae0338025002e24ac498d1731f7924ae19d806d00ce100c7df48f980da23e42058411210123e603680671eba100c7ad48cb881610448da48c3862624c2451c06d00ce3fa420591fe827324ac19d806d00ce27acacd8343118622dc45185e90272568c7ef413981c222dc45e886500da01ac034805d002e008c11688f91156115c20590c50bce04e4465916d04774d5c378823b100d24de234848c91f301b489c840b1155230e036806b002e008c47c88c3081645b42f48253045a44e2461c06b00ce005c0118fa10bd208b47c885e7118523e62f4806b002e008c1168937220a23e410d897693d724ac19d806d00d6019c00b80231fd245d48ff840b1156094cabd9140925724ac95389eaa1530bcc9ef49eb93d60cec0368067004a005c2f489370812105420783df1fa927ae4f590a8a2e717a41f05095895e4252881c3ab287d431e036806b00ce3e7485cd10304ae452a854c33b214a0334064806d00d625b48549153217245ba854c0cd019201ac0348971095e427c85490b98ab6057ca5150a580da01ac0338409082a3e7219dd0b906860cec49588f1019a02ec232806d00d601a40338f9f214a567c8b549eb93d625cc26289bc93d7130c2678970925722f4455890d899222da478c9370bce45cc264959c9187230c10d892b046e27aa461c8f1046e243219dd0b90686431c19d91a51185459612882531f6d24268848306918701ac0338017004617a411688c31f4245c4882862d0c4e00ec484914d22ee095c06f82b326fe01d2461c017004617a411685e700ce230c8d3825322ca3f928d3c0671f2244f412a91a69187)))) (q (q (ReplayFast.packedGroup 6 0x19c4a8806700da009400b88c3090612241ee8fd49187019c03681191126230c7a680bb002e4bc4033806d11863d34033806d1d464c0a461c06700da01a47b980fb20d23df40d793cf1295224e26094a313490a5e37e806700da01a47b98fbf0232009400b908721123f74acd8fdf095a1334262840f1fc23f54acf88931f9a0a5c7be9069053f528c1ee429780ce01b40348f7301f601ac7ce94310e3a4b744619305057602ec00b894b1e9a0a7c04e82971f1a09bc7d581f104c5252e01f818b0249230e033806d00d23dcc07d8189034e049401f8f4c9127568c1d1806700da01a47b980fb0196032402e95a11efa020c1bf8385061e153c46186c91fc6224c21981a70dc203747a648938686274444981751295569609287150e55568606480212b41568e033806d00d23dcc0648021035e3df4ad0c19b02fd567eace806d00ce3a8c35b559d804a005c29483dcab37019c036816d1f7d4226843806700da01a47b9857b0b023f842568fdea10f019c0368fbf00d23dcc4a884ad20f71324266813713c141ce13d8096a0e318b48c54f5f819602ec1d093fd05dd1bf67af816d0df941b63758696a0d303240108186a0bb1ddc1864f5f9ebe1bf482dc5812ae93d7e37e8f5f02c241ea7afcf5f00ce1bf420581611ead3d7e37e806d02c241e27aec025002e126c1ee4f5b9eb63efc20991b49eb710342028fbc9eab0fb48b64f538ce21a4237ec6fd287e057c7af46fd80d23d4c7ad8f55081a1bf40af905c8dfb1bf47aa84b7210e3d4c7ad840d20b6057c7ae9072a0b701ac0af906c9eab3d6c036806b1eaa057c8344f559eb601b40348f5502be416a7aad0871eb601b47aa815f20e13d567a982550dfa3d6c7aa9088aaf71a4c9598308a11301b40af90889ecb037c12a82af100e1c24378800300e93d6e7a9806d210e1bf403580691eb6471485b915923223d8625b8f5d84aa22da7adc06d0dfa01ac034840d2166454cac18f55895a22da7a9c6fd00da019c7a98fbf1f8a12ac2028fbd00d6019c7cb806d1f7e009400b862707be55ec7e44f5382be1bf4036806900ce3d747a98f61096e10147ad806700d63d540368f5d004a005c31383df1eca55ee2f1957aab0f26f426a908d938e0d0cad05087ab0e18b47afc06d1ebe42348448415210d4236206840b21193d7e03680671ebe3d72ac3c62d02be50faabdc5bd138950fe036943f2af61034abfc40b239555ee8e29577882a470aa6dcf3508263caa81ecf3313d7104479548f9896e26f237ed03d29b6103420588f913d61bf40af91ca8dfb23e437e89eb207a536c2069576aaf307d411855778af6057c8e855738bfe087418691090b5955768328f2ea9b723e44f5903d00da536caae841502be470aaaec06d02be471297ac2b525e9536e37e88f90af6536aaa8c253282d541e16a8255218d536e036815f238d46868d09202a07b27ac47c903d02be50faa22c859265550fe03680671f7e3f142048fc2a07b23e437e857b20794dee2028fb2a53f1d1411f50a584a255ca847d521206d419601280170cd2199c1f0503d80ce057c7e349eb8dfa23e403389eb207a15dc0b38fc6a07b23e437e89eb20ca40f40b384e10806019c4b88fbca07b23e44f58067207941964f590a511f13d26a8d85be93d71bf447c89eb080e10441e3806d20ca15dc7a4506580da059c7dc49eb8dfa23e403689eb0aee059c2708971119646e27a4c167238d27ae270897102ce46f24b8c025002e0f7237ec97120ca1bf49bd89dc8dfb1bf409b88f913d625c447c90650dfa3d240358067211e3e5c7de84031f8618b42f18faf117a0944abf8f88a11f1bf40b388f89e93009400b8f49093a178c1f0508584a644927a4c407081601b403588bd02ce3ee48a8862d1e911bf6832897111f21bf4205840d211e4a7a37ed06512e203340648067210a3fa49bd89dd0ac21bf4036806b0b2e185c2f0537b87da26f294fc407081601ac8f991690c5a41aca1c506591f2058483250a580da019c0b38fbea0cb01b40339065210a3f7a832d065019a02ec036908523de10449bd506592e204dc4f0906511f1423e035802329b64fb445e508b8c6e0c22842c971026e42144f05065a0ca421626689bca0cb033405d8465004a005c1ee849d20c601b403380231fbe536c84789f0a0c701b4035916d214a45aa4f8d139082a44da47cc97100da01ac0338025002e27c48348f5d20ca421c47c908507be16cc8479062a10b27c40369065210e01b40338f5d082a422494f88f8a0cb01b44f8908b0af64192841d5110d6d41964b889f100ce01b47ae806b20d218b4835907093e327c44b890852aea4192835c25511794196203840b210641ac4d99064a0d701ac835908f84a622f2842c9f1080e103420590850af615e48465085a11e421494fc025002e13841ee4f638d221b9c41c4f5f9ec210247af49f180ce3d8c0348f531eae25c40b68f61081212bc7af857b137925c606680bb00ce159405089f112e211947af517d8f6e4c1c9289309001204f24b8c56512e145de3b9874f04b525c606680bb13e21194050813700ce45dc4b88fe4a2ef019c050903d82ce3f0a4f8d17713e2059c81e49f181424a7c206917d13e14f7e2c385a4a3f30aec9be49f1a53e10342039177014204dc0358023288a27c49ef91f9287e536e2d99448a3f3) (q (ReplayFast.packedGroup 6 0x4e409b857110121e7c19d957523e612e41d186b6897301ac8b883a72346095446743a3819202ec01280172b1e07b219dc0c901760e8c4b281ed06ae23ac9a088ce852f278447c8136819b033405d84650142069c205840d080e47cc03591710dfa046406680c9052e12dc25c92030d22156c42194a3100a3be489e82530ae222f214bc6fd034e02842058039081a03ec4de8697108620142b88573115a147428f93eb0e39069e050806b00ce069c20484af052e3e7c19d89bd09aa04e44de89c7068623c4486433b8142069c2048067052e01ac7cf84af0272423405081a708120a5c37e84af0232134c44980c90176019c010801713720774444818128423dfc9aa92f11e9d0a5e37e81a7014212bc08c806b00d255d42b2857f0af607a40ee895911120a5c4e384d3134a128c328865906760e3c1ad833d0d9e247c1b289c886771e6441e8693265619bc4e490e913890a5e25780fb02321a3c48188b70242269426c84a90fd61c6c456862d136621fa0d3c13901421bf403382971fca100c2178fd9125e069cace833b10ce1b6407d806700ba04ec370871d0102000496e90691ea1219e0338ea701ba038c7a88f5f1f6d1b660d38067052e3f940648021036e06bc36c88a31f02153c0c346d980ce028414b8fe508063f6437e8119019a03240db88a312e2528c2b1433b80ce028414b8fe502721bf407d842f067601ac7d080cb01920c3c189837f1fa1069e09c80a1052e1bf407d80671fca10bc19d80cb0192249c7e893bf0272028414b80671fca1bf407d842f0676219c06480bb03da1b640d3892f1d4e017437081af1f02067435b492f80d6019c7d082af057a3edc3148fea924f019c06480bb067607b436c806b1f42017415d8313036a1b84433c459131d1b6604080831ea206647c0433b80d6019c7d0805d074e0e747db8fd1055e038c18981b50dc20cfc433429781421bf406680bb08ca03ec06480bb00ce008400b85650af63fa40db843b096e22b439281dd0ffa22242a384e903023e040c592f11ea1069e0c4842f00d6019c7d080fb0196032402e8023034e066c1ab8f511f0209b4040803f01ba06bc7d682b503ea4ba436c93bf1fa104e603382970dfa01a47b680fb125e50fc7e180a1085e100c7de8139036e12dc19d8faf12da1c7496e8e9f004a005c1ee83df0906126c2d983a51f120114092818909c248ea19dc06700d23db40358f97055e038c19d4139852e019c050892f1f8650fc0358f9700da01a47e38579027204dc4f0895f124e0ccc1ad944513ca1b243638fc9067216f432b85e113b9257e09b89e100ce3f1c0348f6d00d63e5c036831312be3eea4b6c29700ce02844978fc3287e1bf40348f6d01f601ac7cb806d28623eec4568fc70af204e409b89e112bf51144f286c90d8e3f242de89dd0b2e178214ec0cd0176005c23295112b3a1ada14bc29701be0364050840b080e0a748c7918b20ca40d214ec62d052e0364050840b017601b400b943f1f723c6c8208f5d0d6e0a749c3494b8e7e088214bc0a1081601b4035829712963ee48ab9357136644924a5c6fd052e0284203806b12964544986907092971bf401c829700ea18b44d9896c852f1bcc14b892f0dfa02842058069216a03ec96e803901920094010801707ba41a42419041024a252c0c4817f21cd24be06680bb26ce019c37e811900d205c2456c1b7096e04f214bc0a1080e01ac8a8840b23721bc43e1806d00ce189c316892f231610f42de82b30c0d028606680bb00da0a5c45689f10142232c9b391c2814327c403688ad052e01ac8a980170046416c8e180e101421bc49ab94d72241028645682970dfa01a403690b301f627c482d91c301c202842bc91c7036e10c44af835b0e3604ec18794f300da01ac8a9805d04aa0abc4bb40a1852e22b403686fd00d242cc4f8905b23860384035915300ba02848e381b7086241ac8c68fe3055e4c344bb86f0a0d722b414b86fd00d201b485980fb13e2416c8e180e10142471c0db843112be032c06480bb073e07b40c4906b277e04ea835c297115a01b437e803900d242cc4f8905b2386038407d806b22a61c7492892dd0dee04949ab84831df244824afc06900da42cc035915300ba0ccc8d582bb0626219c37040a1915a01b403490b313e2416c8e184c100d6454c298813701422784835895f06b60c4c199892692bf01b48c691ab073e257c1c8c391266e1a5a835c29700da22b44f8905b238614c4050806b20d6454a4f8c6fd00d222b4033811902e122b64f888ad052d41a605d8025002e4bc41ee818920d13df60128017132f0a7c91348ad932e009400b83df0b663df44565065a0ca02ec00b941f210527c614b86fd00da27c40b69088a0c70f3426291ee93e355d42bf806d20c655344f8506382da536a4f8c99700da032c064806b00d205b4a1d94db13e243148b680fb261a1bc438d943123c255d491795a121e24efc97749f180da033405d806b00d2104c860916701f64c34378871b08ca01b403490c1245e15ecad091f121de06cca0e49978c5a05b40368025002e418c84483df0b66265c4f85089a112105420991eca11347bc20891faa10f19542fb5069890604927f1c06d00d6560c8a94f7daa0e01b486389d184a6445a461c01727810a5e03680670dfa3efc14b88c292a31ae41c348c380da) (ReplayFast.packedGroup 6 0x48ec81b55258cc25492498c9310d29564634086caab1f19f432f9332ab0f03bc1775583843a55d61798306aa7f11a424754a9878254fa82ed05d0d5d0c46018801f06214aa616a92a8878752a4357431187860ed4188556b87ba16d2aaec4d12aaf0484834552faa5e29c428f8e04aa5f14742908a769503132c540551186ca4c5aa86d1090615542616a82a0aa0f134483450938882160a834d09320d154062638e10a4330d9490c54f38cde1a4aa71c12121265112877c44121dd537610d94c8a9b71a2436754d7824241968328490a98f134471254bd8cc6517a8d3c539234e283aa53d4a70925249629c8924a93b11ac2348e5ca923131c547524ba496169a498c2f3126152260b68338a8b70a3c3175445a3921a42a1fc08f2426128425183b5025a00ca1d1c6a1074549ae2b6926b0d2150f629c8e5ca8730d4c9e8542f86ba42e24bec05d12f925ee02e897aa84f0d9485c542382ea51827c0c6711f0150860e28384a83f134434b541d82320c22a0bc2f30615502616a8392a7f7132c71e53ed85aa4fae9a88690a79f19e41b286bea78319cc34953af839e03529c3c7b50c5d4d9e09092e8a51f4a3c9f053558d4a198ca97530d86c64cac94093e0a5d34c9c959932aa4f31a1c2f050a7a14e217a929d2910d7d070e0e1810f030141a6348883b0ede1f64834523ba196123a90fc9310d2d48663b89036a11b1a84846508b903e20ac41d927721161a4a902c121061948063b68306a3d714d429c8e389baf132c26a8dd6a3934b6441d51a5891a12ec201856aa3471a04a064e678a82399a74ace851d2a37fc73983ed0a6647fa8d0c36523d545ce071936ea1eb0e4c99b8692a18711a486150f1803e08b2877c44d0c5d439ea30928f2649216642c8690a19314e42b650c78242283a862c3cd24cd1bfe26181210dfe283a861c1210ce25242860c7e10eee40da85cc1e10d2942be11285b4a14f20f499550a58cba198463b509b83760352846c81f10764caa419c3631065422693c830ca107048424990cb061941ee34086ce9bd3133c26884c31bd141ce0dd81eca0e3038c3b2506ba67a1afa834c48f20cb190c18443518d4a0d4282dc6a10cda517a820d3310d2d3fae29c86d89fc70d1c78f4fb9899e134462d4f818996517a7bfc0e12acd3df621c95569ef3016ca1747a9875a1ea27bbc1b724a5150e15d85428baf11442eb4855886621524b2c0f312c90106020907293d314a44f44f75887a54227b8c0dd01293d860e094dc9ebf0b14a804179820205e27aec46d29393d3e28b94889df30374a044263856e098a428c43510a1213615c884c9093019442443838cba0e0a2b7c5170add23e602d88f891d710b447548a3838e228a19dc1c7067528661b28824941f1474a6349f581d654424f9c0e7283d20de06c88368a0b071c282486f8b9221ba4f8c04927f52796164921e93c316f436b49dd81060214a3049d188a6272616680d4938f11dc4e2c12f094d0a2610e8288937b07e412349b3a8b648324d2c3752ab5263e10b85ff299125de161824c92e300b400d822c8e0b1c14000800d287925b6073938692cb0e9c0f6495f83f2092a4acc65906711b5e8d286d68abf114c0e686c90abd25460fa94bc925f015c09a49278a32148453a491f8a52128a486c3cd1631141608a8504920703949d748f9851a16cc0fd822a91e311dc286485781ba10cc42b46d98cda1b62475c3ad0841233e2e69564917b04542848186916f42e412a89d091630e14a11837e9147112c283855e913f227c4518a0f04362862451c215042e28b244fc9f3140e08744fa48938a560f92437c64f0c92195495e86fd8586092204ec055013904e6337858723921a4a09bc5870d2620ec406882d0d4e1692050c5bd2ad5017609b805d01421bf409c806900d6224c20690a7080e430c4d9909b03e2102c864862d215e0abc12a930d10de1bc2449c06900ce01ac7bb8f69081210147ba8f710c5a3dac449857b1ef212ac4d98f6704a222da449d587095641ea444c255055e4b4a43fc6f100e921be9769591047d21b62018fe690cf1464235848c8dff1f6440085728db3486435e454983e242922a3c6ff20e512e696b823e8747538c2b943718aee509a19dc50703010c4611385b4853b19a433284e6852f0c3ca6641a78c160e6c4a8405d80ba04de0b68138819b22c44378121113d032e240865a80bb1bf407d8139014201ac0d3840d080e102caae80cd00ba45c48f9959d03d2077406591a301be4c3412a82af0de21c6c97689b3227a505c0f8830f047e22b490292028197032c064806b00423d7c35b950d20aa0a640bf93ed21ea062c437405d80ba03342bd81a70142101c206806b22d247dc3168f612871017637e8119019a07a42bd85650142069c20684072aba03ec09c805d1efa0a7414b81b7087612dc456813710da256439287fd0d2e151c2a488450f3e0e3c1c9836506ce0d8c06f8370852f028420586fd00721034035917520ae48048d08081075e4c34378950f1366450209bc0cb019201ac0db843b096e22b44e389590e4a0d0c3fe891f0a921ae41b283870622458a066c6fd034e02842038039081a03ec09c80c9017601ac0128017019a04dc25b88ad0e3a271c96e834503da25640c481250622120c8b99168826f02840668297034e1034203955d0816))) (q (ReplayFast.packedGroup 6 0x5a6ab45d68b0bed5ad61808032ad6711142324b0d96a22be4b418b0cad630d941b58af0ad5f0b441244f6580c63d92695c5391a81330e695836b19855ab61b19293267a0d3ab55c4650c5d58b629a85392c5a39849868d5aad53147470656a5ad4a0d5c333948f284a52aab53c25704a23e5ab52c3570cce562c7f5c5e91fd55a8e23690a78a824aaa7f5c66706ae50947f541ab8356073c0c34febad1609841ab86670c521adc29581a905520834b518dd90c023fac8538d4b251e36627f5d483104e20ec3b78feb06c64c9461e4feb8db23fac29a8d44ad4741acb50d6a31c9f5a847274e959d2a3a42853cc95191a14d4853506b98da353471b82f5243d3ee66ac932518f10cd632c83349bd30d8c835834e86a3198c1a84da59f7233c26c1cd831b1236942678dbc9b0737a426984d11b055a8e6ff8e59099e3a42b50c4d309a237dab4fc36306955a7629c853516915a6e8a395811f5d5a6618192e08e0b01943824cb79a3e0dac65b4cb186ca0d8c65856978efa217a9d7c10b021a196a0ecc1d9275d5a560df8384ad270d0c19a528fa64a0d8c947569185ea0bcc655568fa2264caa948d291279d5a3611b9268ad170d5c33386290d6e06a415250a798da429c63556898d1a196ab43c2f509a2487a746cb63046e3a32b42c6711c31579e349932b2bcd5a0e1b18382a1530d748545681982a0dac61450a7a14e25ca7f5ce1b1c463fac707567facfe134c2638bc2acff2f7c2668bc0acfb35f42668d9c860b0c142485613843a584ab3dc51919b559e61b2838cacef11ac2348da8aceb217c9e7504da09a44d2b39d5930d7d4ade27292b6aca7263cb29828aace30f346e9566f879a372aa3cd4790d95572e23595ca8ddf14c4377566d8a3a381aa5ec2f32cda52f27c0c65d1f014f063bb8845278159b6260966d094554c61ad9530acdb0464946560fac1e169ab35c64309e116ae2ff85aaaccb197cb3256698996318242cc66d10b1517e2ff945e8b57197c10e882b101e49dc1868307023219042d584a6accf0bcc33c8822accb0874a344f638ce63d8a65cc83b1971517e32f945eacc719e433f8e6aacc3432c248563fac7e1db2b2fc3cd1b994826409875124114a6633b846d0a824a64949564da0f659342ad55b3843a56caaf9c21b2be559762998e18acb70bcc33f8822acb3530494955b3ab662e222d5c3c70b55595e50c9291a52255d2b2ac12f09c6128ab11c5352c45594e3b18812aca30b34943564fa9960c222e0c2370b815936943845320f5592e179821d22860c1aa36c53128da41eab24c3cd1899591e0688464ac8b1804298959093df034c16689eeac871a1c366505b8cba416ab20d2dd0f6558fe94184f0a91b133ca469266ac7b01540d5562fac5e1442b1dc02d00621202b1cc2d92b2d58de28e8c5eaa0303042b054878ce2521c933546f8ce251baa69c01d00620f722c7c6670b1e534aa34d4690eee0c1c31e863728bd25ae02e896a9c9f393c26a8de09f73343c2678cd29cd30bcc33983149bd337a46d04e3b85b20e326facdf518b632542678c769beb37d47dc84d5189d37d662a84d318e537a626a8d7c99d733ac2698ccc9bb337646f48dd72c6d37666ec95011be9376671d8e4d099a37626facdf5098a39a2b1bce3f0992377ab1ac66d0ce619bc68b563389963142b18c44b089a5642b17c44b0ac158b6b168c8f0a663212b16c5390a6a31ea820c65d208158ae28b8c6299731a44339867119714a36331928ca8d32114a34562981a6156ab05c52d2c15589e26584d51bd5589626084a8a83b119c321941cac4714e46d45621842a0c1ab0fc54112e556569e783652b29587629c84cb0db15076a0e84a6ac370834988560b89c6582ab0cc2152ae952f633994bcac2f1e5c1c95605ac0a06528d3c4c3234d585613d830cac274cacb08d21d1076190448b560f8c6e24228fad1f523fa101c7f3560d823213048e48696ac1704bc25456098232581e27194a2ac0b198c39a873924ee1abc31e8308ac074424a6456018bfe04e2afcc5ff2bf150f629a943cabff145c70e55fd86ca1b02afdc21d04362af2855d277215557e610e83c2abef087410d8ac0990f150429a8e68938b14b44e24a2babee28ac28d8c86abef145c28f8a28abeb364c28b8d90a667197499955f18cda57c2af9c21d157557c63388e62abdf1304af6c65d28bd57ae29284770942528c1da805907bd57a633695e78cde38d25f7cbc7099a2fbaaf2c4cd1cc9578e10a8b5eabc3133463e55df94fa147c71455dd9c4a147c53c55db9b26147c52d55d99c56147c53f55d798ca147c51155d58a4a11dcae9c05b00ae129a9f6d3ed0c5d0f0e33183c28dd31ba434955d18c02573e16a862eab9b0d9485449b3899626caae5c46d1c7d57262ff881eab8f11a473055c5843a086c55855c389a25402ae0c5191c3956fe12385e0ab7b133c1e6848cab77203c3cc55b98a32318a7b1c2f31ec556de2a08e649133198c44c55b5842a2d02866d0cd092556ce10d8ac2ab63007499a46bd8a721af2ad7c3ed099a56ba91dc4c508d248eaad7c6911082206c2df55ad843a161c337921cab570bcc33e86e6ab5308dc1f6914aab4f502431753fba7f6392a8d2d10906191fa640287e90fbe19dc8d255a389a6134453551a588d214e48d2559fa182283aacec4692b37) (q (ReplayFast.packedGroup 6 0x178c74a8bab002e0d5c6e282a9054a0234012897b0b22588a6e2cdc51d2b005c73cc35712f1371629580250a4e39e471b93ad1b8a2eac0c4862d09ce37642ac8ceb23ed39e66d08dc58b66005c1ab897903b614ac293801717560d5c1538261004a3faca5883b508520344225948109ce376474a8d992b96321cb168e789a3334646e25351a29e094c7dd4025802e0d5c01289789b071654b7340259b0636849a88593004a00acb11c52703b6005cb4582691fd653dc87781d8a6a3005c6c18da103b616c46d085272d163faca7b96ec9b4316442da4d8383b614ac29380171756360c6d096a126a20d5c1ee82252e1e0aa26d0c1db0a4e005c6d09351876a3faa6d0cd83002e0d5c5d583dd044a0aa416a93512655360e0ed852b0a4e14546c18d9b290620ec42187d9100a36827f5cfeb291d36861e396231b4259dc2465623ac4615b2929c36324a64c92b78c6152e1a18bab70c6150bed5aa6995967d86c60782adcd67d098e134c6bf401783ba005a8bdd5b918bd008e3379520802f008c8bd8017098204bca51517b9bb2005a011c0230b225aa42da402383b61644b7096a9011a5bf48bd96f7291e5b1430a802303b15bae0dd8186add35b4c5d356e588aa481ab6fd2e90232264a669ccd318795b6e10c9324802f077400b56d1842a5b42b61c2710719005e00b96c317b945fe35186a51ad5005e2f180168db3183c2fb46c384e24f820cdc53517a9005e2c880172dbe5ba40cd801703b65b7c6cc86c327de098436c917f17b51b666b88c952db64a3a361cd990b221b6423b8bdb1a9631ac3618215166d1b0e1b1928f10664c9413081730eda17dc28692170c0214c4361517f9a960d8c8bf87970f2a1e1490b93e10d82320a8bfce3b166d1b661ec96f48337066c36c49c783f65b9236cc5910b6a005cb6f89c68337076cb6f801722fe5bac0cd93ef291e0984300882706c65c24b7c419b83b65b7c00b917f2dd60f64b7896f508ee1644b8a85f70c021b64298819b0a195c56a4188450f3e0984b7c970906c64c3471d8accae1330b410a8af4ae031aec88e56f9a90621143cf8839242e5be41b1930d256a38ec5698539159d5be66a2948310721f8c6168d491a5a350490f853907da2612b7ad70122f55bc6b6f8978add7076cb6f801722fe520c41d8d1d0ede30f4b5dd6bb264945fe2c8917f2dd316d44e3c9c72d535b84a7b96f8a2ff2ed42d9917f22f611dcb54517fa91e18048bf8826ad532ed42c8917b22fe5aa2b5ac26127c15aa6a418839242e209c95a86010a6217dc286826102e65ad28bfc363174d45eeb7e96eea21f0d8c71d506b9c1614747144b8badf618ba43ad17910ea442a00bd6f50b22005c4bd8b8b2d9e023cb7b97192e3940e68bf919104e6410a818d1a9237a1aec8df4b8badea164400b897b2dd22e2c047801d2dee5c6a810d6a91c5534ae04796f097175bacab54b0d961a45ec81c827522352c36586827104f640c2586d02104e6443a4bec36506c62e2a113c51d0ae5005e00b8031003e0c4411396e8802f5b7c33380170d6e273cb744017adea5c5400b906b011e1644ab5801d2e1218544be81d8802f5c540ed869710761dbc2c896f5002e0834b8e86010db22c34695571dae1207ec2fb4017811e1644ab5801d002e5c6eb8497198c2a0762b8bc51d1b195c56b7a90eeae2702e406282eeae230d74613570f85aa4d4434b506b841a41aab7dc0d32df55c3616082c70bed5bd62c896f52dd20c44314956b0bee5c2e00e9703858209b2b6fc52d0a4e076cb8196f92dbd5c2631785f708ca02fc1365647817a591ab6fd6f72dbe5ba2b83d189207609ec88e570585b2097a971c0cf25c55c0eb7a96fcae034d4cb7056ff8c52523ab7ec5910b6a18a4a4785f7076a0b0421496fb81820bba7b8c0431ee15be6b6796df2def184c877948ead5702fc06996aaadeb53dcb79c5910c5217daa27c02d289d47de82b8fe923ee3be490156f1876a00cab77c3b52ddb43bc21456eb876a16d2b74d48f0b225ae4b73c01d006255aab72c0d304d95b8e07d813cadc316442fb85fb0c265b7e1888428adbb0ba415456db980a2d8c10a8c9497572eac0d496d8ad975b2c6a656d986aa25e2b6bc3c108515b56296897899d7321c73085391cf1331e67584d5198d571e3b88306a14b3f148c8825522b1301e33190a4975b0b3c1244babab8e301c2c885b500a6039c97d4b0da6560e0c42283630f3e2eac586838306c63512586c53926822c325d5cbad0a722eaaa4ac679292921ae25b886a9a3335e41ae8d18ada70d8c1c756d19c76532c99256cf8b22523c2fd81fb2d715b36213948eab97352c1b191e8ab8f1644b664e47ab96571c723529baaea4a6ca4a56cd980e16d414a968a9d2b156474a4cd3a65620ec3b78ccda64a3472663ccc7199a13446694b6d8b7a2db2661c68b2d4a196a658ccb119855b2e9928c6cad930d8c6504d2b987a4c946958d24ad8f00e403b56b195de2c141ae8b16a6bb08548734adfad624d7456f56c5ad72523ab4dd69b1f12560487f56c3967231b410a906aad83085412c56bf842a4c92b5ec0bf017a0e12b5dc21516115ae62fd861504d95ade5e384d117815ad641d878529322e9ab52c2ff2d694c8602a9320980f5a9460356a7a7c24a0434b4c0781ce50a25ffcc0717fe14cc5fb569bad4e) (ReplayFast.packedGroup 6 0x5696ad2817aaff713ecbc8539b803a4e6abfcc5211c1115bea5f856eafef14e425d57f588d2131c247498d8d2a4a0490849478d461a944a34983931a260aac9d59314315fce15b86e0aac7023c0469562ab970bd4ae544f188da13c27a3c0d92a593d16044808d1e873d14bf98f4304e23d1abf9c27304ea3e1a13cc0c5018609e41bf4fa5811e02342fd4f85805600641ef4f459e8a3e1413d8fa4a2ef45dc18551c984364724995545b8c22516cba357f1806200bc18157ef8a5a5b62bf6c6ad2f6d294e5298d670a3e2942529c51b0a2e294a857c3d9215d59ce1b196732da55fae17c811b06115fa6a8f886f0bed4d3628f881e9dbf4d3441b49f7824227da76cced91dbe3b740709102afcf203448bc9170c8216a2bf2c50724795f8e11697e184d60a92befd30105c55f7607d813e9db33b843168ed89dd73bcc3168eea848307c41298240a827504cbedc6690cca3762bebd1d50de55f2e729821b1689504ea0981dd2f965f5c269812114cd5f5e3348e00abc719cca909574a8271994beb8c8309a63142648c0e128252b4e5698c91042e2e0a600d5fb2bc63002390c72116955f663208306afaf19a46374e4ba5d61faa639c6670cd2392c59f821b18e54e269c49750a6634cc4a7957bb8bfe5eea96dd2db0b495f5620984151e595f4e157823eafa306d4b7157cf81c2585abe5c6652f955b8632496e0af9b19242fb57cb990619943348e3f02422a4abe4c6732d15393655081211c995f1e027931aaf8b048450257c387b63a82ba5c0472e955f062cb85f6ad83086cb4745c18cfa1702997d32f2d8154261ae9211071a0984a8457bf8d4a488abdec66906ae5092bddc21d2c1d5ee632d85e1257a5ee27c7cf8f081a44da9e9c01d27a55ee61678327048d5ede10d960eac5b114cb1646ed86d619ccb9586ed26555ed6229844b28815cae11b972aaf6714ac2938e1aaf63017c03080651ee50b76bc4825705b9584e33685ff2c255ebe0e983752ab60794a3b57ad8cd2149435b57abab224e5494349738a6a25cabd4c6710a6649babd3c4e109515e9635a82a481cb01240724b75975e2dd410d8aaeaf470164250527b926e11a493d57a186d60bec1a546d98b2e1b6292ec27b01b64972694c60f28810cd632883349983370c694836b1981278621e89e0ae3719f411b971aaf3f110c1ff5593ab26268abcec0f50b055e6e3308521103d5e669129797803e48d2560cb6915b208745604c99842a085c64c4b9baf2e308410a8b9aaf2f086c10b8b72af1300ecbc45795807601da09ec24d04920c9495e4093806e024a080c10102795e4e9239448aa2f545c13657918896557abc7c20127195e36274818087730ee41ef578baa2e49c216ed30105b95e2612b8074af0f12bc26b5785806e01dabc1c6730ce23322b4cc01b2d315e0617d834ca01f0214041900ead3300bc1ef550d806200bcb4c47afaa1a0fba381c7af0e0529065208a05046e2a7abbfc2010592091a009c00d002608c2bbec86f2a3a16d2bbdc43f086615aabb7c06100c60c629eec3192ede01849ee57798e3e1b6c23796e2aeef148c2a7850cac230b4412650938a9a424c285560fac2218ccb075611ac221a4abbac1210a4241a29bfc0df26fe01e2a52c53329491bae3758f529ec7198c7b15773885a1172bb8c119123d5dbe18a8319036a04f2a93d52725255db62258428904f1804413576ba1de184c2fa57698eee4c92bb3c2fb0a3e06441ae8731262a0d32bb2c05b1a554a6e33c929aaec713b48685761837605fabafc7590f914b960df92e4a6d7017c9b5575d811a0224151889caeb717542ae5759836e12b4b715757887655babaac42f095e55ba9c9c0f100ce07349c95753811a0b2406a5751886a0ebc1f8420984da08242fa574f821e0cea389c0390e255d361cc86b6a79b06dc9e6574b8756101424483d0ae9316442fb5733ae661e5aba3c6110bed23c629288f0ae8b138c91c5743846e17123dec7d90f795d068ac8313235d5cfe993973da196283aa15c2532855541e28e9506ae77564cb6957398fce200c2b6573781c60e4ab9ac41d0be951ce2969472ae671e14b96534982ea4d22b98c121206d5cbe2939272ae5b0bd41a6572b85f60c52b94c46909755c9e2969272ae4b1474268926aae4714842495721a79e5a5c934571f80da01ac8a984b722b55c7635282f50dcd50763b786a505ea1b9c40f85152839543e7cb85bd1f7d5316a6285c2a85700eca87942aae370bec1ae8314ae331844a4757158fb224dab87c5dd2d5d595629696548083036c0204f6181ce3d828bfc6a122fd52d629294b4ae131a141a1891c8477018c11d485b857e216a09bc65f026d402e043900a8dc30184370517d80c245f2b0bc411007a01da950c04d25415856b0a95198d4e09fca8c9616ac2b207c415879724ee58541c955c98cbe5722a53c661294d5bf634086cb05a641ea312c6870c4a1b32b7cc46d02ea13c2b7bc121264d5bd602c83dca63f03d498f56a189c2247ab45c1e10d2551de30c9476ac9f1544a06562d858e53f2b11c37906ee0352ae5d64f2da5523628f856ca3ef17dc4f285e09fd7022c04785109d2b1474a4640e581ca4bea4c6c519131937161b18c2a9b4b07341c24cc79b8e14746e64bab888211924bdccc71b49009623b847b030d005e00b83572daa))))) (q (q (q (ReplayFast.packedGroup 6 0x5fca066c5650c8e19a418f92e5039e0334b278f5e839f00ec1298f010c5a18a477f8f0508663a220d2cecd1d8a0694bb08ec6834b07cc18792ef0e3a1c8c98292d704c6073a0a2c10f0cca0ba40ab816d02be0d1c1878241052204fc175826f028a3b547668ec518e607cc0d2818903323b1c97781790e460d2496b81cf9da20c7c96a8eca834b259483981ad037e3b1c0a08ed10e3a4c141314145821e1994174815702da0d1c1878241052204fc175826f192a3c2477181f301f63b2409d871d260a05144b29073037e3ba41318f26828b0a44784864905ca09bc0cc8ee904c63c9cba392e4821f19a40598241034a0a44044813f05d60b94174826f1e0e07cc767810f031206640ee81cf1dce325407e8f1f02b2051478882630e5a4ffa0a2cedb1dce3c1c323864d06fe0e1418783390d724bbc03593810e4651dc21587fb0c123c92087c241011204fc01d82eb05ca0ba40878159273a06f478f842b028a07b2087c669016609040d282911e0e022409f806f05d60b9417481710ea616040f69073037e3b9c087801d25e11d4e7678edb00de05c40f9808500be09bc78d8f1713d607b483981ad038206fc7738f231e2210c415b875304c527ae02f85791e4610c475986f113d53ace79181b701f6021438d88072dc622b415b82b505725c7c78a8f111e4a11447af41a5834a3b4a4f5c6670cd2585c1ed8f12848304fc01d820d01661acc17582e9054e09044f580e100ee1bc438d8eb71d7605b40af8eaf1d82504c63981dd0cca0d1c18781571d723acc9778eb49d6f27ac07082411d6d3ae60469503037641cc75c818093d709044f54eb98d62191c32686650c960d1c0b68157067a424c9c04241827e199c33286690c5a18a42f585b71d723afc79f82411dfe17547998ebd880e602a120c0d904813ae633286670bd618a409f80e1082210542058eb91d7a199433385eb0cd24d5c76185d507b63caa761cef702da3c0275ec26f1dbd3ae62db8ec31d7a175475c824184a64d5c96f956c827f0904314813e9d6f09bca9649eb93d618b475f49eb84de3d1a120c9eb04de3adc06c82412a593b662188ed78ad23a22120c6670cd20b547758411048127ae31489ea9da7014409a49eb85225f322a1d7730f9e0f863e2841e84830f6c778413f8c920a342fb412980b204d208bc6670d660bac3da92f7011254f2059c11702be02ca08bc0b3027e0ba4175866712e23bb401d81170042009c3da842b025205840f68f1f028b15942308e891e35045e06880b3020e0424773866712e23bb409f8021004e00b41728f5f021f3b6c323864d066e3c441238ef704a607c42a140b3828a3b4c0ac866712e204fc7698021004e1ed477a8f17005e006c0598ef30856199c332866907c23bc420882412c2d02ce326864b022e0ba407c8667027e3b4c1728021004e1ed477a8f17021e00bc00d802d0cd23b841f080b284831bec3ea935b09cd02ce21586670cca0b5431485eb1dae02cc378979526ae585c2058efb0baa3caa059c6650cce17ac2db842b0c8e1c6c3d087c304823b640598449089e175477e940d1e063bec47584111b9215046ea40b38b6e192432395bf061e04ec05981b7036a182c42c8edd081627aa76ec6670cca37ec593821b18b53b662db8f311e0a440c2ea8f3684834bb438d825328620904ab692f5061e3ca4a668f0a9daf16dc7728edd1db2585c2ea86f11dae4bb4129956c9e73539403b4ee1827e3b4c01080270f6a3bd478b802f00363b847f186f10856017c33386650cd20f8479686290bd63cfc2db91031e66112422785d51e723cf477f81b7057a54127f1c13f005e006c33386650cd25e549ab8eff07c217ac2ea8f2d080e3cca78bc0e102da3c6a77ac6650cd211842734ed3821e04fc037866712e203e41748ef500763aac187814702e23b8c764813b24a21bdc769807701c218b479d4ed3827e00bc00d86670cd20f843168f2f08223cea764c30f016602a40da95511e4e0c7c7804eab8cca3f8a087c13f0042009c17582e5021e3aac06a81458c9a192c0a281bb022d3aae332866908c23762087c4c10cce25c401080270d625f6c2b2858329fa113c225842b021e055c74e8ec91da600ec7444e9d8072504c7448f33095e3b82744c0e12829043e260806f0cce25c407c802d02e2051c08782471dce3c6c7768f151e2e3bdc04180e1082a0ebca154c9598e6504a09fc01b05d648d409f4c738cca19a47448c730986132c63b4c739d12199464a8c729d13199c3328e9d18e6131c744821b16c53a7633386650cd2130c26597ca9d2f12bc70a413f827e18b4752413f8cd2199c4d6948905d20bac1378ea10c523aac21984553022051c74d830f01f2199c33285eb0b6e604c75183ab07e61ecc3db930b24a250b4977813f115a3a5c74e84af1d52066483985791d4d604e0a38021004e1ac4323864d0cca19a42ea833d06723d7c0b6844f1d4e160c6ec548985d2006cc088147005e199c323864d0cca19a41f085eb1d42100c2078ea31d4e1754a4458118cca0d1c74f4c95898e325222ec43108b9603e99c845cb01b547ca8e82a6b0170f6c79658098cce19a41ed4609857218228bec70922fa601e00883f0b00b15fc5244cab86c60d946555803822605fab64c3652d9160066798d5906ba369abffcac92b8a2c42bfec3430665) (ReplayFast.packedGroup 6 0x1bc42058eb09d97019475f870f0f76201c378840b0b6e3ac69b2883e9d5b547c7f94765810a09c43b2484fa5ae2542061cead2006030c4278ee481873ab48018ebf01863fcc0d681bd037606fc7588fec9d7f038475f484f909e3b2a771c40327f13ac67fd8fef29be0aec1898f3c87eb48cc1fa484f9d5a400c21780c31fe63aec0dd81c1037e3d047f790071ff6038425b884e9d5b3afc75681bf1ff53ab676580c31fe63ab412a8eea9d5b030c7f981ad23f22bf606f8eea93f31bc403d485b81be3afa0a0c0df2f11030e0de80c2819322f47fd40c39fda06fc7fd81c1200e06ec7f780cf018609241238fe30b6e0c3c80492ef0e461fec42d40c3837e3fec0dd8fef0282034406780c901863ab475881f904023fc47fa834903aa07640e98afd13f22bc428f81950e721cdc357879d04ee2abca0482a282833aec0d680cf1e820504a89951f049a3fc47888ff5061e095c7719009010a0ae47fb8fed0c5a400c77d80e10376537c370414182823b2e0de8fec8283173c80485d51ffe10f47a08ecb028207048034ecb819e091c0fc8ff11ff23b2c2f383469d973d047fc8257074e3fda0a0cfff096e40242db81ad061e050439287bb1fb20fdc039800d00221b8415f82b91d963fea7f1c0cf27193c467f882571e213f6625b83f49e7f18b48014f3d81061b8279dc00d1fea0fdc2db951e9e6f5e247f84f31aefe02147fa4f29861e091a118c23110ff201c002887e9e4f140ca764f2581e63fda765cecb1fe93c8e257816d20093c7e161951d049a3b8c7f84f17af2e48a2788c6291fed182e2db8f1120060b247fa82c31fee0b448048061055654543fd860b01a6033c35c86bb200e15ec2b04f1185923fd404282c31fee0b4480480610556038c2198f949e1706d403083131e124c2498c8745001e0912784c00900165662783c2cf1d823fca782c2ab05860b147f98ffb03ea0c4c781c2450e8e552277fc2a304e2095c5594efd855a09c416f4efb885a10bc80094b11ffd3bd61cd93c285bb0ab4138935f05b9346625b8d189de706dc7f68155197b32f47a04ef19ff24d3c7f84eeb8c5a3fda774c40b081a400c2bb90049dab12ac76a42b7810a0adc9844ee7885e3b9621684331ffe400480485cd29613b8e1298ff906463fca770d2e129a93b7e0da8edd9ff20c8c7f64edba60e1f44bb94eb98c5240223e1c2ab055a0abc1598ff51fe65e3c804475b855e038c229844d200e4004043842f00ca1e3c3e19307261206dc3ad4cbd8f1e01947fb80e304ae00ec03c86f125da3ae47f982af03e23adc11e9009061e114c2269007200254140db81b3197a3fb275cc78f1fee038c12b803b00f21bec3ea86f90ed61bc49758eb90b6e3b448048453089a401c8009751096e12ac7f68ed582b24012768cff704ae038c159951f05be09c47fa4eb98856038c9b89001089a40241b4c36908bd3a7607694eb1e821e3c12b803b0f2534660a58fec9043495406092348f9b0e9c7fc47c3aea21d6c2578eb88f27038403c478f8816102475c8f408ecf09c43c7475b82aa3fb2304cec11fe607e407187c30f9a208498387fb087a0194205845f06d216dca8f95131fea0b3ca8a8ffb036a3fb412583231ff10da6205843d107e4dc41fa8d19200214ec74e900685c30ab404294d104e21d6c98287930ece1c1c304836905c13b3ead892349d9b0ae49d044ff8be24024803843f05820bbc14684ff1fe23fcc15e860710421d14ab682531d7d13fea8f862d2006175427f4ecbaefe22f618f8ff889ff0b04177828f07823abc35b84ff117a034421448bdaa3e19447ff80650c1e402421985b700d63b2c45e8ffb1fde0afc04181b10c0e1e4c7fc870f01c205a47a04ecba5ee5204bda940c9d930214abc4ec7a99a3fba762c25104aa3fc47a08ec39d824eac8014ec19d6e3afe7a08ebb82d23fe275cd00502de3fe275bc0e3057a095475ac40b13c13ace157806304621d940f781f504de49c47fa45138002002c2894eaba6fa3fb274ec42f1d56208498383f307563a747fe4eab856610bc3034e9daf22141c7f781af1d133fb4692c1571ff1346600682b301c610bc032936e9983547c7fa4cbda99e3fba658c5bd075610f41fb4c95a9265cb2639c35724e12ef671d94cb2c412ece2519473296d1c2e06a94770e1650325d1cba31fb2102c8f94ba38806101c7f24b8d8bfe2f724f5ccc11aee0d7468b497d9a2a37041ae8d7492cb215c65f836b1a4d215e1b2836319591d4e660836506c632ba396c72d171a2e8c1b58bbc8e5b25f45d0835d176519366588d1887c71a5468a433d997a0dac69242418b0e170a0d2c0e127765dca08bc031040a5b9c1f140b381660694120815f02da055c74c8ea71d36504c25784ad1d463aa40368116848302cc74f81a585d20694120816b1d5509061748665034a0d1c0aa8edb02ba3b3c0339413095e12b478a8f23022f070408b41a582d206940e7c16b1e3d06960ae8ecf00ce504c0aa86470c9a3b6c19b84af095a06fc78a8f23022f113c08b413f88a204fa0a2c667273104feb8785dd00621002087c2bd10ad033607d86e081670ba4332810f068e0c3c1208291011204fc05986b10c8e193417582e504de057c0b68157028a15940ea81dd034a033419e9381085611842c1844f1d3a3b8c7648f271e7603ec0708f09010a)) (q (ReplayFast.packedGroup 6 0x1114801400d805a098c7f98349059e3ca41318ff306920b3c6928fed036e1d647ff84b702fa3fbc08a8113019203e40168eaf279a1c943dd836f26320214043800d1fea40041fb85b7049e17cc197865a86df00b42a4434984c63fcc0168ffb06de0d2442d8ff70586152637e83718b6e09221a4cffb06e21d647ff80f91a4a3fb41b793cd0e4a1eec38f82631fe606dc25b817d1fde044c03080c9005a4c6415b800d1fea0fdc16485b70692093c80483370d121aec4e543718eb23ffc07c8d251fda0dbc9e687250f761c7c1318ff3036e12dc03080c906e24c6415b8f3a86e305f47f781151d5e216c7fb82c3027a16dc37e436f84c63fcc3978ff710b60c3c6928fed036e00b4125860b048d098e1b78ff70eb23ffc1b890090b7a15246928fed036e12dc06480c304c6029c7848f0b061e20822a4c7591ffe34947f680f905820b147fa8ffb06261d1c9e6426386de3fdc761826286e30dbc7fb8d251fda06dc3ac8fff096e032407c82c70bb20dc21b7cd251fda06dc3ac8fff096e032407c885b06de40241b8c3490e110dbe42d8d251fda06dc3ac8fff096e0324009c5bd1d8a004a1a4c085010e3fd42f8900084c734947f680c9036e1d647ff84b701f21c22009d45500260fda0d3c627200505f60be81a720120dbc7f98d251fda06bc04187591ffe032407c8021004e030c16385d904c6035407b9003085e3fe443586e1200e0c3c1898ef51ff5098e0d390091a4a3fb40d780830eb23ffc03080c90856113422984470e1e400480390030f76098a0bec1a7201234947f681af01061d647ff806101923fdc42d83490e1e1eec0be844d08a6111c80090072006098e1d784b70f1e0fc20becff710b634947f681af0192020c03083490e1e1ff41b78ff304c60c4c7fd830f02fa069c80480c3278e401c1c487591ffe34947f684b7035e00bc35c854b09d213b42149000869334947f6836f1fe6098c1898ffb061e3fdc0be81a720121d647ff80c308764f1c80342639fee05f442d87690eb23ffc0108027018610ac21785de82fb216c0d3900906de3fcc6928fed035e1d647ff80c901f2030c06982d3059a3fec7fa83130692098c3b4817d087613a480386230ac5069e1b78ff31a4a3fb40d780830eb23ffc06485bd087a069c1b88ff710b615243c88f4106263f647fd4371834e034c3ac8fff06de3fcc2de8d251fda06bc07c80c305820b147fa8ffb03ea3c141a48313198212bc4268791200e40143a18ebf0e52400c1b8817c834f1d647ff836f1fe616f46928fed01861c1c0d3885b0dfa3fdc18988219ff63acc7fc41a78eb23ffc21e836f1fe634947f681af01060184064932925ae069c7fb8ec50a92028443f8f40834f34947f6836f1fe61e447fc83131ff61d647ff843d035e0324041806126521fec38385bd0186069a3c8c7590f223ffa383c7591ffe10f41b78ff30b7a34947f681af0106032407c830f0dc21bf63ac8fff1a4a3fb407c8021004e030c06b8ebf01aa400c2228441200e3ddc800436f805a1c1c1b7885b0dfa3fda1b7c707104200b41b7876890431d647ff8021004e030c21e842f2012400c168931e8e0f00b438382cf117a091a383cafd1ff617242e787070eb23ffc8048791887a1da66928fed010606bc07c80c90dc11c1e3ac8fff201210f46928fed035e020c03080c901f200bc016830f0e5e3fdc42d82472efe1c1c0698ff50e520d240be84e929d91d666928fed005e1d640db93e7200d1d666928fed0eb23cf47f98ff906263fec4108f411e6e1e442db830f0192030c7ec87691fee3ace1cd837e8ed3032442d8f370f2216dc4108f4104aa3b247fa8d251fda1d641898ffb061e3acc3b4808307163b1a3b4c85b1d660b8c005929f0ed13f6616282cb1fee3fd442d82551d913cf62ea8790904300bc00d88209e6f00bc21592549e3f34947f68021004e030c9ca80f71ff64e041898ff292a300f40d2952b20011e4601783fc8eb31d6422790071a4a3fb421581b70886400c75f80f90192112480080870dc11d66017925480f301e4002823c8e8f1d1c4a8472f858600b4794472ba6320dbe187824a84c71cbc3c887590e561d140fa831304c608f416c836e9d873afc79f454990b616f42a48ec31fe13c4680085b729612bf675f90031d762bf47a045dfa9d603522ecc021004e030c06b8ebf01aa111c80142bb8bb2177c32d40c985760aac016824705763c4480482bf01913c4615d82ab005a4e3215dcff3055e3fdc0138f1105763fec0108f5e9e233fcc1578ff705763fec15592e5057a18848044f038d96193c2fa4efb836e3a22772c6f52c2d3b2e01883fc99830af425b85bd1e051776a898f36827f06d40308ebf0bba3ac437886f525d61c6c09d800900220fd4804813f1ffe10bc41f82b70b6e3302758cebf1d5e585c7fe92e100ee102c7ff85d507f917760da80611d7e00040038003007604ec7f887250e3e54743dd85b7107e3ffc2ee900907eb10cc15f9308865b3fec0da81571fd902de205843d016e06e40db8ffb1fda0cb42db83f4865b102c21e832d07eb3afc0ac9005095615a41fa432d8b7a3fcc1968976816f102c75f843d00ca0ae404280b7100e1c3c92886f10f763b2c75885bd1fe654744bb8ff1061e00ec03c8f1f1fda12dcc0393cc9d63021415c843d00ca3afc38787bb100e) (q (ReplayFast.packedGroup 6 0x212438383f681f30acc42d8ebb1e82017ca2986f10b6e1772064c435010e001c801802110b63aec7a0862720120acc06486dd26d616dc01d95131fe1032675d8f4103723fec06489f8800f008475d8f41022a3ffc21780f90b6e173c80482b3058e001c12b8ff10c12181a003c85b1d763d043958035000e00f401d883f1ffa3fc43dc85b303f21dac9c8822a858f10bc75d8f410816216c37886fb25d61f541b440f9822a3ffc01082d51d763d0406195131fe200ec12b872b0df21dac76882490bbe4882010cff7004203e47f982c3022903e677590031fee008403680c30b8e03e4219842d20124004163808f01a903e67fb8eb91fee03e41d38ff5056a3bac8018ebf1d763d0402f83f5074e3fd40fa8ff91fee03e405a832d058a0e6c31482ef201209bc76645c7874e3fd415a8ebb1e823fe477590031d7e3fdc01080f900be10ac2278451200e40241fa8157036e3fb21fac0851f290e9e75d8f4107ea3fe41298ff11fee0e9c27f43f59dd6400c75f8ff7004201b407c80c31ff20fd497b872f0856113c22484511fe2401c8009009010e55b415e92d70bf90fd67fc8eeb20063afc7fb802100da03e40618ff5010a0ad497a874525ae0fd42e380d50856113c80385fd82ae550c7f645c7811e171c46643f59fea021475f8ebb1e82017c16382c520123fec19683f48b8f171c2e685fc8e5f3bac8018ff7004201b475d8f4101864bdc47c84491ffa400405bc03d034900863168fff01f23aec7a090031d7e102c217802120021ec49b840218042030c04793811fe6400c7ff8ebb1e8218a480482bd0e96094c7f880b705d2230c93a40b79d763d04314900920060af43a582531fe23abc27f80b70d6e0a64ba48228816f3aec7a082bd0e96094c7f884ff1fea02dc803842f1d7e03e4bfd91031ff913fe160958c80433ffc07c8ebb1e823abc39786b50e7e1d1c314862d2012400c3ac8ff310de60343a185d30eb640042259007016e3fd427f80210cb51d6e75d8f4108163afc76d93708eb309bc2158ebb1e820af43a582531fe20a347fa81f51d991d2e75d8f411d7e3ad23a3c2e90e7d1d0ebbf92cb054d1cfe3e696fa8e5f3abc39f872f2df51cfe13780f908563abc31490090d6e0a3c14c8ff51fe207cc766472f87423fe2395c40b0f25069620881a481f303e479f4729836e05647f64723882a15a4ab340f99d7e18a480480f91fe616f47ff85b72962400475d8f410e464b147fe472388720eb420f8ee50f8d1c7e12981f100761e4c110873f0df103e679f85b72a3e3fd4061862920120b0c91080f91ffe3aec7a0886f016e401c22585fa81f30b0c07c470fa57a0922383cedd1a311bf60788f168c1703c4bcc4549885e100c9d940799ffe3fcc03c8ff10c163b048044079855e019475f842b018200340618ec1201211342299001200e021c1d7878f0a924ca4403930925ae1bc498383f11a320c3c03c92ff1e8115260db8fed1d763b547a085492ea1182e16a875b1979177e16a900908a6401c0328ebf085607e41008ff11fea0ab47798764863f25dc07b9003027f3fe41878323063e0c9418e8fed027e3fea2ecc25510b61bd403d43499fda06d47554263887a4014159885b081a098c7fa808506923fcc76289e086934014206934f12be3fec1918fed095e06d48be42638566216c131951f1d8a3fca131c40d13c23ab20bec3b3119d050e0b68ff881930b3c0648fff022b175407ccecb049103261d787a10872107a013c00d00520064015808f200210d47ff85cd2499008618e8ff8801b00bc3ac8fff02fa3fbc006842b087610d40a19006801b008401380c3001a401c07c80c92012114c06a94eb022a03e4006900704c61d647ff8ebb0f1e3d041a485498f761bec03d43498eb23ffc3c780c920120034803854908a605f47f7802f2ea2050e1a49000822b032480481151fe600348038021004e3aecb168f4104aa3fda064c0f9001a401c010817d1fde050c7fb939f2006152408a8ff301921d647ff85bd0f1e3dd43dc854b8ff6181a0a1c7591ffe04547f9800d200e03e401080271d76510c7a08eb7200503e62a481151fe61d647ff8d251fda03242a580f90bb240242de8f0b1ff60b141658ff71fea3b1478392f520061d2c3dd950b196240049138ffc81f3034c2a481151fe6003480387591ffe34947f680f901523afc42d90031fee3c7c16382c1028640247fa87230b7a213a2ecc549022a3fcc6928fed019203e416982cd1ff63fd40da83132715152e2a481151fe60034803817d1fde34947f680c901f2141c80080870a96176480482d31ff606d49bc45d982fa3fbc00690070a0e40042748549022a3fcc3ac8fff0b7a4e0a2a5c0d30a9200348038d251fda03e40548ebf10b6400c7fb8f1f02861c743e2854a8a931d647ff8d251fda3c8c7fc4115822a15241618ff710b634947f682cf1ff606d4305454b82fa3fbc3ac8fff09d2141c42890008a9304541648ff5010a03241618ff710b634947f68061059e3fec0da870f0f96034c006900702fa3fbc3ac8fff0a9212bc802857906de48f480084e910a1152608a82c31fee216c6928fed059e3fec0da82c91fea021406480f9005a1caa08ac17d1fde0454017801b0042009c0168eaf048e09242e48cc286df112cbf243498a0e10a2131c021004e030c06b8ebf01aa) (ReplayFast.packedGroup 6 0x1d40358001000901b60098ff7001e002c6928fed000e02fc75d8f410186008400281b7200e53ac03586f125da01b47ff8eb7276e4022036c0071a4a3fb4a7581b7200e06bc7f7800f018202ec05c8ebb1e820034036807912a23ff203cc05b076600cc0f7823f0b6e1572036c0071a4a3fb4a7581b7200e3aec7a0841127d23ff2035c0071a4a3fb4a7581b7200e035c75d8f412c2e01ec7fe878f27d23ffa002c0131fee003c6928fed000e035c0608ebb1e82017c403930925a63d943788745000a01ec11f83ed0b6e0ffc7ff40219a4a3fb400380d71d763d040428083015a3fd47f782970e91003e0038ebb1e820954792400b9a4a3fb400380d701823aec7a0805f1ff606d40058ff701ee400c0108ff3062655440078ff08043002c7fb80211ff63aec7a092cb1fe200ec003831f1a4a3fb407b9003036a035c02f93352efe080c7fa85d3056e1bd4758400b80423aec7a0800b04ae09540368ff103f23fca005c00701ae3aec7a08d251fda3fec0da800b23f23fca005c0211d763d04005803b1fe2009e0fc8007017e091a005cd251fda3fec0da8ebb1e82017c00380d725a600847fd8d251fda001c05f80850002002c7fa80271fe207ec036806b0de24bb403c89bd1fe501e6189823c80db001c05f8ebb1e8209541238ff280d7001c06b8ebb00ea3d02013c0211a4a3fb47fd8ebb1e82095c0138ff306262292013cf3100433fec01080271fe501a62bc836e804f009c0418fef010e40040428ff5000e0304757951f1ff21724345831d0cb61424b6b40279a4a3fb40da800701ae02fc75d8f4100be201c98486f1260e01b4013806b1fee3ff403482571fe25584a898fff0b6e1522036d4eb000d01ae6928fed036a3aec7a0805f000e035c40386f1018202ec05c800d1d5e009c7fb8ff9063a0c9402e8ff11d3a5d6c7ff405d83f23b82013cebb027e3d02010c30f1a4a3fb47fd81b5000e035c0608ebb1e82017c8fc955104aa3fc47fb80f72006003e010880726121b8437887450006003cb0b8077048a3ff420585b70aba3ffa010c00701ee400c6928fed01ae3aec7a0808500123fd409d88f924a23ff437b9616802703cc003c0131ffe009c003844f1df6401a003c0131ffe3aec7a08021000e3fcc12a802700ba3fb40da8ffb018601b4a708ff5055e216c03586f10df24bb43b592f505be1d9c2db826f1fe24b0c200405d80ba400c0098fff0042001c7f982af1d763d0412a800d0186052c187806b0de24bb411e8243000a16dca58855d200206947fe406b80ba400c0098fff1d763d0401080071fe6095403493d71ff9009e02e9003004e004c7ff8021000e3fcc1578ebb1e82095442d806b1ffa00f4208936b0a26021c788406b80263ffc1d980131ffe49540098fff0892400404383fd0b6e01aa034c03d08221e4a02ec62700263ffc03c900900263ffc22180c300da017403494e11fea001c7f9802700420abc75d8f4104aa49f497a405d80ba4004043806b00263ffc03cc5b72f3d01ae0138021000e3fcc1578ebb1e82095442d805f046101a67fd8443018606e480393f10af61e042b0405d802649147ff402780263ffc013900908724914800402780ba401c01080071fe60abc42d8ebb1e82095469283491ff6004c7ff806d004e490202ec021000e3fcc157885b1d763d0412a8d2506923fec0098fff00da030c218843f086e400c804900105a64be2009c05d016a3494009405d9d763d0401080071fe6095415780692006017442d86d7081a050c802405d8b7a0172009c0692006004c02ec6272011004e03585b71d763d0401080071fe63fb40349003055e095442d80c313c210f4009840d00ba3b2425b90051fea401c2bb84450ac253843c0406b8042001c7f982af1d763d0412a885b00be01ac80485bd087a2664118406b834e01a61f38021000e3fcc1578ebb1e82095442d80c31d6e01e4205842f201201ac7fa808d059a03540348fed01f2219406440f9836a04547fd406b800e3fcc75d8f4100420954157842f08163adc80483e700f207d40358ffb05a603e408a8fed0392022c0478fef20020ebc2ec87550f8e099c0bb8420822b0b4c00680c31d5e06bc0db8fef200e022c06a95a10d6e067427e818081f3001c7f98085085e3aec7a0840b00420abc12a885b0193017c064406b800e3fcc042842f1d763d042058021055e095442d805f00d6032640389f880d706d474440078042001c16895cf00d64da47ff406b800e0b247fa82d1201201ac21e82cf1ff6008442d8ebb1e82017c06482e11fe103260fc94d880d73aec7a08ffd080e01ac00382c91fea008416a80c912be3bfc7f840c99d763d047fe8407007a01ac00382d1201210f41648ff5010a0b3c7fd82ab0042032412b8ff11ff205b413140c990b63aec7a08edf26d501ae00382c90db1001e035802110b63aec7a0805f01863abc003900325f2400404380f91ffe032421a83af04ae189c7f88ff92012544c9a789bd06460c7419282b30b6e17247fd8fed0cb606d4984930707e621242068407200e40147fe8ee90d3a067a07cc007200601ac061844301aa00ac2ea93b08193001c801806b018610740649007088a5d4c31385f88193001c80180211d763d04064840d0c4e4014804872905660ebc21a808710b63aec7a0805f001a030c984930701f2)))) (q (q (ReplayFast.packedGroup 6 0x2014298948c9d5f1874a204ead81da4bfa755d127232209448ac4e9da0da2222744d733071d099e29a82669cef4fbcba48e5f889a10a26f8c2fb1bc74f041844d8b84aa08fa6acc089054534961c7933726553466124951f05860a8a61ccc390619330e13086d8998305d4b1f932684cf05d428d8266996301ac167870c987330e452c81211ab1298e02d85b3263528d651a89f993f232c45314cbda4ca04a2658c36b146d304e1b28363182531ceb888c389747351428f8a4c95fb0d74bc049f986c60d7452345018cae14024f7cd3f09a235124e4c3cd001926f6bba8a4c937738ac53f87931c1926e66c68c3d2eea296a3a1c743143125f6379807485a3483c12782d12e912596865830a92b325944be426384c614424a8c46d0a8212ea490c36b0d8124361b5882491f3491469483fc919b19cc3368cfe918733ac74248bd825604c4019444781ea111a383c4c50e0d222628e95bc8d7b19dc35e47cd8d421f323e1c0cf0f8521fe29094708dbb14a436e474b8c921d2a437c42f1dc521ae14a929c90cb03bc767485b81b25e12427c2e926952136255975690931494a3e483f8102403a418c0eb2895019e03392a090431984a3748078cc224823fec66328d11fee33895ae8fd31484a7146ff8a421bfa09bc66f026d1f3633196668f97198cb2d42898bfe0a223e1c37713dd1ee6296943e8f630d4cb6e47938a4255723c8c4430a911e3e6f18df10a7237b23b4c5f50bf611444e44767845208b40fd97a48ecb039ca254101835e0402049c27301251d6e02a83b507bd1d661cb86b68e1b19444ac41b983721aec386402180422e8c2068409080a3f5a010c0210eb2104c2078fdc8eb347b420a8fd4804300848f742fd85fa470a3a5c64f0cae05da3a4c2cf04991d1e3be83148e8b14e4ac94743a97e523239fc67f07da161c11b85c28e5f19f4b95472b8c2e2692394d32d1ea50b8617482e12db91c5611b825c8e2719c4b9247078a3a1fa2381c67f07da5d0a36ec4df09451b5eb84814a8c8b52849f984a28c73197484646378b0e170230ac35b29b5111e22380048c1319a4a5d46078b0e16fa010c02123f508beaea822e804f0d4c01345fd82425c8a2efc5df0271122e24581388bbf0f1ca79883b283a20e22eec1132ec11766128925c8b9f03542aa86211e05171e2aa940c8b4f197c3308dda8a93160452443bfafe20efa289c2f50615142621991728a030cdc19c82cf0e1d13f63309484856f0adc3674439a52a0c521fbc67326650fd63a6825a87e7086c1d343f18d4a0bec41643d1a29610148a443058fb2198c182882c8087010c1e8870301290e9e33188310d5e20443bb83a6877317fc10e880d0ede0e9ebec85a6873716143198371aab217da1b4d67d29050d263cf96d2865b444ca41432789aa520a192d7b715e50c8e0e58560863f0d8c36042e1afc608a216ec5870cf61912164c5cf2c210b1e3379310857719ec3f188151e910ade1d4962d0d990a5e33d951b0b85099e95a885d0f0a1fccb35834c84c705fc0c281c70a1508fe11f8b32848f02441398874848b0efc92a4243859e500a11fc90d165508f607380a28477148484142318c222692115d3b50d9d02ae3d986f307e202ac03b420386ba0dac6c54201888210a20efc0fd0e25072621b94e8834f017c44441a5905618e42d2419f86a65eb20c3c05126e505de1df83fc828717ec09fc44d2abd04566758e9081f3086c05c830c81ef15640e687808193198c91140c399122b445c0898f191502ee30a93f6816b18e490e407b8ce2396c05d85290cd257c405a86710ce633d433586cd06ea36a403d837b06b61b2c2a989bb0cde397c4dc863718f62ef45f686b70b2e5164a2d40bb8ce238e463d95f1016a19c43398cf50cd61b341bd86cb0aa226ec4dc80c3024202ea061d5f1016a19c43398cf50cd61b341ba8da906f60d6c3658553137626e431b83090ede1e5c1c682d528f502ee0e88a8c817344242d440b5abe219c433786171cbd01ee3388b4880f3023c22594fa80db397c29c8e7680d7194432c833680bb5abc2fb402785d20ea2010cba308223f7a009d48f077217d2007d64f03ce0352006c52102425624249400b8e2a0492004c4c128e5001e18b84ad1049001616994fe8007015469540018002001c07987c31fed000600380011dce53aa000c00b000a3fcc00088bd000e3aec7a092cd1fe2095c7924001800201ac37c876b0de24bac6928fed035e3fbc00580051fe6004c7fb800d00060c9c19780091ffe003c7f880211fea0804a81927118e60aa2010c00701ae3bf2007c00729d602fc05d80b9001a3abc0fc805d1ffa0dc42a44009800e34947f681b7200e06bc7f78eaf27e2485415d4003800e00046928fed035e3fbc00580051fe6004c7fb80d7017e3aec7a0800d0186000c7fa82dd1de1000ea8181df2999000600580051fe600046928fed000e035c75d8f4100be4b4c001803b0dc23fc41878026800334947f6800701ae02fc75d8f41001a030c7578087010602b4000800920023fbc03a86f1030e1c6c280813b2e9a4efa002c00b1ff20e7475d8f41018601b47f881f1000e035c05f800b001e001437892ed047a0c3c0098ff705ba3fd411f8d251fda0084a66823b035e3fba036c00f000e035c0098ff700da0e2cbef8005801e001c06b8ebb1e82) (q (ReplayFast.packedGroup 6 0x25ac05d52f592d64be2001c96b00054bbe4b59764800b25ac002470b92d61c2a95ac96b28fd49f64b597aea4eb25acbd5522992d6588a909c96b28ed3d7e4b5962c83b325ac0ec4d2b92d634aa77fc96b2d491ee64b587b893bf25ac4ef4ddd92d64bda6edc96b29f9331e4b594e0979325ac7af47b592d61ed25e0c96b28a107464b581d0963725aca21482392d649d206ac96b01a900ce4b58032901f25ac9094729a17e0fda2d3c5ff0b4d1bfe29987288b4f087477f44f9aed2204a243d229090e13e44b586810b8e54d4a3181e52c4513e66e385a7245234b4243880f1b9e208c2f3896b0a461a042e386650c2254d4a3195910aae13e427d927d28165e2c3da862f08aa372453286ff1899208e6e78d2d101e48a424385a725aa4b5c2f3853124fa37242d390bf08d2130c5328dd1291a161c33d8c4d10060bd4411480fa452121c696880f1bb6149ca578bc10bce313c58d8ddc901f076c2d392291a5a121c66385271792373428e94af217e179c96f8bbf101e20aa94fc2f508d219ec2c38806901f203c6e8898f047e4f7a93ecde518aa11a495a4bc99b0a1a0433286b728c6315c1ab835b16460bd45de8bc8998f25ac340854f2a9651e22e7c7df2fe9121e6e3927d198e121c91495350462173c0f48dd91b9e4bbc96f929f1ba54bbe30892ed9492519a972d2450bc149f60ed8487890e49f46e98dcd189a1e4c53245cf92d6034c06080d10b9d4b7e2ff8bbea5af18443ab86cb0ca2193c344850d299a5d1a93ed2d52451331e2908a64890f48a429383db1a5a169c96a8cc71bb2139c6e7927d1e5e1adc1ab8bbf0bfe42fc4159525294e203c2348487043a314293ecdd9198e42fc6ef965f189a372417a927d1f014b56308854f22e617b43ab86510d125d1ca669776a53f42fcbc195ec8c6b549431a95eca403086c2c382f32b56480258dd29f16354af62c392bca327161c17d867d046e464cb22944ca59733447618a6ca57b0bec33e93cb15f94ad617a90bf1be62c846f292a190d21ddc16e529f90d24a76884898ea52b0984ba34325864a30aa93ec5a3243d47de2cb91f6a46749148fb41378cde0bd498885a3026d48a635985a71b8e373c6e5851908d605146e885870d021844ac894630a620d6c0a28dd11a5a372c85f8dc90cf648cc914527992d6593ca2c9386a4bb0b2c10492212f1549362609241868648e28a5d40b22965d1a919c2f518991ace2f5814592d643a43c081cd0c2e1a1c2cb8d290db25ed491892210852538493c91f72f72007c17581450d664db431752299046506c3c3841d06960984a0552238b2e34a4bda9231085200c4adf52218ca25b5c7a4940ca43b131c6e4521587b2498c25351fb814a26240298da09bd7131c6f54dfb8436571a6efcddf2ce237ea2f6c5230a9e1954327850b0bda45ca8fcc38f291a47ce1ad85310ead47be2c89746a3db25ac9d4517d92d6153caa5844722e7153c36545cf884a173a8a5c5992ed945266268dc7222704845325103aeee07545d950bf8d4a34b2437c4b710dd3f567cd85bd1fa942f6298926ea13b47148ac85bd23a5426e298845524dd0e561ca86b6a1270484acf508d8a461ada845c5252935420e129909ca0e713a4214506d8cce48ba816c35d2d86484280bc357054107860f094f29e773cec85f500f89961ca26f1c2f31bc53fee05480768dd7131c37585211ff540261ad9248a00f5d0485b50058d061a7a801cfb126f63eda800d12121fe16f48954fff8a52160a7fec61d24f13fee26389369ff3095c7d04ff79e7642f27fac0592c793fceb1182b69fe319bc3398aec9fdf17d42fd82cd2a2d3fb620e920c983f0bec17a8c1e9fcb444434e911a9fc703b40b5943309513f76025923495a730045694fd98116426a7ebc5230a5212027cac6b10b053dde138901c9eeb013491a80bf2a2607e49b14f658102021c80b4f538cb63d26281844b2dad3d060ba9298919b19c44664097885a116c99c80969e7f14a42544f3da426129a79dcf3b096e12b48f04f3ba3c612bc8f44f3788da367a23ec47f08fa00ca2b1c6cd0ac53cc65388a7d14e6249c4104f29898e13445a54f25837e07b2791c03f281d3c7ea94899c88bf10cc22f4f17809a08b2223c6cf088e160a788c3cd0b0e1f7440887c1103616a420c82530b85221e1a18685110d3c2e029822c9e0f118c3174f0591621b4215ac6a10d4a35e20fac1f5056a0992781c59b04d617da77fc6630a42048482e486f90de511ca1649d1811a274277ec4ad020129660e29802946b374470483cd1c5927e651a89f914b13bee9d181e500093bd62c3821b0b513bceadb8e8a9de314d42998dea9dd7444c3484ee989a613445e343c38d420f0a773c21d12313b96ad98adb042e086c5c440f18c5e1b2c07896b29dc7382c2908a7c8a1f1094287454dad6618ba287c5230a9a143a770c6cd2c5a1b3a76fc21d058d3b76042808120593b6e25584ad21753b5671785ff17b53b4610d960310d13b3e1ab8a7c8f7b5ed42ad4417898a499c3de84169d9b1b64694828f2dd93b2e344854f0d9d3b2612285e09d8f18443654ec58cea14d4949443988720e3a761c1751d6d3b0635186a518653afe0ba8afc9d7755c4b8d4eb995fa54ccb8d4eb786ba1e0c57e42b18562010602092fd0e813ad632e908a9d675b2469e4eb18d9e) (ReplayFast.packedGroup 6 0x2b129c6c6730cde344a919d3252aea32b24f5c3532466213a3a9c75313d54e2eae08e06a6cb531c9fd4e678cde4d92036c06d0a6a399a9c3d66d1c494e0eb1b8c64a703366c1ae8d4ca6fb337428e8cd6a6f728ec28f8cdca6f329fc2908e0ca6e736342908a5aa6e32cc428f89fe837310fc0dc536f88d25fda9b6ccd70a4228ea9b5cb2b0a4227fa9b2c6710ce633ea9afd23305414d6e290812121994d5e3cb838ea697039c1524ff59fea528a52cc17521cd1b3e2a78a590d9d4cfe94097a0a623146c66d463b842a24c231ac63b0c694b7e3b6877924d118ee31d848ca5972b7c35f52bd8a46098a2e7d6f70242173c3ba52ad8c361a24361800e9e535d249f786210851186e1bd861b2ab537e67948df886570c741958170a543203c92ec8bd2d41114e294845328e90dce28d8e1e80bb547c02e4149867e0dcc0a48332950752445415237ac8e4ab2919d3bd0549487674a8b4ea32714e4a46413d858604f2565c0c101a207b2361c68906fa2b2a196d483108a1e7c41d878506c60cb4361933ea2fb39b47438a0f1ca101ae035870ea2073bcc73a4209841217e2861c04b24552cfebe28b3e9feb11dc2928263021214427a0c6b504c53b9e28e8b309dbf57cc5684eb9817a5402170c35305c13ace334865a9d1319a423b865a9bf75c5442e45fd8bfa2b3a6fccb3b09962cfa6f9c9bb18d937ae1bd80d4838f15840e385109bcf0a8478582a49bcb5e8c251422f88ee08ba6c3c44304893616822845313491bfe28b86fe8e2714e43894d7f8d4a5722660c51b198134e6291917c9a6f146c7a04cd58a42430a667d32529964cfa665c375269508be334822e92cb11a40908965091d32ce29c900e98af4f3cae8967898a7147c62a4c1f85e6586a5e2ca6d1ba52c8e90e8dc6963b37ac6f04a6d8a9a34b46e78b192d823132533c4270be928e63c785350a8237922a6c1371ba9121e1b59217262a2094298978102e623c2192c5352b250b76130839a84070b7465982dd0406346a16eceb306ba5b2466a422ba5ca510209bc487026e4aec09b8487110e0b7424381370d021534192822a8a9b04dc16e8a38845708ac308946306fe02fc162854c94731a04509c61128c648dcac847298c224974a3142dd890e14a416e866903ba0d461ac86b685bb121c09b888705b90c962ab907b038a23c216ec487026e0c9416e86810cd2138ca5a94a32a1a04c41ef42dd910e5ef42f383510e520b7417d8a131b022c7c629835d1bf5284e0ba8a671472284a16ecc1715c2332c66482f510d211b43bb82dc86a30d446504a698ab608aa533d2cb1b0d28e60ba865f217e3ae48c9846d1afd284e32f90bf160e2b8458e8b2508da4af22d5c6810c22518cac881cd0b551ca632f90bf149629b45108a6714d227f417a846d254116ae308953528c6452c165927886a3197c85f8d311a6630ac69c8af308da4802192c487026e361469b85e71bf2315c6f38325110e333a192c67b05ea0d7421c8237164504de6e98137090e373c192835125be067c6e5435189d21aca192c13722060c949ab8dcf026e121c1a88189142637cc394851f0b5628e485f95f90ce64c44a2f4a39978a149451c45aba17e332c60b8b8f08ee14942d54729983e48cc3944df3a17e34cc6508c2b266a11dc29294bc9427121c33490bf033e495c665851507ed0d4609b832526ae373c24390bf06a233147618a2114264ca4afc4a39a17e2de45e284772979212e1e389c486a3067cbde8a68864b0c948818136864b0c946e7865d217e0d4451c81750a3637cc42593152f020d6c3c0958f217e3164afc8bca9be742fc60b8ee7171d28e61a893571b9e42fc6628a39142629ac51085172bf128e69ab8a390a2e373251cc487026e0d546628673217e04bcaf78ff48e532f1c6f98edf18a90d4609b8325090e19a4bde92570a2a28e40ba872905d20d4c60b835104c23a2251cd0bf07ee28e2192c3251b9d4d5e0f48136a46718443438597246634a2881c37525ed3b0e33497269d13213c15280e7277904de09b8dd28f7b4b7c6e741379af6121c6e79357026e4b7c6268d2d1d12440a07bd0e901ee1ef2744c6ad1b9a1844744852525ae3724298900e9d133b0c6e5955b02ea3a22881d7bd14c91bfe26586fe826f373c9ab848709c2440c6268d2d026e05146e8413785ea19bc09b957b08ce5dc29abcdcf189a5edc58c45df8b0e19bc32e85de9d87372c6968ec3198946068c084f4a4bb49748a5534f878e0464b12534b8d120cfc15b533983ce035299bc80f0945111e22386caa20714a423b9102a66b292c28f8d34a653299428f8dcca46f0734b14837ea15b02fc91b46d38d0e18743694ee1873e3b8284cd0ad2132095c7b6427986ea09e49144acb8aa61b3a559cab315953fd629694a3094612a423d84792dd63fd298fd50d07bd2ace10e8ab285bb197c85f8cd105ba332298dc681088e56427facff507bd4c6628b97a886733bfc19c4e8986b63a225f7cbef09962f0a988d63318a94bf6bf882449d93195432c8ec8a5f307ac90952f78f0217aa904c671266503a607480a29e7b085c4c782d9241125ae4b58f3c93a325ac4e84fd992d63f627f9c96b1fe511f64b5847c888f25ac2234efb92d63bea770c96b1dc122f64b588bc8ed325ac3b442b792d60ada03cc96b00f1003e4b5800e8177))) (q (ReplayFast.packedGroup 6 0x523a433c4d310cd55de2ff8b90aacf17fc55a52b195be559c9588af0aadb5c0cb795351a6a24472ab3cadf2e0e2abaab0d749291e09b4069955eaabb52442668202a9fb1644a7e55598c4e0082aa5c0891ff2552aaa8c6b509c25e72aa5cb0d2eb955261be8deaa9bf1844a6f940a8b33166430894d5281554f6a5895650bf154e611b8f9e9f3b22dc7ce82511f6554ce30886870457165c115552d8c22299aa94c6c70d9249e26b8cd711aae130c6b155278a3a2f3aa62c67d046e53144c7462586ee18929f7c261083a4fbaa92c0bf05ca0b2c9af551b94fa146c7105515842e492aa85c6570ca64b841349746918728ec4618cac9fe7171c0f28ff2aa0b17fc709550184965dfc10297469bf337e45b18b5109862d12550c6110b225d24a478aa1084a02fc23296f0954353d46c1826c95132a8454484c3152553fe3e194f4a9d31874be090e92c8609a4a744f538d0e165c8748f531d5d53f606585b49b4b0b4c6d254fb8cee19d47364ddf996e377a970c61125c2518aa76c3c5006553ae79483b527dd53a62a9837e8c43007c00e86230c4209b421485fa92fb17dc2fc859908511cf639e897ca5c3500c36540cba5c2032a594c4292f222ca2a71c0bb0bed0f1623e83c4a86f072ca1b88f0a9c32e347184da5a84236942864a67a29a02348f68a670065537e27d86caa9ab5db421486d101a222c2a5dc6710cde39b29a4d547297532ae319924a8487187434390e904861b32461cd03269233e2394c6110e521b2a19ec8c319560cf2a65c5ff17a9531eaf58ff4a97f1a843518e84a97b17fc5da54bba3da3a22375c9f9194a5244375864ca9134de4a449372a94f52c49dc85f4849f034c127534786ba342282ad0551ea11d1ea58934700621d1a9d3cacb274e5d84478955e9b7f06f43224d739ae60dac1b28d1c9ae7328c1b18cb4918735cc6df835d1a211d1e2cc92bc8d7f19e435f874710bd01b603688c2a937381c2ff8bce878b109c1e24cb7a936529c7294ca5b00232dc1b1836519492376a9c88dca94f0f34717549b879a382aa48ce1919b20d946c7548986ca4db2a42c51f1c35492e32f924aa68f1004ab294b101a6082295ed6b90be9004e69596b9002533ae0178525084e098a594c6210da12c9e9a38e809643109c95e4b1fac5e1432036c06d1d0614cc73848c380da3a3a08acceb022a230c2998e7295e70f345e749fd879a3812133caf3164e27f45908b1f04ce2ca2a3cc5b30bd54156a3c905484b321043a78fa104b151fe5e58237171d3e867d08cc4a8fb52c4ab2948e9d2b0f3474a547b8a5a0f6a8fbc60f23ed51e620a840b20a1517ea2c945ea8ef183c1155475a48a53e4a475473aefe0b24ba45165a2ca3e5a964d2c92a3a0ea2a28c52924ad3d6e7ad94509f373e742028f9aa8e3368469593eea8df007c1fe54698db25d242f5545fa38a55fc7e25301a2523f1c129915aa2cb454c20591569fb749142e6948e90db3f6c4368fe0a29b17dc2fc808f23d93fe67fc91651f22095488d4ff9a29a3fe4882521d9f2244f4205913880eb0abc03a517196c22d0c90e8b6ea2d744842059124a0730ddc3854fa3882610348da4f9f9f463e7c2048f9c9f47103420a916a9f4308dc6e845d19f463e82171cfa122da102c8b8407581be0954171930100e909162e882449f4745a4203916c90df40e485b91d1208647148e5886f237528e682d8b468f1f28e43c78ef11bed000601c80370001232e2608413081a50ec12b913085fb0bf44658fa31f855166a2c8fc308123efaa2cc40d2aed51569f894f92b215146a2891baa8a720543eb48cb9196100c7de531381a64c4aa28cfc5080e47123a6c74d04bd34e63448d38a89b285428d8bd2a88f350c28d8a4ca887364428d8a5aa2e71a248b954418a3629daa1fc25725a51c8e01b84310e4550f66798521148d20f6b3d8cd6834b1a4c41d883d101a0692a18c6a507ed50b62da86550949124631f8490a8130464a044f318d5a3cc2628cc5109a613346374c5198a2131c627542b89aa5782a0ec4cd1c01375e6eb8e04a837149c4bc541593e250d4154540f86ba5f22629cc53144150261e3908a8d9f1b3c32d4f37acee3cda9ffc21b2ae94fee418862ea7ef25dcb08862ea7e725dc12696112d554f3611b8c46a79709548c453c78a3e41029e1d5c52ffe085c5bb53bf85ea328a988d31114754ea69d48a74a77b0ff41de84a09e47198cb8e445f81ba3c8a071c0e308bd254633b89508127036404940b58c6202d2784c0af1e11045e0fc81168783112c1e0531989964c62367c6530d9d3d960418f64800f19dc00353318cc64cc2082c1052ef14eee33196148bb30abc2ec4143828617da0d2c65f03494b4e02f92d29e4f1a84a9341a781be069a391c0e10e4514261598508816b1a9c05a424785aa091a784c0ad1e11045e00e811687830f047934bb3804a2eca4f0c2bd13c13ba633195aa92331a9448c4be39446146c6314a83ad6e3ba426a8be295032a0c2688a809d93194476453b7abfe3892367c6590d9e5dda24cc65b25c21264b7a53b5879a34fa58ecb1d099a134c7204f379e6e3672773cee716553cc64938f310a36380a9d9d3a113fd4ea628b8a76a743146c597539faff229ea9ceca230a42317a798c6a91e614e6609097f4a72b19c43398cf8a20750f4881539186ca) (q (ReplayFast.packedGroup 6 0xe82011c3030ba6178c011811f021e26242e286310cde19cc9bd81128b8b1a4c41d876f2c3258849bd863d2665043e181811f0046178c087866f2bae4ccca1590be823f018c011811f0cba1a5c41d8297852e285428f9537278e497c35197ad17a50a5e1818bd4823f008c2e98303023e1c7a13fc66f0ce6343208fc69725661cf208dc83b2bae1974a9b8c2c8047178c2e98303052e008c4668bef0982178c18184d5142e2e644728c030b22368433982f3211e53cc08c811f023620eca51876f2dde55d42fa820f0c020faa011c0a1042a008c26a8fa128e647ec87e827f2035008e66e8e27004658621f5c23710721de4420881b0b8a1c0c1f593dc852f174c34b883b0ede1c7c51c88390ef21ab42f18303052e2f1c5c7947f179619cc734835b174a1bb45e695230c22426c36842978ba61a5c41d876f0e3e28e441c87e31082206c2f1830317b22e4411b8bd10e060fb430082970c5e14c43064a39ac3226e6b5f8ca28e3f1a5c42087c10ba6306462685e318d230b43768c6d0e3e31824c4cbd509aa42fc99483f7171d23365bc84d517051cf610a961926f61ff238fcda12a460f1cb7246eb8d4a2bd22e9c3030bc63fc458c8b3109aa4dc42e98455217a1836b2385911b425dacabc862708ca23c4ba480bf02fe00b413645d386062cc431786012a462ce4b0e8af9203e2b922e5d04107ee2ba426a8ae0890f449c7e2825723210cf60eb92f8860707a403142d1890e2bd2133c639208208863528b04831b0d6c9f0411387ee343426a8cd0821f316426a8c92814359a451c406380c60284087955d2b72349458e410f80c613040508da1031a0e0413785910cce1674347955d068e51cc08994a31fea49142f1868d1d124ebc181826b1e06043c313871e822751cc34783470142018c6d0818d2aba0e0413785910b3a178cabc94a70e3e46b48d589f1286a50cc20482a906a24abcaa8826680c7018c347818d014236841c0826f078e55542ce88cd022632f41a394730d2220ec3ec82d1235e139c0c2804f00aa0882168d489194a24dca484221a23a453c83a804503e24d447dd903b0442036439e4185a4ca534c1ee847d1641044e05080630d1e06346d085912aaa42bc1eb84770a4a0d1c2f194a70d1a3a2416884e1030a044c47881c1163d061601981850c4e3c0a168c381235e4714131d49104060fb43a94185870200cc135810f030a46bc8e28fc52396102c10141858a4a11dc9d38262821f27c4a1a82a280c702846d0818d0d1e0e0413783c70b22199c16894d324ca0c0c0c294fd2b1e174c2e58347291e1bac1da92272eda52ac69591b12076453c8d690df236600d40d98063021d0b466d083d71cee36841eb8591031a42bc34780a1070209ac30682d10ab20d1c8d791d129220cf429985391b6e4d1c6b5460d9b42063405088cd0d1e127424d860d0d2220e44219217100a55e41a3947312f20a3c31786011fc65a6c9658b5316ba52945b2460d831a09ac6d083d70b2242bc168d5552541090e35a82a8814302844c4868f1372299a050c59101423f6c1218ffc814326246d094d305a21644a53926514ce1ae4347861125aa54b41a384e7009e449c8ac91c523a655fc0f8843d01420af42de93f50c19299e0c68da129d609a44bdc61112f60ed4a474a3998fa133462a4989831a16444c485250cce4b5435b923728b526260c68da107ae3ca4134897b8c225354a47418d8bc606321a8d11d229e09448c4420b83aa079c05d418d9b421a3c1e38667031a082c4c489b92c6a0d44ad78a8312f637d410a95e286a34dac349883b0ede1f641a886391632134c5a349b9a5aa37624c4c20b1b4256ac6c185912b1a5bbcb5c43518d5a2cac56684d322264192105c20b0a4a199c1a8420b9b4251cc34783472b5618d4b1a8693107621143c2879f041627e4b4d420b9b4218d433395550b220f5c1ec865313120d1c59c8acd1e4251cc2c8820b07022b7c13093e1256118d6308958c831b1a3c1a38da1078e06346c18cbd2b3258d4348883b108a1f643cf95a1137228e4ad8952f0c6a416c5f54a39a6d618d451c49b9ab421a3c6d08347031a360c65e95992c6a1a4441d87d924ca0f1cad985fd1372299c02784e72afd26e66d083c70d1e06341a38d83197a5664b1a869110761f642fe86ad108a1e7c41c92171082206c30086272b6e123431f95bd137229ec2e08a3a93735dd44dc8c57183156f653f977518d956de5f58d8d18ae335a2fec6ad0bf956cead095b18cce56be1ac908c8bfb2cac49b85fd140556ae314958cab4316440c68d831b425634309955f257956669328611291e563469592d509ce013ca38c171037a052a0c6c6230319410e3468e88831b36841eb85912aaa199c0c686538cb2194c7f7842901a60304068951729c53c86407968893f303b4a19418d8d1e27e4b1a869110761e143b78da1068e16443339599031927e66d086112b1a188e1ac97ac8c4336842c894d324ca5584311862104da51c2396c27b20a106361c08da113123c848939043235e1cb44fc8d7304ea0a04636904119ca353481b818d28c1566624a96888e3f3eec8a791ad223a516438f558f8d1a032a009d4d30025209e413974897d7369c9a08beaab1b523cabc862f2df6557aac4d51f2d3555fe7e2912704a6095c8ac91910c525fa2abcc627244e) (ReplayFast.packedGroup 6 0x210c402883b0ede0a0402e832d2d75017657a805d1a390ca66c78c611c324c346a0429796f62e9c5ee930d176904fe2fd813f2e91017616c90f48027008c00980630d1e16446d086890cce360c30d861128c625ec2fa86cb24ca32f496a952d1e92139c027865b06520c6c0b84013802601740c2d5c31bad0176af480130d26210c402805d1c023834702919314e10176af480130d26210c402883910761f64a97818508d224dc1e385b50b0a37cc02e8f23050331948c98a22830b3844630879314e5044eb4f836304c2209a02ec9bd1859004e0318da10026555402e84c1163a56e499588450f3e044c35a81d5030a55e42c197910416523a0c2cda124ca05fcaaa81850a1e015428082692671044e6d095550cce4234abc820b2b4d01760318da12aaa57a43478691107620e43ec87e30502044caf4869110761f643c28da1078e004c6c1859100ba51d4aaa8063030a013c02a850104c20a3c1ba829726e64e749bc8521261a29321bad5e90d2221043e0883b0ede0e5c2c785cb06d23ee472b8b4706ea37822e5ce41261a31ba2c7cd4f1a5e355457b83ed116e10621cbcda71b3a2c2c68f8da31afa30fcb47837587da3e7214bc48d126e190c14b839706e91406ba4862905450e5e130969f1c310dd6527955718610a5e620955714b90a06af4869110721f8c41d87d900c63684aaa86670d1e4234089d5791e62044c10593ec8227366c79b81131b3a367c6d190a71af9044e2478c3d0242296a009c2971b42018c14082971b4216443478d8324ca0174009804f1bb2044a176d2210be90ade06992be852f018c6d094d306b21644333956d257a4234b774267916e3e747c642598caa14020e5c4770a4a072a0d5d62704ce37da0a4c52d003604cc0d5411f83822f02031c5e3004616440a48da107ae55541ec8eff03d2018c19f866704b250d414b811f294e55e431497e90ab251643c79301021d0a5e29283a484cf133473541cb97662c7a031c5e300c5047e1ba8689134a4114794833724b6072c4e84063829236843338259023e07a40118da10462164403194a704b250d419f95790ab247448e291cb1f8a102c3c740639b4205241eb955500460f6477f84770b1e14942c886670d1e018c4bc8259072e0e8431485f52fd210941999437104509662c895552ed607a40e9826682931a3c12c85e31b4207a4a6985912aaa008c02e956d2ed60524133ca4903ca099a089c4e702250966031825882271a3c14b8da1078e55b47fc811284cf02ec317425984fe36820a1c3750d120ada089d36b0d2e099c41d87d90bf9008e12c81431b421644011811303121a3c2f180632daa005c1ab86352e8e098460c8e6724161a4441d87850ede13a42418ca30f464c94a3093e1008a03f40d895a4828736842e5868f00460bb42c881428b97008c2938e7905d90fae65a8c1919464c3467241138d1e008c08983eb0b2236840a1c14304d23684031897b002d0fae011811306070d5ca0d41138b96044c12c830323de09841f586730d2620ec422876f0f0a1e7caba8ab515ea40b458443eb81420faa2e5c0230b8b1a3c00b43eb95922634563430380461a3c18180172fde5ef41a38da128e6164430883eb2e1a49fa1f5d69b258218ba181c0230d1e0bb41ab85e31b06092c6d0859100c6505400b83472d36506cb86897a85db008c3478259052f3684031801705032a8431a425983ba008a089c0230d1e018e76183551b42199c00b958b0c2255e4a3386208047008c12c8cd700460964031941d1b8d018e03182810f62240c2f1802304b2360c12582e902262caa140c2970046096414042978046096462f4281965618ec5e742598502131c269825919910a06140802304b24db4834812114750a0660c82598ce61a4c41d87d9004609649ce8da1078e31349338c6084b3178c0118d830496018c181825884ff1d943d842598ce61a4c41d876f05e655ec090868f13fe586450a82e90f62240cad184e71ff10866269848c81d30484b3097308047008c03187b101d213043b2809f285903a60318023109e5dfc3d889f101d20ba4089d69b02da3fe2074c5e31fe2008c031819f01d22cbc089946708aa4c6459641138d2620e490b860112e6184459c40e986062cc2011c113060603a401182d50bc6086426a84cb0142096410a8bc284b30964a798dd08433008c2f1897700c60bb408980e9060609fc349883b0ede02842c88da1294e50cc3168cdd2c322f1ca9c8c0282270c0c074810f9662135458c40e985022e44339869110760a04031865d052e19cc34888390ef2044c14080e900460c0c03186670d1e23742f18977021e0864a3f85911b4239a41eb862906b6523c1d28525092e194c594868d1d6508662f186730d2220ec3b79575041e086435686a705e620e43bc976f10862014420874f05aa236c5ec8a15046e1c54bf58e69063201cc1f582bf036a5dec973870908de162c7b1410f8bc619cc34888410e9e0b543338bc7180608dc38a85911b42529c037862d021d0a0608980e90c761a5c41d876f137103a655a8ae300c60c0c01181130bc63fc4348883b01d24dc437585ca81d31dbcaba85e301d2199c1408b190b223684a5394350c5a415408fc49b0749044e60c8023159a018c33385e30b223684a3994a7189a31a4a1a862d046e043e17191650936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ccc3388e009043317c61686a5104231822e7ca4d144629c4352896509124102280c5ff1106173c52c8501142f1a2436186112a6a285a52cc8ff14b231b22e7cb7b174e526c2e78bd09107220c53f8a1514b31a243618a589543048418685a320c92a0e995883b0c72027c3678a6715065aa43ec876f185a535c69f4a83a65620ec3b785a32d5230b49028d3e94cf363461e93671a391b3e99588450f3e296cb698a4c8bdb19a423b85ed0d9d29763348965023206941e3933320824cc433884c1094a19647a98d6085bb4c341b182dc94b3184450bc61b24f21b2a194c6692f5a1ca208fca17023e0ca4339869310761dbc9ff8785013e27ac96a89fc8653027c34783471832086cbdb8eed0652293e60c950b19463d4c17a82c719c1047e50b8a4f19ca047c6364a4f949e4cac422879f1346285c60c96c11945293e50b809f196a19cc61e952127fd292e36c977f2a6528e6130969e942f2b8c04f8b09281e2bd22ccc5992e8d1b4e298835b0da527f661e8c1918ca288c33986932f92210c4228365100a1e7c636966923f118ce51d812119ad069632e81a50c6618c4aa046538ca6318a4f5cc3d1832288c6168ebf18c5276e6728d9b281e35324dccacf16fe263c6404989819e0b2ca714023879a008a4bdc5ff16f5259675a86310c7a55ea46dd32b0c7220eca2683b917c523362c394c4918711dc67545178a2e51021e0c6550781211e3079222904f197c96d400f83aa003a082c061020900260048dd88fd3146c8c041b9857e06e239ec6ad2a311c7e17489ea8b9f14842e747158a422592389c663240118862688e9c8a1f2bcc09c427f880e3cba04fc1db013d047e10d95e2813f09fc04f87b10a1e41146c2861b023d143e04f827f109e5dfc34780132a6617aa19ed0fb067a43ec17494671e0e118491492f684ff027c11881e904fe004c287871305024dc4310471386525eda287c01303d2575c2878281158e50c4562450f83d2575c009827f0652143c10b85ac8a1f2dcc339850e8c435eec55794311559172617982f515b9143e99985ad0d4a085c5ba432986524f04abb427f813e08c400981e92bba09fc1408aff28622baa13fc013272a004c6338d470d260bd441d876f2c422f5a04fc09f0c42143c1a9827f0b921c4c38a866928491c5659c8e2b1a9a383410d96868e27172404f827f0c42143c42782611376067c59c8a7f1a9a388c10d8a588b93078c2e4460daf6e2ce22e4c621013e143c3818501a6f229fc6a68e0d0b9e386213fc501013f076c04f850f0f62240c427826103d24cac41d87850ede188413f819f0b922bd44ff9423165d1726310850f2d8217249ff833f194509fe995883b0ede1c4c13f8af52dee27fa13fd6c1043627bc3f48a4c813f07a4995883b0fe61e1400986210a1e1ec4481884f04c21c7c19f809f0c1a09fc38a908b11865e846a3471f909e098401385c906b64f8457f47158c1a1c543c98a552f4228ea38acd532f4233b2389cd3f2d822caa310c62118d91c0e33494508c43143c31081e32f7a317c632871318c11886381862115991c0e4278261265620ec3c28c192f4230b2310c7b112060cfc2e4c7b1109e0ba4013969b01ce277ca8f85c92ed5183668597a11ad9143e00986210a1e1834a7097bb2f6e2b0a306c50f18d916b605a8cab2665143e31085ad0a1e18845bd87031d864cac41d86a10c191c0e28786690a5249cc310850f16f64cac41d880d0d422b3441a95c9078e2f8c329c4e12969143e31080130a1e16b6b098ab52c265b045d3450f96f6143c995883b0bfe085c2d6462180261884718463ba48a47da310c0130c422f5a311c68f0bd518860098b33265620ec3b78c672d7e351a306d5d72b910fbe88483ee8b5b20341dc85d30b5917f67c484072241174eb248c5e8b97134c4ed458fafda4e72287cb33156a584c5664501802638c21cbd2c102c612a21bacac316d6560c56d432da70e5fb49c143298bfe55dc9ff8b7a852f27f47124281aace2cca089d4cb1c49008e26994868027178c0118113002636842c886890cce186c8f786110bea1b2cbfd8f491cf2545a089c5c50025025e06e8096821f1804b9a405d9c2a132c71340138046017434480130cce55546d0859107b20f5c77f865b1d12203ca75826b0e51018e45e908a80bb57a4031868f00ba043c0d588470d2621143cf811309961334b698d3482275b4c6ae84d51a610176031810f0046004caaa8da107ae0f64af4869110761e143b7805d0502044c6a6932702320a5c77f826104d65184407803302e64e5a089cda100ba044c14bc7650a01044e03180131b42008caaa83d707b23bfc02e95e90d2220ec3c28843100a043c140811304c209a4135951f101e00cc45e8147272e05cca10946106660ca414b86b502da128a14bc6911086201414b8539291a2932194ca4b232634d214bc69110721f8c6b783ed12a25eb46b341139a820bd40898d8e850357a434888450f3e210c4028c6d050230c4b698c40821f004c02e8da107ae0f64aaa92a104d6140409f809f1325017600995e900c61a3c14b83590c1206ac4238693108a1e7cb748693108a1e7c3478847021e443c02e42978026368403183590c1257a4348883b0ede188c09f826106520a5a09fc591027d0a5e130829686530ca41968b3918da5afc6a6432d8d22) (ReplayFast.packedGroup 6 0x18ba30ac6890e510e46350821d072118362a096f88a2f4ea428b94848723197c1c846078c02181a2f6c63b1a51177e2ce93c28b9f27e40b845cb813605222d0d6af2a3a18ba2ccc971125d163e0f2871e865b0cb47734547af8217ec30f96d68a030f346c64485811a35621c8c82b2156492a13fc27f1e690e0e01890f086cf07740eb436183b6075a1afc59d069708a404f433d8bfe5452194c3c70b510b862c38ee8821f25cc08789ae83af16740eb42dd879a219a163c6a10d462d720ebc2e105ba075c050820d2bc6028410697bb19ba28ec65a8b910f26335c33482c719c21b641308a4f19464c344ed42e185ba0b84176c673183e0282170c1d705ba028466e8a3b05da1b64694860f045221aca33879305c2335c00f95d504010bb610682c719c1075e0eb82dd01420834af180a1041a583cabb82ed19c21b64a74826107d50bb6050820d058f4efc16341d781420bb436c8d290c1e08a4174946704d23c1c0eb92f485db0b74050820d2c1e028410695e301420834670957729e61c0c41d863325b10b7617682dd13f90bb616e8c3d183219cc349883b0f0a0bb436c8261242230b2176cc190ce61a4c41d880d0142083463485870b520f1c41d8785189a0f3462f89eb09d2194a16ec2dd2bae306433980a1041a02d4349883b2b922dec1768d290c1e0ba487792ec85db0b74aeb80a1041a02d460c86730d2620ecae48b7b06a61e1447f82e905da31b4a919377054a30b4130826905f60d2c1ad8b1b0ead0bb66348c19159a1bb461642dd85da0284194883b159a0b74626858f0b96317a194c68f265631b419e822885db306433980a1041a1a3c4bd82ed18d21b6419e8261185a31b499f869285db53cc2c3897b0e06317c41d880d2c9216a216ec7030451028604f80130142365416e8e252bba319c19482ed1c62384c265900f249214c430a43298026028404f8d9514f20b747128cdf065238c4aee8e130996403c8f990b886531e4c70392192b26509c08c85350982528c70e42dd85ba004c05082ed1c62265495642dd85da004c0508a7918ce337c7188e1319aa381c6f181192d42264c30882dc85db027c00980a11b2a4cacb3e8d4685bb195417641e195220c7c52a411f899650ba003d2170ef2001a08dc4cb23f1036e361868924261b2caad85511bd5028604f80db0236028408f81e105ba5edc19486a50bbe4dc40d29041090a25941e384c10a4a0464252805d24423aba194cba307220694a04896485bb353471595d90d4a3e0470c41e1985a575c63286a51f02318208fd32b0c722114aed83491745028616e809f01b6046c08f80a106520e0c1af852506c21a241b381e10d12186ca31859906b609843c193e083c30514a318d4906b607821b3cd1d1b220514a3181751b2e0d6cb96928129e50d861b08e2a86bf1ab408d8669023e027c280835f06ce1a2430d95350c221adca3185990d960df4147925b0e150d9e08f8689013e046c1b395470d12004c30d861128c6171c1ad837d0f6a035431780eb0546531c13084c12d4d0d9e6a2861128c64b5c1ad853106ce35021afc09f023e1ab428085ff1c560d7c1b0ce230dfe38621afcd4d02365a1417a89a1133e1a4cabd90f51076210c42281190ede20143cf94a310d20e3c70c84c106c20d7c80785730a6e41c2280cd931b361a2430886cb0a62403c6c74383813e296c53b8a7f0d121844a3186cb06b614c453983678d5a19c426586e9255249ba194c359171a1a2419440a1813e036c08f8c3d18da1844aad835b0142492216ec0db013e4cac422879f0d5a0b74b698d931966363a16ec6ad1a8a32cc6a040db8236036c16e8529023e0d9cbdb89ff07061a242f683910d4a4e84242d041034a4d3c4b24391a88e29743518d428707047c08d80db05ba18341b3cc2d18da1a9434485ed18c22f8c90442dd823e208404f82dd06ce1a4c41d88390ede0e0c50b8d4c87070e4499343678ce2285c70c42dd86b2182206dc0db0c72046c99588450f3e19a404f82dd06ce121447f8c2d17c60d8c23b88c3070649743008f02890b5fb4b698af486cf0d6484688da85bb510c61e96df1a39036e08d82dd0bfe1ab499588450f3e027c24296d3185a350406d84cd1a59036e99588450f3e20e490b96d310761dbc399866d1a4a4fac1b382d50a0204648e4830d032a087c06d85468a03138429489932d4212a46a186552dde587c30085f4890b4cac41d876f107219b461e8d1d25d20e4699281190b423c8c23396a085bb027c367411b85ba54bc1c881a50b9e121462f8c650236507a1c8c50105ba54bc08f809f07221aa44dd86890c221b2c29887a31c0a403c70047a3ab86555a354cc3d18da317c632868909a24024a3143918bfe54bc52d8a7714fe29345118a7109a21a2417a861128c61a5c90f86cb06b620ec421821b042614c41c88785100a15ac6d793e08a030b7404f932b108a1e7c3678a6709165b4c69f87931a89122eb698c2c890b5edc4b2812116550b7608f809f0a024e749b982dd26f2121428d85211c063b2c69c835b09824922242c6ad149a29c449391731a7218742608a7b09161e8a16ed32b108a1e7c16e85212da634fa16ed32b1072485c33686a90cba293453882f525d20b7424286e68a03047c0098a830a01208652c897a8a0314040d285cf104225940908d3f0d4a)) (q (ReplayFast.packedGroup 6 0x1f7c24840bb8b0614ac28a8fff0176080c1698c4d1b8e555c53242d3840602ec7ff8b228407160c29580bb01423ffc48185830a5602ec0508ead05a502ee05d8ead133a3ffc1018867120716cc1ed486785a61b5e2f48dce85a72ca4aac42038b3a54ec10540bb920602ec7178903017631ac7ff89030176374c6ef83db166e086c88f9133226a17ac20484150b9a05a47c640bb817637243148f950b062ca405d81371816179c2918fff04060b4c4338b190e46055cb4d42038176080c36b4867a7ee1a144334723949e3fe2101c13703d25c2410146d78c522ca405d81371816179c57981bd0dae00b400d96af0b0614ac0f3815725e25a6c3914c0b83d20554b848dc90702080c579caf31fed02ee5948fff07b60084076923503aa006405d49038bd2178c2c1852b0d6a18a46e989030eca4ee44fc82a913c2268659b8c6b042a2f6a481cfff0b0614ac3148dd30b6a164c4678021120605a40aa85ef10de2684705499d933a082a5f7d07302f50b8e7cf82e297d713a42ac4b69a37e16f48a84807900e2e1a560cac116d23264afb8b8696d32da464c8c0a97b308340094bd7a8d621fa412c679062a5a5c4124bcf846e586416c932e979b5cec18f4aa18fb21dbcbcd85211541125624a802696db0dac3974a6f9076083480849e1a43a3e3c20a84091f1926a67c39117081a446a46dc5e911b6004c6e948db9a5a3134106854f0bd2178c9928777108a05c46e9488398ba4c9469e41718d264cac0b8464d9b1237bc6ff8c5b14de34ec0ba883282e319bc6fe413f827e0c44100976d085205c422680c101a618bc19f82ee82e303042c8808f01a2538c069854f0bd253d413680131b42360ca19817109c23ffa0b8cb37022a4c0209fc08f027e16c40b892c3093310a406980c101a2236a0b8c5e909320d1c24a8170893309bc09f85b30a9e178ca5880270c9a4bfc346849904060bf47ad871f88821522346c629051a5d22326c5e90a9e178c33380c108525fc434694a8893346a48a791ab1f76462401e82af080e09549bf449583ca0d1a0b8c54f0bd2005c38f82e906a617c4877862f20da292209fc54f0bd2005c2f194b100263684aaf922701821134a19944b027e1ec41a3864d135246cc8a791ab1f7640ec9a880dd0816278209fcda10a9e17a4aaf80c1286604fc2c885e30cce220c1038d8302e21a3424c4171aabe0344b448495092e52840b8954d068d2a266e28c3a8003000403b4a8195022a22391cfbb236240ec8d68723235d2c567ef84ad1ee52ace8b684ad21451ee658a8b0306c62dc22a7d1ef0a9e1d5c22594f72a461d5c2bd8a488a9f16448f78757089616d4aaf85570a9e1ee40798ddc935344947e191572386473c1298b6c8f732924a9147a38f4616d496094350c5d1e8e9d593ad0c5d177e1a989728bb307c42ec82512fa5129e2ef97ff188a08545dc43eb97ca56d463a43758f462aca0a4c1492f7a0b4634585ec829304bc30786d92efe2f341b0859d1a521ee429684a72d324f4c3ad83b51a560b44aaf80d30db20524766826c85a334a430786690b2e1b64bbf8bcd0a5a129cb4c93d3135219ac348883b0ede20e43438d2b009e4bbc347834704c23e9421281d904d20b041f5969b05a20dd25e6c65104551ee62cb860f1a521b642ce84c12efe14b4af592310bc219446f284a127a61ee2441c8832ac12c7e7e08fc709da3dea51ccb1f220639ba1cdc64114720e6a5e1c21d280d2e2e97e92549707198c82e4b53a7a65362598c0bf017a0dfa087c83b10721fcc90b810e96531734a7c4b27885a214a590c7a111d510ee38d92eb096e10ecc0388ac963f440c5934a4f949e2c7c59082511f3a12bc7b44b219f1a12bc7b34b1f916e095c12a9094963b06fc0e0907a960f45b41289138949f293c257909721063daa579cedb1e752b8656f96b095873eb48c3840723092a0e4658a4f080a3ec2315c62b24e929debbf897705451cce3998b1094cf02fca024a5d901e129252cc4091f69293e7ce9116946b1d24b089286887f10fc21e91c694374fc4a7c86ca93fb0ff48e245fd8bfa447a4f5c527163d276e8a9843b22b526eea409345054926be1ad80269343385c2628dd2933f5e7c1ff94f9171526565e082a890db47d4436840b082247c22cac595044616d24b9d34b26bd25962649658924f14849cc4117aefa045c12448ff842a1c522adc6670d121844a3191ef0d96523c1be978b0896140e281855a91b753d4a7148838bde17c4b62476988921da219cc4770a4a164474488c3242a3bfa0adc04d02b60ce2435c66315a9219e433824890432a9c4108c9a90cf58ec3874821824239522d0c1f90b41201e5f4812114350e462ff83908f47086c10b8b7882870d4c0a142358d4224920fbc23503ed1cce58583cd160d1c2e76f95f3042e2e02110c6a1044101ae342866500d60cca048c70b0a26083415482a1012209840ca946b27c11c2e3b68775262a1cdc9f0819504c2024415246ff81aa02ec87782088ddb36142ad90448dd3137c9514607879a181a099c3cd18bd04b68458133025a47b4a7646cf879a18ea354c5ff0d511b0e6fd86bc8c0f0fb433d893724f61f74298881b0c0e1b2a354c21d2495194e234867b100d18ee267867507da14e493d4639899e11a429c92aa8c67549c5ea461f8b3a28d2229c46108a6) (q (ReplayFast.packedGroup 6 0x112c4ef8bc9012504361da804f132d042e274922682132134b2093c8820f5f3c9b08b26812f293c08491531dee025c017810b021a041c8ab844307f5041e0ae8f97012e04248a9810722a23bdc42984330bae457204bc10722a21f3c8ac8037012e104c284409794d604bc01b813522b615ec8ab815d1f2e025c0e14135832e43443e79159025e15942568efd0e4a49443f786f709ae120c2a18a6b10b63b4c8124109820e45443e7915914d604bc2b284050212120c29484a1021a053484f84af2f0e1fac975871b08765d44080915b187e4552084c03714d65004812813522ae0f9c097814d213e04242bd89da821329ac3e79159020e4544202812f0aca12bc9fc87b724a21fb408084dd21a20284084892e826b1f3c8ac810722a210140978565085e0374429845b1f2e1f440a793072eaa427a083cbc122ae21548a987cf22b24b047cb840d0f9e2f048ab92c11f2e29ac418902510aa454c02c915910b61bc437b871b0fda302c2418135020e042484f90d1095e0402605c7cf22b204bc2b29787149d2f0642a91530f9e4564535803708122f043e886f52802409442d8542978321548a987cf22b21024217815d1f2e04bc2b280e108b521563e791590766302c7cb814f213e2f041fc915710aa3722605cc0b07f2455a605cc5b204a025e3e79159082a216c37d87d501b204bc2b2845b086610b48ae9155011e307c04b91468f9f31643e7935922a11f3e0978c0b18b205947cb8853085a1f3a62dc03714d6500262cc1651f2e454c62c915722ca10bc429915101c229ac0978565006e512c812941110b531662c0812e90a704bc2b2885298af50cc7cb4093a28a024c8a34c55a2ba0acc8a34c0b8b02455a535c1dd025d27d642d80d927c5239e3168627228e4574159874090a75f3c37d87d510a5150e0ae8f9683875004812412f82c204ba0a9c2f325be40da097d159025e37640a99151006e48e40e1883722ae3f742ac84e91f2e5f3c37887a111d6455422593a48387070c8ad45099fba3e5a0e1d15902a645440ae814d1f2e427c20984ad1b91054e01b805902a6454c28491590a86456c25581c28a87142409791591bb2054c8a98543106f48e422293a48a1304bc27382458bd20f6a0e1cdc9081a09120a9c12f00b24f52097c1190906054c8ab850922b220dc8a981c3213e21544738f9701c227d41d98c0b025e31545358bc109ae1fac3f6871b0dee040442d97952112063a5e0c4ad1781302e41b915313ea0ecc0a991570a1245642b48bc1a7ce456a4fac8e71f2e054c8ab850922b220dc8a99151296a1f4cbe786fb0faa2c9c3e748e7806e3f7242ac037081e10548a88f9700b248d20e1c50922b2054c8ab81c3082a053c7cb41c38a1245640a99157106e454c42a915b0ad204bc92281c290ab4fa4a5a9258838745548ad88491bda070cbb148378a1245640a98543a2ae10242a18dc88fa715a4930915a8f9f49148aa4509893a45440a99157090614248a98165248a3e5c8aa8411007a5f3c1d697d68a1312748a8815322ae120c20183ab02ca3e5c01e97d72f9d054e01b850922a24f6cb59915322b61f3c0b288e71b9212dc0a947cfa2b6454c8ac8405095637222a1c4af149d136e72584da8a1300dc9ed9153093a456424f80591dee591c53396b325ea456c8aa84ab0d6e27d481280f3048b48d47cb40f3881a039e9c4885a812b0374c07809481c7056484f4097886610c48ae8f5f22b500de01b80c1017a02fc5e080f3204a451c04b826f04e64514103826c812f025c38080bd017e03045e0902501da20dc7cb4097817a02fc0608bc1204a03b40718f96806f03b40739025006e454c7cb80f522ae10bc62b80d729ca216a01bc03701823bdc12293f0806f030477b8037012e454c59483ff1d92493a04bd15b012e455405e80bf018203d48ab8bc1204a02040768f9700be03cc8a3843118ae150c13991450be24574159850910aa14f49e287d28a8702f405f80c101ea455c5e0902501da3e5c2188c5701ae603c41b409781ea455c21883af01ea455c62b80d70a8500de8ad80e7204a03b40798097006e455204bc0ed1f2e03cc8a3809701ea455c2188c5701ae116c3e7930b181620da527c14d213d038e62b80e2812f457404b80f3228d038e37a885a812f03d48ab8c5701c61f4437a80ed149d00de7cb8037228e03d48ab843118ae02fc04b8f7f04de09ccb4d94f52289315e62b80c118b24f5c8a84c5981ea455c20880ed1f2d315e07a80ed22c93106313915c987f0cec8684c1f9e8e302e13985f12289054e0a9909e8f934dd43e44a4f90b63e5a4e8c6812b22500c36646338f2e443a27cd5bb131d0cb610e84f929910616196906b030a4e0a196c32d1dce18cc10a93828c674e0c1968633149e3b9c16c8c0b26fa1a144e88ccf2da251948104c0b865a18cc5278ee705b242a44e84185865a1a3cbdd8185270e20ec009876f041a4c944e846338c660cb4a9785152db24e1cbdd938291c7238c4c746338a2a54bc1aa93d120d50cb64e88633030a0cb441d4185a0d6061434b432d8ede41ac9c19325041a004c1964b238d3a467a532c6852d25293eb8b8d9293a3351428e8d3e8c6718cca97899d8a2a52ba495c4c51255158e66389d10ac5219eb7b876d25064c54a2b93ef28c1124629497a685a703442a88f048407) (ReplayFast.packedGroup 6 0x454c1d7809720ce05547cb815900724564079840d204a02ac41887a72e964542005c079037a454c0008097006e002c03291590956456c05181ed0086455c222853f0bb6528c91c8f1f150248a403b814719960cd47a04077837a025c83380370296533c00d90d103164bc48124043a2a601948ac8079001605547cb840d012e419c01c804301c2454403b86f3261602a4a6790d108be024a054d15300ca456403c800b02aa3e5c206809720ce00e407080770de21bcc98587a1008645440a3809300f206f48a9800122aa025c833845f21a25e3442840a3a2a601948ac84ab22b601e40009155086a15942bd91570812070c04b906700723242049c765204901960ac8078801701e40ac80a31f2e06248a9809722b21034255915b0016006ca3881dd03b6019419a80a880cb006403c81bd01b20374812915700aa010c8a8400ba2a64564255915b01463e5c0ee915322b2103403c81bd0012528403c8111012e419c01c8189037a00048aa9153075e0194043833501b24094044819901ba43448ab80fd01c2010c03b91510de20edc36a81ef006500268ac8189001248e441b85590016024c4f540dd8bb60dec58d40d9800245548a983af086a002c42d853f0de213a43d084208153454c8ac84ab22b6062403c81bd01524094005853f0bb6149c7f5861b163502a604b915322b212ac8ad80a31f2e10348338039031200048aa843503323d84868851101fa14fc8ab80e100ee1bcc37d92dd0faa0494261845a8147055403cd153213e01e405184af02d64562051c00122aa454c1d7843501b200048aa9153213e0ebc21a8079012e419c07d8065010e00dc77b96e32fba22b408097d1035a0c3c8ad90d1229e4bfc87f8045083e1f1c36d81ef03e64514a6689df264649c41cf83990aaa060c98182a880f3427c8a9800122aa025c8338f97007201e405480a32ea102a604b9067213e03ec000915522a60ebc21a91650152456c45680d987c21c7203ccf97213e00048aa9153086a12dc257915b22b207042bc80d922ca0fb429f85db09d21ae4313807910a21f248ae40d9812e419c01c800122aa454c21a80a922ae038479c404380024554be780e1008502a601b809481471edc3dd92510df63fecb7140958af65aca03cc62d0c4e3152034c9f12049014e3d387c511d60f4c274859d026e1562021c6fb0faa5dca01fc1c70ab10046227857708c9000601f871f22ae004401f80e3085e00fc024800122a2010c7cb97cf0de21c6c37a80e100be00dc456915b0af20dbc03c90d10556020c0d793088093025c83380fb01c5010e0b5803e800300fc04b90670086409492291530092455c00580dd031643440b58f9722ca00043788159213e10ec034915a80931c7c01f404380aa00dc9789429076a5ef41ee403f812e00fc81280a30092010c029809522a1014e054818900860eec22480d921a2014c8ad81b3012e419c07e915927921c443938bee815300fc81280a3009200dc9784043807e40940518049006e4bc4029915b22b2454c25580a3012e419c06c90d101fa06240849151021a455c0218dc88147014c8ad803f204a456420e8ef71f2e050409780df22ae451c922829b22a6103498184ab012e419c41880a122a2122426d884c80a7112c04b906701b2434407e803f204a456401b817b22a2014c05192fb01ca062400f8f972792077c2148711015213a49f24053812e419c0bd9151008e036486880fd010600fc812803704de06a402480531f2e43fc02f8079055609a48a281f304ca1d5436d83ab002106a601f9025006e4bc40d481b0838705547cb41b186ae3bdc35b417b807e409401b8ef728525fec1f2944a825f3e5c070814081b306ec01b803f204a0364978801b02fd036601f80938332409201fd159011e025c833803f1f2e03649229153081a216c09790d10316077c049800b02164542097c03f083a05ec8ad85070a7e107401f817b22b6141c7cb9159248a454c206844b01b2455c00581892e9e48f40d8909e807f00fc1dd9225007e11248ac809720ce455c005818b21a2055484f812f2a56456a097c0dd086212b40974197806e50ca01fd159012e454c01f9151021a455c2048196807f454c8ac8155213e12bc04b90670756101401f81972ade10f4620403f891200fc8ea87b2832f454c8ac809720ce455c00580dd0312062c8688155213e06c41b7915b0ad2065a0d8c565032e456c283833b005e5db20cbc42f08764e120bdcf9701b205068ac9155012e419c7cb803902823b648ab4141806e11042328f970282456404b90670072454420980770de24bac4268010829f4e2403b41419f2e053c87f80370c5a189c8a3969b22ba037c15981410df21dac3a082df204a09bca14414f812e00dc02d85b308c204d41ed8f8527a6203c2a484a2826b119429483da812b0ed414f923080871024008d24522a5002e8ab80dd012e419c01f813522b202548a8840f09123dc402187010022002a04ac13522b2455c04b9067007e00dc0a79155085a025420a8c56829f491409a915922ae025c833803f22a610242178094829b055484f413582d6025c833803f1f2e27d48ab8f971df245448b283b311f104be040809720ce00dc07d81b70e120aac7ec4093812e419c0c580fd0de21bcc393930b02f6025c833818b006e06cc0d8915b229e)))) (q (q (ReplayFast.packedGroup 6 0x61419a82b116d6231c93e4335968e22d493e42b1879a08c456d8b0516de088494f413196322c2c3998b111626181c31d8b16825704c409588c31dfe4d220e0c121141e1f843cf87390eee0e4c1c7819505620c32051c1c10145011e1ab8046865f19c44d942df8bfe2f0a169c95f14ed0ae61ab85ca84b3193c12c40c5818a2622159cfa529c50aae09785aa812b03d404a42a5807650fa151c08d2a950a7e2a99528853700c41e2429182de0e5a12cc64904b103a629080e884fb147c13d827d2c09089e313923f0d95084633b846906c60c7c23a8f2710ba167cb8a41efabaa0f7a0efc3630735072617487b1109e27c4ac441c79a1a3a3c1b28dba838706e463285e90bc60d1c0e18595049600040e38da1041a578c686866f0d2620ec3b79691060d071e7468d0e8387178c2f485b3038600040e380131a1e08dc71941c780262d8a0e1d20f12ee584453b901727f506e60dc85e91c5106f62d9944b0f6106e6632809f041a578c66e41b39dd635120d8c0270e9200020a1c341028506b60ba8d4483530df43da4197a2d63e220c6c5912d9e0c4424c41838c2247bca478261031a153a0c0d4b52c1a422a0bdc1211c0905c610680a0829f1a747d7414d84360b641dc874c828f221c70241418ede4ffa09fd2b909c60d142e78651094904be0f492d4824f39fc10d8b5a824b3fb42fa4117aefe4b34150411186921aba087c5e9002d04369928d3e821355640b682fc820f3e9c8bc8257221504062c985b481fb5c0489440e3a32a44ac12b8fc8800b1644071976b000a47bca91861108c615ec4ef86d0800b00142f48667002e03f491781e906b100160718005044a16442da8055054609a4bb5955501fa118c0ea80d481fb038c3179555041503963268171107620e43b792171106587c6c096831a650016002857d01c9039e0b382fc81cb555410586670d6e038c2c8976b2e92523c31780e50cce1adcba480e705264d4a073c0050b225b34270956a800b1644071976b2aaa03cc07e80e72f3a277c002974881e715fc2ba80bb0c5d039e07185912ed6555433386b701fa5e742c186272e9203cc7ec80e72d9a1434478847d03f655aa073c627291e039cba440f38bc603f42c186272e92547ca4789c3027e270cba496cd13d20f7407940fd81c655542bd820b0c5d03ce2c893530b69039e2c880e5aaf210a42da82930621038e07182e90c520394b85974881cb5bfc17483110b22199c072956b0a520e92071d6ff0b225c3407186292e9203942da83b507ba1824147927e81cb18a4ba4868d26a5038eb7f9245003a5bfc2c8970d0cce039c314956d2e92224c14780e5211a0b4c07140e78b2216d4346956c81cb178c2f4801b003a5bfc2c8970d0cce4bbc001804f07b2004c08b862d0c5255b47199749051e423435b80e32f2203444dd88db01ca0fb42be945f13c2055c57987b901ce3f84129916e81cf2acc1298b1481cb2a4c7308c831c7e358c0ba886681c71644214955f06221a342da40ddadf65daa06cd3cb1f7502ae8b88b2481532e6c5628aad043a2baa052cee516d6303410a8c9a814715e40f6409795823bb2049c32f0e1d01e626186a10cc2249203bd737044d01a6235810e80cb08342d64061a4921a5c1ad8eb11085017e11b800080a7016c1ef404982422a72023c09b0549010e7e48255232900dea878fc8805f104c20a9115245a4462015cacf042e2dfa008c52b0141002e2e483088013418483782571ead0006021800b012e00dc0249255005600bc1de805322ae011c000915b038215ec00885db001207b493e9470808f014c8ab800b008e45440218f9708261e448ac40018016012492a801f012e419c0218f971dee0004b63885b01be40948a389f326064ff405240018002455421b800b00924954017804722a20eb404b906700863e5c01c86f10de61e843d383d3084207242ce84e921a204dc0dd818103ba1e3a029c00122aa011c8a883ad012e419c0218f970072038420897cf020e420437886f30aca16743d08053026e23ac778915a8093011c8a880431f2e002c00091550886113c8ab915b08225f3c0838dc90de214cc5904047812e419c0218f970072002c1d983f924aa455c215844f22b6011c76b9158808f002c1d99255119e4b1402481590016113c8ad80431f2e0fe48ab80e122ba10ac2db805f00024554043909f036e01840239147056606e480586e1229e1ae4187931280c3010c7cb80e122ba00048aa8087228a0ae42a59542808f4574005844f22b6010c7cb80e10b6e017c0009155010e011c0dc914e808f03441cf9419051e0a4487489ba8087065c04b906722a2010c8ab816b22b212242078dc722a200048aa804322ae05ac8ac840f012e419c02384890f5213a40058f3f0fa63732021c16b258205348ac9151006e4bfc87f8069012e419c07d8061091200048aa83ad008e021c02183d500ca1b8c36f876b0e2e049c10d88e680cb00048aa83ad012e419c244804700860f5407d82130422049c38c876b11cd010e04b906701f60184244800122aa0eb402380870f5a1e943d5876b0daa1c5c093820f11cd002e03c81551f2e002c8a9840d00ca4562005c043001600048aa91531dee039c98190248087002c03c91530002455404b90670086455c0aa8f9722ca00e4070814e8087002c03c800122aa) (q (ReplayFast.packedGroup 6 0x48e408b8b8f172a2e84185c3ed0a72132489c93f12281045e08b8bbe8397072c4c78b99022e2f1a0e5c21b10261ddca0b8cdc812303f40e582f3012257ec55e830b07a717fcb0140fd86a6009c0df95250711024659c839101fa2ae45018af906a60ba41b5809081fb2ce407e8ab48397107c556839115dd045e10d82f3046e0f4c000917702aa3e8a07cc69f254648e44fc85e92d3251c40ed812903d203e46e79005258a193ca2f862703a6072c91385f481f303e42ce869f0cd648e495189f908320d4c20b802705d2045c20f8b532d35107e5728aef01fa2ba220cd005258a4a8c4fc80f900da161c2ce83c7027e1a7c3358229015216a44058813102a1ddc2898ca115ba329c4f083ed0c5a170cac08f8c81f30bcc0368587078e04fc18480f90ee620442d285a9041a167480289f916324b14a2f828106a64f443d8947b10610dc6262953e849f17447cd8413081a459a0aac3fd07fe00c4127406d8bd21a7c32881e908320cd40aa813f200a48e4951806d04de08a41b88d171d26029417985ff1dde4a321b8c3911c590cd628a84a1030901b60f4869f0cd6401491c806d16c22dbc55f8b4f01fb0d4c29c93d1004e2c6428a835b12c901b60f48155027e401491c92a300da33ec68b8d131a1a2e7410d8caf0a261db490b89af0d8101b60f48155027e1a7c335864f200a48e4210821b25b2505c42e876d262a01b47478d4506d64f84130837080db0554210821b027e505c3ba87df083207a434f8651200a48e42168a0f01fa395cb2a94b5155201b419a8e83198235da07ec1550842086c09f92d910ba505c3ba87df085a283c20c81e9200a1a7c36086bd06b6009c1148be7083e03f2216d0051c2910860aa841903d204fc34f900524723a1c7368e930a7210848e89243296a43048be44219cda3a1c2648dce883f52d4921441983d2055409f900525460f1c20c85e9084208a420f8c0917e62f2c55f821b0992449a20fc5e9078e055409f90052546107c0aa84190bd208a49519005027e07a41e38421042a55cc6e79127099239b220fcaed083e2d9a210cd0d1d0e300c20fc2f3043a1eba20cc5e907b60d4c80281e9027e48e420c89790a4a127c2ac806d20f910664fc835325464f44b4c849f28e1105e332925705d203ca1fdce711a2e395c5548dfd08d21484262959a82ab4014634413fa00a04fc0aa8c68827f04fc1fd900502aa38221fdc155200a04840ed8a7a878b2aa40908e5682f705ec54f415582aa401495183c5082e04fc1fd8b3a827f046409f4417823204fc1e28155200a48e49518417168e0fee11b83fb0001105e1e281550d3e193c80292a307f6000411b84170c0216f458c85f5248a471426481e91c09105e1e28155254640141fd8001046e07a40c28e050a721af443088050ada132458c43fb85920f86907824b003a00b48a643d58e9225dc1d443c5878a0f5409083fb03d20f821fdd23903b62a521f0c3d502420f1491c83e10986076c55143e187aa04841e2815524720f740ed8a0c87bb401491c92a3046e0004907874912be09341258977017e033c069801d005a00c49d183a9090e50cc2b084012456052ca1c896d10dd0f561e28155247232140f48c6515b611a42f48c5d19361cfca298888878b07a41e28c6102420f146e483d5099e076c54743d582aa0f540ed85e915210f5680292a307a6076c50143d3846e086c000895f224d0f161e2815508d21a841e98b190bd21c4c6e743d3878a04840aa8469090606142f483d303b61a8454e871314090f4e26285392e7218e21e2c483030a319429c84c308d2055434f866b0c9e40141e2860107a65ce425e43d3acb20c4c8ac951f0bed0f1629c94c10d79055608c83c5027f17a434f8651094a5a64951813f02aa51c21e2d2a319ae17a495183db19b217a49518cc519be13141e691ba877b30840908a42876f197c43543af800a08a21d6c21517e10eae6e784d52bca373a1d2d3271a890b1690980d50d9a0b14317439ba10a3f0a1ccc2511f150e5e3408a6886f70bccb2b83652b2e0944412436d8d3a5a6a19dd3251a890cd6741846d1ce10ab6a1d900283e70ab40f9934285bf0bcc9639036857b161c35442b18b0e4ffc10d914285430b6410b88e2840713e471d40f38afa03ca0ecc38307f90706090813184360c3407c82030ee9032633180c912321abc16a820d0f1a5ad41504103901a086c48b406580ca0282070c4c50c0d03368d282de816f17fcb01958280772cac34292a500762d7c5b286770d4222fc2608469030a0c3c58c90c5079a179c3ee87d716c21f0440d87e307da161c32992070832170c2df892b097e10cc07082bd0a8a040c370403b8bd2061426085e7163204c405b80cd11a22d1c5b7846911120f3433d858707da1f7493d841710221f0440d85370a7611642d484190b8616fc01d82bd25a5033658c8685030a2cac3038b34816f17a40c280cd02620d0c2f3868516ce2dac4638b410c3651540e08a0716320fb433d84c102d607647df940d2c6214c48e0957d016e49ea0e0c1c115a904c658c85e7066a2c642f38b2b079a18ec59a40cd8d0a061426085e7163204c4158833b165619dc29c830f08d21c1c74a8889079a218422c84570fae18ec36192930fc6266456b8b01057e0db425e80cd2e7d0cee58c833596ce2d0411f863a8563) (ReplayFast.packedGroup 6 0x25fa244c083010a14e433a89431bd2256a22fc47f08f607142db94b1033202040428edd0b7a408c22f933b2055117e22f86bb12ce253c1ae893288ff11fc2208a4888ff17cc21985f108fd11ee23d85f1091112ae87c90d30b7a43ca244c47b086627942444499888203ac23244898cca020c04085e726062664a58900d203216f480a447f8c5e5bc493f447b907e19949814463810602144b089e71a8a37a433a837f8bce26620e2c1c50c2256420e2c681038a518a1b7c34321a907162318433038a0dbc3648085010643742fb8083010a165c2cd8999296243642de8bad219d0dbeb1886810cca17c494381cd0a065e2a0e2c4630d0210cc33281c50be2564494385052f15071623181a306de41ecb7e81c508be0dfa231c4330cca118c0d084750866020c043808521b60b2c308820888eb1a04a3141a38cca06860d081a30d6d118e3408665010e0204042902f1eca118c83d92870a0a17bc7f744638d0202040438085205e3d94332978b0596071428286111161117e0408085068640a222dc309122110ce21997bd1302262c041808728ae23f43fc878d08b3277449e445793ba2442224c93513ba23da21ed499127910ee81390590b7a414a21bc8d507ab19e4b56423d926a244c4a79639114d05fe0bf823d06e313940364289800a26c211ec90f047a23b40bf8081010a25344ee87890ebe0a241b842e7a8ae1fc443f423d82fe1c0c4da82e70f1608f44a642e785ce225404180810e6e21fc4874371800a27b2173c1e302fd08f64ee890e82ff05fc11e82e713350c26a4989dc85cf262c03684e3061201b427182950ff21e344ee82e686130a543fa87e70fb6241447d890108da14cc444892b06e2242a173c2950fea1f9c3ed8941128624e42358533111224ac1b88948852b020c0439457241a269a11ec17f0106021c4f189cd00da26fc2368c6509c6061427a87f90f1a27746a2417f8612266c0bf866500da1a7434c972f0106020411e829505ce404c23f976085cf545c1738a6707a90a560408085205105fe2f486652e5e01b41a982e9033e1a742f38027084205ac0df95252a3e0e240bf969b007622e20bfc083010225c414a817f202510d62f4894886e317944cc43099322266c47e8309086a10dc28f84370d02020c04092b906e2277417a87870f1649dc39b887f2c4222ca1b8c6812572020c0408941024221fc9448370886f21ec4ee82f50f0e49dcb108870886b1994b9743098d02199403f972f061210d44394309a576147c0418081086e064c1848734886f1a0403f812111be10d61a283531fe50c263ed927700da130403f90370612190c247891b0286237a1b8c93912820dc44a144338a4e52ba218c95d12ce04bc4b043e980ca0d841f48bbf17222f5426a8bb5285e2e9a1f4c1d72f7a008a15cc47b08ee11e413582b90065008e0c283e91c0a37340118e1087d316745368431079a188431f84d10d2e20ec40685a9041a0fa4422879f030a1e1401181d700ca2f441ab8cd92a123502218cdc719ae135434a883b19ae317c0a08b2a87d306141b08d8d06c235ec0118d8e86d3527c2d4432f8996520c29c88390fc6587442c82bf12a20cbcb5183e91ef901961b48065086210ccbdd8a3288670da403284351c6a0524219443586d201942ff95ad18d90da61b4809f04de16741144369ac2630f433686931072485c2ff86a12666584c6328c2d06d2159c455443380ca06142ff84331c9e59940328c6d086706142ff868f2c2637d482d4065af7610cc0328435030a0524b158c6908ee212cb0044358bfe10d434b883b1afe16b410b8ac680cb17fcaeb8064886b10cc2ce84d5026d10cebdd8c64886310c41068189014110c6bdd85ff0b5a147c632442f8b7a17621bcc37905d240e2216d45d10ed0e961d28c6485c72784171825104a63fe452c826688430ba44b9441f9c662cdc02f8ce284d700c42cd826a83ff08b40ff826b84d60fba20cd5d304590fbe2fb8e5f0bf50f7600d802d26c50cee19d8c64867b161c19e43d5859a18ba1d6c4a9009e4cda0fcc1f91e150e46351846d0e250cd611b916e8617085410d8c0116ea5cfc5f2428587de560a0e5c3cd038106c63b382a8805703f40158c7e81fb086c1d6406d868a01b207cc8cf2762519a048c2a9009a1d9a036d2a3200a01b404880f918362b3c07e8355027f0f5402f40fd80da02442f480f918fe161c56792a3183608dc6e492390d3e193c80280fd04522dfc01589b90bfe23344058813102a1d8c2e086010bee09849078285220a0b54202969b13f2440207cc091159a04fc35085e9012201b434f864f200a48e495181e903b6319429c80fd045203e40d88587061613240e5823716e628745cd85ff0a3e492a185cc53067a2de20e5d175220a4fc47aa8374836330846e7823707da13248b693f122e904fe2f4809100da401491c92a318ba309c64d83ed046e23340d88b88822f18042fb40f98592483c2fb40918bd202440ed9239254603f459985e9045202446e781e900da4a8c07c8ad3015208541ee84c917e103e62f480911b9e07a407c806d027e401491c92a3022e0bcc11b83dd22ee104c88f41179b9e33e468a830b1a15024634f865101f207a419a81db0bd201b409f866b200a48e495180fd0452024410d81cb022e0e444c788130eee505c67241178436))) (q (ReplayFast.packedGroup 6 0x161c3b9876d10221d3c40d877929ba3bd412d85c306321a9c2038705096a1c4a040c1470386266c0418081010e51740c8818f117e146c2908119117652cc45940878e6a49dc0a38087114a266c45095830bd223120a3c1c30106020404282d9028e0a1c35681910e6e1e749a041478ebe1e6c9a04087933617a40438147043a08544624087810e020404288a105b2051c141859d0ec21cdc11e4147914202040e289992ca6242a043c07f028e08a44cd81c300fe06640438081110e0d0c2f38eef22464074a58875b0dca17f44b785a71b9d051e2f4899a80ff0664440807f028e068c0bf89cd28ba1cc498a89dd128905fe0bf814700fe266c14481a3010e064c4b0895b241a1fd493b8887122a22a49ff85e912c5064e0c9851b028e01fc4cd82890346020c043828b137e11b427a87f524ee221c49488bf27fe17a44ec428b8a36020c043945d0e621cdc941879d28da13ca0d1c083010e020448381a312090a260a381990106021c0408289120e21dc480846b0fd10a26144807f028e0a54090828b0612251214ac9ab1c0a0a543f8945c8517020c043808105cd0a260a381990106021c446888528ae1fe43c689dd10f501fe0a3819905120a2c03f8321111a146444243218a3614844d5428b920e146c43b407f80fe266c0c986810512145426f84470a62051c0cc828b10f6146c4a2428b933605fc041808713ba0c243c581190fee1b7423384f712ba3adc19042899336064c3408147033201fc041808701020a2429484df088e14c414587f909e62234483894513ba1e2c39b81908517266c0cc817f01061ce43c684490516277457e970911e50a2e0418081032221ea144c083010e0a2439a873124ee4a0c145899b028e066444689071356048481b8321ae12248a144c1470332020c0408289111a241c43f89aa8513266c0cc8083010e5c241448877110a21e443894570fea49dc9ff83228513020c04382890517515c27a846d134d0a264cd97090fea49dc14589011166246c9ff82888517020c040836e8327064c0cc8897028e2754041808701020c820d1c46d0fd1064e14589910326068c0bf89530a36266c0bf8083010a0d3c3fc87f70f1a2184a4c89430a824a64b848a1909110dbe43f88fc869f020c0438f5d130d0c8e002889083470c8c3fb81a28647051c0cc83231119068e3c581a28647020c0438f5d11150a2e0e181470106021c040828b13aa0c863f4846d13950a2e041808728ba1cc49418f4f0327262c0a3c147032623d20a3c19302fe24d40e1828b13360c840a3819328ba1cd439c873724ee20243ce90372e620e3c08c835b20f614c4a4684c129462502145c321025e26420a3c1470516064c4a743218326051c4a7428b832604bc6a2899b03260a2c44389128517070c0c9894128ba048439a87db141e250a0c9c14703321a940c98897025e21dc447866313ba1e341458885030a1abc4ee87870fb6266c0cc8083010a439c44584c3126e168c2f48890851706640c9887706120464b03899a8327051c4cd819305160c844f394b30232116a190c12f18ca5824184428b8326020c0408321025e31941458e048643051c0418081136e0c843c5873710fe2442190c14708ad064e0a381931336020c040808528ba5d9c398931513ba0d3c1ad832112022444a2e8739101241ec298890509865232190c99b110e23ca0c9c4e9133606640bf8083010210c443e851f11ee27743c5873710fe064cb04895685172f5c4ee41478342051c04180850386517439893150879070e0cc8880828f05fc4a9893d01060214a4c878b0e6e1e1c93b88fd033222044cd8083010221fc1458005028e070a145c99b03320a2c4ec89b109ca531a145c869117e266c0cc84e5298e22ca11ec199085a242c0028c64838b179c4cd41a3833205fc041808510f6526443e41a182fe254a0ccc99b02fe07740cc823d0686020c0438081207e068c8724199927a071411e828b07021994041808701020664499835d21d606848244199838a08f414583810106021c040836321d60664824428b810624d44b38961122a20bc3c688631242256a11ec08306fe14c41b7828b047a24d448a882f267a243211ec28b06de0dfc2988083010a08f447a83d511e508f6219837f0a620dbc1458321038a08f404180852d5a439c33a8679043a26642f2892c8643020c042843711ad0a2e0e2837f0a6210cc190828b08bd0c8621988d9126a020c04284ae85170dbc041808505163514a4c87850c6622fa145c36f08660c844f281c506fe112c145879710ba0c8c887831f11710c8e45383231c750a2e0418081010a1d743c29499114e0a2c21a436f88660c844f281c506fe112c4b388ef129e0e141b7832386b60c8cbfe436f810602141b7834e870b253c4778967010624cc1ae978106df1e143cb8e3b11a10c860e2843308c610cc0418085064223642578934864307141bf88a301060214190836f0702244c1b290d686df020c042836e864314c404180852d5a0d8c33a86790cee435c1c081cd070a0b3c86a90cf06423c24848437f810a11fc1bf847b0102068c81944af91ee439c10a88a888bf020c04288d911ae23bcb56867711c10dfe22f837e891324541b1891288c723bc4a78083010a24449ae88d088bf16dc23f847b038a52c422f84630912272c0cc8edd07da) (q (ReplayFast.packedGroup 6 0x88caaa85e9021216cc112820d000a5b5c07281bd12d612840b280e6837b139c10341a985162b22065cc25046e2b62062d55b035218ba053c5e90bc6001400981bd014e0d5cb6a80170606360c59b8dd909ce1a2430d8a1b044e09240628ff90c52556c6e986670042517c2d792650636032a062d4151b41029e2f48013000a38a42f480131ba617a400981bd014e031470b94db0a62556c30080052bbe178c71983ed09920aec3ff856c818b17a40098e37000a17a40098e290bd2004c0848d991c2e2f346a540a7821217a40098d99000a17a4009835b014e0e3c7148e170f2a485c3608e36814f029c0de8da10d125554b8c861106725e4436540a79b4206f406285e31b062eb400285e909ce37640098b370b5e186c34495552e3218441da87a30d965db40538ff8818b04246d085af2d7a0314b4a41bd8bd204241a380050bc64fcc00985e90bc6107a0dcd325187103960728dc8821306e417483210c5e042487d83530cce1adc19f8efa83730ba419086130c5d04260849467059a08940de85950632043c002832306a643ec33386b7069e009c0b6815f03710d3e084946706320014a4792cf17550b3608494671b4206f618c810f0b6620c43d8410982120c6408785e9037a4b3c24a4109859a0c64087832306a643ec00286670b2a04240b7816313e21ec411286b70373297429741098372178c31394f902110b3618c834f059a4b44013436f93e21ec20dcc3190bd200140dc832306a6199c6e4878f0d6e14548078dd2869f0c64174810f0bbd0c8e1a783230cce0d4c35b82e921f6184c77d4323873a0c8a1a7c00528ce03d45d5948e8647009c19f83030b1e0ba487d85e9092a074c2c8976b04d20352190c2e90cce0c8492b43198cce495c174831906431644bb5980486330ba4a9140618d120182188d7bd01b90c261b2930e85cf08741a188871dde061405b42c5878a0fea05bc21d016d0a965ec9324852b4a3432184fc85174f3460a4289a5fe50cc2da410187ae0402103cead0041018eaa3806281bb00142c891ef0512037410385b526a653d4aea87c2840f03741448ec32e3247bc1ec854f24e200b41039503073e5bbc47886c726910376144800501ba156c31a91ef2e32153ca6682cb280623c206ec2892e320c448f785910b6a03749a995d508510a26b8c91ef0b220a242da81fb24e2153a144c0050bd247bc2f194790512548c6c1956c8513299ca69826c835726f469f40db89aa381202ec05d0d2619c49958e1880bb036c34b868f1bb21a5c0d5953509821a4c337866b00ba17b407b97bd0256528a0d5c697265606aa06dc6892c9e1844a9a946301b62f24783428784520282141cb0315fe0194557427986f64a6c259871280ff01fc15241a780fe069a082c07f020909d603f86e084e701fc384401580fe005212dc07f0dc5091e03f86da847b01fc23941eba37216cc89241b396f2220cb478ba4832f165ca3b414d8b7a46320a0c5510ac50386271806c818714d42a08cf6816f17fc1d3402f8b3a06cc11485e70e1600bc05b81b32e2618ac97196fb1b961a04a2a80c3058a03bc0cb40c38c561a0434e82c501de2782017c0b70366372c2ce85e701c2310c5c082290e16030c568881305b21d44017825e81c305040d9870b029a372c07085ff2992204c3bb859d0452179c05b94552b0632ec57381eb19e90506926814083d70b641f691168283372c2f381b30e16053407094550b3a08a405b8fe503d6050489c41eb83661674114870b1fca372c2f3814d01c2515405b869d224205061f68b4905b236a2070c14d0366372c340814124821a7448e9745030a2f840708bec828306cc55d870b0b3a08a40a685871b96179c51a8b970282017c33e8193046e205c34e85c3081a44120a6c5e7191602dc0d98dcb0b3a36cc5fe821d04522d640a682d9005f01bc888869d1fca00bc4d441a18bfe592a05bcb1d00da06cc05b81eb0af2068205bc6810bce06cc385859d045201b43768a35068a05ac4578ee12d362aec5688b59016e2b9a0e2c69d05f906ce1558b1d036654d40e241b3868606ca0e2d64d0d02071406980c10c320de44e841c5838a1a740d941c580da0e5a048c9f10121025631380952b21070e23296b3234506ceba28dcb0b3a0f6c2f394551c1e380cac28e1e83475cc4090923a8343468c13c907a83331a4c41d876f264a350a03dc1210f260c3403d952083230fb433d8b5d032239240c28f112189064e11b814104360fd20a7c14f1f6d06460c88e85099a398a0c8cb5d032234240c98e811cc6179c741873f102e050464741939cc613240028e7a83235c2473d84c91cc5063e139827b221905fe43a824704ea44420a3d7e11e2d02c6a4784fb0d6d02be2aa8557104502b60d98c64814f15546ed40879d0e2d7c11b8d0a810b5cf418640838d12338a040ccfd00be2d4203fc08100fe021c41d86930ce2020c042894311722704056890481030204053807e815b086c87340a78bc653cc4cc40878f0a116447e4081927a20ec3c289dd11f901fe0d0807f0102234c03f80811136070c03f8081010e2394a2e87350fb6266c05388d5110e237c86388e0814f01fc04081c3010e2394a2e873524ee266c9ff85e911d1021e040807f1336029c05880ad015e0014474970911aa179c179889b13324ffc10d82370cfa) (ReplayFast.packedGroup 6 0x5e660b80830a2a199461d86b706aa288462985210dd2313a089c0830bd2373c58c898f10261ddc13796bf0452328434281131a364adc1734113931e204c3bb962105e2020c10182a106b608cc53240db9632020c36b86ad131e0ac4405877916da30aa041cbc51ba6020c02e883b0ede036c6268b192d7e34b206dc2691ba6020c02e883b0ede018c009820d0365020e6e98cc500260834af18c4c80471a3c13485eb0bc6020c09b80db00220614011805d107620343ec8113034a0f340bc848c834b020c02e88450f3e210c40280db002202b47028d8d23f229c20bcc63f02e216a2089c02300ba21143cf8843100a020c09b80db002202b40bc811318ca28b48fc8c4482f302b404180db002238146c691f91509044e041813701b606148348121022505160b893248227004453c40238022020c0eb8023022633b468583bd2a0d044e0118011010604dc06d81711261008e056801103ae020c09b80db18ca308463a8c450ce642e436997248023044c05680110c22518c36592e10596452c05680830226008c13480110c22518c97082cb0db24e343498843100a20ec3b786cb039a539ca9184552dc214c40c2852726ca0f942b5818282270044089814528c60df4a9a86110c36171c06a80f5018905160a282690c45044e00886110d9614c402e883b0106061432e8113103e1a943188d4513de49aa089c08304d2004430886cb00ba210c4028185293609a4298811309a215b206dc4d301b5020e0418011034a017441d81790c360044b27800506ae553c0e841a5ac9e04bc056861128c61b2c4be85531662158a0bcc12f0cba05e44c1894711ba207a0bcc61b0022593c0e88082824b16342c5894b04b5020e0508083075d039e02e883b0ede039a041c12f0022518cb2795350c221b2c2a9829f229602fc66340118c8e193c34481250022020c13981791126075c0568005188a308463f8c35098e4a544c64179824a0014327974704c204940418273015a04bc8bd868918a23b040bc897b29de3062041c083002204940978689034a0a0c26984c71b961a8c28c828b05365eec5e8429b898e2fc467c950507ed0a2e04180110506131c0d281250d12191c44981d7152233e46af81211be10a0e0d28083024a1a2433586470506224c0eb80a1041a554c9194283834a020c344828b050624c466f42838d1204940978083051624c4abb82828517020c092820d03ba0282141c7fd126220f2112c76d2ae906960028124802304940028125025e1a043448687002238cc7238c7719e2394c1178b448023381c344866b00221a4441d8125025e1a1c32381d70a560f9409b949b044a0ee48bd8133034908962878be680231a2409286470022075c29583e52cfe5eec62840118d1204940978647271633b463a8e430d46578c1fb820d293600441f280a0824b089413980ad024a1a246c6802304d233b4327974704c226346a941258d1209cc01182250516049413480ad08d21a24a4e8cf91b5a0a0c498428b8d1202b4327974704d209840bccc21188a263461a4125830a089413986890046049433581790d2220ec3b782691c3a48cc141c20d01421a24327974704c21a04323958b06ae0a2c5d7821505050a2e4c68cde82f31a240568cb90d1202b4323876f0fb2123c09082691b62297c29383e5094e48ca092c26908d602b4335869110761f643f9848f1c4a3654327817918fe1844092417988d60484344864f0c2217d420e84f509de48342988cf9285e05e43ab82f32a6109ce041868118d5020e041826980c60372041c0830d0238ba041c0830d022cdc34086871c6608bc13484691c1509a63408e16845f1c4c35382b081071a0404142258d023762057c0af0d0e1874ab18ee121d21894112417f90ea05fc7bb9034815f089c05785ea844f18444d292872b2222bc1bb94f1044b2c6ca9140af82120372056c0af021202bc00280af002602b4a7f92c31e51081e936869683072b4c19d40af8c4602bc87486250d0e02b442340af8e56188a056c183040e076c112819f015a1b1411780a0815b060c09789a506c20eac1128183134a0d849ca819f025e02bc56980ac815f060c4d2836103b604bcaee8207030626941b093950d22210c40282252a8e02bc298856b08aa548a112c1db040e14c40c1812f030a0284106823106c24e549b2926b0159088e9928931195907be0f7908a840f060c34781bda1d217aa0c1c32301b9056e2b78ec4822f06dc13940e5858a3272058c16f02b5029e594862e80c7018c0538109000a199c07291ef2e3218442a7828d04d243bca91964708ca22c4058925a81cb17a408480a7041a178c08b8e3301ca060c6a541ab89924aaa0c1cd991c6e19d4929928f0c020984a3440e58bd2045c08480e5189230dc64f8bcd1905045e0028109021e03942f180a7041a045c61695e7108a1e7c61e96d318d9045eaf38843100a20ec3b793251746045c6e494971a79045e26a8a4d1a82464c6a640e58bd2042405385b1041a178c0028c651a8a0cec3b68777262a21140c195e705ea38cc6de8e912d3e19d49298261022d018e2f180a7044655542f481090b6616c411280050d6a273c149947523de17dc31380e50536018c23e8da509ce081c46d40e7a64a06aa072c0a70b620a4c2fb86270c0247bc2f1947505325dac4e783570d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x64402e883b0ede00ec050820d264a05c20ccc0051911049e2f48db08077049c2f4803b191200bc0cc8c1d1c4605e4632874518f5066609385e9007632240178e231456319444385e718e2322c63d86cf006900ee093803b0bd2387201dc179024e00bc7118199110e179c0c280350076068c0e08e05179a35420e0c127005e388c1e681c1152e18ec54d41a39c72072c546403b8bd200ec5a4419983321dbc3cb8127005e388c0bc89a319b5066666d8127005e388c0bc93ff16aa5a74ac94127824e05e60428d90824f386c710812702f2064402e88450f3e210c4028a5114a6356c265811b2192388a0bcc2691c4600d41938843100a135428b90c91c1d049e0938a29191a05e40c8805d10862114b5488050f3e388c6e584d523f105e613496a91c45049e093820d1c424c943b787970eee211402e819104d25b4c71141278142049c992876f0f2e0bd4b6995c71c460d6c1ae817928c5049e0508127033209a47114199979a39820c8c085023e075c68141798d12341a0b8c0051ad1021663180851c4202b4711866d02e20662042c1a301c200d4042819118c902160d180e1030a00d4042806d09820d0410381790b3a00bc711917f0ab2179c05b81cf1c7247ac59e8e4517c2086c1f69129238e0e0c07c41cf80da1304070803502f200bc71181a3040e06141e681ff001a070457d417980da13040d180e1006a081c101817904565cfc09081ce845717a46b44207952e38146a285e9139239d20d1d709010b068c0428e208347318c050820d2bc6336a042c06d09ca00d407081a3010a064663d8c71030a17a42f38c89191600bc1e6863b032102162f481a3010a080c72e8d0321262a62101c0e10bd2390a042c0e1030a0d141018ce9005e388c35085e71c8a0af45f08353010a2cf2101c1a3005e388c0708185006a01b426083cd03fe08ec9ad821b05e62b9a0ffca8d0c76179c54d41a381c2061401a8c65152e340470281a31cb507de2f48d02839f17a454c41798bd2397209bc2172e09047e18781d71b2a04dc0118287061e02840bc820d03ae578c6328c7f023e30d20bcc611025e182414c829308a625f209bc137061e075c050820d2bc6326a09bc6730d260c244224117a4d611742b940b387b608fc8cb4083822e00d409b808301663c6c0bc8f15080a4b047894179810602cc3058f1a816700d409b8409081e3c540598f12826f020c0b481cf0105045e0b4808280830abc02040b38106199c33497c6814f103c01a40a3881200d2041c083014e00d40598413022d020e0bc80a7006a02cc051857b010604da0bcd7db014d04de317817d2fa902ce05980a7006a028c32398091d421014751862727e24da411540b3814e00d4041862f1d4a10242078ea302fa3a82053c1371d4e028c3348665014e3a8c01a98091d42100c0598ea4826f028c0bc8137014e4fa479740a78146020c14e8577014d04de0bc80a30106199433481f7026e02cc787413782f204dc0fbc083014d04de33486670cca00d465b8023014605e409b844f0d62192c9228577007d05e601a80a30a62199c332866907b607dc08b8411080e32dc7998577030a081c14b4117806a199c33483db03ee028c3328179016715dc27340a38cce19a40598035022e028c1ed81f784fe104c2068f2a826f199c33483db1e5e4da46c58f00822f05b40418f0d016604dc3338669006a0f6c78984071e2a4da46c5800081673aa408b8e9b03ee3a9c256941301663a620fbc1370cca19a42c084e682f33cac796840b1d4104fe2e685ea826f020c317860f0cca199c2f5411782ae3a7a06dc3bd19d902ce0af8e9e812f03d44ef40838c52199c33285eb0c8e08ac33380b30c5a0b0c2ea809701de2194177834b067e020a04bc667012e00d43348ea51d46100cbe14097812e028e92286670cca34a42f54097806a199c334862d012e0f6c81e40978c5a00d4333866908163af2041c6670cca08a404b4035806a179c0414035806a3742042c5b7027d00d60bc854d0106036c08b8417014600d46e68dcb0106036c1068665033e5cbc6e39149189a02146e4403589d2313404185e91b9e028c08b838301b60ba41a98b19041a161c32f8675217e34b44b4826b03fe0bd49928de7006a1dcc3b6826110221b9c77a81f70479045e05182731af5028e58c80a301b616dc6bd80830bd201b4a1c835305d2213c048951f06d9028e58c80a3189a372404185e91b9e42fc10d827901064a9c66240a39b92020c2f48dcf01b604dc33290bf189a086c13c80a306ae562c1018cc48147045c14180830d3a0e2c8948eb901450a0e6e485391b99045e272808281ff08dcae69291045e0dec94d827902a60b5c16d860301fe045a139cc4d1a5a0d8c10682f52b8d036e04185e901b642fc6e78b19067a2de406d8dcf217e2c643de83f28407020c3428343123a15643c7912883a319d411b82f303670d9421c41a58cbe54420bcc5e90105036e06d8dd5026f020c2f4813681b7036c62641138b0e0dac17d8675046e2db4412877b0efe0fc440d84b10b85036e356808301b617a46e782b11631036e06d8083022605e465081a52e124cd20d2c99d010505e604185e91b9e0bd458c86ad29ba086c4844113810617a46e786ad174a0bd458c83751212537206dc0db02262c6404185e91b9e05e41c58a890405) (q (ReplayFast.packedGroup 6 0xb746c680231c1a5aa469f421980ca02841ab8296821b043462f409f813e00d2099cd49264a31a204fc06506a6017441d87d90ede203404f820d03ee145409985a904fa18fc10c413382664c949da427dafce317a12dc3cd06d101a6090806914220a84008406586be01920bcc50b0021035e478801080cb0a04032953501ad019613e8065174e09f403282a302f20b1c02e40d784fa01940bc805d108a1e7c1558785101a008c30886890c360ac40a484772ab6171c104825b06b65524a58974701ae16142cd812d078e16a45da8ba716f6086c1c6921b27c109f60bc805d05560ab413e83b9176a2e9c163d67d17b90ab609782b0855720ec02e8178854701945da427d987a30b4636836304fa2b320cdc01103362ffa140c59d050d09f699588450f3e38ec5bd427b861e35cc9c0424f8b3202820f3c1bf179226520cac20d013e38bc635821b166d063e262803481d70464075414182824eecb02417d840e08b20a0c6ad0e7a065439a873724ee1e74186827d072503ae64a932702e61db4377850c8177048464a409d9d9e0a5a044d1bd236e13b4870400f89ca05f40c780bb0556003c92081dd24722c7401a82c90c520224178868102d2079c171809d028203ac44e9212831f189c0bec5e92482179c51a8035055601b40ee923902d25644943835b01120bc409780110d4615eca0c89e105c6129c1db828127664c5a075cb0d1e861054206904f031e4672044c00f02fa0ecc9f39590801f0b1c0078627250d003e00786810bce286a007c035058e48e431682f105ce0224340800f006a0b9c16392390c5a0bc404480eb05560b3c1278ab481d70b9c15682f10d0209ec075857f263605041518303061209c4898840d22690c268c1840d15850c0e1518413080e2b0c138913885470a8c18182711f5a10147d542a39f1609c47d4427b855a0a8c1848f8b04f63d2a184c30304f63d442028f4c86073e342028f9085470a8c20984070e5a44e2151d04d081a0236898827b209502261568029011a022497982a3049e5d747a2840d0826063c82542c7ae120b9c34080bb0042154416342f185564f62010c02100690b9e0b49238828304bc2a9814081ab03546639650849f093c7fc82671506232c2028398817702ecac840cd843a033216dc311002d020e041931e85af020c1df42cd81060f92049c08301250b2e0418d86858f020c5c542bb81061c3a158c0830c290a86041972e853f020c394429d810652a20bbc08302ed0a6e041924e8533020c84642978106562a145c08307290a0e041889284ff020c3ac413d810604f213cc0832f7109ce041979284d7020ca86425b8106545a033c08300cd08f604183a08457020c92b42078106491a101c0830cb507fe64f82f51af107de04186b6807f11dca588849089e00fa0e7c1ad039e004c48181ad00265554031818d035a178c00981cf00c64b0ca3e868f000a139c0fb868f035a178c0e7800509ce004c03192c328fa00d40fecead2ab107de01a9469291e4d4c212804d149200820e7c1ad0d1e073c06e85e30b22004c96181f724c620a49a981fd20860fba0fbc5b32aaa422c0c641e38c4e0804a4741cf80c606b20e5c9f105f9070625c825a835b00ec1b383e8807700ec6ca8cdf035a0eaca178d46835b00ec0ee811e8347520c1f14113a94a06b201dc03b06c200d408981db014208340d184d50367578c68541a3814208340568361034624c468a41a3814208341b0948310761dbc919411383c600ec1b080a1041a578c66f4085abc633b201dc36118cd004604280111b2100be17e80348023318c0898011005e388c01d81a303a22cba0d1c1a3002100ee0418011022600bc71186a10076336cb848887030a02dc0d98bf92f660f920d9c113002200bc7118cdb2e12221c0c280350bce380c707966f0c76387a0d2c2f306ca571a0a9c3630191044e70e85e90023020c01d8e210226388c00883112f7a054c0d286151a05069663181131c4200ec71180112f7a5eec5e9415380763884187815302f307741f441538076044c7118e210022021433983111b6235a41ae968a824f01ecac141139a863884b548d91010b076c01d407b86ca1dc201dc03b000a05e403d80851cfe2d5c644970903ee179c73e81131c462f3c1558bfa822700ec002807b010a39fcb8481f70bce39f433e8b57046e322417981b302f10216631803b02f2021403d811316b65c240178ae71c460b1c9d981a48227021403d8113024e38cc15881531a0d049e0938153822601ec4e9808500764ab4a5f951b07e5049e089821b00f6341c04281270786292c711412780f6546a089c65f02f2021401d9709005e179c71186a10226341454d83732a21044e0178e230d4200ecb84808505624c441f940ff846e054a042c07b010a03fc6da8d23024e021401d807b1b6a5c2465d86ab005e388c2f38b0f1b66044c6d440ff81fe01ec71040ff8bd200ecb8486ab038203fc6198c1d1912179c5978c8b022631ea07fc0ff0347179c70f40ff83822cbc01d970903461a9c65480ff1ad10706711802f1c39068e01d970919b619d41b182f5033103fe10d80fe833308dc21c4171879a00d203dca7518c605c4050820d00f6380a0b8c03b02e2075c02e883b0142083463181918ede203496c830702321904194849082e300ec0cc803b000a) (ReplayFast.packedGroup 6 0x65e0018a7c832b000c63b419180062d8a0c6c00316e106060018be88293000c602414780062eea0a2c003182104e60018e368267000c6bc412d800639ca08fc0031d21046e0018e58822f000c6a5411380062ec2086c0031aad03de0018c9e81cf000c5cf40b58006295a058c003160502b60018aaa8143000c59b408580062fd203bc00316a1019e0018b8680cb000c518406180062b6202ec003152500ee0018b44802b3dd4058401388ee0042001c00300c2004a001c0030c45004e032803b00ba21143cf8843100a20ec3b78067002602b403b80150142083419d93251a4e357c08d8a548077004c03380ad023e000c00a8cbf19f2290c6898d0b29e6210c42288050f3e046a009c0150076004c50b806780ee005405a806705da33e2033c015016a000ca5d807700ce028410680e7098e0212073c0a1041a005449880db2889019e05a806700ee004c00a87030142083407384cb0365039e00a80b5034620ec3b780a1041a088c03b40b580ce01dc009801500ba20ec421876f100a02d438180a1041a4c9419d819f1abe132ca528010816b017441d876f002a019c03b868f016a29540ca9324816b017441d87d90ede005405a81451aa502d600a89272dee357a033c0b501ce017441d87d900ee005403380f714aa249c6af40f780ba019c41d876f00ee005499396f71042043452f40e7816a017441d876f002a01dc07380f7028a349a07bc05d10761dbc03b801301ee59f46a28529014208341c1830d023207dc14981ef2d4219541f7410d802a5aa452a40f79072485c00a81e11086201400a967d0a3e525c6af40e780ee00540a28d74816b005408f8cbf1a2a02d4b3e8cac816b000c00a94f31a2502664f893ad028d01de00a8c6700cb018c009c2870026000c01a806504d20014af388390fc63194636807718d2317c31c8c6080ef01940028c65006a01dc008832f18c101de032800518ca57549a997490c025874630406580ca0a1a034ca91024238f2032c06500d20854aaa80030142063403b95d5006a073c9a9805d2e9220ec300876f264a0c1c32081330ff6350203bc00500ca01a410a81cf00ba20ec3b7932513de039a034c0a1041a02640028077039e02b42c8805d10761dbc992830d067606e40348ba880ef001403b80a081330014050807701424b0c001868f066251f4273809926a6013404fd2370041026634784e701424b0c198800328fa00d40fe974880ef083400192c328fa01dc01a8269258616441f7819b0ab24d4c1ec804d03c621b2001c0030bc606b2001c68b0bda000c2f186d90c1e34a4141809f01360282033c0151caa02d46c6402387d6048444f400380460bfc2cb80030db209b453396f08007178c01186d901ee34a4307897500ba21043a7868b00ca02640fb81970466175401a806701360284001947b05aa18b412e806f05f9026e1c1828d040218ba033c3010cb21a3c29397ad084e028412784e700ce0caa04ccd290c1e008c3458597063a4b92001c6d901ee34a44ba802306020bfc05082a90132026c0018eff0776108c23281cb0069008e16880230b2e1a2c101810d0a8e03dc1418d2903ee028414e83dd1fad043604f86d881ef0a4c1ab80a0813f0a0c14c82930141008e2f180f70226008c661810c8047178c00a80230a72384a011c0230bc6027a089c5e300ba03dc0c2801526ca1b64130932d021b0054011805d10761e143b7868f1d163514632833b05ea5a7c0ca8db881ef165c345820308ce017441d87f3002a3a2400893b71a5203dc20e8a3909dd02d6b3e8d52813f005471840779ef20602032c01516662b340e7805d10761dbc1528af480c3018401185c480c31a3c16d403fa116004200ac07700c20054032809f06ae14b40a481db12aa366c6c78d97265620ec421880d100a18246c9961d0c023c0c05a803f025a0f1c9ef86ad292d02d66c995f51965027e0eb805d1076210c40287f3002a019403b8061013e067c00880b5149a35346a094470a821c0c2788d450996044a05ac01103ae017441d87f3022e31b46308a2317c6183204fc0a1041a334c6cd407780c2005403280ad187a5ef408b8d1c80c3018403b8015016a0192030c077013e005403283e91a823514bde84cb00c2293203bc09f00ee353204fc09f021a045e0eb80a114de0172086c0652f7a005204fc077013e00540328c6d016b285cbde81d6813f01dc00a806507d201744218845100a1e7c6368c6518c2046cbde8a2280ef4cac422879f2da64cac41d801500ca01dc14180a1185a08340c840779a8a00546a084cb2656210c4028539291a29340a48d4900ee0f1c09c86ad196501de6a2801500ca3504265932b1086201429c948d149a24fc15c89c4802b019400a83e90506075a00ac10d002a08640118065050601dc08b8c6c80ef017441d809f0432083405a880d002a01dc41c92170f0a045c61681df0ba616a208bc05d1076083405a876f15424c94526407780ca30f4550828314b5005602e883b0432083404f876f002a333461e40158432083402e883b00461dbcb658219021a0614336805d1076203410688450f3e210c40287d90ede0cec268807704b609f499283072fce24ec17c82f7079e0f2c00a87d5022d09f602e88450f3e122a086c219041a017441d876f0219086604f805d10761f6401a82190022))) (q (ReplayFast.packedGroup 6 0x8448594279811a4d52134cf57043241e20c0c0f7024202b201dc1950302085401d42638026050c25141fd83fa047c299812c846706e40e581390d4202da118c8b704223fe2113c53903265232030c79700c100d620d8034844b100c01a4219880e00d210bc40b0069084620680348413104401a407180e200d2039c073006907be209803483db0f2401a41e5880a00d20d5c4150069067e1f680348327132401a418389d21202008c50d002105ee288801082db149c00841438a4a004209fc523002104de33e928a8127024c3a4412f8d6a5492095c5e905b5043e02f810e81bf130c10840798a3a01e2049c2cf012501fe06f807e80c34d0403041158242469a075c0f30359039e404879f2682028206ec6a1012b017c09c408d8466086423b81ef2d42023404a868b043208ccaa3812a812b06e404a81b30cee0864119847703de14540e7811706d603ac4c940c586ca4d5a046c08d04d902560f78233025e04e2046c1ef0d5a00140b6828080834b04915804b02d601b402084912c1648da020d2c1012a02742f386fd0c5a4eac915801d02d601b412589f1006a17a403780c50082023407380350bd2131408a8d8c811b01b41f680dd160e13146c682d9011903761f695a91736445a046cb9317ca064c5be4041806a03741f68041098a2adc11f808c808344e48b6919f0082414206ecb67157e2d0c1e684c52099031659685e9012a02742f3862d25824eac0b5806d01ba3634062811597ce394410b82d90c3e445206ec0950bce18b49d5922b003a05ac12580dd01cf05a475540dd8bd2025404e85e70c5a1bf4915801d02d601b412580dd1c5a2fc401a92c119f208dc1e882d91b29037604a809d0bce48ac00e816b00da092c01a83cd1c2a01bc06e957727be204c3a88d8f026e2e5206ec23702d20002062ce3d17be3cf467340b39c2a2ae45a682bd159d02be0bd8c64813b02542f4805f0bce189c316922b275627c404c801d0032012c1218d1902d60eb496086fd015e0e0404e40af806a52441318ca520c6256204ec9f1013a05a41a8409d847e02cc8ee912d22be475c2179046812b1a141a1816b0d3d017e04e805f0c36031404a862724564a1cac8801927250256057838b012a017c30d80c52b0e548a062c09500be02742f48035027e1d1c0cf80e7110e0f6a04ac09d006a17a4062813f2f7a0f6c04a945501ce027402f834302d648e204ec09d01ba0a0409f826d0406045c0dc832d039502760628189013a018c35940af822a02bc0d64115818a17a408a83572a9e060c0a1805e8307031408a97bd006a07142808d8d295e145461e818324ce363a0c1c7e10eee3474992821b1611045634085e9027e08a402f861b015e129c0f2847506b6184476382090e8e04546938c45264a1db498a93e104c20f0415d83432001045605781e50bd2129c0f6811515e22ac41e99324822b02bc0f285e9022a06ac0c1929d176d06ae0f686810bd202bc0f28ec70a62129c01a8bb50772263c3f288130eee58849928643035634820f6c0af1879079609f8d96839b06e42f48c66838b06b42f48d94838730f46348c191e7a2dea0dec0610bd22b52062c05f018a186c344861104623b1c104835903ee13ec14f419f822a067c76384451491031602f819f2a6a184408a81bd0b8e292406241bd80be08c40cf8ec728c6073408a925b03d9067e344805e82db045c0508ed1037103566328d4515a6246202fc16d01aa017c3408115142505b6113805e81e3081c20c40e7838a008206ac05f0d023b1c2ab94632a6a171c07380d5015e2cc2073c05f0d023b1c2ab9463022a537c078952301ce070c1158b3081e309fca7340e780be17a4114868129be502ca3180e70c220454a9180f103861264598828b2d3605fc55a405f827e09b40dc80a1039e039c02f834701e6072cb0c87731022263c134828081cf04fca8040cb81ce032c00040e7842a017c073413f8c2e1a1c3c090e91a52165c7a4924504f102360469198822b003c0028281022a03cc50b94e904da161c141812f00221a8c0dc81b3035a065c0e7846d022e0bcc3e5817506ba1e1c1a64115825e00440078005050206e40d982b1039611b40e7821d053e04bc00886a3001e1a1c13682e1044904260dc821d039503ce08482e901e608aa084c0990136042417483db027e139c08a413f86a604240fb82e90bd634a4877980481330d4c084809906dd0456317813f0041026e0ed809b02120d4c174833f004e10840f285eb13be165cbb5409b83d2067c1a982e90212026c0b6862f0bd6185c2e681f70abe0d4c0488035022a21b424d828c82db026c0b681bc851b127cb4c839d28e106f698992cf08c905b60cf8109247e06f204dc02702da057c0f281db033e04242c7977f0bd6026c3d8944b094a194432a860f0bc24f6ca33409b8212183c04d8d28850f04840cb400380063932140c0031c5d0276001809c83ff000c0ff40cb8006032a040c003010109f6001880684db000c719425d80062b0212dc0031341093e0018d708467000ca8d411580060452111c003056908660018ee28407000c76a420180063b3a0fec003190d07be00195de83c7000c26c41e18006358a0efc0031905075e0018e0a839f000c67141cb80062f6a0dcc00318d506ce0018e16835b000c6cc41a3800638a20cdc0031415) (q (ReplayFast.packedGroup 6 0x17a4027869f0ca2005c00c83df093e5a641c1941528e1013e00188870bd2012c34d804f002e020c00c404f8006179c296852900da196424b817702d2027a025c04b0006013c0a1852900be2fac03688870bce17a44cf822900a20a74001913b228208440518f93008244fa028c5352cb9013e00181430a52017c5f588870bce17a49f9808704522b4c77991068097017c0018887028614b4294806d009617fca658b8d297a55dc5e88a150a6a064c3a1404b80061674036888702861a8c29485150bce0a741d381c31599006e2f38002803312842529569002e006c00c403b96222bac5b5921915a9006e00281870d6a18b40d84019a9721294ab4801900061a7c341815d003500660018019094a1a6c03182728033000c25086b52ad252e400b80190c9e1a0c2da801b00fa024200dc00300da008456583fe8033000c252869f02c6008400c829b02ed006600184a50d3e058c0108b29248a195c2fa40178006379400f8019094a012c00b85e707f9006600185e70006016c6f280550486013c00c801b0a5214b40a183d9093e0b5401d869f0d6a0a9c160806d258a04f402f862917d6221c0ab8acb03ce0a7c028805900ca019c29a80611b1e564c66c406780062fac03680671b1e33dc39095cc80cf000c0368af30a82071c255843b0316417a032c0651d1e34447358b6507223a2a032cbeb2cba3864030c19320be43dc0c5905680b3319402c85330a6a321202cc00300da0a5a02bd1fd240608447f3405180062fac036805118ca28745178a1f1466289c29c91a080a3000c0368beb00ae014453f40579b1e27ec51b8a5f07222982028ca7315e60d9451d403b80061a1434d9470802f016402b8051004218b412140058bd2000e00280630005001601d81ad0006001402f81390396005c0d981a3032e039c113405d8116023a00bc0170007017403097bd0005018608b809503720a04030821d007606b400193250eda485c17a836310662ef40b980770cee4a4c298854101ad018601d805d0372017c1408147022602140a2806103ba0522030c2f5063e21743b7810880bb00ec0d68197022e017c09c800306920d8c43181b30cee0c7c69b92930346050c29884e101ae07545d9403b80be00ea01fcfc5237608648e2403b83b60234001809b007608cc140403b8bc603cc136838b000600fc03092c3263a0ff4050803b093a059c0b28001005e02b43168627008601c403a814c8077017c01d800500060184aa2803f025620a40fd8057289e4ad496183fd00ca019c14480bd1d7252dc06b805d271d019e2d9802080cb017c01d80050006018401f812b01424b0c1fe826d2c8e176ca5b80d703fa019403340618076000c08083fd04da028403081b3033e096c19f912080c3000c01d800527e604041fe826d00c2032c040819f22410186001803b000a4fcc02f803f02020ff40b1815102ce019c0a1806080cf07f45f5807880c308f439181b2807f000c01d800504da00fc08083fd00c2050c13180a1016208f40b7833f27e6019c13340b184da06cc0cf825b224102b60338fbe80c3000c02f803b000a2fac0fe803f02020ff413680a100c20cfc03cc26d27e606cc0e7819f0669019e0cf81b280cb0cfc030c1b3033e471a01fc003007616cc01f92c32d9e01760689073138e51a201dc26d0006026c12e82810b0e000c04d82031d86023402f822324960a02001c05f000603dc0308c65032a02ec03c81de8007018402e800301e602ec0328215007605d40a4406580c20614603805f017624640998d4503c2093c11a406183d2000a02ec00303d201dc02f818d180e02ec0c281911bf208d2001c1ad03ae06e402f8003017601741ab81dd030a088c09c8153022d017600180bb00ba043c0ee80bb030a035202ec05f0446147402e8899123207fc03c81e080bb043c12e4003980e017c05d808d0162075c064800300c2019402e80671706050410a819a80cf1a8431e80b5031a02b426188fe80bb017c05d81810d420172032c05f028a09f48d3808480bb0234155805d00f202b2030c05f01ee019403386a1269a0182064c0b10372001412e808d050e02ec06e8b82816b1a84096400398ca017c08f86a1011a02ec0018dd9052902c60468c0700be02ec11180b10236044408640b180be088c60381b9011a02ec058882b0fb6032405a8a0f03c1032605d808d03724d5402f82230372023405d80c88163017c1118c070372023405d80b104f203260c0812106c6080406440b180be088c04680bb016a3514415800524ee0a04186821b016105d602f814500f20212075c2370d7d02ee05d8203021e02ec10180050346075c0dc82870552045a05dc1170176062402f80eb027206e414395ca8177065c05d80df82da0b3205dc0f3022e017c09c81d701be06e40d681a306c60a0c05d819681bf06e429a86ad0d560bd40318281035a037c0d940bb82ea02ea156c48f21960e92155c12102810aa6b9f81b2854b471c87184ed238109a61349076850f0a1c0eb41818302046a151c2f30cf210e2150d1a9043246aa14fc1bb2f190a762538ad3014a0c94054429983563efa14bcc3d18da564c60c428da3723f0c145c219238505ee0cf927a816b02d4090810c811f023c0bd41098372042418340d1889a41ca00bc05f002d031e06880c1018e1da213fcf6d216e) (ReplayFast.packedGroup 6 0x27e0048af08137002461440998012349a04ac03907b502460038a84811f001c500408d800e28f203dc0091b1d01de0049391159101d60048c132d0101ce0038a2480ab04fc2c1403d807a02348e1403d8012000c03a924500e6000402a84e300f60304215844f08a24bfc8e68fc314c646e401e8077034e463c27f85f880ef01d40db8076811b000c02a807b01824bfc7e1820d00ea138c1f38219051a07aca56407b800617a4001805500ea138ca56838324aa05ac017407782b242d2039c00300aa179c2d04055800617a4001912500ea139403b8ad300f63f0c039805501172b3c5a6821d15710156001800900ea1394271818509823c6478e808b0a6215ac6d5880100aa1f6449b85e7133e0a2a045d1cd010b14e403ec05f167101ce0018009224a01dc03d8fc300ea1394569839b0056095c000918f05860bbc02f8eb900e6029203dc16b00e901de892807500f6463c03b816b1f8501de12b807680f7000c03a85e705ca05ac001807509c601dc1cd8001049200c49cd806680ef000c03a84e3010901d600185e7239601dc03d80751f8501ee03b804b07fa0304bcb4077a386472c1088fc303ca27e48dc407583de4b148dc40738a724732038c217227101b6108918c8073138c001403589ca000a014c019258a4ef2007c0091b1e268c60d40079c0200a4003800f0012381435c818503263294a61400f80be000c0048d8d005233cc63c82f3168e17a4703821b194a571a003c003001e001c5a38003001200a4007800718f23294001800f19e600d409b85e71cad00d6001877b0ede4ffc2f48e06800f317c700803900da009c00480031b1a0dec2a0813f0a620bcc1b2867709ca160c03d84552aea268c21c87990f2a094c3be87bf000e525425b803480db00e459580091b1a019603d93fe8073335c014c009000638046c6802900be2d1cb848e05179a2bda014c00300525c247024029800638040c9805f0bd2179c014948d1002200c3b787e70012064c6c68e07007231e45e68c2e8073086c43483071aaa067c4c2402980be14e47064027800617a45a0400980060d14004400d833e5ca2004c003001201c41b8818500da13040068029004e381423482ac8053003400185e90006019402f8009044201c41b881850036076c03e806d098200e423480290fae1f8c03a80890a7201cc25d80b7033e2d9a03aca0d2dee2c12039c0030fc6485c004807106e2061400d807d00da130403b80890a721af45578abf0b723c8a01cc003003601f4004805f044201c41b881850071019600181db00fa002402f822100e20dc40c2801b0eea1f7c002802900732d0c5a38b4100ee0af455b4029800601f403684c100c90036001800900e2076c03e806d0982280c59d8af9001a05c4011c0051699002600185e90006002400d81db00fa01b42608071007201cc0118075078e4b144d6912102524184014819f154a08ec7284075800600e400d806d02d60122011c00300fa0dc403880fd00460c2a024c08b223d008e03e8071004500e6001801b00e20dc40c2805f03b608a44b894ad0706026449780f904d200a402480771041002600d81db00fa01c41c5821b001202341148971295a0d4c04c82e9125e41dc7de92c9231600e403a8000811b01f410d800900e20f6c88f40098006006c03683c7001205ac045c3c71f12022c104979f224901ce00d81c88013006c1148383013203e4004802e80d305c4098404983d201f403880491c0900a603e807100d1009e0f481db00fa01c459f4009800601b401381db00fa002402f822100e216040c284550cc613042f485e70166023c01483a30a7215c440087d900aa019649b90c702e2281a02acab70bfe2d02014c07d1a8a281417a8090804f000c1a9800900e201b42c0818500be076c26085e705d2009c313835b2f3e019400185e70bd201444b9823f2a3e2da48da4009800601b42c080f500be076c00486270bce009c11581bf025e2eac1c4815904b217d2004c0030bd2000c2f38003045201b40b581d301ea18b4004969b175a0b3c01486fe8013000c114979f00be074c03685810bb605840ac816b03b61a6431686272d36038c0049099075201544f2843f01f606d415f8107011a0c3c19b813b04ea177438e8073260a3e247d7928503e50236114969b13ca01f4038824b003a4e6c4b6808b011a05fc10d812117c9023e02f81db00fa283458282f5011d0246001807d00da13040388e0515a61c52047c00300fa01b42608071014a1c545a3408d8452076c44f808a80830104001408ba242447c10c8f88811319d433b8e14810f05c4866408587b608fc8dc4083880200ba040c5330a8238aa03ec0030bd22b340388c5f0006179c02f808100e20dc4632818500da1304041807c80f319dc03c408398c2000c02f837118ca01c40c2834500da130449b87dd102220d4636807716f5020603885d318cd01f663f8c97193653ec03cc53902f501de001806d0982009c1ad94c280e30384001404f809e0222033c3fd005d019670a8b6129862dba031d2c52f3e46a410491ac80c33db47df80371d2d016e02d80611f9a07bc8f0406183ca08647e8405ba3b63f2c10891d680b33eec8d7821103de46ac96291a880ab3eec88e8257231101461228002809f2c7c10c82a48097000c2f383fe8033000c35a88870096)))) (q (q (ReplayFast.packedGroup 6 0x340798073000e2a1c0e88a8a801b0074260800d05e6003cacf808700a9003e00780691cdd003e03d80ff1c29003600e84c118ca012c044804d02e2124c3eb87e1242e1f8c3cf800f003a1304afe8539001a0352026c0cb0e8a31fa025cc9d190a326c11b867d033e283ca2982408077002c0c2801d0982023401d8c651836017c8d3804a807701a401d805f1a2900ee034804d00aa045467c400b830a0074260808f00be2ce401d817109261f843bb800b18ca2b3c03b89d68003006c0198185003a130402c800100c2023c031806d0242319456780d10e8a01f2036ca0314822824503867f033e05c4042927a80c727dc56240618002061400e84c100be018404680db02e2018c0368c65183601e4613406d82e204840818a41147e291c3f2819f0cee4dba031cc2302422912030c2371c2a02bc072853900c21d1406a406186f603f202cc033025a093202acd0b2b3a3992026ca911486567c54e404b811a2ce46138d15287a01a2021c0631f7500fe8d48225235500ce01a801c80570a847dd401d80560074030402b8c5a00aa00ec033008600ac316801b2f3e05dc025801d033e00140208229007e0f6c9e9816704961c8c59a401d803a01ec021802b0c5a02d4328801b2f3e05dc0028041045200fc990809315ca2ae456781271699012e021802b0c5a02d4328801b2f3e05dc8e280590096001402082290126022c890404b8056006cbcf91c7238a02d43288177003a12b42a090b30afe533c00840338af600ae00d8005007a05d402680b50ca2010c019806d005605dc00e81130152046c1b2804b047e0f6c8d491bb2626028c1ff91b4805700f40ba802b009b01840bd9435029500ae01e804302ea00cc0368177003a0014054811b00560154b1c837b02862e12019d2ff2a8a4b0ca27804d01da00ca036d1270146029c89092c5223d0156298854100a9012e00c8fff094612842988119078e564c5628aad15da0334575404382ee010a01bc00101b200dc08f40438036010c020803d00da060407794350146029c025406d800a02940368060814b4bfc02680ed045901b6020862f090a082a021c01b0086044c0ba803d2f3e00fc002862d0c4e02d40308f070ca2118409a83db27a6106406e969b029d010e0218177028a5dfc002801b03f205544f893f7202e20c401f404382ee010c169405993e200fc0b0816e807f04c401f401d80b2007405a81010301016600e80590c5a00f202cc01b003a029c051817501de50d4025d23528de46d200ec01d0087040405a401d800a044c00e8c9d014a2ce405a80610ca2193c084976b0096010c16c8c0f05060b1406e811f2972059402c92c10079010e05a864f022600747498b39193a042468b976b00964ffc3b9874f04364644036825e803b044c59c80430186034c05f81131672001402580b50212092c4af93d3003a48d409884868187030c1268177821202d2061c1131672010e00082370086044c59c8005008202d40848cff184e34540cf821b0c5e2ca475691208087010c31381750079010e0898b392d3600dc00281d8806f000402180370b7a522a030c06102f6010401e80c30297028c05380b50212044c8da804b262605da061c9f900c305ec0898005003602d40ba8651021200f4313979f02624fcc53380512c8e4f4cb4c800101ae00646f285db029608b4695805902f209fc030969b0626084459c80c3238d024e03d81132d36547c04982d302fe01645ca836517ed05ee00d818102f6189c594803d238a05d411289f923750606316803d02ea03bca1a92352376007c11289fc82f706040ba803d2f3e00fc05a810902f6044c9f98a6700a2591c84e80190c8a035c8038aec83030104317417ba14a257c243417582f605d49628299238905ee0bd80a703563ef20bdd1bb04123f120bbc0a3236a114422791bd206215a471541758146085c7e2416fa64200f20b3c0191b7d04c60988fbf03de46d2098c1e504223ef202bc15d00ae02040984165a356028c8d7415d82ca05740d580a31f9905967e791df0422479a064c07518e603220aecfd1042e47820a9c15323c2479c11291da82a7054c8ef81e523b1054e05380a323ad03f6079812101f904e60a9815d027204f20b0c1ab01463efa0a0c00527a504e610c8138825f05040978ce482bb07940f78fb282a73ec48cc8211233503b601880c124aa0014076405780ae054c7f080a31fd1054e0d5821723fd03b607a80ed27a600820a7c13300b105360038a86829344f41089136822f045c0b88128828f0064200855d08f212820a2c01b12ed00260048f248077002401d409d80120712001c09d0005050e00481c28283002413d413f801206a209ec14f000504ee00482b682732c8c001413380122b82035c06b000504c60049490825f00246b9412d801242b2095c00915bd04a60048958823f00243a9411b8012129a08bc0091949044e91c800282230d0c001410f8d36000a086c69900050426342800282031a0c00140fd8012298207cc009196903de0048b1081e700246c640e78012296a071c009187903860048d9681bb00241c040d780120e1a06ac009188d03460048ac88197002462240c98012312a05ec009197d02ee0048b12816f1a7400140b58d3e000a059c00916ed02c60048bb8815b00246e040a58012370a050c4df0005) (q (ReplayFast.packedGroup 6 0x15c01a845500f638540ad8cff1aca3aec59c4003825e0374009801b1c2a000c00d84830a5202840b38029003e15ec00c401f8036028400f40198056098c254891f0216008401180310031008e8f291e909da43b2010c1bb004900660f187eb0e36006410891e321765d6483f40199fa63dbcbac8f58800701ec6a28cf71cd6598c00196728027008406e802d005e006400984a10952196416580328027008c1fc802d003200bc06e803b04d600d4009805d04c6050445e403597d602047e991e90422478a011c0dd004500ce861805a8047028400d857b02ce2bcc22181468043037401c801b003f00a4018815c8017006c00580011c59002e0008b3500020384005800100ca31a200bcad70176049c55f40118036344a005c00100363382000c0050b6e000c00e8011003e00bc016860107c2000400c81f715c6002c11480f10526421a005c02d003207dc03782310c5a002c011969901520a3c2fb914d0caa005a000c003003a2b8c00e8011003e16dc037802d0d720084a568033001609543168000804318042db801d0022007c1f0806f005a08c43168020806701bc4af80dd00b6045c8b3821122d1008e0a481ab00e1007e2db8034802316dc01a80050c021ae4001801d0022007c01980dd0b6e180405481331e063f341258022806700b4020862f286a03740998152803f004400e802d0c02007c00280410c5e50d435c80dd02a604a410d8074803f0014008801d000616dc35c8601003e02f40548f030496037442b8032803f004400e80030d72086c05485b70c023c0c12580dd019200ca008c011003a3ab435c8005045216dc4af802d0c023c0ca2494d901ba016c7ea801f022d004600e802d006216dc008920f0496093410280ed019e0aca01ac3ff0e96031a019cfcd004716f47cc40119f0616f47c6400380460044300800501960c3c33a85b70d72034409f803301663c0c12580dd00ea026c397802d0efe458c40d82410422028c7cc800322c100ce466819f00f5008e00880230cea06f411b8365000a30d417d843880470d9400886750cbe161c0118033071e1e5c1f88ac68067197c2c3802300660bec11b8365002219d4618819f0b864c3c40e40338cea1a84416877b2d19008e1b280110cea190c0cc864306ca19d494b959309662b3a008c6750d42198c17980110b0e008c1b2803e80470bcc33a86a10cc600442c38033105a1decbb7822f0f9a1e1c170876d0e76008c18786050c0204ac04f8315062e5e849929327047216f407d826104ca087c2fc8755083a091c0f683b0806700b4011801105e616dc233803501e6006403d84a3094211bc2388119006e0f1c96290b10232161c33a8ef50b52087c109819f006640dcbd887730eda091c40d93150eaa170c0fa97a1013d010e05c9574807f55c4a4a9593071e1e5c41684b3008d00f60b88587031e11a432986ad104d00d6234807a804700fc008c6b900460044002826f05e60c3c08d80f7060e1db43bc8129026d0046002830f0d7203741b2802305e62ef413786750b6e08a457f803524d216ec2de8043007a0044130912f005e0b5ca9e404386ca1e0a008c36505e62ef457f8663061e1a84417902d007a05cc3cb827104ee20b4acb97bf08ce13ac2988515002100d63bd877d0ede1e143cc902d2ae9008e3028601004608dc0218005061e08dc17986630cea16dc35c86a101623c0c125809902521cbc16f877b0ede1e14aba96db006a5e84b96820f04c209940d785f70eaa1614082882c806b0c3c35c80dd025200d485040238046001407b402380460d9417986630cea1a84ab89269292a16ecac984b3105a0312023c07b008608dc596404386ca0a8a01fc587034100f657580f724222bfa000c139000100ee1488000806f0544000403582ae0002019c163000100c60b48000805f043c000402d816e0002015c15f000100861ed800a803f0064254401d8222000200ad5930b0e0d941c782f30cf2198c35087970f3220b43be94950966280a007c0e7034a288a006ca2313fe086c53c400b800202dc010400180be007401a8000801305c471840018036001400680f5001a1194000801d00160034316979f001200e408484c101a611040288049001e5a6ca8f82490576041c01680310306005400f8fbf1f8204f4428975f29a1007e10c8257231900567de82572315003e00e800b001200e4006805100921114215862d0c4e5e7c22a823f167202ac7de91bd231646d48df860500fe067c29e8b4a801b00740ac801d001600e400683ff00a200ba006c00101a604ec035400b82d60072004c00500020e0c00e81092a76005401c94ad07fa00bc0ac8001021218b411480f50016081c0be800d066604ec04b804700110036124951f008e04b2005c0011962544c38640018036002c000800d00be0374099804300550036002809500390006019800100160014006800f04520e0c1668053003e00dc01795650c5d00de02f803314ce591c9d8862701ae00da00fc16d000a014c175806727622eacb59819d009d003e002801d012a00cc0058005001a5a6c316801d021a00bc16b83fc801b093412580d314ce00c49e980828017007401c800507b6010401e805f001a48d400f83fd01ba002a006c03d01824b3c1ff800b825e00fa000c01d00720014019818500360004005803b00be) (ReplayFast.packedGroup 4 0x64006808c8013000c0488015003e0074007805f00225cc4010876d0012485c00593ce8023000400840218002007c074846900363852007c01d14860084006c00d001d008e0018001029a007c59c8a0915da048490c40158002006c07040018002005404e4001800a0002010c05f154d000600e801f004200540118001004a337a011c01500be38c2010c027002a007c011807d000a008400e8aea8043001446080f7000209bc9e7929110ba1dbcb989037140e011408e80df024a11ac0104027803a009c03e8015003e001402f8c0d015a2f3c68a4027802a009c0028b32804f00140138015003a337a013c001002a007c17982372e420272012c2f306ca03aa011c003004e0056001801501e6008c000801f0cea009410d92531a7d009600180151655008e00a800300be383200ac01d00be005467280010cea007c011821b002a03e49298ca28047005400e8ae2802b161c00f8171050a008c0128001005201ec55c802108d6486406f8121002900a608188170c6d00960b8858700be2ce410d8042804719f400f82f308d200f411786ea804300043e69674803f2b340e6805f18da00742ce800b01c6006c60c93cf10be206431b8c688033000c0038a8a802707c40e0400380be0074097801b0006159406e8039006200ac1318beb0052))) (q (ReplayFast.packedGroup 2 0x1a8400e801f00022bb446482f3243219e4aca93cf25225c8400b8123023a0abc42e80df0026146423585890609000e00f80150002002402f801d000e006c0018025024201a401140258002007c5048a4500ca2aa2001c003273d00860018cee8033000c728400f80062d0a006c0031cad001e001801d000e) (q (ReplayFast.packedGroup 1 0x3c03280208007017c0008e35003a007c00a80010016000c5b3801105e6565494882512e41000e00e800b0006007c00a8171000e01940008ce0800f) (ReplayFast.packedGroup 0 0x50036007c00a80010006006402f800d003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37185 : (runProg 6 (evenMask 217) (s37185,get4 s37185 0) p37185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z6895,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4911 u84 84),Z7837,(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z5292,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4079 u38 38) u102 102),Z7145,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R Z5012 u107 107),Z1095,Z1095⟩,⟨(R Z2131 u107 107),(R (R Z5385 u90 90) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3045 121),Z5827,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u90 90),Z7493,(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5110 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z5481,Z2330,Z2330⟩,⟨Z3375,Z6434,Z3375,Z3375⟩⟩,⟨⟨Z647,(R (R Z4515 u38 38) u102 102),(R Z7649 u28 28),Z647⟩,⟨(R Z1601 u93 93),(R Z5200 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u80 Z2498 80),(R Z5590 u100 100),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3579,Z6775,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3821,Z6955,(R u65 Z25 65)⟩,⟨Z887,(R (R Z4940 u90 90) u100 100),Z887,Z887⟩,⟨(R Z1897 u53 53),(R Z5321 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2865 117),(R (R Z5730 u38 38) u102 102),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4127 u84 84) u90 90),Z7218,(R Z296 u102 102)⟩,⟨(R Z1124 u118 118),Z5040,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2183,(R (R Z5419 u93 93) u100 100),Z2183,Z2183⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5998,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z459,(R Z4336 u107 107),(R Z7524 u28 28),Z459⟩,⟨Z1373,(R (R Z5131 u84 84) u100 100),Z1373,Z1373⟩,⟨(R u62 Z2367 62),(R (R Z5512 u93 93) u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,(R Z6555 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z686,(R (R Z4551 u38 38) u102 102),Z7715,Z686⟩,⟨Z1643,Z5221,Z1643,Z1643⟩,⟨Z2567,Z5610,Z2567,Z2567⟩,⟨Z3620,Z6814,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z6996 u28 28),(R u1 Z41 1)⟩,⟨Z941,Z4959,Z941,Z941⟩,⟨(R u71 Z2007 71),(R (R Z5343 u90 90) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z5760 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4165 u84 84),Z7265,(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),(R Z5071 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z5438,Z2242,Z2242⟩,⟨(R Z3234 u64 64),Z6086,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4383 u93 93),Z7561,(R Z518 u12 12)⟩,⟨Z1427,(R Z5151 u84 84),Z1427,Z1427⟩,⟨Z2413,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z2413,Z2413⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4599 u107 107),(R Z7748 u28 28),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1703 65),(R Z5248 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),Z5642,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3656,(R Z6842 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R Z7085 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4986,Z1023,Z1023⟩,⟨(R u120 Z2064 120),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z5794 u107 107),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4219 u107 107),(R Z7354 u28 28),(R u7 Z341 7)⟩,⟨(R Z1206 u56 56),(R (R Z5090 u84 84) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2281 76),(R (R Z5459 u38 38) u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3324,Z6214,Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4443,Z7600,(R u80 (R u76 Z585 76) 80)⟩,⟨Z1556,(R Z5173 u84 84),Z1556,Z1556⟩,⟨(R Z2452 u107 107),(R (R Z5554 u93 93) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3533,Z6744,Z3533,Z3533⟩⟩,⟨⟨(R u80 Z799 80),Z4666,Z7778,(R u80 Z799 80)⟩,⟨(R Z1762 u100 100),Z5269,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,(R Z5671 u100 100),Z2665,Z2665⟩,⟨Z3715,Z6866,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z6900,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4916 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,Z5298,Z1823,Z1823⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z5712 u38 38) u102 102),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),Z7154,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),Z5019,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,(R Z5391 u90 90),Z2151,Z2151⟩,⟨(R u121 Z3057 121),Z5841,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4290 u90 90),Z7501,(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5116 u38 38) u84 84) u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2339,Z5487,Z2339,Z2339⟩,⟨Z3385,Z6478,Z3385,Z3385⟩⟩,⟨⟨Z652,(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z7688 u28 28),Z652⟩,⟨(R Z1605 u93 93),(R Z5207 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2515 57),(R Z5596 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3594,(R Z6796 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z6972 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4944 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1919 u102 102),(R (R Z5327 u90 90) u93 93),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z5736 u38 38) u102 102),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4139 u84 84),Z7224,(R u7 Z304 7)⟩,⟨(R Z1128 u118 118),Z5050,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2188,(R Z5423 u93 93),Z2188,Z2188⟩,⟨(R u62 Z3182 62),Z6018,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 Z467 76),Z4343,(R Z7528 u28 28),(R u76 Z467 76)⟩,⟨Z1379,(R (R Z5137 u84 84) u100 100),Z1379,Z1379⟩,⟨(R u126 Z2386 126),(R Z5516 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z6598,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z693 80),(R Z4556 u107 107),(R Z7733 u28 28),(R u80 Z693 80)⟩,⟨(R Z1654 u128 128),(R Z5225 u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2584 u52 52),(R Z5617 u107 107),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3635,Z6821,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,Z7003,(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z4966 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5350 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),Z5767,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4169 u84 84),Z7283,(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2247,(R (R Z5445 u100 100) u107 107),Z2247,Z2247⟩,⟨Z3257,Z6114,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z525 76),(R Z4399 u93 93),Z7580,(R u76 Z525 76)⟩,⟨Z1461,(R (R Z5157 u84 84) u107 107),Z1461,Z1461⟩,⟨Z2426,(R (R (R Z5537 u38 38) u93 93) u102 102),Z2426,Z2426⟩,⟨Z3505,(R Z6721 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z4618 u107 107),(R Z7753 u28 28),(R u71 Z748 71)⟩,⟨Z1715,(R Z5252 u100 100),Z1715,Z1715⟩,⟨(R u116 Z2643 116),(R (R (R (R Z5654 u38 38) u100 100) u102 102) u107 107),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3668,(R Z6847 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3927 u100 100),Z7100,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R Z4994 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5800 u107 107),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4231,(R Z7359 u28 28),(R u71 Z363 71)⟩,⟨(R u120 Z1223 120),(R Z5095 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2295,Z5465,Z2295,Z2295⟩,⟨Z3333,Z6278,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z4469 u38 38) u100 100) u102 102),Z7608,(R u80 (R u76 Z589 76) 80)⟩,⟨Z1563,(R Z5181 u84 84),Z1563,Z1563⟩,⟨Z2459,(R Z5560 u93 93),Z2459,Z2459⟩,⟨Z3547,Z6751,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4672,Z7791,(R u80 (R u76 Z803 76) 80)⟩,⟨Z1767,Z5275,Z1767,Z1767⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z5678 u100 100) u107 107),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3722,Z6878,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z6921,(R u1 Z16 1)⟩,⟨Z868,(R Z4923 u93 93),Z868,Z868⟩,⟨Z1831,Z5312,Z1831,Z1831⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z247,Z4099,Z7176,Z247⟩,⟨Z1105,(R Z5023 u107 107),Z1105,Z1105⟩,⟨Z2161,(R Z5397 u90 90),Z2161,Z2161⟩,⟨(R (R Z3092 u52 52) u64 64),Z5852,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4311 u90 90),(R Z7512 u28 28),(R u65 Z428 65)⟩,⟨Z1355,(R Z5121 u84 84),Z1355,Z1355⟩,⟨(R Z2346 u125 125),Z5493,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3412,(R Z6534 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4527 u38 38) u102 102),(R Z7693 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5211 u38 38) u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5600 u38 38) u102 102),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3611,Z6802,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,Z6978,(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4950 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),(R (R Z5742 u38 38) u102 102),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4150 u84 84),Z7245,(R u7 Z310 7)⟩,⟨(R u7 Z1137 7),(R Z5060 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2200,(R Z5429 u93 93),Z2200,Z2200⟩,⟨(R u126 Z3205 126),Z6031,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4350,Z7539,(R u76 Z481 76)⟩,⟨Z1386,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1386,Z1386⟩,⟨Z2401,(R (R (R Z5523 u93 93) u100 100) u107 107),Z2401,Z2401⟩,⟨Z3451,Z6626,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z719 7),Z4567,(R Z7738 u28 28),(R u7 Z719 7)⟩,⟨Z1680,(R Z5233 u93 93),Z1680,Z1680⟩,⟨(R u116 Z2590 116),Z5626,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3642,Z6831,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7018,(R u65 Z66 65)⟩,⟨Z971,(R Z4971 u93 93),Z971,Z971⟩,⟨(R u71 Z2022 71),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z5774,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4187 u84 84),(R Z7322 u28 28),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R Z5449 u100 100),Z2254,Z2254⟩,⟨(R (R Z3261 u125 125) u128 128),Z6134,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4422 u100 100),(R Z7589 u28 28),(R u76 Z575 76)⟩,⟨(R Z1472 u30 30),(R (R Z5163 u84 84) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2435,(R Z5543 u93 93),Z2435,Z2435⟩,⟨Z3515,Z6727,Z3515,Z3515⟩⟩,⟨⟨(R u80 Z788 80),Z4642,(R Z7763 u28 28),(R u80 Z788 80)⟩,⟨(R Z1734 u38 38),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2647 116),(R (R (R Z5658 u38 38) u100 100) u102 102),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3691,Z6852,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z157,(R Z4051 u84 84),Z7121,Z157⟩,⟨Z1077,(R (R Z5002 u38 38) u102 102),Z1077,Z1077⟩,⟨(R u57 Z2099 57),(R Z5374 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),(R Z5810 u107 107),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4254 u90 90),Z7379,(R u71 Z367 71)⟩,⟨Z1235,(R (R Z5102 u84 84) u93 93),Z1235,Z1235⟩,⟨Z2318,Z5471,Z2318,Z2318⟩,⟨Z3351,Z6370,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4478 u100 100) u107 107),Z7623,(R u76 Z596 76)⟩,⟨Z1579,(R Z5192 u84 84),Z1579,Z1579⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5570 u93 93),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3566,Z6756,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),Z4702,Z7800,(R u1 Z814 1)⟩,⟨Z1787,(R Z5279 u107 107),Z1787,Z1787⟩,⟨(R u117 Z2761 117),(R Z5686 u100 100),(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3733,Z6887,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,Z6931,(R u65 Z20 65)⟩,⟨Z878,Z4931,Z878,Z878⟩,⟨(R Z1842 u52 52),(R (R (R Z5316 u38 38) u90 90) u102 102),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 Z2859 120),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z287,Z4120,(R Z7205 u28 28),Z287⟩,⟨Z1113,Z5030,Z1113,Z1113⟩,⟨Z2171,(R Z5406 u90 90),Z2171,Z2171⟩,⟨(R u116 Z3105 116),Z5958,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z440,(R (R Z4328 u38 38) u102 102),Z7517,Z440⟩,⟨(R Z1365 u28 28),(R (R (R (R Z5127 u38 38) u84 84) u100 100) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),Z5508,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3418,(R Z6549 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4535 u38 38) u102 102),Z7705,(R u80 Z680 80)⟩,⟨(R u80 Z1635 80),Z5215,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5606 u38 38) u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3616,Z6809,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z6988,(R u1 Z37 1)⟩,⟨Z932,(R Z4954 u100 100),Z932,Z932⟩,⟨(R u7 Z1993 7),(R (R Z5339 u90 90) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),(R Z5753 u107 107),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4155 u84 84) u107 107),(R Z7254 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,(R Z5434 u107 107),Z2209,Z2209⟩,⟨Z3211,Z6050,Z3211,Z3211⟩⟩,⟨⟨Z512,(R (R Z4375 u93 93) u100 100),Z7548,Z512⟩,⟨Z1391,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1391,Z1391⟩,⟨Z2407,(R (R Z5527 u93 93) u100 100),Z2407,Z2407⟩,⟨Z3458,Z6654,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R Z4590 u107 107),(R Z7743 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5241,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,Z5632,Z2625,Z2625⟩,⟨Z3649,Z6836,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,Z7035,(R u65 Z70 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4978 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2048,(R (R Z5358 u90 90) u100 100),Z2048,Z2048⟩,⟨(R u121 Z2963 121),Z5788,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4203,Z7336,(R u7 Z335 7)⟩,⟨Z1193,(R (R Z5086 u84 84) u90 90),Z1193,Z1193⟩,⟨(R Z2265 u12 12),(R (R (R Z5455 u38 38) u102 102) u107 107),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3319,Z6190,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4434 u107 107),(R Z7593 u28 28),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5167 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2448 u107 107),(R Z5550 u93 93),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3524,Z6739,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4651,Z7771,(R u80 (R u76 Z795 76) 80)⟩,⟨Z1758,(R (R Z5263 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2655,(R Z5665 u100 100),Z2655,Z2655⟩,⟨Z3708,Z6859,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z164,Z4063,(R Z7130 u28 28),Z164⟩,⟨Z1086,(R (R Z5006 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u121 Z2117 121),(R Z5381 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z5821,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R (R Z4266 u90 90) u100 100),Z7396,Z387⟩,⟨(R u57 Z1245 57),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2322,(R Z5475 u107 107),Z2322,Z2322⟩,⟨Z3357,(R Z6411 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z620,(R Z4494 u100 100),(R Z7633 u28 28),Z620⟩,⟨Z1589,(R (R Z5196 u90 90) u100 100),Z1589,Z1589⟩,⟨(R u80 Z2487 80),(R Z5586 u93 93),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3572,Z6761,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4907 u84 84) u93 93),Z7814,(R u65 Z840 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5285,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z5693 u100 100),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3741,(R Z6891 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z6896,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R (R Z4912 u84 84) u107 107),Z7843,(R u65 Z851 65)⟩,⟨Z1819,Z5293,Z1819,Z1819⟩,⟨Z2842,(R (R Z5709 u38 38) u102 102),Z2842,Z2842⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4080 u38 38) u102 102),Z7147,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),Z5014,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2136,(R (R Z5388 u90 90) u107 107),Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z5831,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4278 u90 90) u107 107),Z7494,(R u1 Z401 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5113 u84 84) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2332,Z5482,Z2332,Z2332⟩,⟨Z3380,Z6438,Z3380,Z3380⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4516 u38 38) u102 102),Z7660,(R Z649 u93 93)⟩,⟨(R Z1602 u93 93),(R Z5201 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2501 u128 128),(R Z5591 u100 100),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3589,Z6793,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3823,Z6959,(R u65 Z26 65)⟩,⟨Z897,(R (R (R Z4941 u38 38) u90 90) u102 102),Z897,Z897⟩,⟨(R u117 Z1909 117),(R Z5322 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2866 117),(R (R Z5731 u38 38) u102 102),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4130 u84 84),Z7220,(R Z297 u102 102)⟩,⟨(R Z1125 u118 118),Z5041,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2185,(R (R (R Z5420 u38 38) u93 93) u102 102),Z2185,Z2185⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6002,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z460,Z4339,(R Z7525 u28 28),Z460⟩,⟨Z1375,(R (R Z5132 u84 84) u100 100),Z1375,Z1375⟩,⟨(R u126 Z2377 126),(R Z5513 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z6558 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z687,(R (R Z4552 u38 38) u102 102),Z7723,Z687⟩,⟨(R u80 Z1644 80),(R Z5222 u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2579,Z5612,Z2579,Z2579⟩,⟨Z3627,Z6815,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R Z6997 u28 28),(R u1 Z42 1)⟩,⟨Z942,Z4960,Z942,Z942⟩,⟨(R u71 Z2010 71),(R Z5344 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z5762,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4166 u84 84),Z7268,(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5072 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2243,Z5441,Z2243,Z2243⟩,⟨(R Z3235 u64 64),Z6098,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z519,(R (R Z4387 u93 93) u107 107),Z7567,Z519⟩,⟨(R u76 Z1430 76),(R Z5152 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2415,(R (R (R Z5534 u38 38) u93 93) u102 102),Z2415,Z2415⟩,⟨Z3500,Z6717,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z4600 u107 107),(R Z7749 u28 28),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),(R (R Z5249 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),Z5646,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3661,(R Z6843 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,Z7088,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z4990,Z1044,Z1044⟩,⟨(R u120 Z2076 120),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z5795 u107 107),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4224,(R Z7355 u28 28),(R u7 Z344 7)⟩,⟨(R Z1207 u56 56),(R (R (R Z5091 u38 38) u84 84) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2284 76),(R (R Z5462 u38 38) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3325,Z6218,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z586 76),Z4447,Z7601,(R u76 Z586 76)⟩,⟨Z1557,(R Z5176 u84 84),Z1557,Z1557⟩,⟨(R Z2453 u107 107),(R (R Z5557 u93 93) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3534,Z6745,Z3534,Z3534⟩⟩,⟨⟨(R u80 Z800 80),Z4667,Z7779,(R u80 Z800 80)⟩,⟨(R Z1763 u102 102),Z5270,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z5672 u100 100) u107 107),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3716,Z6868,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z6918,(R u1 Z13 1)⟩,⟨Z859,(R Z4919 u84 84),Z859,Z859⟩,⟨Z1825,Z5301,Z1825,Z1825⟩,⟨(R Z2850 u56 56),(R (R Z5715 u38 38) u102 102),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4087 u107 107),Z7155,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),Z5020,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2154,(R Z5392 u90 90),Z2154,Z2154⟩,⟨(R u121 Z3059 121),Z5842,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4291 u90 90),(R Z7502 u28 28),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R Z5117 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2342 u125 125),Z5488,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3386,Z6490,Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4523 u38 38) u102 102),(R Z7689 u28 28),Z657⟩,⟨Z1606,(R Z5208 u93 93),Z1606,Z1606⟩,⟨(R u57 Z2521 57),(R Z5597 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,Z6798,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z6973,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z4945 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1977,Z1977⟩,⟨(R u120 Z2914 120),(R (R Z5737 u38 38) u102 102),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4142 u84 84) u100 100),Z7235,(R u7 Z306 7)⟩,⟨Z1129,Z5056,Z1129,Z1129⟩,⟨Z2194,(R Z5424 u93 93),Z2194,Z2194⟩,⟨(R u62 Z3188 62),Z6026,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4346,(R Z7530 u28 28),(R u76 Z470 76)⟩,⟨Z1381,(R (R (R Z5138 u38 38) u84 84) u102 102),Z1381,Z1381⟩,⟨(R u126 Z2390 126),(R Z5519 u93 93),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z6602,Z3445,Z3445⟩⟩,⟨⟨Z703,Z4559,(R Z7734 u28 28),Z703⟩,⟨(R u1 Z1663 1),(R (R Z5226 u93 93) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R Z5618 u107 107),Z2585,Z2585⟩,⟨Z3637,Z6822,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,Z7009,(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R (R Z4967 u93 93) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5351 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z5768,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4170 u84 84),Z7308,(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2248,(R Z5446 u100 100),Z2248,Z2248⟩,⟨(R (R Z3258 u125 125) u128 128),Z6118,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4414 u93 93),Z7581,(R Z545 u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5158 u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2427,(R (R (R Z5540 u38 38) u93 93) u102 102),Z2427,Z2427⟩,⟨Z3506,Z6723,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z4619 u107 107),(R Z7759 u28 28),(R u71 Z749 71)⟩,⟨Z1720,(R Z5253 u100 100),Z1720,Z1720⟩,⟨(R u116 Z2644 116),(R (R (R Z5655 u38 38) u100 100) u102 102),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3670,Z6848,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3931 u38 38) u102 102),Z7102,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4995 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z5801 u107 107),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4246,Z7364,(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),(R Z5096 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2308,Z5466,Z2308,Z2308⟩,⟨Z3337,Z6358,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z4470 u38 38) u100 100) u102 102),Z7613,(R u80 (R u76 Z590 76) 80)⟩,⟨Z1566,(R Z5182 u84 84),Z1566,Z1566⟩,⟨(R Z2475 u64 64),(R Z5565 u93 93),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3550,Z6753,Z3550,Z3550⟩⟩,⟨⟨(R u80 Z804 80),Z4674,Z7795,(R u80 Z804 80)⟩,⟨Z1768,Z5276,Z1768,Z1768⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z5679 u100 100) u107 107),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3725,Z6880,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R Z6922 u28 28),(R u1 Z17 1)⟩,⟨Z873,(R Z4925 u100 100),Z873,Z873⟩,⟨Z1833,(R (R Z5313 u90 90) u93 93),Z1833,Z1833⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z268,Z4114,(R Z7178 u28 28),Z268⟩,⟨Z1107,(R Z5027 u107 107),Z1107,Z1107⟩,⟨Z2162,(R Z5398 u90 90),Z2162,Z2162⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5856,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4315 u93 93),Z7513,(R u65 Z430 65)⟩,⟨Z1358,(R Z5122 u84 84),Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z5494,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3413,(R Z6538 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4528 u38 38) u102 102),(R Z7694 u28 28),(R Z677 u30 30)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5212,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5601 u38 38) u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z6803,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,Z6979,(R u65 Z34 65)⟩,⟨Z917,(R Z4951 u90 90),Z917,Z917⟩,⟨(R u7 Z1987 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R (R Z5745 u38 38) u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4151 u84 84),(R Z7250 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,(R Z5431 u100 100),Z2202,Z2202⟩,⟨(R u126 Z3206 126),Z6034,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z484,Z4367,Z7541,Z484⟩,⟨Z1388,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1388,Z1388⟩,⟨Z2402,(R (R Z5524 u93 93) u100 100),Z2402,Z2402⟩,⟨Z3452,Z6634,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z720 7),Z4570,(R Z7740 u28 28),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5234 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2602 116),Z5627,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3644,Z6832,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,Z7019,(R u65 Z67 65)⟩,⟨Z973,(R Z4972 u93 93),Z973,Z973⟩,⟨(R u71 Z2023 71),(R (R Z5355 u90 90) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z5777,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4191 u90 90),Z7329,(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2256,(R Z5452 u100 100),Z2256,Z2256⟩,⟨(R Z3263 u125 125),Z6150,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4427 u38 38) u102 102),(R Z7590 u28 28),(R u76 Z576 76)⟩,⟨(R u126 Z1541 126),(R (R Z5164 u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2437,(R Z5545 u93 93),Z2437,Z2437⟩,⟨Z3519,Z6731,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4644,(R Z7765 u28 28),(R u80 (R u76 Z790 76) 80)⟩,⟨(R Z1735 u38 38),(R (R Z5260 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2648 116),(R (R (R Z5661 u38 38) u100 100) u102 102),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3694,Z6853,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z160,Z4055,Z7124,Z160⟩,⟨Z1079,(R (R (R Z5003 u38 38) u102 102) u107 107),Z1079,Z1079⟩,⟨(R u57 Z2100 57),(R Z5375 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),(R Z5816 u107 107),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4255 u90 90),Z7380,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1239 57),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2319,Z5472,Z2319,Z2319⟩,⟨Z3352,Z6382,Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z4486 u100 100),Z7624,Z599⟩,⟨Z1585,(R Z5193 u90 90),Z1585,Z1585⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5571 u93 93),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3568,Z6757,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R Z4904 u84 84),Z7808,(R u1 Z817 1)⟩,⟨Z1788,(R Z5280 u107 107),Z1788,Z1788⟩,⟨(R u117 Z2764 117),(R Z5688 u100 100),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3735,Z6888,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,Z6946,(R u65 Z21 65)⟩,⟨Z879,Z4935,Z879,Z879⟩,⟨(R Z1843 u52 52),(R (R Z5318 u90 90) u107 107),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u120 Z2860 120),(R (R Z5725 u38 38) u102 102),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z290,(R Z4123 u84 84),Z7211,Z290⟩,⟨Z1114,Z5031,Z1114,Z1114⟩,⟨Z2173,(R Z5407 u90 90),Z2173,Z2173⟩,⟨(R u116 Z3106 116),Z5962,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z446,Z4331,Z7518,Z446⟩,⟨Z1368,(R (R Z5128 u84 84) u100 100),Z1368,Z1368⟩,⟨(R u62 Z2358 62),(R (R Z5509 u93 93) u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,(R Z6550 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4547 u38 38) u102 102),Z7708,(R u80 Z681 80)⟩,⟨Z1637,Z5216,Z1637,Z1637⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5607 u38 38) u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3617,Z6810,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z6992 u28 28),(R u1 Z38 1)⟩,⟨Z935,(R (R Z4955 u38 38) u102 102),Z935,Z935⟩,⟨(R u7 Z1995 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),(R Z5754 u107 107),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4159 u84 84),Z7258,(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5065 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z5435,Z2210,Z2210⟩,⟨Z3231,(R Z6062 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4377 u38 38) u93 93) u102 102),Z7549,(R Z514 u12 12)⟩,⟨Z1392,(R (R Z5148 u84 84) u107 107),Z1392,Z1392⟩,⟨Z2408,(R (R Z5530 u93 93) u100 100),Z2408,Z2408⟩,⟨Z3477,Z6674,Z3477,Z3477⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4592 u107 107),(R Z7744 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1698 65),Z5245,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2626,Z5633,Z2626,Z2626⟩,⟨Z3651,(R Z6839 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z7046,(R u65 Z71 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4980 u38 38) u102 102),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2052 u38 38),(R (R Z5361 u90 90) u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z5789 u107 107),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4211 u38 38) u102 102),Z7337,(R u7 Z337 7)⟩,⟨Z1199,(R (R Z5087 u84 84) u90 90),Z1199,Z1199⟩,⟨(R Z2266 u12 12),(R (R Z5456 u38 38) u102 102),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3321,(R Z6194 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z581 76),(R Z4435 u107 107),(R Z7594 u28 28),(R u76 Z581 76)⟩,⟨Z1553,(R Z5170 u84 84),Z1553,Z1553⟩,⟨(R Z2449 u107 107),(R (R Z5551 u93 93) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3525,Z6740,Z3525,Z3525⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4652,Z7772,(R u80 (R u76 Z796 76) 80)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5266 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2656,(R Z5666 u100 100),Z2656,Z2656⟩,⟨Z3710,Z6860,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4067 u93 93),(R Z7132 u28 28),(R Z166 u12 12)⟩,⟨Z1088,(R (R Z5007 u38 38) u102 102),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R (R Z5382 u90 90) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z5822,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4267 u90 90) u100 100),Z7489,(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5107 u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2323,(R Z5476 u107 107),Z2323,Z2323⟩,⟨Z3359,Z6418,Z3359,Z3359⟩⟩,⟨⟨Z621,(R Z4506 u100 100),Z7639,Z621⟩,⟨Z1597,(R (R (R Z5197 u38 38) u90 90) u102 102),Z1597,Z1597⟩,⟨(R u80 Z2489 80),(R (R (R Z5587 u38 38) u100 100) u102 102),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3574,(R Z6769 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),(R Z4908 u84 84),Z7823,(R u65 Z843 65)⟩,⟨(R Z1814 u100 100),Z5286,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z5696 u100 100),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3756,Z6892,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z6897,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z4914 u84 84),Z7845,(R u65 Z853 65)⟩,⟨Z1820,Z5296,Z1820,Z1820⟩,⟨Z2843,(R (R Z5710 u38 38) u102 102),Z2843,Z2843⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4083,Z7149,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),Z5015,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2143,(R (R Z5389 u90 90) u107 107),Z2143,Z2143⟩,⟨(R u121 Z3048 121),Z5837,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4279 u90 90) u107 107),Z7497,(R u1 Z402 1)⟩,⟨Z1296,(R (R Z5114 u84 84) u93 93),Z1296,Z1296⟩,⟨Z2334,Z5483,Z2334,Z2334⟩,⟨Z3382,Z6446,Z3382,Z3382⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4518 u38 38) u102 102) u107 107),Z7663,(R Z650 u93 93)⟩,⟨(R Z1603 u93 93),(R Z5202 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2507,(R Z5592 u100 100),Z2507,Z2507⟩,⟨Z3591,Z6794,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3824,(R Z6961 u28 28),(R u65 Z27 65)⟩,⟨Z909,(R Z4942 u90 90),Z909,Z909⟩,⟨(R u117 Z1911 117),(R Z5325 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,(R (R Z5732 u38 38) u102 102),Z2869,Z2869⟩⟩,⟨⟨(R Z298 u102 102),(R Z4131 u84 84),Z7222,(R Z298 u102 102)⟩,⟨(R Z1126 u118 118),Z5042,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2186,(R Z5421 u93 93),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6010,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z462 u12 12),Z4340,(R Z7526 u28 28),(R Z462 u12 12)⟩,⟨Z1376,(R (R Z5133 u84 84) u100 100),Z1376,Z1376⟩,⟨(R u126 Z2380 126),(R Z5514 u93 93),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z6566 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z689 80),(R Z4554 u107 107),Z7724,(R u80 Z689 80)⟩,⟨(R u80 Z1646 80),(R (R Z5223 u93 93) u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2581 u52 52),Z5615,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3632,Z6818,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z6998 u28 28),(R u1 Z43 1)⟩,⟨Z943,Z4961,Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5346 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2948 57),Z5763,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4167 u84 84),Z7274,(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2244,(R (R (R Z5443 u38 38) u100 100) u102 102),Z2244,Z2244⟩,⟨Z3254,Z6102,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z520 76),(R Z4391 u93 93),(R Z7568 u28 28),(R u76 Z520 76)⟩,⟨(R u76 Z1439 76),(R Z5155 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2420,(R (R (R Z5535 u38 38) u93 93) u102 102),Z2420,Z2420⟩,⟨Z3501,Z6719,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z4602 u107 107),(R Z7750 u28 28),(R u71 Z745 71)⟩,⟨Z1706,(R Z5250 u100 100),Z1706,Z1706⟩,⟨(R Z2638 u52 52),Z5652,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3663,(R Z6844 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3903 u84 84),Z7090,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z4991 u38 38) u100 100) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R (R Z5366 u38 38) u90 90) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5796 u107 107),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4227,(R Z7356 u28 28),(R u71 Z361 71)⟩,⟨(R u120 Z1212 120),(R (R Z5093 u84 84) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2287 76),(R (R Z5463 u38 38) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3326,Z6230,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z587 76),Z4462,Z7602,(R u76 Z587 76)⟩,⟨Z1560,(R Z5177 u84 84),Z1560,Z1560⟩,⟨Z2454,(R (R Z5558 u93 93) u107 107),Z2454,Z2454⟩,⟨Z3545,Z6747,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4670,Z7783,(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5271,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u116 Z2694 116),(R (R Z5673 u100 100) u107 107),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3718,Z6874,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z6919,(R u1 Z14 1)⟩,⟨Z864,(R Z4920 u84 84),Z864,Z864⟩,⟨Z1827,Z5302,Z1827,Z1827⟩,⟨(R Z2851 u53 53),(R (R Z5716 u38 38) u102 102),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4091,Z7163,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R Z5021 u107 107),Z1103,Z1103⟩,⟨Z2157,(R Z5395 u90 90),Z2157,Z2157⟩,⟨(R Z3069 u107 107),Z5845,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4294 u90 90),Z7505,(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5118 u84 84) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),Z5489,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3388,(R Z6494 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z659,(R (R Z4524 u38 38) u102 102),(R Z7690 u28 28),Z659⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5209,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),(R (R Z5598 u38 38) u102 102),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,Z6799,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z6975,(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4946 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z5738 u38 38) u102 102),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7238 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R Z5058 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,(R Z5425 u93 93),Z2196,Z2196⟩,⟨(R u62 Z3191 62),Z6029,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z473,Z4347,Z7531,Z473⟩,⟨Z1384,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1384,Z1384⟩,⟨(R u126 Z2393 126),(R (R (R (R Z5521 u38 38) u93 93) u100 100) u102 102),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z6610,Z3446,Z3446⟩⟩,⟨⟨Z705,Z4560,(R Z7736 u28 28),Z705⟩,⟨(R u1 Z1666 1),(R Z5228 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2586 u52 52),(R Z5619 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3639,Z6825,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,Z7012,(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4968 u38 38) u93 93) u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),(R (R (R (R Z5352 u38 38) u90 90) u100 100) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2953 121),Z5772,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4172 u84 84),Z7309,(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R Z5447 u100 100),Z2250,Z2250⟩,⟨(R (R Z3259 u125 125) u128 128),Z6122,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z4415 u93 93),Z7584,(R u80 (R u76 Z573 76) 80)⟩,⟨(R Z1470 u30 30),(R (R Z5159 u84 84) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,(R (R (R Z5541 u38 38) u93 93) u102 102),Z2429,Z2429⟩,⟨Z3509,Z6724,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),Z4623,(R Z7760 u28 28),(R u71 Z751 71)⟩,⟨Z1726,(R Z5257 u100 100),Z1726,Z1726⟩,⟨(R u116 Z2645 116),(R (R (R Z5656 u38 38) u100 100) u102 102),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3689,Z6849,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u107 107),Z7103,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1070 u93 93),(R Z4997 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2095 57),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z5802 u107 107),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4247,Z7366,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u120 Z1228 120),(R Z5097 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,Z5467,Z2310,Z2310⟩,⟨Z3339,(R Z6362 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4474 u100 100),Z7614,(R u80 (R u76 Z591 76) 80)⟩,⟨Z1569,(R Z5185 u84 84),Z1569,Z1569⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5566 u93 93),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3563,(R Z6754 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z808 80),Z4687,Z7798,(R u80 Z808 80)⟩,⟨Z1773,(R Z5277 u107 107),Z1773,Z1773⟩,⟨(R u117 Z2757 117),(R Z5680 u100 100),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3729,Z6884,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,Z6925,(R u1 Z18 1)⟩,⟨Z875,(R (R Z4926 u38 38) u102 102),Z875,Z875⟩,⟨Z1836,(R Z5314 u90 90),Z1836,Z1836⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z269 u38 38),Z4115,Z7202,(R Z269 u38 38)⟩,⟨Z1108,(R Z5028 u107 107),Z1108,Z1108⟩,⟨Z2164,(R Z5401 u90 90),Z2164,Z2164⟩,⟨(R (R Z3094 u28 28) u64 64),Z5868,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4319,Z7514,(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5125 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2348,Z5498,Z2348,Z2348⟩,⟨Z3415,(R Z6542 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4532 u38 38) u102 102),(R Z7696 u28 28),(R (R Z678 u16 16) u30 30)⟩,⟨Z1633,(R Z5213 u107 107),Z1633,Z1633⟩,⟨(R u121 Z2542 121),(R (R Z5602 u38 38) u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z6806,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z6982 u28 28),Z35⟩,⟨Z921,(R Z4952 u93 93),Z921,Z921⟩,⟨(R u7 Z1990 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),(R (R Z5746 u38 38) u102 102),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4152 u84 84),(R Z7252 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R (R Z5432 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u126 Z3209 126),Z6038,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4371 u93 93),Z7542,(R Z491 u90 90)⟩,⟨Z1389,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1389,Z1389⟩,⟨Z2404,(R (R Z5525 u93 93) u100 100),Z2404,Z2404⟩,⟨Z3454,Z6638,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),Z4583,(R Z7741 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),(R (R Z5236 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u118 118),Z5630,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3645,Z6834,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,Z7027,(R u65 Z68 65)⟩,⟨Z976,(R Z4973 u93 93),Z976,Z976⟩,⟨Z2030,(R (R Z5356 u90 90) u100 100),Z2030,Z2030⟩,⟨(R u121 Z2961 121),Z5778,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4195,(R Z7333 u28 28),(R u71 Z333 71)⟩,⟨Z1182,(R (R Z5082 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2259,(R Z5453 u100 100),Z2259,Z2259⟩,⟨Z3317,Z6154,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4428 u38 38) u102 102),(R Z7591 u28 28),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 Z1542 126),(R Z5165 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2441,(R Z5546 u93 93),Z2441,Z2441⟩,⟨Z3521,Z6735,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4647,(R Z7767 u28 28),(R u80 (R u76 Z791 76) 80)⟩,⟨(R Z1737 u38 38),(R (R Z5261 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2649 116),(R (R (R Z5662 u38 38) u100 100) u102 102),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3696,Z6856,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4056,(R Z7128 u28 28),(R Z162 u12 12)⟩,⟨Z1082,(R (R Z5004 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u57 Z2102 57),(R Z5376 u90 90),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),Z5817,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4259 u90 90) u93 93),Z7388,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,(R Z5473 u107 107),Z2320,Z2320⟩,⟨Z3353,Z6386,Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4488 u100 100),Z7627,Z609⟩,⟨Z1586,(R (R Z5194 u90 90) u93 93),Z1586,Z1586⟩,⟨(R u80 Z2484 80),(R Z5576 u93 93),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3569,Z6759,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4905 u84 84) u90 90),Z7809,(R u1 Z823 1)⟩,⟨Z1790,(R Z5283 u107 107),Z1790,Z1790⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z5691 u100 100),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3737,Z6889,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R Z6949 u28 28),(R u65 Z22 65)⟩,⟨Z882,(R Z4937 u90 90),Z882,Z882⟩,⟨Z1871,(R Z5319 u90 90),Z1871,Z1871⟩,⟨(R u117 Z2862 117),(R (R Z5726 u38 38) u102 102),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z294,(R Z4124 u84 84),Z7216,Z294⟩,⟨Z1116,Z5036,Z1116,Z1116⟩,⟨Z2177,(R Z5411 u90 90),Z2177,Z2177⟩,⟨(R u116 Z3117 116),Z5966,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z450,Z4332,(R Z7522 u28 28),Z450⟩,⟨Z1369,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1369,Z1369⟩,⟨(R u62 Z2360 62),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,(R Z6551 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4548 u38 38) u102 102),Z7713,(R u80 Z682 80)⟩,⟨(R u80 Z1638 80),Z5217,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2560,(R Z5608 u107 107),Z2560,Z2560⟩,⟨Z3618,Z6811,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R Z6994 u28 28),(R u1 Z39 1)⟩,⟨Z938,Z4956,Z938,Z938⟩,⟨(R u7 Z1996 7),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),(R Z5755 u107 107),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),Z7261,(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5066 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z5436,Z2212,Z2212⟩,⟨(R Z3232 u64 64),Z6074,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7557,(R Z515 u12 12)⟩,⟨Z1393,(R Z5149 u84 84),Z1393,Z1393⟩,⟨Z2411,(R (R Z5531 u93 93) u100 100),Z2411,Z2411⟩,⟨Z3489,Z6678,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4594 u107 107),(R Z7745 u28 28),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1700 65),Z5246,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z5636,Z2632,Z2632⟩,⟨Z3653,(R Z6840 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z7049,Z88⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4982 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5362 u90 90) u100 100),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5790 u107 107),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4212 u38 38) u102 102),Z7342,(R u7 Z338 7)⟩,⟨Z1203,(R (R Z5088 u84 84) u93 93),Z1203,Z1203⟩,⟨(R Z2267 u12 12),(R (R Z5457 u38 38) u102 102),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3322,Z6202,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4439,(R Z7596 u28 28),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1554,(R Z5171 u84 84),Z1554,Z1554⟩,⟨(R Z2450 u107 107),(R (R Z5552 u93 93) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3528,Z6741,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4654,Z7775,(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5267 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2658,(R Z5667 u100 100),Z2658,Z2658⟩,⟨Z3712,Z6864,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4071,(R Z7134 u28 28),(R (R Z190 u84 84) u100 100)⟩,⟨Z1089,(R (R Z5010 u38 38) u102 102),Z1089,Z1089⟩,⟨(R u121 Z2126 121),(R (R Z5383 u90 90) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z5823,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4271 u38 38) u90 90) u102 102),Z7490,(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R (R Z5108 u84 84) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2325,(R Z5479 u107 107),Z2325,Z2325⟩,⟨Z3372,Z6426,Z3372,Z3372⟩⟩,⟨⟨Z625,(R Z4510 u100 100),(R Z7645 u28 28),Z625⟩,⟨Z1598,(R Z5198 u90 90),Z1598,Z1598⟩,⟨(R u80 Z2493 80),(R Z5588 u100 100),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3575,Z6772,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4909 u84 84) u100 100),Z7824,(R u65 Z845 65)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5287,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5701 u100 100),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3757,Z6893,Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z6898,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4915 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5297,Z1822,Z1822⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z5711 u38 38) u102 102),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4084,Z7153,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),Z5016,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2145,(R Z5390 u90 90),Z2145,Z2145⟩,⟨(R u121 Z3055 121),Z5838,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4283 u90 90),Z7498,(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5115 u84 84) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,Z5486,Z2336,Z2336⟩,⟨Z3384,(R Z6454 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4519 u38 38) u102 102) u107 107),Z7669,(R Z651 u93 93)⟩,⟨Z1604,(R Z5206 u90 90),Z1604,Z1604⟩,⟨(R u57 Z2509 57),(R Z5593 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z6795,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,Z6968,(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4943 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z5326 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z5733 u38 38) u102 102),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4135 u84 84) u93 93),Z7223,(R u7 Z302 7)⟩,⟨(R Z1127 u118 118),Z5046,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2187,(R (R Z5422 u93 93) u107 107),Z2187,Z2187⟩,⟨(R u62 Z3181 62),Z6014,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z464 u12 12),Z4342,(R Z7527 u28 28),(R Z464 u12 12)⟩,⟨Z1378,(R (R Z5136 u84 84) u100 100),Z1378,Z1378⟩,⟨(R u126 Z2384 126),(R Z5515 u93 93),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z6586,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z692 80),(R Z4555 u107 107),Z7727,(R u80 Z692 80)⟩,⟨(R u80 Z1649 80),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2582 u52 52),Z5616,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3633,(R Z6819 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7001,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4965,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2013 71),(R Z5347 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2949 121),Z5766,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4168 u84 84),Z7275,(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z5444 u100 100),Z2245,Z2245⟩,⟨Z3256,Z6106,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z522 76),(R Z4392 u93 93),(R Z7578 u28 28),(R u76 Z522 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5156 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2423,(R (R (R Z5536 u38 38) u93 93) u102 102),Z2423,Z2423⟩,⟨Z3503,Z6720,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z4614 u107 107),(R Z7751 u28 28),(R u71 Z746 71)⟩,⟨Z1712,(R Z5251 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2642 116),(R (R (R Z5653 u38 38) u100 100) u102 102),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3665,(R Z6845 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R Z7097 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z4993 u100 100) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2083,(R (R (R Z5367 u38 38) u90 90) u102 102),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5797 u107 107),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4228,(R Z7357 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 Z1217 120),(R Z5094 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5464 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3327,(R Z6254 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z588 76),Z4467,Z7605,(R u76 Z588 76)⟩,⟨Z1562,(R Z5178 u84 84),Z1562,Z1562⟩,⟨Z2455,(R Z5559 u93 93),Z2455,Z2455⟩,⟨Z3546,Z6750,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4671,Z7787,(R u80 (R u76 Z802 76) 80)⟩,⟨Z1765,Z5272,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z5674 u100 100) u107 107),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3719,Z6875,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z6920,(R u1 Z15 1)⟩,⟨Z866,(R Z4921 u90 90),Z866,Z866⟩,⟨Z1829,Z5306,Z1829,Z1829⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4095,Z7167,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z5022 u107 107),Z1104,Z1104⟩,⟨Z2159,(R Z5396 u90 90),Z2159,Z2159⟩,⟨Z3071,Z5846,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4307 u90 90),Z7508,(R u65 Z424 65)⟩,⟨Z1341,(R Z5119 u84 84),Z1341,Z1341⟩,⟨(R Z2345 u125 125),Z5492,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3390,Z6518,Z3390,Z3390⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4526 u38 38) u102 102),(R Z7692 u28 28),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5210 u100 100),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z6801,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,Z6976,(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z4947 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z5741 u38 38) u102 102),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4148 u38 38) u84 84) u102 102),Z7244,(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R (R Z5059 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,(R Z5426 u93 93),Z2198,Z2198⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6030,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4348,Z7532,(R u76 Z479 76)⟩,⟨Z1385,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1385,Z1385⟩,⟨(R Z2396 u102 102),(R (R Z5522 u93 93) u100 100),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3447,Z6614,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),Z4564,(R Z7737 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5229 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),(R Z5623 u107 107),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3641,(R Z6829 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7017,(R u65 Z65 65)⟩,⟨Z969,(R (R Z4970 u93 93) u107 107),Z969,Z969⟩,⟨(R u71 Z2021 71),(R (R Z5353 u90 90) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z5773,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4182 u84 84),Z7320,(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R Z5448 u100 100),Z2253,Z2253⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6130 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4419 u93 93),(R Z7588 u28 28),(R u76 Z574 76)⟩,⟨(R Z1471 u30 30),(R (R Z5160 u84 84) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2430,(R (R Z5542 u93 93) u107 107),Z2430,Z2430⟩,⟨Z3512,Z6726,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4624,(R Z7762 u28 28),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1732,(R (R Z5258 u38 38) u102 102),Z1732,Z1732⟩,⟨(R u116 Z2646 116),(R (R (R Z5657 u38 38) u100 100) u102 102),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3690,Z6851,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z4050 u84 84),(R Z7118 u28 28),Z141⟩,⟨Z1076,(R Z5000 u100 100),Z1076,Z1076⟩,⟨(R u57 Z2097 57),(R (R Z5373 u90 90) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3020 57),(R Z5806 u107 107),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4251,Z7370,(R u71 Z366 71)⟩,⟨(R Z1229 u84 84),(R Z5101 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2316,Z5468,Z2316,Z2316⟩,⟨Z3341,(R Z6363 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z592 76),(R Z4475 u100 100),Z7615,(R u76 Z592 76)⟩,⟨Z1574,(R Z5186 u84 84),Z1574,Z1574⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5567 u93 93),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3564,Z6755,Z3564,Z3564⟩⟩,⟨⟨Z811,Z4692,Z7799,Z811⟩,⟨Z1779,(R Z5278 u107 107),Z1779,Z1779⟩,⟨(R u117 Z2758 117),(R Z5685 u100 100),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3732,Z6885,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,Z6926,(R u65 Z19 65)⟩,⟨Z877,Z4930,Z877,Z877⟩,⟨(R Z1839 u52 52),(R (R Z5315 u90 90) u100 100),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2856 120),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4119,Z7204,(R Z270 u38 38)⟩,⟨Z1110,Z5029,Z1110,Z1110⟩,⟨Z2167,(R Z5403 u90 90),Z2167,Z2167⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z5954,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z436,(R Z4322 u100 100),Z7515,Z436⟩,⟨(R Z1364 u28 28),(R Z5126 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),Z5502,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3417,(R Z6546 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4534 u38 38) u102 102),Z7697,(R u80 Z679 80)⟩,⟨Z1634,Z5214,Z1634,Z1634⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5603 u38 38) u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3615,(R Z6808 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z6983,(R u1 Z36 1)⟩,⟨Z926,Z4953,Z926,Z926⟩,⟨(R u7 Z1992 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),(R (R Z5752 u38 38) u102 102),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4154 u84 84) u107 107),(R Z7253 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R Z5063 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z5433,Z2207,Z2207⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6046,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z509,(R (R Z4374 u93 93) u100 100),Z7547,Z509⟩,⟨Z1390,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1390,Z1390⟩,⟨Z2406,(R (R Z5526 u93 93) u100 100),Z2406,Z2406⟩,⟨Z3456,Z6650,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),Z4587,(R Z7742 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5240,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z5631,Z2613,Z2613⟩,⟨Z3647,Z6835,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7031,(R u65 Z69 65)⟩,⟨Z982,(R Z4977 u93 93),Z982,Z982⟩,⟨Z2035,(R (R Z5357 u90 90) u100 100),Z2035,Z2035⟩,⟨(R u121 Z2962 121),Z5782,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R Z4199 u93 93),Z7334,Z334⟩,⟨Z1187,(R (R Z5083 u84 84) u90 90),Z1187,Z1187⟩,⟨(R Z2264 u12 12),(R (R Z5454 u38 38) u102 102),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3318,Z6182,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z4431,(R Z7592 u28 28),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1546 126),(R Z5166 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2443,(R Z5549 u93 93),Z2443,Z2443⟩,⟨Z3522,(R Z6738 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u80 Z794 80),Z4648,Z7769,(R u80 Z794 80)⟩,⟨Z1746,(R (R Z5262 u38 38) u102 102),Z1746,Z1746⟩,⟨Z2651,(R (R Z5663 u100 100) u107 107),Z2651,Z2651⟩,⟨Z3707,Z6858,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4059 u90 90),(R Z7129 u28 28),(R Z163 u12 12)⟩,⟨Z1083,(R (R Z5005 u38 38) u102 102),Z1083,Z1083⟩,⟨(R u121 Z2115 121),(R Z5380 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z5818,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4263 u90 90),Z7392,(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),(R (R Z5105 u84 84) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2321,(R Z5474 u107 107),Z2321,Z2321⟩,⟨Z3355,(R Z6410 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z615,(R Z4490 u100 100),Z7629,Z615⟩,⟨Z1588,(R Z5195 u90 90),Z1588,Z1588⟩,⟨Z2485,(R Z5580 u93 93),Z2485,Z2485⟩,⟨Z3570,Z6760,Z3570,Z3570⟩⟩,⟨⟨Z833,(R Z4906 u84 84),Z7812,Z833⟩,⟨Z1791,(R Z5284 u107 107),Z1791,Z1791⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z5692 u100 100),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3739,Z6890,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3818,Z6950,(R u65 Z23 65)⟩,⟨Z884,(R Z4939 u90 90),Z884,Z884⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5320 u90 90),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u117 Z2863 117),(R (R Z5727 u38 38) u102 102),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4126 u84 84) u90 90),(R Z7217 u28 28),(R Z295 u102 102)⟩,⟨Z1119,Z5037,Z1119,Z1119⟩,⟨Z2180,(R Z5417 u90 90),Z2180,Z2180⟩,⟨(R Z3120 u128 128),(R Z5990 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z457,(R Z4334 u107 107),(R Z7523 u28 28),Z457⟩,⟨Z1372,(R (R Z5130 u84 84) u100 100),Z1372,Z1372⟩,⟨(R u62 Z2364 62),(R Z5511 u93 93),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,(R Z6554 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z684,(R (R Z4549 u38 38) u102 102),Z7714,Z684⟩,⟨(R u80 Z1640 80),Z5220,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2566,Z5609,Z2566,Z2566⟩,⟨Z3619,Z6813,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z6995 u28 28),(R u1 Z40 1)⟩,⟨Z940,(R Z4957 u107 107),Z940,Z940⟩,⟨(R u7 Z1997 7),(R Z5342 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z5759 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4163 u84 84),Z7262,(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5068 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z5437,Z2213,Z2213⟩,⟨(R Z3233 u64 64),Z6082,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4380 u38 38) u93 93) u102 102),Z7558,(R Z517 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5150 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2412,(R (R (R Z5532 u38 38) u93 93) u102 102),Z2412,Z2412⟩,⟨Z3495,Z6686,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4595 u107 107),(R Z7747 u28 28),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1701 65),(R (R (R Z5247 u38 38) u100 100) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),Z5637,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3654,(R Z6841 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,Z7050,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z4985,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2055 u56 56),(R (R (R Z5363 u38 38) u90 90) u102 102),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5791 u107 107),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4215,(R Z7353 u28 28),(R u7 Z340 7)⟩,⟨(R Z1205 u56 56),(R Z5089 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2280,(R (R Z5458 u38 38) u102 102),Z2280,Z2280⟩,⟨Z3323,Z6206,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z4442,Z7597,(R u80 (R u76 Z584 76) 80)⟩,⟨Z1555,(R Z5172 u84 84),Z1555,Z1555⟩,⟨Z2451,(R (R Z5553 u93 93) u107 107),Z2451,Z2451⟩,⟨Z3531,Z6743,Z3531,Z3531⟩⟩,⟨⟨(R u80 Z798 80),Z4656,Z7777,(R u80 Z798 80)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5268 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2659,(R Z5670 u100 100),Z2659,Z2659⟩,⟨Z3713,Z6865,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,(R Z4074 u100 100),Z7138,Z194⟩,⟨Z1092,(R (R Z5011 u38 38) u102 102),Z1092,Z1092⟩,⟨(R u121 Z2128 121),(R (R Z5384 u90 90) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),Z5826,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4272 u38 38) u90 90) u102 102),(R Z7491 u28 28),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R (R Z5109 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2326,(R Z5480 u107 107),Z2326,Z2326⟩,⟨Z3373,Z6430,Z3373,Z3373⟩⟩,⟨⟨(R Z646 u93 93),(R Z4511 u100 100),(R Z7648 u28 28),(R Z646 u93 93)⟩,⟨(R Z1600 u93 93),(R (R Z5199 u90 90) u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u80 Z2495 80),(R (R Z5589 u100 100) u107 107),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3577,Z6774,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4910 u38 38) u84 84) u102 102),Z7827,(R u65 Z847 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5291,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 Z2790 62),(R Z5707 u100 100),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3758,Z6894,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37185 ok37185)
