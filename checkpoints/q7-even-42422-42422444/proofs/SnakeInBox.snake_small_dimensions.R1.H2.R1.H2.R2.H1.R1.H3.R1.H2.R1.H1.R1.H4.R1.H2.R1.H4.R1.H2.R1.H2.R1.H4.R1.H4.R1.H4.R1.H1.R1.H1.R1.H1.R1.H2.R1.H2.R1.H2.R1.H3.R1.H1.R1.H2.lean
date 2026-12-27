import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 7231871362397781671968) (lf 90117)) (node (lf 53328528777241) (lf 119857236738076) (lf 53328528777241) (lf 53328528777241)) (node (lf 7822338331541218279556) (lf 1053965470321606710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 6051207670890045292552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 900799099506311300) (lf 109960223064104) (lf 7453376411968333201450) (lf 900799099506311300)) (node (lf 26940786663461) (lf 1053967667600064540) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 136355146301504) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 119860189790219) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 136354072559656) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 1103473177297993736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326221) (lf 6272586620770541846548) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 918828887084204056) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 123157785346100) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832803997) (lf 134705745018918) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 828750302432985110) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 94567060045848) (lf 1044942876427452448) (lf 1597575)) (node (lf 1335331) (lf 954848888547082268) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 128656283746376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071984270166769830) (lf 8191047997842755108872) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 81000833945388945089052676) (lf 1026915279751708683) (lf 1044943977012838448) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1116987273641295912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 1117021363871088712) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410180968632) (lf 7674521151578461880332) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10403094675) (lf 123159932829703) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1116987273641361452) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681532436) (lf 96766418878476) (lf 186922681532436) (lf 186922681532436)) (node (lf 3490073) (lf 6272631656766815633428) (lf 3490073) (lf 3490073))) (node (node (lf 1279038238836817932) (lf 15703900184) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325087) (lf 119860189790260) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 15570698288) (lf 14967070879) (lf 14967070879)) (node (lf 3408201) (lf 828759098526138390) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483200005) (lf 125351036649483) (lf 891813892295540772) (lf 2483200005)) (node (lf 55528357437477) (lf 1008908581582143516) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490495625) (lf 136354073100408) (lf 13490495625) (lf 13490495625)) (node (lf 131407411962027) (lf 828753600028393480) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 139275) (lf 126453166161972) (lf 127556906319946) (lf 139275)) (node (lf 97318390292621) (lf 112162668904488) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1117012568583372884) (lf 7449862223) (lf 7449862223)) (node (lf 17181819102) (lf 7305658327697637818380) (lf 17181819102) (lf 17181819102))) (node (node (lf 117108525670547) (lf 128658162089995) (lf 117108525670547) (lf 117108525670547)) (node (lf 170428463505430) (lf 128654403698732) (lf 170428463505430) (lf 170428463505430)) (node (lf 14161600663) (lf 114359142055956) (lf 14161600663) (lf 14161600663)) (node (lf 3162407) (lf 7674638249566820237332) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 125351036977176) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 128657088217140) (lf 13624729795) (lf 13624729795)) (node (lf 15101304993) (lf 134705745281094) (lf 15101304993) (lf 15101304993)) (node (lf 3277151) (lf 7453376400973216923670) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 954848891969896476) (lf 7305766428382346068006) (lf 188423)) (node (lf 30239724216359) (lf 1053954473460334620) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461699) (lf 119860995194944) (lf 129206509461699) (lf 129206509461699)) (node (lf 7449927759) (lf 999900281473581064) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433735) (lf 126456320278539) (lf 1044957172628963398) (lf 1433735)) (node (lf 8707709976289488486540) (lf 128656282812456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1117019166055792742) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326211) (lf 7305793435686459179020) (lf 3326211) (lf 3326211))) (node (node (lf 12282224791) (lf 1026906483658555416) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 8412724198492798189612) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610245066907) (lf 15570567200) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506477) (lf 1044943975133790228) (lf 3506477) (lf 3506477))) (node (node (lf 6375596055) (lf 125358956118040) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 1116994974384062518) (lf 112713432342723) (lf 112713432342723)) (node (lf 23891583044) (lf 7231754255613330292744) (lf 23891583044) (lf 23891583044)) (node (lf 3424615) (lf 7231889373497756303386) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 7305703374689027883040) (lf 548875)) (node (lf 87045020344130017658339344) (lf 1116978477548240924) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172896167501956) (lf 112162668904512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108608643271) (lf 828744803935240200) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 106507) (lf 126450682626059) (lf 882806693846089776) (lf 106507)) (node (lf 1333091880732508196) (lf 94561490010152) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082829) (lf 981901280421773384) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 828743704692031500) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 128656282812427) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 1117018059967332392) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 12349145096) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 8191048004439824875540) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 128654403534872) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107357) (lf 136351925076020) (lf 12685107357) (lf 12685107357)) (node (lf 1576312652513787934) (lf 111062083518506) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3506497) (lf 8191075027137100775446) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 9328558104) (lf 828753601907441700) (lf 1335443)) (node (lf 11476967587) (lf 128653329858588) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1008918479200059468) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 828750301493461000) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 891817192172601406) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 112155286732840) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132620) (lf 1008926176989413452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105533) (lf 828747003226963980) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 15705260043) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 900822191598796844) (lf 12282388643) (lf 12282388643)) (node (lf 14832804037) (lf 1103496267310956556) (lf 14832804037) (lf 14832804037)) (node (lf 3277083) (lf 7674584206371291693076) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638235) (lf 12482773016) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356162593) (lf 128656282812468) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826975) (lf 13289062470) (lf 1826975) (lf 1826975)) (node (lf 3260747) (lf 8191147084731138834454) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 136348502523928) (lf 7674737337554715590692) (lf 10000343173)) (node (lf 88253503491431971867082756) (lf 900805692213428252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035209) (lf 1117018064396681316) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071986469458690218) (lf 7231889363602151653384) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647179) (lf 900819990092513334) (lf 130857454469230) (lf 647179)) (node (lf 103915460059277) (lf 15704997928) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 9150593983432754987092) (lf 16040730831) (lf 16040730831)) (node (lf 15973728446) (lf 1044928581433901068) (lf 15973728446) (lf 15973728446))) (node (node (lf 116558702747794) (lf 1117019160754192486) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107957911) (lf 7822338316140471222316) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040021) (lf 1103489670912180246) (lf 2040021) (lf 2040021)) (node (lf 3326247) (lf 891813891221798932) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939724) (lf 1008916274136809496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235375299) (lf 126458467762228) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 1103512764146368586) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440993) (lf 7674755344256643710998) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 1008892084880637963) (lf 7453376409769309945894) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 8412670146501176623132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 128657088217152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 7305793433487435923464) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 109960223064128) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 1008918473160097832) (lf 3288719399) (lf 3288719399)) (node (lf 5436416017) (lf 1117021365481701472) (lf 5436416017) (lf 5436416017)) (node (lf 3514795) (lf 1044949472155140108) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 3489988632) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644513974) (lf 9150611975841031946284) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867162) (lf 1103489671851704356) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391797) (lf 1044949472692011028) (lf 3391797) (lf 3391797))) (node (node (lf 12819112095) (lf 1026943867054456856) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 1116992771199598646) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425541) (lf 5534689829625983565832) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408241) (lf 8191120065332397817882) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100064618266635) (lf 891813892027105312) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 981879287236100124) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027628456416746422278) (lf 125356808634432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 128108608413863) (lf 7674521149379438624776) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155211) (lf 102266124468235) (lf 127555698294832) (lf 1155211)) (node (lf 10994466657705893576714) (lf 900814488306286632) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849485) (lf 1026940575230492744) (lf 121509793849485) (lf 121509793849485)) (node (lf 3080313) (lf 1044916486805815308) (lf 3080313) (lf 3080313))) (node (node (lf 14027071633) (lf 1008918475777507404) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 94562295382060) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 1103496267042521096) (lf 1728707) (lf 1728707)) (node (lf 3227925) (lf 6493974571253223391252) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 4295393304) (lf 1286173) (lf 1286173)) (node (lf 35738356211759) (lf 14630256692) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025195727) (lf 12349472816) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195205) (lf 7305649325995941199894) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 109960223064088) (lf 828755800930730020) (lf 1089541)) (node (lf 12013854883) (lf 8412535038512355262492) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614661) (lf 119860996030548) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 7453205256490795139080) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093893) (lf 109960223064116) (lf 909834889216999492) (lf 112710479093893)) (node (lf 24741897609229) (lf 125351036878888) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 8486511192379956658252) (lf 5436465223) (lf 5436465223)) (node (lf 1941725) (lf 828750301761896460) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 1026943867054456843) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 1008908582655885356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827027) (lf 1103512759985618956) (lf 1827027) (lf 1827027)) (node (lf 3490077) (lf 7305658332095684329492) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 14631256088) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 1008918473160097844) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 1900728) (lf 193520556818464) (lf 193520556818464)) (node (lf 3490125) (lf 999900282413105174) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 774704906874748956) (lf 7305676356389798494246) (lf 11074117765)) (node (lf 94569074278532) (lf 128653329956892) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 119860189790272) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15906726117) (lf 7305703361494888349704) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 109963646165064) (lf 7674737355146901635140) (lf 1187975)) (node (lf 130304007577765) (lf 123151745286184) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 9150621005030519259220) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 1044931879968833548) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673875) (lf 85765396856856) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101239497) (lf 1103490770692259866) (lf 15101239497) (lf 15101239497)) (node (lf 3522857) (lf 7305766418486741418004) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 128656551280664) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021443) (lf 1035951066443415604) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 134705745477726) (lf 15369789603) (lf 15369789603)) (node (lf 3539297) (lf 6272613645666841002010) (lf 3539297) (lf 3539297)))) (node (node (node (lf 40134926016521) (lf 1116978478555529244) (lf 1044949473899970598) (lf 40134926016521)) (node (lf 100617059360931) (lf 1026940572277702684) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 15705260096) (lf 1679437) (lf 1679437)) (node (lf 24696963152) (lf 1044942874816839688) (lf 24696963152) (lf 24696963152))) (node (node (lf 3288473613) (lf 123151745286155) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 1008922871206674472) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 16443064362) (lf 123709085573321) (lf 123709085573321)) (node (lf 3227913) (lf 6124994653782087483412) (lf 3227913) (lf 3227913))) (node (node (lf 10404098780955983101962) (lf 116553870016536) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105016045559963) (lf 100059853537332) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305051) (lf 134705745002532) (lf 15101305051) (lf 15101305051)) (node (lf 3522869) (lf 828747003898052630) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 1117018059967332376) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342661) (lf 9150503894947532996662) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307766132901) (lf 828743704423596040) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506545) (lf 127555698114586) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335429) (lf 85770966892568) (lf 1071957877122252832) (lf 1335429)) (node (lf 123156108132508) (lf 102265050791964) (lf 123156108132508) (lf 123156108132508)) (node (lf 13490512067) (lf 954873084648259656) (lf 13490512067) (lf 13490512067)) (node (lf 131407143297191) (lf 6272586614173472079880) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 119858310512647) (lf 8191237171017337569328) (lf 1155085)) (node (lf 129204227498147) (lf 1008900880973791272) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 1053965471529566280) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249018089) (lf 828744804203675660) (lf 17249018089) (lf 17249018089))) (node (node (lf 1543675923) (lf 1117004865827602443) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 119858310578220) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 84671790792716) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 7674566191972782178324) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 14630158360) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 15703998516) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321423) (lf 1103492971191943216) (lf 15101321423) (lf 15101321423)) (node (lf 3227975) (lf 7305658333195195957270) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 14629928971) (lf 7305703376888051138596) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 900822190525055004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128106595147913) (lf 1117009268303659092) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407546245323) (lf 8781370829800298774536) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7526974222789667537028) (lf 14630158347) (lf 936857586492899398) (lf 7526974222789667537028)) (node (lf 1351106279510458380) (lf 1035927976698888232) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989323) (lf 1117021364139524172) (lf 6375989323) (lf 6375989323)) (node (lf 17248936159) (lf 828752500785184780) (lf 17248936159) (lf 17248936159))) (node (node (lf 46731190542357) (lf 128657893621771) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328347742228) (lf 918828887084367916) (lf 169328347742228) (lf 169328347742228)) (node (lf 1826967) (lf 134702523645972) (lf 1826967) (lf 1826967)) (node (lf 3244321) (lf 6494019607249497178132) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638229) (lf 136351925075992) (lf 103914654638229) (lf 103914654638229)) (node (lf 13356277955) (lf 119860995194932) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 1103496271069052996) (lf 17248821471) (lf 17248821471)) (node (lf 3473749) (lf 8191210135125922136086) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 85765396856843) (lf 882806693175001126) (lf 13221798021)) (node (lf 1026915284114751620) (lf 981894680399118364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 119860458258496) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 882806691161735176) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302667) (lf 116560715931732) (lf 1044949475913236548) (lf 1302667)) (node (lf 130303739076749) (lf 918844280247222312) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 128657894621280) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 936849886958714892) (lf 3252619) (lf 3252619))) (node (node (lf 10256632912558071889926) (lf 918820090991050776) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 855785096552530086) (lf 1008926174841929772) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136354475966664) (lf 12349341728) (lf 136354475966664) (lf 136354475966664)) (node (lf 3309867) (lf 8191237155624174780436) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1026937269984591896) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1117018059967332404) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 5682227753418909384712) (lf 15772442819) (lf 15772442819)) (node (lf 3506533) (lf 6272640667264605274138) (lf 3506533) (lf 3506533)))) (node (node (node (lf 79791760605864921497911300) (lf 3489988619) (lf 891813892698193962) (lf 79791760605864921497911300)) (node (lf 1035923583015338118) (lf 8412724189696705167388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1117015860944044096) (lf 44535388872717) (lf 44535388872717)) (node (lf 24696717360) (lf 8781541966586139164680) (lf 24696717360) (lf 24696717360))) (node (node (lf 5435957257) (lf 136348502523968) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 123159932829736) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 81372987424776) (lf 123709085524113) (lf 123709085524113)) (node (lf 3178765) (lf 7305586274501646270484) (lf 3178765) (lf 3178765))) (node (node (lf 102815008792731) (lf 15703801880) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 109963645616180) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305045) (lf 1103489671985922086) (lf 15101305045) (lf 15101305045)) (node (lf 3522871) (lf 8191048005539336503318) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627843104918) (lf 102265050693660) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1053958873251741750) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 7674512142180183867400) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408249) (lf 7674737332057157451802) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 1044926383752790048) (lf 155653)) (node (lf 53330676293661) (lf 1008892084880736284) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 196819964190758) (lf 6124994647185017716744) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 109960357789828) (lf 116557292929064) (lf 7674737340853250474026) (lf 109960357789828)) (node (lf 22542605918217) (lf 9150611967044938924060) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 7822338331533634011208) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 119860190339144) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 1026943867054456872) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322158224) (lf 1103475376321282056) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162383) (lf 828747003763834900) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 954857684640038936) (lf 120409073901723) (lf 120409073901723)) (node (lf 846779546229620890) (lf 125356808634420) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832738461) (lf 15570616358) (lf 14832738461) (lf 14832738461)) (node (lf 3408193) (lf 7010483406417541988374) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 94560952975371) (lf 7674737335355692335136) (lf 1204363)) (node (lf 2617548835) (lf 119857236836380) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 1117002671233892424) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 6051252706886319079432) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017446539126980612) (lf 1035922479140667403) (lf 8781541988576371720240) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 12482674728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 981901280690208844) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105589) (lf 8191029985643268849676) (lf 2105589) (lf 2105589))) (node (node (lf 12013707411) (lf 123159932829707) (lf 12013707411) (lf 12013707411)) (node (lf 11879694480) (lf 981884785868062764) (lf 11879694480) (lf 11879694480)) (node (lf 14295916741) (lf 134702523580428) (lf 14295916741) (lf 14295916741)) (node (lf 3162395) (lf 6493992585651732906004) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 136347495333912) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819292335) (lf 1008916274136809524) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 1103512762401538096) (lf 14967070927) (lf 14967070927)) (node (lf 3457353) (lf 7231916392896497319958) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 15704580120) (lf 936849888569327652) (lf 4630683653)) (node (lf 55528894308389) (lf 1026922980091658268) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595131529) (lf 1026943872825852000) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411765419) (lf 7305658325498614562824) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 15703900171) (lf 999913478834339920) (lf 253969)) (node (lf 103915460059301) (lf 116560715481128) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448523) (lf 8412724220483030745172) (lf 14027448523) (lf 14027448523)) (node (lf 17181819070) (lf 7674593209172499939340) (lf 17181819070) (lf 17181819070))) (node (node (lf 117108525670533) (lf 128658296324107) (lf 117108525670533) (lf 117108525670533)) (node (lf 170427993604118) (lf 1116987273641459756) (lf 170427993604118) (lf 170427993604118)) (node (lf 122059885166742) (lf 134705744871444) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211559) (lf 1044931880505704468) (lf 3211559) (lf 3211559))) (node (node (lf 6936696433977169445004) (lf 15703998488) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161600707) (lf 1117009263874179124) (lf 14161600707) (lf 14161600707)) (node (lf 17248821457) (lf 1103512763877933126) (lf 17248821457) (lf 17248821457)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 954848888546885643) (lf 7305793449980110340134) (lf 319495)) (node (lf 56628003282983) (lf 9150503880653881835548) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314800843) (lf 1008922871206674496) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 127555697967112) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695879) (lf 15704997899) (lf 8191291228506517274698) (lf 1695879)) (node (lf 8707709974640019669132) (lf 1117002666804314152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 136355147104376) (lf 5436448841) (lf 5436448841)) (node (lf 3350935) (lf 7674728317161321299980) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 128653329661976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515702) (lf 1053965469650518060) (lf 1515702) (lf 1515702)) (node (lf 122610245001371) (lf 1103473179177041956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 8191264177221939052564) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 126458467762200) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 954863182198341686) (lf 117111478853827) (lf 117111478853827)) (node (lf 23891583012) (lf 7305541231908302716936) (lf 23891583012) (lf 23891583012)) (node (lf 3457383) (lf 7305676349792728727578) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 1044931881311010848) (lf 286739)) (node (lf 87046200935750735069642768) (lf 774704901304713244) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 116560715481152) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 7231799291609604079624) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 221195) (lf 136348502523944) (lf 891813893100847152) (lf 221195)) (node (lf 1333091880732491784) (lf 819749693805658152) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121509793849541) (lf 8265096218100487585864) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1117019159478976552) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1103489669972656136) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 1044919785877618708) (lf 3293455) (lf 3293455))) (node (node (lf 8043618172539944263818) (lf 1116987273641295896) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 109955995140148) (lf 12684992669) (lf 12684992669)) (node (lf 1576312652513787934) (lf 114360618450986) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3522881) (lf 1044923084546768918) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 12483354648) (lf 7305658340891777351716) (lf 1597587)) (node (lf 12013838499) (lf 1116978477548339228) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 1026932877709574220) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 7010483398720960593928) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112710479126669) (lf 12482674699) (lf 936853188446388286) (lf 112710479126669)) (node (lf 1417261) (lf 116553870114856) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1026940575498928204) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 7305604284502109274124) (lf 2007277) (lf 2007277))) (node (node (lf 12013756563) (lf 136354072559627) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 918836590108311596) (lf 12282388627) (lf 12282388627)) (node (lf 14832803989) (lf 114358605185036) (lf 14832803989) (lf 14832803989)) (node (lf 3391773) (lf 8191093040436098662420) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682651) (lf 109963645616152) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223028272) (lf 1117002666804314164) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 134704134553680) (lf 1843297) (lf 1843297)) (node (lf 3391821) (lf 882806692101259286) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 136348770959384) (lf 1044943976207532068) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 954848888547180572) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012041) (lf 1117019163908309094) (lf 15638012041) (lf 15638012041)) (node (lf 1071986469458493610) (lf 7305676339897124077576) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385055) (lf 1008906381149601846) (lf 8191237178713918963774) (lf 385055)) (node (lf 130303739125901) (lf 136351925076008) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 8486529211176512684116) (lf 13893198023) (lf 13893198023)) (node (lf 2105593) (lf 828759097855049740) (lf 2105593) (lf 2105593))) (node (node (lf 116558232961156) (lf 136355146301451) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015777091751) (lf 981896880496148524) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 1103496267982045206) (lf 1843401) (lf 1843401)) (node (lf 3408169) (lf 936849887495585812) (lf 3408169) (lf 3408169))) (node (node (lf 8117414155484147122316) (lf 128656282812440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8338874188302428700867) (lf 15705260084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 134705745363024) (lf 15504023779) (lf 15504023779)) (node (lf 3473761) (lf 8191291199919214952470) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1368199) (lf 1035913683047514123) (lf 7674737338654227218470) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1053958871506911260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 1117009263874179136) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911023) (lf 7453367386077380771848) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 116553870213131) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 1026932871938015272) (lf 4228259887) (lf 4228259887)) (node (lf 6510223377) (lf 9150621013826612281444) (lf 6510223377) (lf 6510223377)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 18143619751945) (lf 12482576408) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644513974) (lf 9150620983040286703660) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253801626) (lf 107763145932836) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424565) (lf 1044957169273520148) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 128657893621784) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 981894682143948854) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 5903624711100845686792) (lf 128108474425509) (lf 128108474425509)) (node (lf 3441009) (lf 7305703371390492999706) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1106053) (lf 109960223064075) (lf 936849888300892192) (lf 1106053)) (node (lf 123705863938193) (lf 8412490002516081475612) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217785703672605851654) (lf 15704997952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 8191029983444245594120) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 94562295316491) (lf 7305766433879904206896) (lf 1269899)) (node (lf 102816082665643) (lf 918828887084204072) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 1035947774485250120) (lf 130305886871693) (lf 130305886871693)) (node (lf 3080313) (lf 5903633720499123699724) (lf 3080313) (lf 3080313))) (node (node (lf 14027202705) (lf 1026932871938015243) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 900814488306352172) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 134705744773128) (lf 1728659) (lf 1728659)) (node (lf 3162391) (lf 828750302298767380) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 109955995041816) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211743) (lf 123151745286196) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321435) (lf 1103486374122078256) (lf 15101321435) (lf 15101321435)) (node (lf 3227973) (lf 7674584207470803320854) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 112159246352408) (lf 1044928583044513828) (lf 872488965)) (node (lf 15235080355) (lf 1053942378832248860) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 1008922877246570580) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 7674566185375712411656) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552835717) (lf 112155286732811) (lf 936856486981271620) (lf 112711552835717)) (node (lf 26941055082509) (lf 126450682724392) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1053965471798001740) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 7305631306099873546252) (lf 1941693) (lf 1941693))) (node (node (lf 29139004465171) (lf 1035951068658057312) (lf 29139004465171) (lf 29139004465171)) (node (lf 20669964324) (lf 1026922981165400108) (lf 20669964324) (lf 20669964324)) (node (lf 1728711) (lf 87970862596116) (lf 1728711) (lf 1728711)) (node (lf 3522845) (lf 7674593213570546450452) (lf 3522845) (lf 3522845))) (node (node (lf 103914386186381) (lf 123157785346072) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 1035940071326974004) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1103496270666399806) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3539277) (lf 127555698081814) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 828759099599880230) (lf 13221601413)) (node (lf 125355869642914) (lf 1116978477548437532) (lf 125355869642914) (lf 125355869642914)) (node (lf 113813212455107) (lf 128656282812480) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906726093) (lf 7674638242969750470664) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302673) (lf 112162668904455) (lf 8191246189211708604484) (lf 1302673)) (node (lf 103915728511117) (lf 125351036977192) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1117021364676395092) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 882806691430170636) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 102265050595352) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 8412670155297269645356) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950549) (lf 111061009776666) (lf 16711950549) (lf 16711950549)) (node (lf 3162411) (lf 1044939577087213588) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 1117004865827602456) (lf 2214846487) (lf 2214846487)) (node (lf 46734412161093) (lf 128657893621812) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 134706148212846) (lf 15772475619) (lf 15772475619)) (node (lf 3391845) (lf 828750302701420570) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40134926082057) (lf 1116978477548142603) (lf 828759099868315690) (lf 40134926082057)) (node (lf 127005875298467) (lf 1035947771532460060) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 136354072559680) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696963120) (lf 7674737322161552801800) (lf 24696963120) (lf 24696963120))) (node (node (lf 5435957261) (lf 125351036977163) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 1026937269984591912) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556937) (lf 2007224) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260681) (lf 6493929535256949604372) (lf 3260681) (lf 3260681))) (node (node (lf 10404098780955983101962) (lf 14630060056) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103916399583387) (lf 119858981683252) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853205) (lf 1103512761596231716) (lf 14832853205) (lf 14832853205)) (node (lf 3359031) (lf 7231817313704694988822) (lf 3359031) (lf 3359031))) (node (node (lf 12819095703) (lf 1117019159478976536) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 981901279213813814) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 7231790284410349322248) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539313) (lf 7305793443383040573466) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597573) (lf 85763786211339) (lf 7305793446681575456800) (lf 1597573)) (node (lf 1008894837821505680) (lf 85766202359836) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503794375) (lf 119860190724168) (lf 15503794375) (lf 15503794375)) (node (lf 1071984270166999238) (lf 828747002958528520) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 42333143965709) (lf 119858310512651) (lf 7453376415266868084784) (lf 42333143965709)) (node (lf 129205167038635) (lf 1026915279751708712) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301325) (lf 9150593976835685220424) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303956185273) (lf 7231799293808627335180) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 119860995194891) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 1008900880973856812) (lf 97318457409680) (lf 97318457409680)) (node (lf 22817710148) (lf 1103473177566429196) (lf 22817710148) (lf 22817710148)) (node (lf 3293463) (lf 8191075026037589147668) (lf 3293463) (lf 3293463))) (node (node (lf 10477894764999764770828) (lf 123151745187864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911309471) (lf 136347495432244) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321375) (lf 1103496269726875696) (lf 15101321375) (lf 15101321375)) (node (lf 3260743) (lf 7674593214670058078230) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 7453277329477995986980) (lf 1409392645)) (node (lf 1351717) (lf 918836589034569756) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 123159933567072) (lf 14027399365) (lf 14027399365)) (node (lf 131407546245291) (lf 828752500516749320) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7527046280383705464964) (lf 123154631229492) (lf 999907981276201030) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 128655074705448) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731147) (lf 1008926177526284372) (lf 7449731147) (lf 7449731147)) (node (lf 17248936127) (lf 7305649320498383061004) (lf 17248936127) (lf 17248936127))) (node (node (lf 46732801155093) (lf 1117015861950873696) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 954857684640202796) (lf 1499191) (lf 1499191)) (node (lf 1630359) (lf 12349243412) (lf 1630359) (lf 1630359)) (node (lf 3277089) (lf 828759098391920660) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 109955995140120) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 1008922871206674484) (lf 13624713411) (lf 13624713411)) (node (lf 15101321377) (lf 134705745264708) (lf 15101321377) (lf 15101321377)) (node (lf 3490133) (lf 7305793441184017317910) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 102265050595339) (lf 891813892429758502) (lf 7231862348606289805445)) (node (lf 125355869642884) (lf 8265042150715703230492) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206375243971) (lf 1008918473160097856) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906480301) (lf 891813890416492552) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433739) (lf 14631256075) (lf 7674755370644922777670) (lf 1433739)) (node (lf 6936768500368374268044) (lf 954873077803057192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465229) (lf 1117015867520909408) (lf 5436465229) (lf 5436465229)) (node (lf 3260675) (lf 127555697999884) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856673923078) (lf 954848888546885656) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 855785096552530070) (lf 1026940573351444524) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610379350171) (lf 108862389141536) (lf 122610379350171) (lf 122610379350171)) (node (lf 3391789) (lf 7453376399873705295892) (lf 3391789) (lf 3391789))) (node (node (lf 4228112411) (lf 128657088217112) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 1117019159478976564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772442787) (lf 5903588682303826657288) (lf 15772442787) (lf 15772442787)) (node (lf 3539301) (lf 7305658335394219212826) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760605869319544422404) (lf 12482576395) (lf 936849888971980842) (lf 79791760605869319544422404)) (node (lf 1035927981061849222) (lf 1053965468576776220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104516) (lf 128658162090048) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007267) (lf 1044949471886704648) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 136347495432203) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 125358956118056) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322191048) (lf 1103464381204840456) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3195149) (lf 7674521155976508391444) (lf 3195149) (lf 3195149))) (node (node (lf 120407194837147) (lf 136347495235608) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 112162668904500) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305037) (lf 1103490771497566246) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 6051252714582900473878) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 85766202261532) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 1008926175513018422) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074083391570215076) (lf 1044916486537379848) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424633) (lf 1044946174559731738) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 828759099197227040) (lf 286725)) (node (lf 53330676293657) (lf 1026906483658653724) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 1053967669344895030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 196819494158374) (lf 6272568599774962565128) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 109960827576454) (lf 116553870016523) (lf 1044943976610185258) (lf 109960827576454)) (node (lf 26940786663433) (lf 9150620974244193681436) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301387) (lf 981896882375196744) (lf 121510062301387) (lf 121510062301387)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1008916276754251848) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1117015860944044072) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229187940496) (lf 1103478674856214536) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 119858310512664) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 126456320278580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8265136760400524181660) (lf 1103512761730449446) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440961) (lf 7231844335302459260950) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3489857543) (lf 1044943975939096608) (lf 1335435)) (node (lf 2886000675) (lf 1008892084880834588) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 954875283671515212) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 6125039683181291503624) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95117487743109) (lf 128654403534859) (lf 1044949474571059248) (lf 95117487743109)) (node (lf 8633913991695816810634) (lf 4295393320) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8117504253868195217548) (lf 1053958874728136780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105581) (lf 6125012663782550487052) (lf 2105581) (lf 2105581))) (node (node (lf 14161191059) (lf 125358956118027) (lf 14161191059) (lf 14161191059)) (node (lf 11879678096) (lf 8264961094718503436332) (lf 11879678096) (lf 11879678096)) (node (lf 14295916693) (lf 12349177868) (lf 14295916693) (lf 14295916693)) (node (lf 3195163) (lf 828752501322055700) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 119858981683224) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819292319) (lf 1026930672914726964) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 134703329247300) (lf 14967070879) (lf 14967070879)) (node (lf 3490121) (lf 7305703369191469744150) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630814725) (lf 15703670795) (lf 127555698196516) (lf 4630814725)) (node (lf 55528894341157) (lf 128655343976476) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 1117015865373425760) (lf 15638077641) (lf 15638077641)) (node (lf 129207851638955) (lf 1044926382142177288) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253963) (lf 136347495333899) (lf 127557308973136) (lf 253963)) (node (lf 95119232770189) (lf 14631256104) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 8486511196778003169364) (lf 14027448519) (lf 14027448519)) (node (lf 17181687998) (lf 828755799320117260) (lf 17181687998) (lf 17181687998))) (node (node (lf 85771907383428) (lf 128658296627302) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091763) (lf 7527172396562072010796) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843413) (lf 1103478675795738646) (lf 1843413) (lf 1843413)) (node (lf 3227943) (lf 855785094202769428) (lf 3227943) (lf 3227943))) (node (node (lf 8117288054694580748428) (lf 136347495432216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235342531) (lf 123159932829748) (lf 15235342531) (lf 15235342531)) (node (lf 15101206689) (lf 1103496271471706186) (lf 15101206689) (lf 15101206689)) (node (lf 3342687) (lf 8191246163922941165590) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 119857236639755) (lf 7674728331454972461094) (lf 581639)) (node (lf 56628540153895) (lf 981901277468983324) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314768067) (lf 1026937269984591936) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943823) (lf 1071957875511640072) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 15704998027) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 954875276826345512) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223437) (lf 1053967672163467360) (lf 6510223437) (lf 6510223437)) (node (lf 3449251) (lf 7674737324360576057356) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 1116978477548142616) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644513974) (lf 9150593961442522431532) (lf 16644513974) (lf 16644513974)) (node (lf 120410684874907) (lf 1103478676735262756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211569) (lf 1044946174157078548) (lf 3211569) (lf 3211569))) (node (node (lf 10805829787) (lf 15705260056) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 119858981765174) (lf 125907571876035) (lf 125907571876035)) (node (lf 195719848296484) (lf 7674476113383164837896) (lf 195719848296484) (lf 195719848296484)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548883) (lf 9059893259) (lf 855785095008075808) (lf 548883)) (node (lf 87046201075363972919787536) (lf 7527046286976412385308) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56629748359235) (lf 14631256128) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777095) (lf 7305586267904576503816) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 352267) (lf 136347495235595) (lf 936849889374634032) (lf 352267)) (node (lf 1400875) (lf 102266124468264) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1053958874459701320) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007253) (lf 7453151215494289850380) (lf 2007253) (lf 2007253))) (node (node (lf 14026940553) (lf 954875276826345483) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 136355146301480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1103490769484300296) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 6051252713483388846100) (lf 3326223) (lf 3326223))) (node (node (lf 8043618171440365453450) (lf 100059182432280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103916332482716) (lf 112155286831156) (lf 103916332482716) (lf 103916332482716)) (node (lf 192420910841886) (lf 134705745051690) (lf 192420910841886) (lf 192420910841886)) (node (lf 3547567) (lf 6125057705276382412822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 9060220952) (lf 1044926384021225508) (lf 1597603)) (node (lf 15235063971) (lf 7822239228152575868956) (lf 15235063971) (lf 15235063971)) (node (lf 1477224663142154308) (lf 128656552181836) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1117020816129425608) (lf 7231844327605877866504) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112711552868493) (lf 9060220980) (lf 127556101013566) (lf 112711552868493)) (node (lf 26941055131685) (lf 14630158376) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 128657491853388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007261) (lf 7453178237092054122508) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 136354072715384) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 954865387127341100) (lf 12550824099) (lf 12550824099)) (node (lf 14295802005) (lf 134705744805900) (lf 14295802005) (lf 14295802005)) (node (lf 3440925) (lf 6494001592850987663380) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 112162668904472) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028256) (lf 954875276826345524) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 13960151120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440973) (lf 891813891356016662) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221568645) (lf 85770966990876) (lf 1044949473765752868) (lf 13221568645)) (node (lf 125905692565667) (lf 119857236934684) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560226109437932765320) (lf 136355146842232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1062978719843958954) (lf 1044928581165465608) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 81605370723245044590002182) (lf 12482773003) (lf 7453376422963449479230) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 116553870213160) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1053967671358160980) (lf 14966972619) (lf 14966972619)) (node (lf 2105569) (lf 7231916387398939181068) (lf 2105569) (lf 2105569))) (node (node (lf 954848892909928580) (lf 85764591550488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 8265060173910305767468) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040033) (lf 134705744887830) (lf 2040033) (lf 2040033)) (node (lf 3424553) (lf 127555698065428) (lf 3424553) (lf 3424553))) (node (node (lf 8117414157133615890572) (lf 119860458258456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 136354072559668) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 15570960464) (lf 15772459235) (lf 15772459235)) (node (lf 3490145) (lf 1044949472826228758) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 128653330538524) (lf 8191246172719034187814) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 9150539909450900865052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058123378647646346) (lf 123159932829760) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1076488969238724782) (lf 7674728314962298044424) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 14630256651) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1117004865827602472) (lf 7449485359) (lf 7449485359)) (node (lf 114912858317001) (lf 1117021365750136932) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 5903633724897170210836) (lf 3178761) (lf 3178761))) (node (node (lf 1261025489527668744) (lf 4295295000) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 2031801) (lf 1117021361992040492) (lf 2031801) (lf 2031801)) (node (lf 990912328639266970) (lf 1103490771363348516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473717) (lf 5903651740395191353366) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 1117015860944044056) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 981896881167237174) (lf 117111747322053) (lf 117111747322053)) (node (lf 125909316706469) (lf 6124985639985762959368) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457393) (lf 891813891624452122) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 112159246352395) (lf 999900283084193824) (lf 1138821)) (node (lf 88521290514576) (lf 1053936881274028060) (lf 88521290514576) (lf 88521290514576)) (node (lf 12027736546106405347334) (lf 136351925076032) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526567) (lf 1044917586049024008) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1400971) (lf 918828887084204043) (lf 7305793455477668479024) (lf 1400971)) (node (lf 129204361732267) (lf 954857684640038952) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301381) (lf 128657491820616) (lf 121510062301381) (lf 121510062301381)) (node (lf 3080313) (lf 6124994649384040972300) (lf 3080313) (lf 3080313))) (node (node (lf 7674638256168252833928) (lf 1035940071326973963) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4362477613) (lf 918828887084269612) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 1103512759717183496) (lf 14698569923) (lf 14698569923)) (node (lf 3211543) (lf 7231844334202947633172) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 112155286732824) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 125351036977204) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 1103489672657010736) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162439) (lf 8191093041535610290198) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 116557292929048) (lf 828759099465662500) (lf 1409359877)) (node (lf 12013887651) (lf 9150404801462079504412) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 1026937275756085332) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093896) (lf 8191075019440519381000) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112711552966797) (lf 116557292929076) (lf 127556503666756) (lf 112711552966797)) (node (lf 11068262641749675245580) (lf 136347495333928) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449747535) (lf 9150593979034708475980) (lf 7449747535) (lf 7449747535)) (node (lf 1810621) (lf 7453205258689818394636) (lf 1810621) (lf 1810621))) (node (node (lf 46732801122323) (lf 1035951066443415563) (lf 46732801122323) (lf 46732801122323)) (node (lf 20669964308) (lf 128655344107564) (lf 20669964308) (lf 20669964308)) (node (lf 1728663) (lf 1103478675661520916) (lf 1728663) (lf 1728663)) (node (lf 3178785) (lf 8191102047635353419796) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230797) (lf 125356808634392) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033730115) (lf 128656551280692) (lf 5033730115) (lf 5033730115)) (node (lf 193520556703776) (lf 134705745215550) (lf 193520556703776) (lf 193520556703776)) (node (lf 3391829) (lf 1071957876451164182) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 7305703377987562766374) (lf 11074183301)) (node (lf 1026915284114751620) (lf 7527172387765978988572) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416455883) (lf 1117002666804314176) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906726061) (lf 1044931879700398088) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 112162668904459) (lf 1044943978355015748) (lf 1433745)) (node (lf 130304007577741) (lf 15703998504) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1026943874973335648) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 891813890684928012) (lf 3195139) (lf 3195139))) (node (node (lf 84022336846697872777953286) (lf 85766202163224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 100617327796375) (lf 1053958872580653100) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711852233) (lf 96767761055776) (lf 16711852233) (lf 16711852233)) (node (lf 3195179) (lf 7305793440084505690132) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 119860995194904) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 1117015860944044084) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (node (lf 3424613) (lf 7305631313796454940698) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79790579942186610048679940) (lf 94560953106443) (lf 7305703380186586021930) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 128657491460124) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 1026943867054456896) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317522141232) (lf 8191246156226359771144) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 2214731785) (lf 126450682822667) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 128657088217128) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 1103458883646619656) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 1270031589404983306) (lf 123151745089560) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 105015911276715) (lf 1008906378532012084) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853197) (lf 1103478676869480486) (lf 14832853197) (lf 14832853197)) (node (lf 3408183) (lf 7305604289999667413014) (lf 3408183) (lf 3408183))) (node (node (lf 14966579351) (lf 136355146301464) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 8265096208204882935862) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229124) (lf 7305577260705321746440) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3252619) (lf 7674728324857902694426) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 9060024344) (lf 7674728328156437577760) (lf 1204359)) (node (lf 123156108132496) (lf 900805692213329948) (lf 123156108132496) (lf 123156108132496)) (node (lf 15503777987) (lf 1008916280176803912) (lf 15503777987) (lf 15503777987)) (node (lf 1071984270166999206) (lf 7305604282303086018568) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 42334217805837) (lf 1008900883591462956) (lf 7674737344151785357360) (lf 42334217805837)) (node (lf 129205167055019) (lf 1035922479140667432) (lf 129205167055019) (lf 129205167055019)) (node (lf 130306155323533) (lf 1053967670552854600) (lf 130306155323533) (lf 130306155323533)) (node (lf 17249018041) (lf 7305586270103599759372) (lf 17249018041) (lf 17249018041))) (node (node (lf 1812127763) (lf 1008922871206674443) (lf 1812127763) (lf 1812127763)) (node (lf 11879694508) (lf 1026915279751774252) (lf 11879694508) (lf 11879694508)) (node (lf 22817710100) (lf 93467883945996) (lf 22817710100) (lf 22817710100)) (node (lf 3326231) (lf 1044923084412551188) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 125351036878872) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325111) (lf 918844280247222324) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 114361021104176) (lf 14967070927) (lf 14967070927)) (node (lf 3293511) (lf 8191102048734865047574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 123151744958475) (lf 1044931881579446308) (lf 2483134469)) (node (lf 55528894275619) (lf 954865386053599260) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035269) (lf 125358956822628) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307900137643) (lf 7231862342004387381256) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7527046286980976582794) (lf 125351036878859) (lf 127556637884486) (lf 7527046286980976582794)) (node (lf 1351106279510409228) (lf 12482773032) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6375989319) (lf 1026940576035799124) (lf 6375989319) (lf 6375989319)) (node (lf 17248805055) (lf 7674584201973245181964) (lf 17248805055) (lf 17248805055))) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 119858310676524) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005383) (lf 1103489670777962516) (lf 14967005383) (lf 14967005383)) (node (lf 3178789) (lf 7305703368091958116372) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 116553870213144) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 1026937269984591924) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1103512763743715396) (lf 123710025113761) (lf 123710025113761)) (node (lf 3539285) (lf 7674728322658879438870) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 85766202163211) (lf 936849888703545382) (lf 1105927)) (node (lf 1368103) (lf 8412616103305648078876) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 128656551280704) (lf 129207314784459) (lf 129207314784459)) (node (lf 1067481769849749676) (lf 909828288926007304) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1695883) (lf 14631256203) (lf 8191264204709729747014) (lf 1695883)) (node (lf 8707709976289488486564) (lf 119860189790248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465225) (lf 128658163056740) (lf 5436465225) (lf 5436465225)) (node (lf 3293443) (lf 1071957875780075532) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 119857236639768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 828762948696850582) (lf 128657491591212) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439131) (lf 114359947362336) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440941) (lf 7674737328758622568468) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 1117009263874179096) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 136355146301492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 6272523563778688778248) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359079) (lf 6494019610548032061466) (lf 3359079) (lf 3359079)))) (node (node (node (lf 79174032212100) (lf 9060220968) (lf 127555698245674) (lf 79174032212100)) (node (lf 1035927981531652230) (lf 9150593952646429409308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12248998395249496195084) (lf 1117018059967332416) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007251) (lf 1044957168468213768) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 954873081225707592) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 126458467762216) (lf 12819243183) (lf 12819243183)) (node (lf 8265082710607389065360) (lf 82472499068936) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3244301) (lf 8191029990041315360788) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 94561490010136) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 116560715481140) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101304989) (lf 1103492970520854566) (lf 15101304989) (lf 15101304989)) (node (lf 3309887) (lf 6125039690877872898070) (lf 3309887) (lf 3309887))) (node (node (lf 35736342749213) (lf 918820090991149084) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182341) (lf 128657491673142) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041038983332) (lf 5682272789415183171592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3449251) (lf 828752502127362080) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 7231916398394055458848) (lf 548869)) (node (lf 53330676293649) (lf 128653329760284) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172895966150788) (lf 109963645616192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777123) (lf 6493929528659879837704) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1138699) (lf 123154362794024) (lf 7674755355251759988778) (lf 1138699)) (node (lf 26940786647049) (lf 1117021360918298652) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323595) (lf 9150503904843137646664) (lf 130306155323595) (lf 130306155323595)) (node (lf 134155586912434) (lf 6493920523659648335884) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14026940557) (lf 1026930672914726923) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 128658162090024) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 134702523547656) (lf 1745107) (lf 1745107)) (node (lf 3244303) (lf 7674539170375017906196) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 1026915279751708696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107373) (lf 15704997940) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1103478677137915946) (lf 1826911) (lf 1826911)) (node (lf 3473729) (lf 7674566193072293806102) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 9060122648) (lf 1044949473497317408) (lf 1597579)) (node (lf 11208532131) (lf 1026906483658752028) (lf 11208532131) (lf 11208532131)) (node (lf 40136939708425) (lf 119860459159628) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608659657) (lf 6493974564656153624584) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112709673787525) (lf 1116987273641295883) (lf 1071984266475061296) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 109955995041832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707800064226900869260) (lf 9150539935839179931724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2105565) (lf 6272586616372495335436) (lf 2105565) (lf 2105565))) (node (node (lf 10403111059) (lf 126458467762187) (lf 10403111059) (lf 10403111059)) (node (lf 12550856883) (lf 1053942379905990700) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 1103490769752735756) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244315) (lf 7305649324896429572116) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 128655074705432) (lf 88521223397517) (lf 88521223397517)) (node (lf 860289795624386718) (lf 1035937872303685684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1827023) (lf 134703463465030) (lf 1827023) (lf 1827023)) (node (lf 3162443) (lf 7674638250666331865110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 15704612888) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 55528894275589) (lf 1116994972639232028) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399305) (lf 128658162794596) (lf 14027399305) (lf 14027399305)) (node (lf 1071986469458690250) (lf 828755799051681800) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 385035) (lf 136348770959412) (lf 127558248497246) (lf 385035)) (node (lf 130303739125925) (lf 123157785346088) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 1053965472334872660) (lf 14966989007) (lf 14966989007)) (node (lf 140753462083774) (lf 7453250294686092181516) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 954848892909928580) (lf 1117019159478976523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 981894681472860204) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745097) (lf 134702523662358) (lf 1745097) (lf 1745097)) (node (lf 3309863) (lf 882806691967041556) (lf 3309863) (lf 3309863))) (node (node (lf 8117414157133615939732) (lf 918844280247222296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161633475) (lf 125358956118068) (lf 14161633475) (lf 14161633475)) (node (lf 17248821409) (lf 134705745313866) (lf 17248821409) (lf 17248821409)) (node (lf 3408225) (lf 1044943975268007958) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 1008892087498440732) (lf 8191237165519779430438) (lf 1122439)) (node (lf 56628003266595) (lf 8265096193911231774748) (lf 56628003266595) (lf 56628003266595)) (node (lf 8043708269824413548682) (lf 1035944469373550656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 7305766411889671651336) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 136351925075979) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 119860458258472) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 9150621011627589025888) (lf 6510223433) (lf 6510223433)) (node (lf 3482023) (lf 1044943974596919308) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 94560953106456) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644513974) (lf 1053967668673806380) (lf 16644513974) (lf 16644513974)) (node (lf 999920078253867210) (lf 96768029491236) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309873) (lf 8191291198819703324692) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 136354072559640) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 128655074787382) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 1044912088490803208) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375473) (lf 7674611231267590848538) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548899) (lf 9060024331) (lf 882806692772347936) (lf 548899)) (node (lf 87046201075363972785569808) (lf 7822194192156302082076) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 56630151028807) (lf 123157785346112) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407277777063) (lf 7453160220494521352200) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 614411) (lf 94561490010123) (lf 999900284157935664) (lf 614411)) (node (lf 10994466657705893576714) (lf 94562295316520) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 1008926176720977992) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 7674512144379207122956) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 119860458258443) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 819749693805723692) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 1103492968507588616) (lf 1794259) (lf 1794259)) (node (lf 3195157) (lf 6125039689778361270292) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 12482674712) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 116553870213172) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 134702523875376) (lf 15101321435) (lf 15101321435)) (node (lf 3178821) (lf 828752501456273430) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 4295163915) (lf 6494019616045590200356) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 981884784794320924) (lf 11476983971) (lf 11476983971)) (node (lf 1477224663142137864) (lf 1117004870257147980) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 136355080093924) (lf 7305631303900850290696) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 95118293049477) (lf 4295393291) (lf 891820490707484740) (lf 95118293049477)) (node (lf 26941055131661) (lf 123151745187880) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1117012568046501964) (lf 5436465227) (lf 5436465227)) (node (lf 2007229) (lf 8781343810401557757964) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 1026943869403299936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 119859251085356) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 15570403340) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3473693) (lf 828753600833699860) (lf 3473693) (lf 3473693))) (node (node (lf 103914386186389) (lf 116560715481112) (lf 103914386186389) (lf 103914386186389)) (node (lf 1441187619047604256) (lf 119860458258484) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818512) (lf 16443572408) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457357) (lf 936849887629803542) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 85764591550475) (lf 1071984265669754916) (lf 10000375941)) (node (lf 125905692565637) (lf 1026906483658850332) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 954873077803057216) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 828759097586614280) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187979) (lf 109963646132296) (lf 7674737351848366751806) (lf 1187979)) (node (lf 97318390243469) (lf 14630256680) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 7305703363693911605260) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558702747780) (lf 774704900767711256) (lf 116558702747780) (lf 116558702747780)) (node (lf 101717107859607) (lf 981901278542725164) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 93468823470106) (lf 2040009) (lf 2040009)) (node (lf 3457321) (lf 1071957876316946452) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 1008918473160097816) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 1026943867054456884) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 1103512764549021776) (lf 15369789635) (lf 15369789635)) (node (lf 3514795) (lf 1044957169407737878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133852274697) (lf 128653329661963) (lf 1044943976341749798) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 1008926173768187932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 125358956118080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449747505) (lf 8191237149027105013768) (lf 7449747505) (lf 7449747505))) (node (node (lf 2214731789) (lf 123154362794048) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 119860995194920) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1117021365884354662) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 6051207677487115059220) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 112155286634520) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 102266795638836) (lf 105016045559979) (lf 105016045559979)) (node (lf 999919527894007962) (lf 1103496268921569316) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506485) (lf 6272586621870053474326) (lf 3506485) (lf 3506485))) (node (node (lf 12819095707) (lf 128658162090008) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 8265060179407863906358) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 6493920521460625080328) (lf 130307766132933) (lf 130307766132933)) (node (lf 3482023) (lf 909828290133966874) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 127555698163744) (lf 1204357)) (node (lf 1008894837821505680) (lf 9150359765465805717532) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027736546106338197510) (lf 918844287629230152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 5903651732698609958920) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1663115) (lf 954857684640038923) (lf 7674728336952530599984) (lf 1663115)) (node (lf 102815948431523) (lf 119858310512680) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323589) (lf 1117012567778066504) (lf 130306155323589) (lf 130306155323589)) (node (lf 3080313) (lf 6493929530858903093260) (lf 3080313) (lf 3080313))) (node (node (lf 1204243) (lf 128656551280651) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 954857684640104492) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 81373255860236) (lf 14698569875) (lf 14698569875)) (node (lf 3227927) (lf 7305631310497920057364) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 116553870114840) (lf 15944730714125) (lf 15944730714125)) (node (lf 1432179319744348190) (lf 126450682822708) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1843423) (lf 1103490772168654896) (lf 1843423) (lf 1843423)) (node (lf 3211591) (lf 7231871356900223533078) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 14630838296) (lf 7231916400593078714404) (lf 2483101701)) (node (lf 15235113123) (lf 102265050890268) (lf 15235113123) (lf 15235113123)) (node (lf 15638012103) (lf 128657089052756) (lf 15638012103) (lf 15638012103)) (node (lf 136355080077512) (lf 1044923083607244808) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 6346382602072256233604) (lf 116553870114827) (lf 909835988728627270) (lf 6346382602072256233604)) (node (lf 1351106279510458404) (lf 954863182198259752) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 1153055660864929980) (lf 7674566187574735667212) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 29139004497941) (lf 128657893941344) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347742228) (lf 1116994973712973868) (lf 169328347742228) (lf 169328347742228)) (node (lf 1827015) (lf 96766955749396) (lf 1827015) (lf 1827015)) (node (lf 3211553) (lf 1044926382947483668) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 15704997912) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1117004865827602484) (lf 5033746499) (lf 5033746499)) (node (lf 15101321425) (lf 1103490773510832196) (lf 15101321425) (lf 15101321425)) (node (lf 3424597) (lf 7674701301061115166742) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 85770967089180) (lf 1044931881713664038) (lf 13221666949)) (node (lf 125355399856260) (lf 7822320292945868685340) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509478091) (lf 954875276826345536) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906676941) (lf 855785093397463048) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 116560715481099) (lf 7674755369545411149892) (lf 1695889)) (node (lf 103915460010125) (lf 136347495432232) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 1035951074228093024) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227907) (lf 909828289194442764) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 900805692213133336) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950537) (lf 134702523744288) (lf 16711950537) (lf 16711950537)) (node (lf 3244331) (lf 7674728321559367811092) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1008922871206674456) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 1035953265466703924) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 5534653800828964536328) (lf 15504007331) (lf 15504007331)) (node (lf 3457381) (lf 7305649328194964455450) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760533807327459983364) (lf 9060122664) (lf 1044931881982099498) (lf 79791760533807327459983364)) (node (lf 819750800901554310) (lf 1117012564825276444) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 128657893621824) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317522141232) (lf 1044943974328483848) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 3288473609) (lf 15703998475) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1103463281693196296) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326217) (lf 7231799298206673846292) (lf 3326217) (lf 3326217))) (node (node (lf 87421711769747) (lf 125351036780568) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 12482773044) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853149) (lf 12349390886) (lf 14832853149) (lf 14832853149)) (node (lf 3424567) (lf 7674539171474529533974) (lf 3424567) (lf 3424567))) (node (node (lf 14966841503) (lf 85765396955164) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 8412670160794827784246) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 7453151213295266594824) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3375481) (lf 7453376403172240179226) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 2684551179) (lf 8191237162221244547104) (lf 1335431)) (node (lf 123156108116112) (lf 918820090991247388) (lf 123156108116112) (lf 123156108116112)) (node (lf 15503843527) (lf 1026930678686318664) (lf 15503843527) (lf 15503843527)) (node (lf 1044962122311188646) (lf 7453178234893030866952) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 80999653353768227677749252) (lf 1008900880973791243) (lf 8191246178216592326704) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 128654403534888) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793800333) (lf 9150620998433449492552) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712016057) (lf 7453160222693544607756) (lf 16712016057) (lf 16712016057))) (node (node (lf 10134659219) (lf 128657088217099) (lf 10134659219) (lf 10134659219)) (node (lf 97318457409680) (lf 1035922479140732972) (lf 97318457409680) (lf 97318457409680)) (node (lf 186922681532436) (lf 1103478675124649996) (lf 186922681532436) (lf 186922681532436)) (node (lf 3408153) (lf 6125057704176870785044) (lf 3408153) (lf 3408153))) (node (node (lf 1279039888305635340) (lf 126450682724376) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325103) (lf 954873077803057204) (lf 12819325103) (lf 12819325103)) (node (lf 1827035) (lf 134705745100848) (lf 1827035) (lf 1827035)) (node (lf 3342663) (lf 7305676347593705472022) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 125353386082328) (lf 882806693040783396) (lf 4630618117)) (node (lf 29140078370853) (lf 119859250954268) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 15705260218) (lf 15638012101) (lf 15638012101)) (node (lf 131407411962059) (lf 1044925282630533128) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 126450682724363) (lf 936859785516154954) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 109963645616168) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 128657491918932) (lf 7449731143) (lf 7449731143)) (node (lf 16040845503) (lf 1044925282898968588) (lf 16040845503) (lf 16040845503))) (node (node (lf 83418980732527781374738436) (lf 1035953265466703883) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 170428463505446) (lf 1026915279751872556) (lf 170428463505446) (lf 170428463505446)) (node (lf 14967005335) (lf 1103496267847827476) (lf 14967005335) (lf 14967005335)) (node (lf 3195173) (lf 7453277320681902964756) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 14630256664) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235326147) (lf 1035944469373550644) (lf 15235326147) (lf 15235326147)) (node (lf 15101305041) (lf 1103496271203270726) (lf 15101305041) (lf 15101305041)) (node (lf 3162463) (lf 8191237156723686408214) (lf 3162463) (lf 3162463)))) (node (node (node (lf 73735) (lf 918820090991050763) (lf 127555698212902) (lf 73735)) (node (lf 30239321546787) (lf 1053952274437046300) (lf 30239321546787) (lf 30239321546787)) (node (lf 120410416439491) (lf 1117004865827602496) (lf 120410416439491) (lf 120410416439491)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 125356808634379) (lf 1044949476047454278) (lf 1302663)) (node (lf 8707655931444491223180) (lf 1026930672914726952) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223439) (lf 1117018066544164964) (lf 6510223439) (lf 6510223439)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 1008892084880637976) (lf 12282159251) (lf 12282159251)) (node (lf 855785096552431766) (lf 1117012565899018284) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245066955) (lf 134705744969760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457325) (lf 8191246162823429537812) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 123159932829720) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 128655344189494) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 828739306377019400) (lf 1876069) (lf 1876069)) (node (lf 3408231) (lf 828755800259641370) (lf 3408231) (lf 3408231)))) (node (node (node (lf 900799099506311300) (lf 4295294987) (lf 7305793452179133595690) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 8486529180390187106332) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 1117019159478976576) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007219) (lf 1071984263790706696) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 119860189790215) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 15705260072) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 1103472077786349576) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293453) (lf 1044917586854330388) (lf 3293453) (lf 3293453))) (node (node (lf 120407060603027) (lf 94562295316504) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 14631256116) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832804045) (lf 1103496269055787046) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 6493974572352735019030) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732825) (lf 954848888546983964) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412670172896167502018) (lf 1117012566570106934) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455)) (node (lf 3473785) (lf 828753601639006240) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p33481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8a152c095054943d604a90f4854f025415350f9812a43e2210c06d0841058e0348162810b019c04240b9812202e205bc091016d02f604880bc8beb1a2c2fa45fd8d1617f22fcc68b0bf117ee34585fa8a5f1a34297408180ce0202350c6890d4143be04990ee8313024c0c441878126061a0c6c093031943a603590e8a3f71b3435b51f98cae1ada8b5c06922d505c6045811b032605c28fbc5d9005d47ae24c84fe861b199c186475f8fde1d7a8c5c0f723151f0e8d08b868eb3040c10a41c580d2079c0b141c3838a1ad40e146ff85d603ec1d4831885230a443ac87c30dfe477404f4735808e04048874703a3d616b438188050e6a0c54106477b8ef60e5a8fac38707011df63e1877c80fb012c03e4723900a1c8a3a3c08901e20acc01e809e8dbb004436e8746a3e704640b28154a3e30b8c8f7c10506451f0612190f28e13089c12b40cd819a1c243f287c10b1143de04a90f6a3db019c0258080a3d703fc25980cca3d31c2406651e7898e03aa371c6e30145479617f8322a3c71e5437646df80be023c36f91cca3c31fcc8efc78d0f160ec28eec1910429476e23884fea2ff45fc066515f85de457a8ecc09505f203aa235c09708d5470e08782168f3318048e14707819a1c0c38388050fea1bb43cc8077000e1042237c09708dd475e03582fb01d5475606b91d381d20c7a38dc33d0e35474601980a2a39f035c19147578de21d5a8e6c4af00be0edc2148412a397033438386f100f147262e285028e1b1c3406651c78a5a15620abc05f02d2055a8e2c0d301ca0c7a8e1c6df0829470638180cca2c34584135477b8ef603328d3d1a70e8d461e02f8283006e01d28b4c16901ea0a14174871b80be1c6c3e1874704d2002c00291688e37017c37a871b230d45fe8bf826c8ef71c243f2877aa37f034c0728322a37b0aac18d47278e2e1c9a8b8c011019a45c436a51bb81d2140a3c9c7f50f2546e611482e0a36f047c8cc479f8efe1e7a371c6e3019946d602882c5236708a412847058e0a03328d8c105063546be37886fc851f023414751ad85121d3c3ff514786220ec23a6d1470e9946ae34f836ca3531d648d3c7c30dfd460e0488105059e460a8d2c7fb0f09468e8d089a1178204e451451a1a34204dc09d8a6aa343276c09e89628dbb1f0c36e519f8eda1d3e3f7874ea2bb03348ae80768dd31ba43dd519d862e0eaa3fdc7fd0ff51c2e38580cc8f6b20243da515b8206456a8cdc4c901d5466603481f3069a058a3a9c8050ea5449602591248e8b1fd43a251978e721bc63fa86f0a317018c142918aa32b01840ab46d980c21b628c9c1110b8a08728a9c3330d27454c349407f809201fa8c5c03500e91bee40386faa307014405b4755900e1d528bfd1830e891d06031918a8dc71c0c40286f88dbf1e7c06686e30e191b4e3a087470da61b7c376879d22fd464638380cca2ff45fc03c518f819a104c383918d8fea1e628c5c22504d546261db8416a30f01d400181548ecb027c18c86fb100e1d928c2d185019946068c080cc8e2f1fd438b51858e2e460e3fa8706a3031c2438c81548db3033438386d90e2e05723b3c6df0ecd45fe0038412a2b702440db915a8e272014389517d80c200dc07a816922f701d48bcc0cd22bb457437647298fca1ca28b2d1650e8145de0ec8154a2eb0c1c1ae5173900a1d02392c8070e491e564028794a2e3201c38247a98e521f943d4516f8e6a082a104c0fb041203348ae87348317024c0c5516d819a1c1c36c871702ad45ae08f8162a2d3055403a91678e26459640286ec8e1f201c387425b812a096a88ac0972229458e36f8746a2c31d1c06686df0e15096e18182a484a7094c00c825aa2bf0894134515d900a1c0a8adc04f016d020e0338082a2b314b40a547ed80d60c1c11382788dcf1b9c3f6512f803600b4128418f8126063a3bcc4e7225d1bae3758778a2af08c411986868dd31ba44005155815612b28a9c7f90ed320243b446e58ff61b943c283aaa2a30c3c1d5514f8f9a1ba43c483aca29b445c017514b840a0eb23c0c7810ee7202c3b9514984060eb23b5c76b075a451e3728784a28b099419f47b78ffa1eda8a1c12b0d0d1c863748720a283015412a513f8ffa1daa89ec5830156084c0e4513b846e0c14151513986060a8289bc301054544d62bf865707ee128a899c653226315d422e84a2a25f1a442d785058ff61ff43e444fb89f6035c282512d8d961a82895c01700561002894c22b04520e0a893c37f07060254114830305450b0e11482c3054101f6033810b00f94496033844b0105448e0918144a2070f048815121812e132c1e0846ea23f0e1c1c1407f80ce042403f47198fca1c6288ec42122371824343511981ba038c0175117845608b43435115899a11ba889c69f0ab144462bd84a8a21f019c03e47bf900a1efa886c57b0959087e06880df0435086610f80d30431442e2de9109898e140a883c32301ca086a882c10f0645440e04b84cb08cd440604b83bb220110c6262806d08620ee421051018906130c23350ff8cb619f487ec58307161ada87dc5830d6d43e631d90f7860a0a9287ac22f054143ce34985e321e31fe43e9c8090fa513e62bd86b689e313c427c80eaa1df04b40c450ed8a16143401750eb862a19e2874c22f060209fa873c315056d439627184e71969) (ReplayFast.packedGroup 6 0x1f1a975c1070a0110261e0842087ff0ffc00d8408a5d3041c05d52e780a6123c972c3bb08014b8e3e985e0a5c30f6424052df8a1214ba96ec089011a33c296dc575016a4b660c081caa5af0fdc29752d58f561f1a969c3f70bf54b4622e9274a59f0a6c88f52cd8b0e15a2965c5cd0c8d4b262ba845d0acd4b1e2bb92c2a58b1f1c2d752c3830215a2960c5d1005d4afe1f784ac92870c5c33c4935840a16d2493c1430a5d24562e885cf005d21ae435859f124d21ae435892691eb147428d8131079a073425681fb111313642da486b9286143c44486cd126a23d4353808f0112159c2b4845d122a139423f87b30e664abc43552bd8a12159a95dc181255b143c2b448e1870e1ada109d1a507590846109821101d521ae470818110d533c618a82b8927f0c2c3364889911224d449f892724ea222449a8593255a1b1436086390c8633c295ac13d034133c6045808d19e2353c47083710d6d4ab636084cf0cda251e18586c4927f15c449348bf871e0eb2451c29b0c91222649f92b5124e23d447088890d6e19f4344894711464abc43581810b3e15a2451d2a90e592226044808d255a0e1c39788a3117e1d7c15d823f11114ae62cf86c4a56f0a6c1be52b5a56a4adc43552b591ea4abc39787af256a249a95bc577124d4ad69598575122924fe49f92b3256a2452959c08f01124ac249fd2b3127e19444a152b38f661d8c044808d1286195495988a2a56b194c4a152b38576090444452b189ca11fa957c08b01124aaa956c08b01120e2443592ab8406067a954c7fb0d214a9e267866ca54b1ebc39752a3811e12ec3d352a18122040c075529f802e094294ec5750ad94a6e02980b8a533015412b529788264a568f18078a3cf07ac08891e6a527066404f52918d16095a947c5d30c8d0e5617583a90e161df41ca528d8afa0732945c039084e104c944d1e300ed4a1e2b8857b0312005c05c5285808e02e2941c4c90cd916762ce92818a1e159a93fc1ed024e061a93ec65b095549ee2b090eea463027c918820aa4f314d42b3527783be0cf40aa52758a1e15c42c78566834b04840f281a5030d49ce079803f08f2028a915c651245547de0c3818b025a159a871c03700f143762ed91f6a1b7437425984bd21b5437687184b121b949c63098686a4df1774343526d8b021ada935c447010949a61e283c30d0d499e3cf8410a4cb0bf492a5263a2d21002930c4c50841497e26384470a0549760a585810391496e111918722ca09a292cc10b24af112c042525582260c8a929c6ed09661e9a928c2fd23dd493e2de821ca49b1f740148144a4971b342cb86c4a493194c32652478cca1b02922c5cd0be9490e17f831ea483039410a523f81ca441291ec1f7074d48ee2bf86b6a47308b42e68256a46f174c326523587661042919c20b014248c637d8736a45f45a4202522d86a61a1a915c5cd0c99465e8cb820aa2fb00cc076917ca45311040415227805a095a912c3330ed21e0c1d55223a22e095a910c69f0c6d0b6616c82d70d6d487e2ff8634a3834704376521da2e60b7e16f8368a4370ee42005219805a100a8b7c7a722dd485e2db8502a42b44a41284727a32a1c9c0b95213803e0942908c2ab01750a4607b82e7011a0abc0198290a41f01e48afd16522bd483626983b90841482e3448366a413171c35b5207874e0c2c36052058766104a901c65505b90b7e19d826885b70b7c35982daa403014408182d7037602da8ffc6530d6d47f60148258a3e717cc20251d1824a1a1a8e0c71302ad46a61dc8404a3130cec1b1517f8caa0b828bec09f23520a3a8bbc717232945a61df83bd0d0d459e02882d9094202ea8b0c07522ce45da88ec6cd0b2e1b023b2c0f1007a0acc3b25107822213f23acc1b70eb1202e08e815c8e0703fc381476581121d92371c0890dc520260319160900f018c8bf480580da447236fc4b70dbd1b4e03286d28ffb074c8be458d898216323fac4b923111fbe08791068fcb074c8f9415783a6055a3f1c1d322d11f8604491d08fbb0154128407980be01e203ac05f00e901ee02f807a80ef017c03b426980c609a2051c089014505ce045817282eb022c0ba441380ca104a04fc089013d10460328410882f019420b441580ca1052137c06304dd09ae031826a84db018c136415d80c205720acc06102b1056e030815a82ab01840aa4451811e1142050c08901411f563fe87e08eef1ff43bb47cf8ffa1f523d5c8090f551d6e404875a8e57202439546d78fea1b5a388c7f50e211e9e40291c08da32014368478d900a1e9a3c5c78d0f151dc63c687708ec71e343b147518f1a1d42399c78d0e651f363e787cc8f771f3c3dd47b18f9e1ec23d2c7cf0f491cc63e787308faf1fbc3f147af8fde1eba3d1c7ef0f451f163f787d68f23202c3ee477f8efe1f1239dc7e50e751b5640386d48e7f201c3c846e1900e1cfa008c6e100211b6e36d80108daf1b5c00846d58daa0042368c6d10021457e031915ea2ef0474030917682e307440b8513b812a44ea89bc095226d44e604a9138a25b1a24896512380aa448a161c0950585442e088910a88cf025c23340bf812202fa05dc091017517de34585f684ef01ac13b4469812e11a2236c09708d909fe035827e84f701ac13d427980d609e213ec06b04f90aa604a82a88543025415042a3812a)) (q (ReplayFast.packedGroup 6 0xcf407c8153201a1afc80c82f50f31506e168941b0a9e1524a18543780ce398aa1ac0671bf550c606f80d1043a019c00e8013029650d4a18942f286605946fd5435803a004c0a580df01a2087485288fd286a22c294bc00f000a4a5aa1ac13b1e3950ce03480671c2950c6036806908523f1c0b49024a85f019c71b53f387124fcaa16c54f106150ae1ee873f0ddd50a62158fbaa8370b442a7941b1061509e0338e58a84b01b4a12842908563d52a12c06d00ce37d42128df2a81b01a4033940c82a3054c0a89170a84710a421590aea8431bb43ca8410a83f008400985ef080939f62148e7ca83b196435b541b89ce20eaa0cc62b09ce2202a0bc31707614a2e1d9928aa82b01b403580671c8640ac1439054a827178c441d377066521de43b813b11055046465893304ca221aa06cef5281a37c40348067281f0594704540d80d23bd40338e289deb50340b4816b1de9503678981671f01502e70881651bf1502600e80130295501e0b38faea80b037c068821ca807059c0b48f1a9cab0a0472a54018026007c32b865b04b14bbe1c592eea7e715dc0c081c6a14b2414418820511d141360b4816b1df51f2689f87c885a34fcc34f854f0d961a2407180d12802500ca0394091076080c40c850310620384068806d00d60084009904d280a41c486f8285084e429486c831b059a0b4435b85810b061002a04c067040a241403993e31cf5501e07180d111d220b40398503280b019c73d540381be034410e80e30a06409aa00c0df01a2087440e888710fa08149f19026a7ff03840688322904f215c41353fd8aee1ada826c06b00ce39ec838828320994fce2a793f2a7f701b403480671f5a396c0b49010a7f338ec1408e4ea7ef01ac0338e4120a60a1c81453f5850a0a0c81a53f381c6034428180671cbe01ac82e80e101be034410e832327de42349f8c28510394fbe03480671f5e397c0b49012a7db19642fe53eb8b96187a9f4c06d00ce396c1419040a7cf01b40338e5b050a422a9f2c013003e095a962d3a525894f8e07180d10a054f86379879b08521044003807690130ba440446d38da609aa9efc38706fd4f7611193c585ea09aa023c047278948a60269228a7b7134c210500b8ba6193a801d00b050a400a9ecc0e701ae08729ebc48f27ab0eec23345618ac2063a9e9d15704ed4f4605b80bb21f70e2487d480b83b2202a9e7c511279b0f2434353cb81a2033c1dd8057005d09be177826ea79306b40a753c78aea11542ce472783b204740c981650e4d4f160808080a7870ff402a85fa8427084c34b53c1835e053a9dfd3b90d0d4ef61c581c9251a4eee090818ea773133c31f83c908d122d610893b090c3218445a8961027629a245ac137027a2762430c99d144e04e45de4827903220d409e882690af22d442b813b10c122d609c813711694ede97187f8a76b141c34353b38092020a9d8c57d0b914ebe28785670812150a9d6c3d50bc14eae0f49306a753090c9d3c3370eda1f142f153a587ae4b8a9d1c7e90cf14e8622e84aaa717172c9c552e58bee17d402c92e4a73f173414a8648a73b0e2c32d80b505c14e6e1f283f5005d4e66120831105794e5e02980bea46f025c04a92368f9f1f3c3f553958b964e4e20d861ea72304c419b538f8b0e16ca9c6d07d1db60abc848538b8c4e17d29c4c38f0d853b161598ec4a70f025c04985770ad54e1617787a6a6f3025c04a922b0122009c00a865326f14e0e3dd851aa7030244011801501264dfe0a581caa6fb160c2544f038ff21a5a744cf131e06065474453738ae24dca9bdc38f24954de625584a909e61012349c69306694dde3e2876ca6eb04dc19a5373812e024c2c9856aa6e3025c049857326d14dbe34f8f1ca6db14749b5c3350f7b1dc43de525d8122008c00a809324ba070a9b4c5090ad94d9e00a802504a14d960198074a6c70c8c16d53618c0e1a1a9afc5390d894d76170935b81b6033c19153598b961a1a9abc015004a095a9a3c09701264d1a375c2d1063d0d061a086910dd6200a9aac50309514d4e04b809326a3143c2b6534f8dd214729a6c0db019e0c7a9a5c7d30bc54d264018690a68f143c2cf856ea68b0c041178278a6870bec99d4adb95e62b941ea8adaa68308d411b8686a67f1aa4351832d0d0e08dc1c1533d811a0b9c385533b844e09e299cd2e9071602e299bc1130a011b4603182230da14cd625d83b70c02105a999c46908de15d49565331811e12e43d3532f83de0de40c3532d821e4cae0f480eaa65315ec993c48d0d6d4c9608781eb01d54c8e11482a0a643404484590a903d24c3a98fc5e721e343c4348522f80b248ba98ed30701d6024c1c1531b8ce64c6637387fea5134a2420853178c9e194c233531589a61b0294ac4b108524a5420a43c58a6e0f14360861308414c4e02a814aa623076408e8172a61f0bf41d3530d855e462c985d1af013d4c2607c84af22d94c1e04a830301d54c163298648a60704ac0c7516d80c245b23abc757051d4c06112828ea5ff17cc12b52fd80b200ba97dc6cd0d814be62ea8686a30b03a406b827900320202204c4cb0811056e0e9918502b54bde0f7837906060e9a97ac37922714bce1c7828d06f90c962a2854b08010c7619280d506394bc689f8784a5df160c05a81cc829f04840c34149829e005c0a452ed8e56) (ReplayFast.packedGroup 6 0x3b40198eff00d63bc402e8013003e0a14174840f0dc609547774f059d16108c9f18d409df303b4019806b1e660174009801f050a0ba420786e31e52095615585f304a93a2e4888395097a51742118067085237ec74583f71df216ac8894ef980ce37dc27480cc9bef02240478dd5091e37da066c06728b601a46f481e100ba0332745c395085251740338dfb0e071a7c7af4395a8ba244403683951ece3d74273806d00ce37d47b094670d3e01a477c81e1096603e40358f3108460174381946523221d1431b85f31e4e0a0c11182de8e0701b40338df51ec201a477c84231e0a3c5c0b48f0700da01a477c80671bea05a4a3381e101f201ac798858700ba11c42ba87031d16123c7ad85672662142437691f3230e3c9a381c06d00d23be40338df502d2519c0f084b301f2017404480330dc61c0c79e4f0580da019c6fa946700d23be40f084b301f2017478280cca8d3088c1344f0581a201b40098089011e022c7458f5b1e0a069c24780b8a8cf01ac0368f3105d23cf69ff8f3ca8cb038c0368089011e3a2c9eb8f5a872b51744888423287a3d9c2df806d242e39ac2e186b70b8a00840098f17072a1004a31c55306d9517e06f801d031e3d461c48188872b019c0368df500d23be40b480f503c201ac79885ab0b0e037c02e8471090612647ad8e8b011e12e40198efd1e0a0e548fb819124650e56033806d1bea03d40348ef900d63cc407080d100ba0e1c1b883211ea23cf419e83949dfb05a407a8efc8f4b1e94216545da8ba517ca04545da8ba108c010801328be100424180e301a2140c2e2940d24ea20daa2fd45d0846517aa30c5c527c5517e07180d10a8a140aa2ec06d00ce51742968df11e9210a47a5545da8ba3d9c7a5545da8be019c214945c8b171dfc2c5545f80da3d9c7a4545da81237c2a2bc6850a851ba6374851a9dfb047477e545581ee0a1417487a722da1bb40018074a89336fc2158db6a6ef4ddc2f3474185de1d02735c0e301a239aaa22c30f050a50520dcc01d002606e40a2541f8af61002a0dce1d28070e1c0c3440f85d2088c15986e30146103c37e874504d5499633186c2a42f0084009868d0d161012735c49709fd3926258806700ba485c724808d05de1e9c37c92650c6e038c06880670042004c32b86590be202ec2348e3d1bc239ac15884750145485e070801f242e0a8c932c6510c6d485e32c8636a38f0384068831ea1970604193837e99f3038c068848709fd244667c8f63122142660108013080a195c2004fd5a02610a48084f6ba03610a480e4f678a5a50227b1c54528113cd6865926521313c2627f86570c6d24460a98cf90846471ca2289111e12108c07180d100ce515c72c842528a92446488815308461562488cf3512213d661c5889c922333e47ac944502a6244403680671cee3d7e2118636922301b403384231cee14ac07180d10a0639cc27189110cae0074009801f289e09449fc81449eb3512467c4f2b8ed20cd267ccf2b19f201b40338df51e6b51147844f2b99f201b42cb8f5e9e0f01b40338df51ec250940358f310846008400984030be6506c7934d3d8b6e50f267cc42301c6034467c84291a7a3da490b8f6a9a7b33e4a2284231a7a4f8c7834f1b850a221a783c42708523c1c7ab4f09907601cc4434f079e0e50ec7944f0780d63ccc14188869a7b108c67c8427085234f277ec1951fa934f669e806b00d2017401080130a8a3c1c7b38f351dfa3d642e285c3064a47cca0f8f1b2806120c79580f5230e203493a8f63006e088c377900d076e3c2408e86d49e0f151469e806b00d20084009858f0b6e3bec7998f5723e6507c20085bb0b723ca48068f191e0e03d4826811d2382461a67cc06719f1516e033806b1bda038406882e9064637baa2cc3cd0bd2178449754458b565114a2bc15306d9511607180d10846019ca2284e728ab140c72f54538d2e2122a28c5cb0bed395672a8e448f4b1e94400544f8c6e18d42e585faa89b038406886370cb20c7aa25c0e301a2140ca02901ca88b054c1b69444a893108c0a991c6a88f1da419c4d3d8042004c346868b080a34f2a22c4e70846038c06894450a063d2aa22c4e70846054c07180d100da156429685032881510e85a84272179510685c943f884e42caa1ec42327c547ce010801323e54fde9fa93f6a87717cc9f254398be60b3c12a4fd5811200cc05086fd0df21bc438b87a700ea09840aa4eb3a8723f540cb8eb2a87306640c98eaaa863203c3d3542d86ee0cc296bc5070afe4b5aa0dc28310394fee22e864685a70b4c18d415b867a0bcc0ad53f98cb602d425653e7876e1142806c0df003a062487d818e9c2f1da419948cf919e376c0cb8e16919f06640c98dd8919309142f3481581be034410e940c9027019c044808f102a377c2478e5c85a320348b6415385a2506c34f81531026152421180e101a201b403580670042004c4648e5b20b6508c202941906464f9a464c42301c2034403580670042004c21484251c82396420294190be60c8c9fc48138d3e019c06f80d1003a004c10e883b281a4fec214842522b239623ccd4231cb5054ea16941b0d3e037c068806b00d20074009821d281a054c1ae814b064e155446741538a9e037c068821d28361a7c168806d00d601a4033805d1026429446490111ffe38a47c090150962))) (q (q (ReplayFast.packedGroup 6 0x74c08c8165232a1c640358e4301a2017400980b70556378472582c109ce1374728881705d247a26f0c06700da01a470681d3023205948ca87150eaa01ac72182ef260124460cc891099f3034400982c5016d33de04682250da9244607780a08b17501403680670b8a01a470685bb1cea07842c5836c9013037c00e81a906e2061a3fac021002615e4a0f458b80ce01b473985bb1cea12cc2e385c100d6390c686842301c2037c068805d0042004c00f869f0aa6162c84c84010d6e11c410a819103760e241c58de30542022401d80f30142392c392d3850df105c6033806d00d238340e9811900d6390c07080df00ba1fd410587390e6e1c5c39287e524ee0cec73383a706e205c470e47f580da019c0cc8de301be03440368067003a004c0c88193283602da3acc19924651c36009801f05b20942380c5f5028f1a0429740cd8846038c06881470a060332375c57f0523141c29740cd8522033403680670dd6396c72c84251cbd1bae06682910b1633e40a389110b0e108c03680690d3e1fd2371ce2d1c661094717458b80da019c73b81b99ce2109473d41478522033448880e101be01b4034806700ba007c375870119ee051c2c58e691c5e38346fa85c50372078473987590966378c01f80f308f2441472882e90dc619bc15582af1cf2392c31d82a28b17051c67b842301be01a4033858b1be6382c71681e10b8a06e473687590a9a39c46f080f31c9200f471e85f10c6d162e033858b0b8a37dc6f5458b884a12f42d580e101be019c02e8cf91a8238cc0f087591bca4414729858b01120ba4078870c8e031bac2d58291019a2444211806d00ce075c4048d071be2396c72c84bd084a397c2df8ded0e02377c24e81bf1d151c0638080e301a2019c02e801d011203bc01f870d05e60bbc27f8e571c8e11c40508191032a37e69978e1a9bdb019c0368e5b097a162a24ec5c30d6e038c068849d09fd051e00e80130b7e15e42be814719f1350603480671c16109470848098522202267cc067284a37e267bc067003a004c346814b19ed203e35286b11d0e1722216c42300d2019c67d8e0b084a384470a85bf0b861a7c216480980ce46ac7b18dfa8dd70a4403580671ec637b2148c9110b0e01b40358e8105223504798442d9d0e1ada148c42d00723a04488858700da0a4437588090b5616fc2e285c3101e075c67c8f491b4e1adc7428e8b803a004c0a24e8580d201b47d680f50026007c0c8838b058e09449f44cf980da46ac7b094632811203e0368d411e2d2026a1e86eb885a10ac74089110b0e01b46a08f5c837306e490442c782d2465c03a4291885a10ac740842300da007c375880f0522089411182c71012420c7459048858f03840368013003e421482582c70546194412c480f80da3d747b088098d3e3a1a375c42d007210ac74080cd1222108c07180e101a201b4034805d003e51047d68cf928c2078427f90b7202211c432d8653093a12e407a82a31daa41e417786e3055e0c7c8454291885a10ac740842300da01a41488fc721be5184812816901c20344036881d050a0a0c85086eb20950a46216842b1d0224442c3842301c601b403480210d3e51347438fc3213a3a140f080f7050a0a4440786370bfe202432b8651097211a486d4e8781c603447844e858d621a942c3806d00d217243fa4de98566028a148c0e301c2037c068806d0026007c31686570ca2196427f82a30176420c1488ee4885b3a040668911084601b403490af1eaa36dc7dd81e1085a434407c84b321aa1a7c7428de9203606e42e085c70d6e3a34036806b20c6513484a828505d23a1c90f826a9d1b01b40359063003e0894111907f208e3a2e16387dc9d0f01b4035906305d201743a2916323224cf4044907f1dc20b2c8ad4de980da01a47dd81691bd13a1603690d100d23eeca028f6b0b5a05a441d442d8846038c068842d0a053a0e2e585f4885b0334740806d00d23eec2e2901b02d2136485790d5085a1a7c3d188490ffe1a5a740ce850852109c0668e831d0a3a0421380cd00d217147438ef702d23c52743cf631d0b3a042148427019a108c034944b02d24f8c7de4e839ec63d5a740c423019a109c21480e301a237a42818f57122237de2c38d409bd315342a28849106a1a5c3fc87b50a3d37568ca85890efe1c726a0c06d00d2150c29294088feb15642928542872b0c9427e40cd8026108c01080cd0802148c488858700da01a42a140cd803a004c8ac80cc84ab01a403381d703c237fa0adc78b075503362388911072a12f421192170b0e038406f80d100d601747458f050af609540f080cd286a3da479b8e6b090612642e285c31eca3a4478e86b7011e03b40b48efd28aa056c7858f431ea60dc419092ef23ed033648883951d163c142d584bd00ce1fd46fc8df7093217146ea8deb01de03323fad45d12220e547458f0504aa078425e93ff0fea37a424c8d409bd301ac02e8e8f1d0a3a1c24185c51d1a3a0c047816928a91fd625e847104aa078434f93ff1bd2120c2e280ed006602240f084bd084601ac02e86370c6a17cc2ff87f51d0201cc0b48f0f081e3c32740c06b00ba515478f828710391fd6035805d1e5a3c4479f8f2302d21fd48f191869bd33be47a0425588e212f407080691df612642e28e811dda075c12a92551de5095603480671bd2) (ReplayFast.packedGroup 6 0x8400983210cb6196420141fd81be0344a0282150b82171c0b8c1bb0d6d002e005806d1ab5002e06680fb006a108c036806b00d203d40b5817103fa4ffc16980cb03a607547d68f991f863e9421584e723160a147dd8fc70dda1bbc379869f22e61c3c370873b041e0c7c28c813f001609a41a08848863f01a4036806b1f32008400991f3080a3e442ef8223062a092a169c0fb019a05ac036806b00d20b4c8358fc3213a0b9e08c831e85a703ec066816b01ea00d4211806d00d601a421584e704161ce4378871100ea0834173918b1f32418c169906e85cf01b4034909521423e94169d1f302320a3e28c813e84bf04648e041fd82e203ec066816b01ea0344036806b00d2004c0c88199032607f48358fc31dca3fe40e980b70556097c8c182c12092420c8c3822305de1d5a12fc01d00d201b47e1806b20d64274147918b050a1c6c37690cf0ea64cbc980908283fb03340cc819101f605ac07a806d01a201ac034805d002610ac169825f1f323a747dd80b9016e123c15593ff1f823e94147808f095e462c14286ed0dea1e9c3b381fd0631097e00e819101be033407d842b05a6061c0cc816b00da034403580130232074c12f8ec120c602e49ff848f20aa41a404784af05ce33e41bc820d2056418417587fc85cf01b40359069011e4ffc82a905105ce4c2212fc0cd0232064407d842b05a606640b5806d04be4ffc767831fa382462a16bc52908010b1e2ba84a884bf0b1c0b880fb019a4ffc16b828f01a2004c05c80b70cb6037c00e81890aea10ac036848f0ac6512486986b70b5a12cc12f86cd102d0b5e14780df003a074c0c3816b01ea01b416b84dd04bd0b5e046808f2102426c1bc82850e364332147c06d003a0ba417982ef21264cbc83a425f81a2004c05b82ab03a604640b580f5006a01b402e87a70e0a4604376875500ea462c106825f19f20a3c83a42d3832606440b580f500da0344035806900ba004c7598fdb1eea3fcc05c81d3091e3fdc9ff808f095e3fac166d18b05d245e2163c17101f6033403680d100d601a400986a90d6a0b1c2e482cd063e06440c9877f08560b4c7598fdb1fe602e405b848f05920b5c7fb93ff1fc63f5c04784af1eea083417787fc8eff01b4772880f1ff10c7e07d80cd02d60b1c0b886b50d52172440c85ab01ea00d4036806905a60c7c03a86f30e76082c0e981d11ee90c7e1c580e101a22272169c58f28bd0b360b886b50d520b1c2e480fb019a05ac09880df003a02640cc88190712070c2c9818e858f05c407d80cd02d600d4098831f05a602640cc877f03860b1c273806b00da41ac4268851050a3544166909c85a705c418f80cd026201b416981c31d663b94386c4e710cd0b4e18f86b50d5e1aa407d80cd0e1a2144273888705a60832428c16b01ea00d407080df00da01ac034906b1f863fe48248193050621348b0838906760cf41d390ce863f03ec036806b101e0c7c7728ec109ce214478d8ece90a301ac0368ec101c20344443831b05060b3475d431f819a0664407877f01f605ac01a80df00da007416384e71a7a061c1c3837310a20c7c8414d3d80d601b483580e101a2007c1c4838b0542420c69e831b213934f60cc816b01ea00d498642c783a603d407080d124620b1c155889d86363544106477f819a01b40348fc31d3a139c3bf480f81be034400e80130366500c05b477f81c201b4034801f0332219c1c4838b054222747cf831f855e0ac418f417182e2074c034806d03ae34f47e241718846038c06881710a051cde38b81190fca097c36b458ba35e462a18fc06d1aa2471c81c42d381c20344169420da88a01b4a0a8283207105c607d80cd02d603d401a813101a2004c10687390de201d42c581710e6e4ce440c80e101a201b4009801f25de0c7c1288de08e6f1bc40b5806d00d601a439b8f99023245da39bc16b01ea108c8c38737093b16fc24e473780da004c00f92911ad9162e07d80cd02d604c439b928d0b16206239bc0fb019a05ac07a80350e721bc439b86fb0846038c068877f101e476c0504de1a88a50548c390389aa3004c909480f80da03840358ec123164954767477f82d6038406f80d100da01ac00e819103323acc760818723160e1c3bf420d8b5603ec066816b01ea038406f80d100da0074105820d032206640b88eb3030e162c1c383711dbe0ea43bfc31b1d9d162e06f8191003a01b406680fb02e23acc0c4857103323b54211858b1dce16dc34f880e8b1701b469385898b861ada0b8c1930322037c068801d002602e42bd8499091205c42c492750311162603684231aa212720b8c0d10322004c05b819302d603d401a80df00da01ac034805d003a0b2416b8387030e3fdc7eb8fe31fe63f6c7ba83b5230e046467b86ee81f701b403380cd0846038406880691a1a396c70681190b1638bc0b281d3232a1c5c39c8de10b1239cc2df817101de03ec6f18e5105a612720b8c5bf0b56019c03680691c1a074c0b28d0d041605c40cc849d1bc516262d5806700da01a470681d3023205948ca87170e721c743bf8d0d01be034400980fd041605c40c881990326378c70e80b9016e4a1c32d86b70b7239d425985889bc3019c03680691c1a033472d858b1c5e074c08c8165232a1c5c39c842327c639cc07e84e7041606440cc8de301fa019c03680691c1a)) (q (ReplayFast.packedGroup 6 0x154c31b413f832201ac0338e4101c2017400f81bb07160e246ef82a101e602843928e468147008400983248087019c03780cd02ce341c098940d0846037c068803b008601046ef8e591c7603ec90091670d6e171c10e406f8016033403480670026007c0378e090232097c72f8425096250dc72c828f03c20b4472780a3007601046ef94391c75028e18f8471041a019c0378423019a01a4704811904be397c00584b1084a396414781e105a2393c16b87150e1e1bec130943700d6390407080d100ba04fc8f98e3b04461b541db8e5d091e377c07991bd014504fe03380691c12046406f80d10a3204fc0c88545042d0c7e033806f084603340348e090232097c72f800b084a396416b87150e1e0984a1b80df01a200840098401080614642f98e3b0082477409f420d85ae1c54387806f00ce002c12f8e5f084a396406680691c12046421180890002204c6ef847104190b4603380691c1201ac72082e901fe0b42147c26100de019c005825f1cbe109472c943700d6390403680691cc216ec273828f11960d7c35f8e6506ba1804341862312650a3e0a9893b00ce39840348e0900d63904036833d051e395a16bc26100de019c005825f1cbe109472c9437019a01a4704811900d6390403692771cae055473085bb09ce054c49d828f8d7e399430089330c4643c4a2c426180de019c12f8e5f001612c406680691c120464714880d03a603f4273917700ce01a470481d300d6390402e801d0e72464410582f305de06440c98e571bf2391a12fc06700d201bc704825f0e3a0c7c71481d3287a16ac2db8ded1cc1097e211946100ce01bc06680691c12046471481d3232901c607180d123d501be0378071103903ee0108013093e0b5a037c00b085201b4035806f01f6510482e90c5230e50ec82140fb819a01bc005842701c201ac07d90592316495484440fb819a00d4037807501f6087ca1d93f6843f038492a40fb8846038c0688021002603ec8608483072903ee005806f019a01ac82f918b2122461c82280691f66046401a80750846017404784b7076e03ec38a9461202e1f940e9873704c2464207dc06b20be0384068805d19ee41f415f831a80df002c214842301c6034403686ed0f1a01bca2190c501f6171427e84710906430425b93e680df1bb438986ef001610a4066806900de03ec12f8faf02320a3c10f85bb02aa430a10fc0cd001610a40348faf0232108c38786fb006a008400983af0802146410f813e875f11c42478ed90142087e0c8821e851f0334005842900d23ebc08c806b20ba1bbc38786ed006a108c02e8021002642fc04783b70da233dc821907b23e617cc28c8529080604fc0c88cf9280212a212fc06f063e03ee07d80cd00d21bb4389800b0852404c7d781d3041f04648ca40fb8846485c07180d11cd6140c379873b019a01a42d585c30b7e16dc35b80fb1f023ec40eb820b0332064c74c880f1ee103ee06686ed0e26046407d901502ab07848ca40fb84be0332037c6ed0e26002c2148427019a01a48598fab023201bc2e28157201d01be0058427085250f4859400b8846038c068806d01f6002c03781552846083a0aac06d00de055485e420fa39242e20aac0cd00d201b40378fad01f6059c035905b0016108c009801f28c242e407c81550dda461c97f904082ab01bc07d80cd00d201b47d681670232108c0059461217203e414785bb2176078425983af071e171c2e08da703f6034400987130e46055419d871b21164c8410786b710120e241c38fed016e4c440cb8ed48e3701b4035905b00ba0a141749430851f01bc07d80cd00d201b47d681670232002c14790bb03c2037c068821b0322465407d806f00da108c0668035001601a47d6816728c242e407c811900d6416c38a87190e1e1bcc09f91870a3247cc82043af80d201b47d6806b20b601741af90a905e60cf44089180851f01bc0368423001601a47d69461217201ac82d858702a6139c49d828f075e0e3c19e835f11950ebe0fd88ef075e0d068d28696851f03ec036806f0846002ca3090b909ce01ac78d905a841b03440108013017210040c8828e80df108c1a080cd01f6002c9ff803500da01a4a30871b287608343a9816700de1d5c7d242df84460ba43aa86fd0e8a0b7a3abc06900da01ac7cc943b1f22088c174869f242e037c068802100260d9c10a833b032209a43a186fb0eaa3a740fe85ef0942100a3aac2b3013d1d4e07d80cd00164ffc211806d0682518438d943b041a1a7c01a80690ea603e403a86ed0e261d549f88fa5023250141b385bb0676427c0f081548eab108c03694610e3650ec34f93ff006a01ac0348f99023203e410680750dda1c4c034806d00d63e641b39405067616ec0aa81e120d91d4e07d800b084601b4a3093ff00d641ac9f8909c8e374ffc38d8167101a50142dd816700da01ac02e906f21be428487082e901f2462c0f092528e3701b40348fc68683002c07d806d08460d04a3082d28683002c06681310846037c06883412226085c257c58105210d0607d806d019a002c18f834102ce512406f80d10b82171c25786b7042a1c461c4882a895f002c07d80cd063e1a7c1a08167109207ec416869710061e2c257882109bb0c541d844af8caa210a1a0c06d00d250a47e1431f88465182169d0d50856437a107c0e101a2) (q (ReplayFast.packedGroup 6 0x19c0518043001603342118cfb1bfe384c12a81fd04ce05cc130825f1bad05ce25e806900ce034400980712672203c7058471091237f41d98e0f0236064c22887a902e5097e0348067014604fc00585c50b6e384c12a84bd1bfe033401d80ef0332019c034806b1c06017410f8e0705d21c1437d8755013e38041558d5083fb108c3598e6b085906ee0fe80d100d2019c02e8013101e02ec05b8dfd091e06ec08d8e0f1bfe0edc0e8917083fb03840348067003e0234044808b1c0a375c6fe82c906e60a8209fc0a3027e01a40339433001603cc0fe943b1c0107f603480a300ce04fc06693ff1c0e01ac7018281103a151443b413f8846002c05180f300d2010c0668131006a10a47e6813f1f0e4134051800b00d210a40fe8217a7fe3e9a0fec0a300d2002c214806b27e23e6a09fc69f00d201ac7cd92170042004ca1d8f930506088c9ff8fa701ee0ba409f85ef080618b423884a10bfe3a8413591a71bd104fe07b806900d63e6c14180df01a208540fe819105be3a82079c0691a82109c2148fbc8147010c00580f3084e10a4051813f2356436209fc42328c2108c07180d1027e140a106c57f0a5d04fe06680f302ce203400584270146046421180e100d616ac2e185b70b7e04fc0e980f5042e419c173825f0419085e2d580cd01e6059c0058119097a375209fc06b00ba407c80081e1097a087ca2a900681e703340058043014603cc0b2813f06d906e60d380b8827f108c033869f037213641d740f38146010c00580cd084603cc10b813f0ab1085e09880df01a2019c00e80130a0e14bc2c0857f0ae6085c40c81890172233a09fc42300ce1a7c9f181b881e703cc2a6884881e7028c0668119001603cc21284b10b56019c41b858f1cde07846ea40f38d2e1ffc3d1842f0a8a20d41e9883307ae20fc32b868b0af61b341ca86b68147010c8d580f308460334051813f02ce0ebe0338e7b28c238da09fc13f0a9204fc05180f3079a20d42a6883b0a361ed418fc7c70b6904fe1e68849027e0b4441a413f814603cc2a2883b28a620043e685b481470c7c06681650146514c40087cd0b56108c2ac852301e601b403485af0b0e150a051c31f0b5603340b281fb0846485c021806d00d20084009869d02a6161c2a4854308024264287900d072a1adc24a80fb027e028a1cac0cd0e22209a18fc0cd02ca20ec2a680cd02ca20ec06681651092151441a82d7879a0b46374869082a31ed428d40f3819a008400980f302ca139c41d8325019a03cc0b284e701fa074c08c815107ee465438b8739041606444134151819a03cc0b2842309ce20ec01080130a8a1012079c00b0852108c06680430262019c0798151280a50bc6ed869f27fe156471382d125ae002c21480430e0650ba168c06700d6389417480d10042004c20180bb0bbe17cc1558e230082088c140824b243a1cf20a8c0f3001610a4211921700860334033815105a246ac6f384a103f90b462118021002610042a9836d008505460108013064a10a4033942f02a20104168415180ce10a46ed848f1c620edc047806b1c4a108ca17869f27fe389c17480ff0962136408c805d0c6e44d42f98e2304460a0416b86d502a21d0c13440f3819a002c02180f302bb15241b640f381e600ec04c842909b2108c90b811900d6019c02e80210026100484c8471063e0e541d7869f23e605747128e23093e16e49ff8e351c4e0784140840e893f122c09885c90b1e40340e188570145057623880df01a2019c2e385bb265208540c881a901420d9c37e833b0e2e202c0ae81e11c410ebe21192170852008404c831f002610041ca847101e6022425880e101be0344035806700ba007ca178e450b8e16ec9948e7d03c208540c8838b0712028415086f9270a39321cac4230ab21a7ca02942e863f108c84c80210026100426c80df01a20c7c88885830ab2085c34f942e863f00840098401213212a216cc6e50d2d0b5e21184b10232019c02e8e31285e023c1db91f327fe388c7138041044603fc174801122da1e7c0f081df266a38d471586bf1c710b46a1d8e22851f158c0c442678b7e1622130c08b0112023407080df00ce007400f82611bb237741b982a10716061a130c08b011e03440338013101e4ce42448e1e841b074c08c820d0e2e1ce4105819924aa3b3212fc5ab03a603d407080d1002601c410687170e321ce4379820b230e064405b83231b2a0b6481b420d82aa49dc79a413f801610a40668119084604fc29480fb02ae0084009840108e203d401a806b0e2a1c6437d86f3122201d47618ee9050647cc75e413f801610a421380cd01be007409f85830aea06243938ff4827f002c213842900d641940e980f5019a00d408c80e300ba008409f857708ce435c04784b7076e055c8b687150e3a1b543cf8267082d04fe021800b084e10a486c869f00d641940e980cd01a2017400980b91dc602240cc886710e21a5c40087cd0b5e12f4a2a93ff212d028e0988067119e070c40c406f876216d43e6878880870334098806f281a019c005842300d2010c704842928c2501a021c0cd00de059c0218067019a04c4037940d0016108ca13842528c2397a021c04300ce01bc06681671a0e04c4a06800b0846037c06894611cbe12c4a1b8815042a1fd42e385bb1cc207840518471102604fc35b90990bde) (ReplayFast.packedGroup 6 0x1c460f8927a8e1f190489d470d8d961b0a383c30121e91bce23584690a120eec29746f188d611a401683c725860a9a166c60105991b860c0856a8dab1acc358863b8302162e2b48685070512ce27285ae893b127431d84b30de61bc438386550e1e1b8432886b1011e022438686d509020f340f8927b0b26162c0c483d9024214bc48d46d58f661d8c96e86d48e1f4acc3d987330ec64abc96e88528e0f1bc437984b310de24a42c987108de31bc432a808b0112023449488e30302353c1658d188de31bcc2598707114a4b743b087b112524acc37847078de61c3c96e86510e1a226c0c087068e1f1944259808f01121d843d892b309021b842c9892507b2151448d470d8116023c0468d530c7a353a379c4b311ee1954328871b0ec21ec495988ed0de3164c370463b893a18ec38784b30e1a4acc37086f30ca21bc2386c7b30ec61c32378c4b3011e022495984810dc2151437888d68c771c5c352808f011a1b0431c863b1b111c6e044808d11261c0c4794717896621bc47b86f30e231b8495992a5255d1bce25985450de6247a387c6b1257612cc238870f0dc21c4449446f187b21bc2388c6b10d4a022c0478089011a1c4426c85c90e2a18e431d8ec7034e3f9238ac6a50d811c4635286c10caa021c045808f0112023431c863b0cce19948438ec71fca4ba40838179002603aa387c4b308e21a942d584e512521b0431d808f0112023431c8665210e4bac763470d8e1a1954471470d91c61944383c089011a237c4488703848a0aea379c6f30a962422379c08f0112138c1e9847f0f5a1edc290813b10891bc604780890a96241c27183d308fe1eb43db852102762102374c6e91142194445246e98cb219544a046e189661ac40478089011a24e432a8651113e24c412282bb0eba1d8489f87b109020f341ec891d0dc21b969c8852e8dc3142449146d58b26226a369c18103a1162e2c589308da3189429b861a8bc7089c13b44b38966194432b8916896712cc48986531281162e2c989248967162425986550cb6245a2c4c08d0112091415d85618eba44fc19944b3912a194c45244a1864e0d6224fc2430bc5127624e88c30caa223c1898878893b230c43c808f011a1954328831d111e22f41298241205e18f481d449b8482178a24ac2fb04f90026014801704ad0006383800100124a22216c22704f5103e341861e881b173432885f6875f4c5c32443958cf20dce98c8696864b03dc16642f38d0a0d72173c10701790b7e15686fe85a7133c18286430cd90b3694b86d284df089413742c98b3e4ab2130c6cd0d89097e02a814c84ab10a4169424b8b96186a124c10b0645087e1ec83d715b1085e66883d9196d082e096856083fb088c179826883bb040494241d18a1215a20ddc1f1029d05ce3439169027f175c01740fb8c1a4f6a079c6432665033611791368197194c2ec845b0c8d030e14d82dc814719ec340915705f609e2038c3b3096249cc37e918d0821010e9db8690808318049e2400b80d2019c051800b0086010403894051bfd01c621180e301a2140c2148069280a3e1a020c041008601a4051800b019a108c0358071006a10a40b580c308e2032c9f18f9b1d424ffc488858b1f4d032e0618423019603ec24d80f28197108c07180d10a06108c21380cb02d603d4214806900d601740798f9b0942123c9ff86b71f923e9c04784b705d2462c37687a703aa075c7db86bd1f95030e211816b01ea10a401a806901c603440358021002613f40798f9b1f9a100c2ef85f327fe3e4c7d382830446461c37786fb0dc2030c12592111d41046e2c181cc80e3019c051806919f9010602180a30016108c07180d100820f3421385031a810106021940500d2019c051800b019a108c07180d1023637fc70580411c2213f403884710906375c707803b096e0edc48886f90f1a1142020c067014601a40358e0300160334258943309ce03f4a1d8e010082088c9ff8e0705d204fc6eb880f037637f41c5819310cd04fe27380cd03320acc7ac870c82375014034813100d600d4214943d01e63f347cd943b1f260a0c7c3904d01ea461c37686ef0df6085c8b9806900d63e6c11182e904d610340618ea1101e3ddc045811b0da1030e0cc87548087028c021800b019a108c09f8173084e030c06580350b7e16dc2e185c50b5601a407180d10d6e12747358f851f7e3a6c07a816b03ae476c3ac40cb80d2485c6a440c3884e00d42db85c50846038406f806b00d207f406580c303ba05ac0e881d503ae3f3c7df8f791f723e7410f943b06e20e9c7d48f9506760a1492d41dd818601a406f806b003a3e147be8f8b1f1201c434f821f287607740f18e931efe3dec7b68f83050a0dc40c3819105bd07f621380350b6e1714034842300d601740fe8f851efa3e2c7c48071043e12f47498f7f011203b414282e90e0a1e9c37d86e10dda01d4a1d8f7b04460acc3aa8137049107f621385b7084601ac034805d01ea05ac0fe820b04aa3efc7cb8e9b097a087c4078fa31ee60ba48c5808b22f10956034806b00ba01c42418e951d463a7c10f84bd011e0b3474b420b81a201a4010801326720c9474d41fd82d603d401a85ab00d201ac0cc8759041648c4238873905561bc403a91c71aa207f414282871f1907f621380690042004c1928fa282e704fc2db85c500d2))))) (q (q (q (ReplayFast.packedGroup 6 0x13946ce45558cae23f466c8ce30cae0e2465f8b5d18e20c5434887f9100623d43ad87690f16026419983ab057208ec1c7828d1cfa17ea1f6c38f0d92197c33940e38d1a038c28485730da615a40b78cb307da1ff42aa88c916ce339409b89f496cf1b2c362845306e24c9a464c5550a1215cc36985690ffa0f344648c7b1c4a2d02464ce81062a010c5b345558a1215cc36985690ffa0f3450a8a811d3a2a1c2aa88c88ffb05bc2978131197220643f087fd033933966768b6d1902091474a4cb9942a2a0412293a687db038c65985730a12382c34683ed07ee0eec1fe8469223221b619685d10d0d0fb636985730a1215a40b7868d0a5e04c41f6845310da3a846408cb909ca1ea2436cea1150d114e36586c51d820ddc9df43ed8ae6142429781310da615a40b78e0b012e116432b88fd08a63a8464087a909b2139c2568ca1009e0fb2229c657026221b450a8a8714a20c5422985d11bad32ce2b9850916c632cc7618ce5048a3a7473593a699671b4c53d8b631d660fdc1f98cb3272e13ec64c809d09c634aa759cc77062a1b4c53d85730a1215a40b7852f02623acc659809d10320682759c5730a1214bc09889371c16025c22c865711fa33a47598dd7805e013c6eb84ac919328545408a5f09ce23243e987e921d62942759c3f70cae174422940e381c63acc67186cb0d8a0e3c75e4ec396c633a46728c770d961b141228315071e4892759ceb307ee0eec2364eb39d6611ac2678ec119c53ace32b8ce311fb23f47594ec18d961b02759c6cb0d8a1b041cf92a681c7038c75983cd16ba3a7466e4eb39d8211ac23684cf078e3aca760c57f0a0e3a8275ecc7116ba337475dc315048a4892071c0e308d611b426783c707763ace7508ea38d4e1b02750c52f02621a4a229c4530bf5038e32b857f07ee038c23783c7079214bc2fd813108a708ec43840e387ee195c2bf84c3095a114c06b80e30d1a025c283852f009e4f4405b8141035a4cfc0174e9d848a4c7a438c8710d2d3a6e10185b09d334dd44c44e97a6ea27ba74ac7e10e5a44fc19b481990321cb254cc24504862a62749c5d70d0d3a46122824315413a3e066837c9d071a047414e8d87f212b2745c38306fe0c0c1514e8789c216ba742c245152d3a0e13986229d03080c41f4e7d8d060df273cc3270e7539d61208aa89ce7015c2014e6f813a4aaa736c23f160539ae1e681310a5d39a6193839906f9399e2b985091cc3016402a852e9cbb0c9c1c24e21861e388272bd3830fb1394e1228243151d39362c191549c970f5c28d4e4980b21012723c3d925c5391609d8ad89c8719ec30d46f1847e2bca36ac6b10daa1bc426787149c7b4dac2904e3987421b1271ac7910fed38c616483710d8938be2fe85f707f64b02716c38f22a138ae1c485751c1611540c0863b0ad21a04342912706fe17ec181848f07f60a8c0e48e23003e4eaa713c5650d0d389612291529c2b0e240c08e149c4702ac9bf4e2183f60ec270fc20303fe266a441c8830bc938762a78ba89c37014405f463b8aee0e2431d4e158ad219f633e86b69c2704f456c4e1180a202e2707c107017138361e485dc9c17145c0c285689c0b130c2344e03873a1b12700c32725f137fe1e084cb08d137f688f837d03de06226f6c0d31bd937e6261850293d3080c0ff89e891630c5c4584df788de130c25648099012293a6fac20312c5141628285b09be7133c9e6846e9bdb062406b802b08dd249e2bf83f9124d37ae1018de989ce16d26f2c6cb0d89242e005890a91d3002c47443ed8afe0fb46f24de7a89e17f26f2c1450a5d378e17c82a89bc300a401582a901d211ba68cc0e501ce34626eec02b0036052a6edc8f50d2d13d627a80ea9bb304ec19a4dd789b20e52071c02101c5375634486cf0d6d038e071846e9b130f242374d5b873a1b2247ac5830ff220043da87cd11e935462e586228a3f147c6a7c7bb0fb1352626783051a3135061e483bb0be934f632f93889a330aa4016846e99fb0fbc9c54cfb86b633e60f68127031133de11d85fa95b34d3c348495f8222140a498c51108dd24763b583349223133c484d3cf08dd241e10181a291fb189474148cf8d3e38a2461cf4f0cde3d2a458d08d200a16b4847489d878e00ac3448543279e0c9c0b1487782c6150a438d4470ff1211609e884490d700bc19788678a261a1a42bc13d14e92146289815f0a85213609e813b12a921260af8513025d21161018843866a4bc41d848419e763cbc1408f24907f0d041d8483b8036095a41ac0e5043920ce2da85058a0a1a5a416c3ef0bf520ae02c84ac904f0fc4256482187f6207612785fa903344fc19a481387f612b2408c13b027a257a407c00b1161203617c8322901308044e047fd8402270a3fac13d0f7b14843de83388fcb002c47e47e1840606723d6c20512a11ea610185b525da06723bfc22f06020aa23b1c0d501a60aa401481868eb315f49de40f3899e03ca3abc0f927c11d5607c92948dbf03e436f425589b20952061c65501851d4e01e8de88e8b018c67b473d8aea4e8239dc68d27691ce617e932c807700ec949458d87124b6a0f1c1e30b191b862bb86e08da715cc369428f83e20a3a39bc58327f11c9e32a939e8e4b15ec9bc47238aee4aea38ec0ed0fc11c6e300886a8e2f1944965420b83e2082a051c60b0145) (ReplayFast.packedGroup 6 0x32bc5808cdb17fe33842728feb84ca41727f2c68b1fb719541c58fce9faf173432a829b0c9a025c324838b016a160c410939d08b60b8c17f824d06460344087802f02fa07227e7c57d23f53f3614d838b06dd3f2632a85cd0536193432484cf08ce008432f838b1f9202a4170830f1f974c6c34b4fc98b9a195414d86490c9a133c04b838b1f8f199c07583a102f20e027e2c51508d1121e24386b69f8706042b64fc186da0d7a7dbcb6b048a2f6a3b8c54501c51c8e7db87230ee22f2a7dfc0e31f7b0e7492547238e46038a7ddc65f22393ee62c992c68e47163c3914fb781c63bfc2a68ce29dcf0e641cd83891dce038c0c08e8b227a007c07584550b221b8265cc389074205e41bf44f7873e32e41be44ef89ee13bc0754771a6921dc4199824516b93ec6343813f8baa04fa7cac18106fd3dfe1f3852e89270e7474740e381c63dfc77f8b5d092638947ca4fad8d06186a249ceff0926338a3c6c78d0df13eae2d386c09f53161c32f86c89f4f01cc14544939dfe124c66c4e8f864e3a3c2504fa38fb61f4c3c587e907563e7e7ad86729f1319a43184e8584863a127bec05523f93dce18b867289eb09044b444938a9e3df40718f951f12124c66e854916ba325427390eb0fd24e9465f44938d961a2487d85830712060427a86851ee64a741c08493071e07240e581fb026224727cec20500dd3e6e8f086789f330c548758f979eca0eaa7caceff17953e4e27392c49f2304240e64f73865a0dd47b94f8d84ca180a7c2c6cb0e1a388e26a86c489eb160c27a83891dce3a2c1c1837f0032007c014830326820e8407585091c4513d62d184550ad513b627684f49efb038c7be8f7f9dfe33727bec54f1f0a3e347bf83d51f22038c365868907123df27c8cb5d048a220a7c6c6cb0d12038c1c48f7d17953e2677f8c709f0b3bfc64a4f838b0206049b44f81a5aa11ea7bfceff19593df62bb865d0d6d3dee10289869ef304240424f778486504a7bacb3d04822b3a7b9c70d060a0a8a7b8c1c703923db6027814a8f7b04ec3de4f6986124f4a7b3c5f500b20942071ceff01c53d96373878681c7038c5e54f63a66e044c8e946d18b961b427b0c65f1ebf161c7604f5d862e0e527adc65f071e1c327acc31506262b327abc51108320f2a7aac31506262b3a7a9c4cd08d53d3e18986729e8714443434f4189ca3cfe18983949e7b0064014814a9e6f139c64140e39dfe038a78bc317152d2d9e78588c980a6072a071cf1701c61a2c5b386cb0f6e232479ac3632259232631584fb063a2322799d39b0be93cc618a86729e5f0fd42fc40e399b215dc0c0859f01c52d9e3658389064e0e745b3836f1c061c343878f068fcf180c3c8c7910fcd3cb609d833881c7038c2b54f298a1e1a1a793c4cd08d13c5e77f8f1717953c7e3ff87d70c053c462e58f109e2f3c5c6714f1d847e2c0278dc30904ed3c5e5ae93490ee20ccc11f8afe99fb08a467e4f158b9617e2788c41b0c353c3e2c386c49e1b172c31393928f730f4c270851b08f61ebc3dc4f0b838e072c08180ba9e13006401684009e0f14fc3434c5998a20f4c62c4f058d164d6277fc59f0e453bf611d91529df70c5416c4ef987d217ea409c5830cae02c44094ef78b06195c00d80b107f637ca778c313056d3bbe18883aa9ddb024404b80cf01ba4d52418c00b10613ba674e837c9dcf024c0128e8a9c9b04447264ee589ca139c5ce4ee388d63b8626684cf1d813b7e27286709d9f0c4c5574ecd871237dc1bf8ec383d2071a75ec37f0702025474e4eb3812602541c04ea1819e036410e925c9d3b0cb4197802e9d2b08740e44e2b89ce43aa6fbc1c70396040c10e4df39bee12aa6ebc4ab020e140a6c5c315075533f617c82a299730c143614b67864e0e74747836092631a9436148f58d0a0e741ad486d8d1621b23fec65719f91ede345865721f5155688b825089170e3c363447f899e1a8c4988df287db0c9c1ce837e86df0c9c1ce837c81c7038c22783ed0776155465c836f08d211fc07480d70986133c1908ec10916285453087fd14a1122e7098b6719010dbe1e6868b0cae122c1f78483091e0dbc47a87b699db04f419a47b7942a297c52884e7062a0e545438ec10cbe19d428d87b70fd50dbe5aa8a6b191a31a427383151d02334c36586c50d6e0e3c1b792251a560ac46c54cb9879a331c53d88f5827a38f22aac3ed0776038c47a8cb90aa9339611f833299731a2c32b83ef21f638ac3658ce316ba31c464a8cb3862a23f6273839491eb0fb41dd80e30aaa195c7158cd88dab1e0c1d845558e4611b21f6c0e3089e155436a83ed1bfe11fc47a8e1316ce23f46404b67827a37fc6598b6d11fb1b2c3628ec10742133c44e846891eb1b541f68a1514a20c5447e88f5150d23f653087b389ca0e5223fcb55194a29ac634847f04060c548ef87b287db195c47e8b6707da2a1c5b68c81027a32ce1018843862a210a1f6ce13142a294418a86910ffe200c373878b07da0eaa5b3cb5514d631a46698b63862a3a0236accc716c629ec63b813d062a1b5456c8ce911eb1b2c3628ec1071e0e7c26793b9244a19b411d86250bf11b5632b88fd15b233a223fc4e5013a11fa2aac0e3071215542bb81810ad21a0434291270bf6195c36a455599b2155423580e901ae130c19088c996ba31c465687fd862a)) (q (ReplayFast.packedGroup 6 0xbac3b251a7805a009400f801907123ba28d2c2272531465e34685730d6d46062b8857d0311389e35886b505c10a3e7138382832f195414d838106fa1a0c095828f0c99064e8c081970325465632b85fca31704840928568a30f16042975183812a0c1486951818332064a166c4bf059945e601c83b508ee50ac8bbc0ed00f1388e711866ca2db0c141544fd3851a05bc1c08c389d534114848828120bd064e75881931d51065e0cb8fd2a2cf2c2455a82451541458611f824117b144ee01b913aa2bb455c13c515b8066027a8accfed028945569a082a0a2a307bc1bc91f6a27b4d0489c513b850e01d21dbc3b7096e104a89bc0d301ce13fa728c017226d381e0f881869bdf39447038dee9d4f02340458ea6a26f00ac2014ff7805a00ac7fb403d807a0282893c10d24d54466025825704a219642fa51138b9618942fb422f845e0c0413b50f59bee079c0e350f18092052a051c0a3268617ea870c4c1096a16ba720c6511c810d0e03080630685428e22e929ca14315c42c98568a13b0c2413e50958ae60b22793c6810ad215b41e48f26a11f1334233501f89c60f54804c6710f9e17823d2c7a50d213f3623285669f8701648304fa589124baa7b9c59f203d3d7e30090bc864b0ba41924f5d853a0a4c07141bd83ca061a0b8c1bd02e13c3e32d831c9de7017c8e542a5896e0edc2084237854a0a8411b86469ca305ac0b48ef29c83173432441d18ae607426a8c7b50f4133de09893f292770e3c787493781ee01e2499c5d304c503fe07f83b0925f06041c4837e920b190c23448ef884e4362036c06d00d2232e287859f0a85228e341835c910f39043008e5a80bb01744434817870e4ada02ec05d1276002c2a7890480bb017432f86910ffe1b9c7b988ee8dbb19640a385fa8cc3098c14d8e7c84c71954451405d80d601b402e8d51125e188400589050c5224ec7e186dd1195017602e893b1ebe054a02ec93711de24cc34887ff0dce1d3c005890501a2038419183171f9a205c7ae892f0b9a194402e8289087e33da02ec00b062e3f34036806900ce0174131908f1ca23e948518445280a10fc330909d2012425407c81d302d200e48ae508f8c0219ca7e6c06d00d6429c850860120ad3d76347806d00ce177c021862f1eba0f3426c844c9f8723bc18b80d101c20c8c2ef868f00d60cec49b8fc3282218bc82b4fc380da01ac2e986228dbb01b403580690dba188c3418361071e1a5c401878b233a23ba36ec663126d07f611186dd03f9352605a8fcc96df15dc7e148218cb620824a3c6431a911d4e32b92d281870e1c061473d81e21d4a077c6530e7900ee077803a8eaf1b2c4a344a78aee2dba252c659211d055e25386b10949000e0b4875708521c640ab800d00064a22867c6cd0ae2433a4a3c9470d81436e0248080a1af19ac36150d580ae1002869c1112335434609b869288ab11542b350cf8b261722866c04d0105430e32487070c453a5604980911d2942ee0488097095542de2049261094542be0af835ca15340dc4334cd78126024406780d919ad427e342835aa137173c1f585f4a12715dc84950998bfa17dc2e784009c0f05ac0b28e06a12f1a0c1ad50838aee420a849cfc90ada16740f880ea9d9b3a74766450d8a1214340c74ecd8b023b34017508f8ba209342fb483581aa20d2843c1e5031d42160e681c902424c4a841d35320a200ba840c1e9038541fe017817d1d793bd677a8e29281e37c283dc3eb0a1614ba83cc23f158d41ce0498095070540c635481cc9d8b41cc76290309d2b033c06c8e94a0c3025c830507583ee0dfa837cac7157e1384560506d86da0d62835d0371e512dbe0bf8b6ea0d30be417f8648a0cf204c8d9503b8b9a17dc81d8f6780b217d20f6c68304563d9a093c1ed024e058a832c1ef031d418e014929ea0c30eec017505b95e20994662505986060aa21e3c3c708cd1dae3b58332a0ab0c1c13c44d189a210820bbc177038e079c097505388b2128a7eacfd51c5141462bb851702fe4144793856ca0a315dc7e4856908d205fc88c504b82f615a2766c14102fa3b32824c00b20022202814d0370d0d01de01a8076a003400471d93f52051411e11f8288a08714c488b503b8b9a19348d985f6a06f0ca481b50398a6a1a1a80fc50f1f91400680f900089fb132427e5037865600ba817c30904f13f5e7eb8df6a05713842da501f850e0a04720501b9cc64244142905ea02b144c1958686a01b02d49be50078d0a0d62800d05327ea393a7fbc33122d1000603280009feb015c0a54ff38afa37527f6c12323a13fae1b186a09fcb160c95f4fd783d6071a7e6c58324f93f262bb85669f8f14441e54cd7843a070a0fcc16103f12dce582826519cd1d6610880eb01521d625b7c5170ad119de0b085428b17511c3f44453970a2a8c1328b6e80430e2c2e686550536192401081810aee162c35f838080433f9434585cd0caa0a6c324864d099e3f5c23383bb0bea3f342fd823b005600840168fc9012e197c1c586670cc63f1c13b80a905c20c3c99b810f1fe616047f6862b078e0eec3458cd70d3e2dcc64286770fd21fc43b487cd0b5e161c22993910385321627384e519092dce5b98aad17923b947f54cd799ae323c5fd8cbb15f232a413283d309c641927f6c3651fd93fce35b81cd0d9618d42a393129fdb) (q (ReplayFast.packedGroup 6 0xc5c848543b8cbe4a4aa1cd157205d50de32990faa86b080c7cd537f8ca24dfaa19c59f2863143c964542f848a385aa15c581039a070c1c4850ca853111427d40038962000aa13c1370276292a151c5cd2742195c9bf80ef0452014416282a2a84b183c84e54218b3219a4360541f87de4652575c187031a07c42b3421f843e2b6c575541b80ae3774202524181320abc762523d860e48f25cfc0d524812b7e5d28b9d07b22e7a56dcadb043e0f4c56f421f843e2b6aa0ac4ad0aea11bc0ab5411a40e1b12a07c4c308cd0a9621382a488a312e42285383a70612c4a10540d8392013c0e3540780aa01440e5535180be0a14174917a8437033c06c821a9bfb0e1c14d929f004237f20ddc1bb26a1383e0278e0ea80b040c05cc04f017140ae32682e3099e4f5a7c0c4e11f0240aa2cac59520954fee32993faa80700b415082a7060a032aa00c37904154ffe0258082a7f324542fc53f78caa0a6c1c382e2a35b1a4418b91ac87f30f642f0420d87f20832797c5cb0c4e3cba9fac5d5083a186a7cbcf970ce53d467a8837c86e70dcc33853f18b5219da819c02b00360512768c13902762892764cec914ca04dc5dc4ec9827204ec5114ebfa0663b4475f82ad1d914fa6279910ca7cf3ebc7a581671cbd4f860f8818ea7a3174c2e6862ca79b17647a15109822644229e2c56105694efe32c85faa77b197c720415b862e056a9d5c655053619329d3c02f0bb60a7c9d0c45d24910a8e05b80d5020e44cc151539f805e43b41f39186a4db0e24346926ca01b196c80653938d060d62995c30b265541de0a48ef48ecb06643b25033a06641dc158903ca0670acc1579032a0631a9c818508183de4202974c48925d2006c702538980a6418297ac379265e4bd40c785771ddd03ee21b80faa70b153c1b651fd807210ac8fe51d9a7fe47629c1c42923f90a961528078a2cb00dc8b25327809a443a8c2c081230a4c9a902c4b1084a48129bfc5cd0bf54de632a82e480f7044c03d536b85524f7c15153698c2a1a1a9acd3df019a0e129aac4cf0c7e4cca741c3291d063a4a9a7c6c11ab61a9c35481cd030d466e142893680f70bfc8cd40078e9245cc3cf86ed0826001c03d5349884a48d299fd34105514cf62e986430c3944ee07b913aa2cb459403c53398c2e1a1a99bc4390c224614210533580ce042c07542f1811a0bc48c852fda2d24bf220bc281082e18043ce916327b947f607c8078882f18041d984bf082d3bbe1c580a903993a2677792f119c938d628391fc8c0b1a4471a86048327064c74453318a661a1a88fc387223d283e6358a53027a2e6a4c1d03706b5253e4a78983141e04ec5054983826e04e458b494f9306253c09e897ca09715dc825532d8b06128a687cd0b2432343a384c68b0e114c9e00d84209a471a241b68d22a433014c345868d24314c8602b814ca4330eec90c531f8d120db469c531b92d225c409e894ca6330db41ad53118d120db468351a98d120d946d7441180a646a2006c00d0821417e822905f0506398a88fd11f03de0df22adc1f10ab6062a801d0031c6d280e5019310a62f1a1c1ba864c95a308ec0614a039406081410089fa94072b440ff8a02a62325d44b6820312994c360958186a613043486d5301954a394c5694e718852109473852ff809a0202976c10b01094bae00c802d08094b7627285b4a5b7025c04a809307020e1435a86850ad94b5632b857f07ee42ea969c091012a45fa791c2b1055e3c8a87ec65b21f9402e04b809520154b2e12b82daa58b195c77683ef21754b0e19390729cbb0254049839d1cb947d604a809323e9476e2e991daa583143c2b74e2f8cae38ba95fc02d00560cc295dc6570be94ade2e591de828f15fc1fb81470ea5381e0158515253a381c2b34e8d815a0e1c32d82e305ca0a5c0898e8d005d4a9e1c382c105fa0e0c0f780eaa54b0e1c95282971dd14a9601781851d794a7e2e6802b05360cbc131922b223e133c0c28466a537025404b922a903b19641fe881ca52b0a6c1c380c321370b8c08280b89b13174412687528b871a2c32c88e1070e0fdc05a87371a92130c2e192951be63624285909b088a140c088811303920b8494bc37b0d0d4a561fb8737016a0e1c36981810392151c88552938b3e1b02945c13306694a1668992851b954a264f684e513a54a1e8d7871ca4a710a421592531b814a162148dc0a4fb03e4945527b81f203dc6cd415982320562913caaf179e090458d4e6d80b2489c2024a99953239b45b0526b8d161a24317525b8d161a2431b42a5a3c60a9227fc489020e130c27f52539b7601648d4523385ea0ba46d152318446487e174826aa43b478c03d478f8f2a1e3a90cc48f080d485e24c929aa427043c172521194fa04f466451a98d161a348d45209934609144f8520194da04ec51551fd8a86151c9ed519f8caa174c3245047a33e411a8f9c5d323d7198c32451e18d1a0e2c93651df845e188a0ddc1bb0acd34f669e83aaa3a31a1c311915723a1477614b911ea3b7198c30d51d3803248628e8c30706a209da8e5c6590bed1b463688ec0a393138c33c50a9a15200ba8e3c6631d81470622e86e0a0eb16a4362505783e241d2816c6630c39395628783c69c7f40b472a8e3ea05b40b41428283207940b6816828720ad1a7634e836ca37b0c5c54a47658752) (ReplayFast.packedGroup 6 0x2240478eac878f157c26683c6a93b0e140c7549b870e0df2a4cd0ed0a5d463e1d9918ea1533d0c854518f80ca12fc8c74fb59f5e3e843378fb4a1af1b3486b54978d0e446628b8515005d092e025910f01aa4cec22082270496183c30a91188497092c21c94968497012c88780d52676089c1258256a92f012c88780d526761104113861722314fa632d93e895432a8418a8ad6a92b49540749486a8f7161c25953218c5651ea12fc25f264217eaa49d3ab099e098aa48c05104ad2b461878ad0a66f14b40a44eeb82d205ac77551858caa176c14c8648a2ff01e47d280351a2d3d461c3829b22fd0e167a883848497189c1254905899e241221cc439266e1844016918501aa09e2a47c1ef06ee4c32192c4290649523606980e70a0548ee346923a9f17075c0f08f8a9e473c8c68b548b881237fc2e9933097bb0f845ee4075806a03d40b58074a913058c0f39012a90f044c281548585363902a38c59304c14dbe1d190d6a4ff08ec3b54a7b879a146a51bc40d07de18d248eca3714f6247493f536d827a4db248ed485290e29ec48e838b0a9251c4a448a65043205244ae820502764dbaa44c3870a9229ec6189487290a24741c59471027a080c2a4821902924dbaa43ca7b123a0e1c61d548594f60e1c606418b831a062c67c812d0056039c2108542a90707c40c5493b8ed224eaa40c317051501be102831709ce01baa3fc3b924861082a3ec4e50cf151ee1f78e929d030c5c740547986da3c4a51bd471146e1a4aa3bc5871d3551c61c38a7b16fd5176331928e949340dc01785db0e7526ee5248137137551461019416a297189ca28493b8f8e1e0c102893b22954dee31a840c927724ec2d84a37870e0e2c53d8a3726f6151ca2e8a3f28d743444d8545d870e0e2c48e8b8114322de4a10c2031067139c419537b94f60e1c5bf8387071629ec9bd813d147d4dee1c3838b146e0e1c1c58a3d123a30cc1018ac326cb0d04a0b4a37946e2ddc09b89a8a6930fbc9bf414d8056006c0a64f33894a3cca4c1c0db206e260a8bac597240d260e8ba89829d9303b49b246d99d92275409e8998897712ec36c4fd99fb250844c74fd9826e04e45be495583d241d248ec9550a8a153453d83871fb22dfc48e813d15b229ec93fc387188148060b68073160124769bd89d503fe04dc48e4fd9871629ec1c38a3e92ab15142a68a7b07163f645258a53143639144aa4fd98a8a2e447ec8e1318c13f662a68c729edf04f440c945c97873dbc9008139026e2f0a7b7c9dd12ca04f44d14c778d06510253dc38b070e31dc53d47e39fba3f447ec8f6f0fc63862513cbcf144e080c5ca4c778a1e1ad435786a90b3e4a4c16486c526920e8c2b384cf24fe18fc63b854294f70e1c35a86a90b3e29ec164536fa6de3c4aa10d421147a04ec4a95421827a04dc4d75405840604f448e4c778c2619b253dc6c503de50424d0c9a118ee29ec0ff89ea92af255c524820514b509fe874827f061239029aad3b90acd4d26287859f05921b1434381ef26194c5698493aea26f44dc0c353098a724b3693f92aca57b05bc966524f8cfe1a1499f5245990a36b2921c5a72629485e1a886c295d72bac2b6517789ce138c654464f8ba6193a8add43728e10f261e493549c0f11647034197870e065a8a6c1eb249d37d60148df49fcb195c7f250b982265152849c4b1269141fe08992429eff15fc7bf502d8ba640b27d2c03322ed130e2618fa4a0a71b34a1050518ae64af2753c1b72809111e22393089d2719449224e8781123a9a735c107242d01c621280709c730e2483f4e158a1e424a44ec3c1113937d600b905097bb15d48294bd38b4a38e25e0c3291d252ed62bb8e1487870ee41e1852e8373040c0dc4ba980aa4532157c2af22b52e6602983bb091e100a514c56322291e663cc90b884fb0c1c13e49a1934208041028a50934337d44e147a98d2e1fe43e986931cd617821b9c37317a61ea45ee8ba917821a4456c8b8710021f345e5813117324b745da87f90f6a146c1e685b509b251ac514813913412e665cc837317a607ec10193f314512ea64d087a917ba0dcc5e98b99040a1a5c40087cd0a8e37a45d44e1d861e136433c47a98d960dcc5e987a9176a139470e87a9176a15245e083d306e62f4c5cc8bcb170e1ee428d844f0f6a1f1c74385b50b0e080c3708a288f530dcc34487a9170e51c6a3880e2a8eb16d43e594738dce43aa3d4c54f14520dcc5e98b991752139c4d08549178204e43d48bcb02de15d416454718cb643eaa37c5df0c5d51b618485e2a8d71cdc071423984e608e2a33c57b23f533ee1f68327073a33ea1b9c59706e551962e5875286e71b341b95461a10a0b92a0ec13915b1170632d88e08b7f1a2ca0e437386e615e42be857b0b7e17045da946109c6152c5d4546194522f044d0814902723c640ff8b9886e751841b984d90b92492c1c781fb04262e621b9c6c10cbe0dcaa31d24b26564472a30c54d17b9517e09e8520a8bb04f40ce545b848a504a80cd0191f6a05a473254598aea195c22c83e90955515626485029d471694751856b03de1b22a29d09308c603ac825c5a12095193e331928f0c9e1954383544d8ba6175c154541b8a5a506aa25d06304bd5126087821ca88f0a7c11c544580ae14b4895814aa88714e46f2544186b60d74183915ca87b)))) (q (q (ReplayFast.packedGroup 6 0x24041dd859f20a103865d180e1173924060058403214606149d348ff8a3a1a1a3ddcc9d007a14242b984eb0a5e1dee1e693b68e03002c28485730a5e4dc4346870120f60ff44368e9d005e1a1c0c28f268e0b3a74343464198a6272c64c880f06e513ae2a484ea8a3b002c86e44eb826200f42b985090d1a20342cf909520a2060c2758055009e147432093f70636174c14e8e7a8c830dcc3498ca08a3b167c9d7916b1c06356c35482d306dd13ae2b9859f1c163bfc0a244df901a0e741b28491101a0e3c01e8eff09be2eac50e821303fe264a26fc03d0b3e143c4068eff07420e7426f813122d605243498543212a4144650840925ee0c6a26fc00b073a4d1c2cf850f1dfe33cc69d84df0ae642548288e0b291e049c3438543275e522c106813e89bf46842ac86cd0ae223444744491807a20345c584911dfe26ea248c3350ede1eec3498c550a3a152462743858cc624ca190c59325f503862729008807b3144190803d0d121b2c76080e1192a20341878315168e195414d826311c23d4432585d90922423a070c80d064200f4386838f1d82161c36586891206323c62883ab0f0e1e2437387cd0cf232148ad8e9b14b100f61908903191e314464a890111fe203464b893b0d221fe43ff88030eb61b9c3c580e127a2098c5a3831521d613741d584e5190a137c27581d504060bdc32987050c921bec14690e7007a0ae2070c69110061e2c628890111fe0e146498add062e0eac1d88da101c20cec13284951b050e161908c51192a20344998b47062a0c746d0432198a23254406865f0cc6324c1c28c9706420e744d543858cbe24ea190cabf192a198c64986670cbe240c6478c51101a19041c280d303d607c43bd829b16522d1c1908cb9062a35541018a588ef720341c083890ef629641018a388c83197c64a880d0d061734320837d19221dec5d08f310fab09149a587e8870b1a2455f8c950cc6324c32f8c51101a0e1414d8b471e621fac3ea860304ba2ca4343853f06c226aa594cb2910190e1664a86890cc6324c32f8c51101a0e14594c32713550e16343851307092afe32f8de51276325a481c6cd192a203455f89030b32491a55fc39f0cce1b0a51cc4dd1eca3cc2481c9030a9a325a4d5cbeb15ba1e4618b87911f19240e366800b18a23254481880d0d22200c3c5893b0cbe1b0436181f7071e03ac1d5830f062a2d1c32a829b1ea2098c32580ad0bb2423a49dcc511f960c5c56e490b851a4ef2474d2ad024e4eba468c6630d8121f62cf8de4901b301c4068b78901f24ec19a480d91d2306443e8c23101e1da41998335027a28e4406823f157d203660d85770d961a24610880d11f22ca2407c80f183a21f46118c21183623443c187c71216161c2d185a51d3616bc51c89ab0e1a0e3c1d5880f183a21f461186cb0d1252ac18a90fd165126ae00584d90cce03aca55845d0ca602ac9be490b901e307443e8c230d961a246108c1b1bca0e3c1d683ab04060c5451c880d165215dc47cc6550d6d23a643e8549184521f660d88e9183214244d5880f183a43443498691147204c43fc91870f560f342cf887c91d3308460d8e1322a61a4451c823b0ff21ed428d83cd26fe307c1ec8e25182e2ca405a80ee90fb306c2848c2120a24b242278c17295611ea407c54d184626ac7228545183120361c4838b16511dee5a3838718351c568a785b487b7002c31d92c7052e446218dc5d30cc61c543244153a10e0732070c1d51f960e5417b84b501fa1dea06fc34b045d0346087880c80db0ecc1ed406b85023402034c68d00cf15e48fd401f884e408a00ecd4f0bc1002e00e91ab0015004e2b992de8017007c0098069001601ac03380d101c20c6c1288e3e80d301ac033800b01c20344191806d003a21f4034831711d20db406f900302a637ba06fc0df01a20874407821491d3002c035806701c2034419193e51c7d22b61c490ca911745cc376919a910319648f0458f8b1e4eba005c00b110222b42a7888a915b0074347836c906f1f4c24f4831871602d440ac65b05c9203e1c586591fe51f9636686c2803b0074036c06d106d01762dd93f2803b017400e80130fca052c2a588148fcb151c02ec8e9106204c402e890b101e2b643f2480f90fa203c02e890b0016151485288ac91d30174485887d03f6203c456c69510061e2c8a983b104760c3c45648b18a5a3fd2418c06900ce3bd441848ad80d6019c824405d8a9e44b402e862501c20344191806b00ce004c00f82572091054e2a4940880bb44b42a7863101c20344191887d01be1534418805d27c6054c10e858727de22c4a0c487d91d223e4a5680e101a201ac033887d06461a4480087f904761da419988ac91f3153c47c54b38ba652c63318622a95f4fec34092c8a95b4e1447450df853e0e0a464c05711913eb632a829b259e0e0433f86830d6e3da635d82629cf71a1c1bd915491df168c0e8425584aa39ec47790de9cef1a0c342861f1ed23eb2738c6470c9a0c148aa425584aa39c473b54ab89ce139460b54a9a68a1282a53c69f20691b4633186d08e03195c1fb857f0e0152961f792ba8f231e4433954a38ba2089c2fb471d88ea1c7208dc11b0b061acc256522785b624749bc877e95332a6491354a1813a345a75cc2ad1d71092e12593fea93f11e401f8425076648143c783dc9d5b) (ReplayFast.packedGroup 6 0x4d5485053ef80ae101a9a9c68722d2149c86a5325a6a64c929f2c50302ad34f6401878b0ffe1b9c18a8d3d1e61301e1d0839f180d415e1d090570d8929165228c37283a26da8ecd1d906f913ae2bb93f309d607ec05785b10b0e0f6a9cad3951e363c4297dc59320a61b3497d866b11694f8e54a84dd15994f0e10085b4927f492c49f911ca76f478c1db53af828a00bc1f1800aa74f05f401741f583ea07cc3624e778cfe39da9cfd1510b3e50428fbc68123ee245243bd1510a1e129c43b4f95871231547ca539b827a0f6471e5389871619649c4531d8ae24c72708ce1105b939ae73582e4a71320c417280af21314db608182e0a6ab164ca478260a61b172c95245a18a0e15cc2b3856d21da1684986532b8d16195ca334aa7954e05ec2c99410a64b143c71c4adf8d9a3bfc56f531d8d02164c9aa8320a62b0e2c2df52bb87d24aea983ce4124564bf63328466a48f4d1492352e3815a12a296fc05100aa073296cc02f122a3d0a963c59f0ae64eba956c1410286391a953d28127724a4a5d2c3eb17494a961fb92baa503167c94052a18d163ca42e88c92824b04947fa4e8d8cb23a3274ec5ed1d39491e13c82fb05b948ee06a80e90a012e962e583fd174947de0a09186a3e31a2c2e69014a3cf280c2da8974a38f09e481787269c23384417051c199061cea0f6c68303d946c69ff90cd0bf907b60f685f6a3570e942cd86c4a307141c2a1517583a213340dd51518a1e412a11bc2370c95453e29c8360837714242b981baa2331a042b350f59d0a2ab2876c68d0a121a1a5d2c68d174a328286ec3f12829435e1d180ea87330e641cd80eaa1a702cc6f950cb8d0a0d542a150c3923a0b8a85fc2dd29220b8230bc6810c2e150a859c39d115942c6139861e8cd319ac33480ea907f0c5441f50a999063a72330c3870cc142962888e3880bb0174369508788ca191a841c38b210302d42c181c8a0d74d041535061864e07d40f8935906c1412667c8360900b49a440250379c461b0a814c65324751b1e16986c6a007167c98a4ff78d521b0a7f9c6630d913b6685e8edb218a01c485a4ed781ae039c10a44758b4e03aa239ced91dae11d42398ed29daf42c423c8ed69db33b6485f847721652a9e832818f0b3609820a9c15303952a465488aa69f9b3dcc31c92929f07419483a818e91df16040c08f8311de26ac3794e1d9c3a1cda7e2c333066a08ec7e1c1311c413ec67fb8402952309145484fad8746435a52bc45d14ad38869778e21106129561c58a549f4740c47b0d41121021b12799d1f105b93c9e09390f49e0722d410880eb020e4a32761c1ef1d853ba62cf8584817b041405e400b80165262766c00b292d3af600591189d3b002c8544a49801629225d4c00b1751260e00589829d1b002c7994e7d8016518a73dc00b28a5391e00593f8916b002c45a413f801604fa71cc00b1f6138be00593889c2b002c97e4e0b80163f0a03dc00b00f537be005932a9b07002c9cf4d5580164a9a6a7c00b254932860059028922b002c48a4c9d80163a32435c00b10d532660059182992b002c7744c938016420a648c00b1c71323e0058e14991b002c7664c8b80164182642c00b20d513be00584ee9907002c81b475980161d62276c00b09d931560058e9c98a3002c7174173801605ca610c00b2735307e0059324982f002c9834c0780164c7239cc00b0e712fae00592a08423002c1084bb58016479a075c00b01d513c600584f0805f002c0174ba5801643b25cec1ff076118ee2c9863a96f314741314b29840a4b72391c5c1286e1c8a570c59321423f142b54adf8a1e492c2ca917495bb184c2a14abfa3ee15aa52fc3d925c61f1c3f484b31ec23b7a181c2a922da0c0c3614a5d8ba6430a52dc65323d5295e329945c94ab196c05a82e29397391c781464fa3b640b4881864e9377199476049ab870e3eb24abc6830d7e192249dc29b1cfa4eaa499c00b071206047c184651d7924061fe93c30a5d02fe05f939700a24dfa406c00b21a641fc6aa44dfa0d246c20ccc19906f2428a0ccc65308ba1afc32540e1a59247043408490807b137c01e887d126606640708c8d18a6137c365803d101a0e3c1b989011932501452f83890aee16fc071493381c20dcc64e80e118a6137c5708903893e0c5c7d149018a9a137a382c38927f9038601e859f09be1b2c344803d101a37948e38e030742038432885cd0a1e1a1c98b832f081221da248c57508ba4e848a8856a81c3137c6f28491071e3b0432f880d007a1b2c31d819928661534480870501c1240652b8c8b19061eee10184e50e291c169b68a5b14ba295427283d9201103865d28adf01c1137e382803d0b26137c130470583321562380c00b22323f34017463d8ae2164c34085670c7e0c8231dc6e1176a18f431d41998a920662320c5090d1a3b046f281d120a218fca47868689d70e2496c4199807a14242b984eb0a5e1c041fe864100a620342a28eff0b3e0864828870506ce34ec6928d590332255a382ce790c7e356a380c00b007a14242b984eb0a5e4dc4346880d0e0a190483d8e9d0e0217a43434641939600f42758573101a0dcc2a287bb0d96190409b8a5f071206047eb86d28f7732843dd86908e0b002c01e85090ae613ac9b8868d101a24042e6907b0e092406406803d0a124dc42b984eb0a5e)) (q (ReplayFast.packedGroup 6 0x417209fc13f0c45182630493309be7409c21490249bc3123c17086451bc1376e88e84c9127d37662e98d509b134cc430f4d5190ce42940174cfd88124f6c38b4abb8ba61cea26bc42b1575107e20f84d6993700ac2024c8789ce138c57449c9990e139464d49c7938e13944e449cf89ce138c4e74c7b845e50947204c7588be03aa62ec0590805314e2bf84aa980b0c141504c018c92192c04b851c97f3015c2024be787fe1e625efc0ed01ea3ac25aad08b2112109c727465d84ce13bc32e4b41857e33f2593d0c51cc610ac85a47998f322c9ca1f8e5e9653398c862842921791486039852095c315c45704b27a846109472c4b0785fe19b255fd05506b92aee2138ff88a43138c2904aa78e960a2a290c3d3027210bc6a88520919f233c71b4a51922a4702519c3fd0286004a50ad2d507ee47da05bc14725aa0fdc2bf865720f637cc028800b1b1202dc06b810708de44d2503d17b0ae227ac2c98321157e133c2348ae10056061a4f5c39d28e127a697c813f1941276e4188a5513a30be499f42c9a5020b2422c817f005d270e77f939e934f0254048935c931315c48fd47a382621e8a104c68b0cb23f3a0ebc4e51dbe4b74259867921c20bb40eb820892c3051c1fb8d89049e002a477c09501220b8a275c3cd09d521b63139394908f1b3455347e181aa4daa3d4ce9b257a1f823d1c3cd00251dc69aa86868e430fdc00946d399ca2b3a2dcc657289e4652275c23b1c39019e1c5806682db30849df4067816a376a02ec05d15762f9c4d38067164e1b4c1b9406780ba2f7c02e89a715762f9c34b88030f16200439087f90ed2019c51981ff173a05b41b9406780ba269c1b980671c8a2fe2033c05d17ce269c55d869710061e2c0338881282e08145fe85b91801019e02e8abb0f82301202ec6910ff21da402e897900ce314c4c4406780ba26dc02e89c312f213ac4b186910ff21da403389db19da0dca033c3870d1a01744e1897909d61a443fc876906e621c44f4865900ce1a443fc87690d1e0dac02e89c312f213ac1b9887113d21964199823b10061e2c4d082191ffd13ae4db86910fee1dcc3fc87690ee20dcc1c588470d2220043e687f90ed20cd44388c7502621a2c32c8fcf13d613ac4f247718716211c2c0837306660cd49cb8871047604c41c789ef0dba41ec1fe8c91052e325202ec6910ff21da402e877106e6468c19a47718d2201743b887f90ed21e8c1b98333047e28523d1c05d0ee21a443fc876913a2281a3b8c05d0ee2247434888030f161fe43b4837326ea0ccc19a8a07048646844f4868d0cb2505c03389a08ee3017434887f90ed22584528405d80ba1a443fc876906e637643d1877116aa339457a47a39592339459a47718ee201761b9838b0f461a44401878b10021f343fc87691f8a37643d4868b0cb201747e78b2880bb1a3c34887a30ff21da4401878b0f520dac02e854520dd017634887f90ed20ccc11d87a9066a04c44368ac900ba2bfa3d4c6910ff21da43d1833502623764401878b1f8a2d043d48871188e23bc66e47a98d221fe43b48dd9168216045838aff0a121ea25a0cccd10e22bd23d1c6910ff21da456a87a31682314e67283728f472b5434887ff0f461fe43b48c7b06e6376419a833318d204c411d85810dba051c1e683f318ba4e0c6294c7b95aa1a443fc876918f60dcc438c243066505b609b816d06711b4e34b88030f161ffc3a78311228e08fc145816b10e105b6143816c8b7316e4369527d889610dc21f8e4f211649f4844539786660b64140833ea70f20c40688a54a0df0ccc19a823b02624e1a436c1470b0241ec347836b07161b747508f2707e60ff48668ef50a464f64837886d19194e1e2c0838b0cb21b7479383f3219a3bd40fd83b1061e400411782dca70701cc271842ea6a3111431b52fb85c6378c17252db8a8e18da7c8c085008e4ecc7c8484d909a509c4de4fff87620c3c14082dd045e3ffa95dc14302822452837cef5220e41bc9f3529584ca2e5a929c73719164032729ce53260209045884e1d9c3a20c2594c9db194a2ca46634d099a1236a46d683b325292d564c48dd916a946ae2738b4c9d2f047c7b64e1f889e3dca23ac5a908e934962138e6298eb33346ec89ee973f2e7c5f547ad9c3e1eb24e8c68f06ce0dcc50a8e9722a61a4c868823b0262051c4e8809d1a4a27949cb80128917197c2c9848a93a327448688a6093d32a044f78961a6ea0dca404c96113d2202463a45c38b02170a1e2d243078941869b992fa9f2b4b6c7ca439b873641827e6c6a51f990f6e9c383da8e47160c39142af81da0aba788c42324a5000e07a800298a33dfc62845278c4e3c42092c527024924ee1c3893a9c0f15d4703514d822245326fac02b1be945ee36691aa9eff173c95d4ead81163ab2285c50b1efd40ae8158648993b017c8bd41fd819e3272031c06303f94bd607b93509fd707bc97a46cf8d9e3faa6aac0911aa93f4e1c78fd29cf7143c73d529588524e0a152c03905492b6e2388adaa4830c3c92051f58caa4a52166c2f5059940ee328903a9a9f47d46a74c959d6632524b0ca4f12c2081453c47ad8f5a289274cc4dd16293a5e34b87f90ed228547128e971501285674c8a14a7f342d485e8425218945d600d80b300ae37ca0ddcad9197d053e0dd846901ce053c8ba53558d0a) (q (ReplayFast.packedGroup 6 0x26842718d5ca6f74a6c9bf91f121ed4bfe0af836d18ed4aee1c3839d29520dba8d0c5712612163a5e5d3df06e6215e8d08692837706ec5e58857197d4ab60b0948aa543191c1e386c8a2ab1a0495d9186a0d70fd41f2906a98ef1a0463b50f787fa0fac52850998b02005c0a18152a0d7320c9504ba59fda097a3bfcf0908020ef41dc8e010efe45b431140cd8b961a2c5d280cd04713a0e1f58c832769053e0a7801284730ca411c45419aa200bc342841d0a85033612d80cd054e43dc83582351d0615041b04f33a98e1a0495691869e0f18d46f380532131163e2b8858e90ef1a3c9bd46099e0e0d6a221c3891f9d0c3602e8f3326fe1824221830d07e61a3c01092ff08190c3622186091e664dfc1f9865900421734186915110ed3cce3478609088600848aa937f081a519c799515588864f8c30444438c1245549cb80e308862b228aac44322aa1a3c1b2831d299521de2cf8876a2ab4dfc206868f18f64554799539780ba1a3c328840d26fe535479946dd8b024efc95d86dc88870174221868f081a4dfc63d83f30c6a53343478609088610349bf83f30c6a4e5c010830ca72f110c9bf83f30d1e103431a8c7b22a9110e02e868f0c12110ca6c8021081a4e5c97f54d78716535aa6cc05d0c12110c9f1c0210b9a4dfc345939727c508261c58208a9af1a2c7e7444380ba1a3c22154d387e65342221c365081a31ec9bf8443063a534aa6ad0530cc6517419093d4a9a70da48669000a9a3189c78a54cf82160b92a64c6e728f952c62718ee51745525e1b48daca53b1964172414fa066053a8cfc981026e2c52304c68f00ba18248cf937f07de24741fb932b0ab140ae1c3829b20554a1e22e93a1053200bc75e914325393b269438ec8a33f01749bf860928be4e5c8cf545fa3ea014c9fb5397881a10fc9bf519fa72e467c02e937f0b9a1a2c9f1cf0922560cc479453978c1201749bf9397053601749bf840d087e4f8c02e519f8c1201742e6881d23ea517ca4b830d8a12173440e86510d1652fc331919f061a0a64843812b2129525e02e86090b9a20748fa91f728bd518e0f880eaa8bf182402e85cd103a47d49bf83f327c7103434792ff8c6a19442e694628c130174a64840d18f618248aac68b297e143c2cf830d1fe60dd4a4b460980ba4dfca6783fb07d25324a32840d063a31ec34783650c4e0f342e6929b0d1652fc33194b1223a4f8c80092ff01aa18242999154a7c71a5c3fc88030f6a1e2c500945f15e24f8c1018acca99f532402e840d18f653362e682a92961455662a9154a8bf517c55654cb9b223d5454b54c980ba4f7e9bf840d0d1e3cce21f863484e34d141388f328553183488187168173272405c80d50551412682493dea59b4b347fc54c78c6a17e2221c40d26fe110c18e9000a6c315c42b45271a6c249c4a62c255089a00f2a61d2550aca403288dc29920552a8688d8aa0a00f13b42564dd98caa376229fd0070a7e0d82a60c0cf01b60c8c9695363812a024406780db26c552fe3318e40a97b4a6ca4554bb874a435aa5cc5b709de0e8c130407d8e6a01f417054b7a47649529afd35f06c152d681881c306f21b0a91ec40927b6192a56ec68115ba1b2288dc31724790c362e98663205a446c311429d873e0a7418654ada23e0622a55c29d01d552661f485b8a4df445c937431b86364bdc7f95497863644f47f94f0ba80e3c2aa45c6670cca03aa9cacf730b3e4e52a33c5d30caa518e331919f28ba440c311523d86262d0a8cfc663045e467c91e54539406405aa27c3172869428e22e8575214615ac34086b927f528de27681568e4328dc9bf40b78e4202daa1fc65104f631eca515423881a4dfc1f98634951b0c54546541d86263f2a05dc15301762d9a2cdc6cd0cc6467c46887e5052a166aa0cd23d20594446277911083f303ac23a83a503f1502e1fd85faa8131d5c3365403819e020270ece1d00792bae575802ea7cb1a042ec84030a5d4e7e32686470cce4c8a9cbd307077648aa97ed2fd0c994e566ff8876a7072d5c653809d14d94dc629c9410a09b4134a05459b8b360e9a8e9d1d322d217729b5d0f704b61b0a9aec6490c961764233453f8a2614fc8cc86c4939f47d402793f6938f273c4e34f219e463c82575cebd15d5429628e90a5005d421e60080950a3a421c0174f6ba6e23daa164d34705914af61e684d9226548f62e986630e0e0c6c324923d126102ee02980baa46f42542cf948f1fe547de2b98547200512462c9863d0922098238ac2050e2931e663c86e3040a29f27b5c51d21d91b8e4e28c7914a5007e3718f6b0856007a8e0c1ff1471468e1ec851f07f10df61be81ef07054546204920d0c8d43868708964a26b049c29c81d09bf337e425540bb8176054a855ce292156403a05dc0bb01a6063a2b6c1810aee1454232856ca1cb1764852d40320b9426e1258b2895d711941e549c9a1360b72379d0e51391117e2858573214a2bac22f86f298f308040ff8c78a1c327b410189c4a157109c808423788424f6c20480e9046d4296015857308ca2baa837c60f0c913eae3328faaa0bb116c9244c75a2a231d464750279cc6405c0b48fb29fff1a147fcc4370a853f1616d82e50caa4cfa7d7c45b2455376691b8dd89d63024404b80cf01ba4f9274dc6531dda147270ec62d16510cf67d790ab067a) (ReplayFast.packedGroup 6 0x2ac21e7c545072504ce19381328727033400888610d26378a1c8c0cd00220d0e5ca8a4f21a22702031c6cd00c506ee48e838c817302e497d4063a2f6522c36086c30b32435a008c01100c606ec1a180430d260f34098801319590d0e03181bb1c4a0d0c008853f079e467c34941bb8686018c0dd8011171a287c5d8820306820dcc29f8e988687018c0088b7b184e010c3d1869283771514008c06300220dcc5308e13194900460dd806300220d0c193839d102e0f3c2458b8d17622d8c58a434380c628ec1c889ce837700441a181ba87231f04349813d15c906ee50381ba8687018c0088391064e0e4c1e7834309173894349813d16910d0e1a18aa8879f283450f4393a7ee47d4967881701862f2c00b81ef03124604a49859108c644621c8ca3b16f61a4c09e8c248267205c71680c280c7010c1ea803d0a8e04cc0088e250f82018c1ce832700860f6454a881715e904ce031801100860f645c7837314420e440998fbd17750e46187831501862c5a186c68d0a124c743b8406380c61f0402183d91586010c1e686930262004c3e08ac480c7018c02183cd07b20f5401e8b7d14321a445bf87f9100215cc28480130e561f342a881310f522e02099c20309ca3e6a031cabd0f822dda008c13300c6004402e86910ff2200c3b4878b10e22dec1a193f70186041418791e5061a0eaa1a1c8f5162904ce03180110f822e32031c01100860f541ec87c100ba03343478365007a1a446d8862f00c6122c04dc3850b35004600889fd00ba1a443fc8769155238946768a9315ca14fc560401182660e44879823d048e3894347836500ba010c34983cd07b20f541e78131072600443488cf3007a1fdc3b983430136180c009855115f1180e5618af115de2a5436685710caa2382008c131048e389402e8ab7007a2a2c00985510a7e519c0088ab8872727fc0098a00872304cc02e89fb1c4a4e6c5478acd0a7e2af2099caa500860f641ea868f007a2aac2a88132861b0e3c33041758b0e0e3c7f9409b8d22200c3c588010f9a1ffc37387f90ed21cac9458203255e452436d86d707260e4439481752556026c23c91911dbe13042d940638d1e018c099c21906ce1eb46ac40639726286c1868990802304c411e8e2500ba1a443fc87ff10061cac3eb878b164a28b409992af2292018c302860300ca12fc9338010945b28b40098a2e964b2c945fa853f1e0d122e3ff86e71e6615442454fd99a7a2c62245cb1717721b3477d848b1e613cce2a88b8e9e0f30ec0098c329beb0f540214a0d9c4a28324e7c9cf16f9378e56c8bbc98eb009c63a4a5b8bb6511a192c2850649170e01085c28473175c11c49578ba6296a380c5d920b907f62bf81fc86eb0dd44ab4199854e1c02070c19901c10c9625883249aab06447ec46d983221b625e5c1051aa92a363178db0939f272c5bd4197832e1b1247ac24121e51f96879877f84822c62393d0d1130d1b76331911c8c13198c3f2453f853647d4a2f89cf002e006c00984930d0652b49674493a756524c233430d84021a5c40087cd25b90b4695f93ce854f024c04b856a84eb0c9c47a8f04819b0a9c06693630b964efc186868b04ea20747414275854e172c06693bf0cb2452c186868b05a209d432c914b0b964efc784912b0cc647aca2e872707764b9c86a891d09260b948e793d48927198c949891d0a1e167c35382e51fe615a419180d11fd509d648e8f0925f6014c3bf840113920b741dc80a90646479413a862285a30a9c2e580cd277e19648a591cb061a1a2c193838724c64d4c02982e305ca0a4c068832301a60fb4794839d064e3c148779031296a183c29f40cd854e0b4418685cb26f639e461f80cd054e0b4434b87f90ed20c342e5937b1cf2004c0988335170d033615382d1061a172c9bd8e7911ca0332168c68f06da0a9c3048627061a452c20686b3092653441e682d08c131a3c1538a8d061a172c30485fb0d661a3c1b684930db91826153868f06da2a342e5830d0d160f34168832709260e7435486090d892a36328937f29aa156243bc61121951b765c391531bea2cd22cec38906dd0d6618b8a8c85a30b4461b42a7979616741c58659061a1a3c43b82a726fe4efc13886830ba20db41ac83a320b20b8c16e80a906450a9e15388770dba378c61f48778b3a0c34347836d257516762ce887726fe2f2c0718b87276a454c6fac23f159121de43b859d17960c346fa82a69bc70c345e582a710ee378a6fac0e3187e378e9a3906a90ef0a9c36ec43f08190a9e2ce8bcb061a1a3c153838b10ee3a8436e83fd0d1618d48e592ff122921de15386590d1e379c5e582a70cb221dc2ce830d0d161a3c7848df50716196431a8f072712378c1714df587160c9c1ce836f22d2498c7ae90d5015e40dc17280d120610a9e3478635054e21dc2ce8bcb01c60c344728f3307fa0fac6418c3f1bea245487642a7854e21dc2ce8bcb01c61a3c6f394c70d4a1ac49538c3e854f0c74347863510ee16745e580e31e120a9c61f93b51d7e4b9c7b953b581c62cd29cbc15f28814a0e36686c125064ec22cecbcb0afa0c349cb8fbd127e4474267859d187d09c61389246a72f1a3c206854b0c6902e602780b897970c345e593b526f632b45e5854717960c349bd8545272d4ed62b991f70b3e4a0473c93b91ab54e5e01e821909f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c5698313167d3eb6829917b1f5a03aa87fc015280543d61a28366a1e31a143cc83490a8543be127824d005d37ce6f98e3697571a5c5d54e77861245749b4860f068e39da857c2e9050251a23c9c4790dfb109437e8793231a0ecc90283dd0bfe51ba851c1cd03920484878509f953208143c7c78f26022e5411f8b3e977b1ad435882e305ca0be41244b538a9e021404180d3002e058a0f9c6cb0a7207cc6f246f196a61bc45de4e7580b2014c97d4a93952639d458a4a939c4a2a463e08a9291134b0c4444a8b95162a42837d2cf0d064eaa31dc6cd0c7520b632b882ca0d71a2c07085cd053620843808c55259e447c877868689f31a2c27c505d923a521c172448781aa034c1d341f383e64dc20abcfed26250556086810102ad00363898795097a00340aa4485890a121a4bfc313062e25fa7f5c1e903d637922ddc29505c506f62dd81bd26c13e1e97d925105b93dee07491ce9eeb4f3c7024b8d839a2e340e54f39a47e512264dc01719353cce9e784669e471cd4a6780849e334f644af44f98cae13e2783c27d213a1c3272dcf191c66059c7c3406580be019472d4ea39e9237c42138f469187230c79d4e9989c646aa742cb3f1ef62d82741c3f72329262e904898a9caf4d0c1704e538c4a1a8254dc317062a2a6a4b6c967062a25b2716c2030b693846516854299270fd41f28c931841034617180d105c937e61c594609bcf50247604de3a0aa40bc3864d098d161a042e78ca498a31294017824f18a132966419397005d324e0af8a0d130609e263ac659049e0ff46f34c078cb2174412685fa97974db47084b8d83ca5122554c68b0bd22aa25b7c68916dd0fc61f8873696df1b2c87e4849865621225b1c827219d1796287868b0b9a17922aac5090aa92d2632f8b1725412c961fb85b88aab1a3473385548fcf1f9c3384b178b9a4fea589c5e922a92bdea15918695eb174c383906e9573160c8fc4ab787d20fec6414aa987fa3a0a54fc38707d92a56668813d15092a3e09e8af6951b2d5c09e8a169517090c1208b1294b70dcc1218a5a8eff43d4742877e94c337e427d4a5b86e6091454f4a3b9a2e3c8c1598f38946f25c44a687f512d128864b783d912e113d627a8a20945b14d49164a2192ce090c4be4a0d865642ba4fec16103d6427c2a149fba066142a4f7d3cf08d9116e2c081431192461a1e5c5d3083a116c1f383ca93d3116c6a449cf864e205a27bc32712660e1c27b839d206d179622e8e708bc3395c2f2451f8a3e17824e0c03d003b0074725493ba6822722499c327073a205a47ac5a301d513d612284f491130c9c4f4478f8bbe394a036c78f00d90f861f0870108b60b1414a8a3690770a640cc482b821a12b2413d17b29711fde73d8c7519251f9600a8027080a42ea3ebc57f0e020f9c22d82c509551ea61ce84a08ee7013420245c78b0602c441543f1816a0e2c2c192ef0ee60722133c5830162209a077c39300ba1ea43f2838b298202d407786530b06177c13385c70b8a16ec81490ff00121b5c39b900d26264b2472483f108ae1f5c0a94267816a0e2c2c190850d1a1544133883a8f531a3c1b580ef00ba177c3fb863725a2177c12987a9208920fe14c8a549077160c256941b25191fde2a580ee8f47116c01740ef80ba0e4c34785df06ce1e8c1c58ea10fca002436b80ef0c6e15646d78507124e445c01740ef816a1fdc22e80ef087640323fbc7e5001202d42c185470716421498981cb02a605e4a248f508fcb02d41c586530b064e1c52a883125de072414a829924aa0484191937d279612b23ebc29b1ea21c0439c8c948f471a3c2ef83670f4618dc6d847a38a8e017432987a30fae1f043f247d78d1e0d9c2ac86970ff24d2c0218db1008a10dc22584451a111ea618e8e851eea50f455647a388ba517434785df0db70d94546467d8ca6160c1c487a30cfa1b6a3d1c181214506662bb84a70331115628485a308a91dee329845709924cb23b9c1211fe91dc63178dae8e531b5c5d44727887e111439b40cb81964c1414f802e8db711745b746d7805a20ea302d48b0cc1075e40087cd0ffe1b9c3fc87ab2566075a2c8c5911921180e2c081811266050c46480128b37389459643938726017430186050b361a448a9823b06fa1b5c34981371c4a261236bc7ff0dce1dec36b459b8d2238948a987f90ffe08ec3e986e706fa28442cd86d68c0b1814301805d072650cca35460580ba0e4ca198a3e8c070e4c02e86030c0a50cc34888030f1643cc11d837d17222c6477d84dd071e080c9258bc48daf11742ba8653226603bc85d84d9020e19c432f94af1d46192c2d194aa8c0b180c34887ff0dce0e4c02e8a1b1446038450590eb257a010a301c05d072628645bf869110021f342488043079a2e045bb9133040622221bec653070e0a6c9fb80b3015a1c040488c55192a0df4603948b08ae192a251c4a30b370f342f0459999da29322c8c29f1929122e7098c30879f174c33191f30836477a070c45d275624ec34080e08727004411d90f287230cb452d4011802203341c8848b0d260e4c09b89ee872700440668a8087230e4c1e7848b002203341c8853f148614fc00880cd0d2604dc4da43918722004406685910b3220fc3934599802203344044591802203345098809107d122e1e78391002203345138341282e) (ReplayFast.packedGroup 6 0xcec03281e30126025404880971db6398c83e90c1217a3fc407683b7096e1e6c8c6871910163ecc1ab90ad03b60bc20f1c68b024a172c05d822710da042c80a87fd083630847468e93271611340f1912f0d62381413a9281187d049605d842d2676036c1138c93205e1fb409289310be9078e1aa9038824b02ec216810b2676036c113902f0fda4d149a190971a12014402a824f0a8e3b6c73190ad212241f48648f4d271a253c0c882af0df21efc29c81e3218d02eea0f80cd081a153c586854f283e0334234868b024a149ca688f2f0b963c3418483e50882143c0928f0d22963cbc34585cb0a9e507c06684690a4e0c24a6883e508821a146a88273081a11cc35986b129a6042c2a5831d0a2622c41b484a51786038c05d44a59e4a3cec1438df0888332849e9412588e6042c092868b0882143c18e8e3f28721292220c65f2526167c35286c90bee0c742e890551c7d0496239831d0a9e507c06681250cbe11cc0858e3f08821b0c13e834b15424242220c54f283e033423486a50bfa528c1b68440824b11cc2a7941f019a11a4206810b0d1617e471f84a5213a0c24817866d003200a401685d1294608c406b80e709aa152c7238a510d0e1a9435886b315421b147018f83069608740928f7117863cea2fcc473063912968538e7f050e413a239c54f283e042c32c84a5123a472c2e59247019a1034586836d20bd11a604a809108d219648614469812202549a68ebf1151042e9c2810a8883324c13d410b88d2042c22085f90bfa53442e886a5205e41543614433923a4a72085c73508d2507c066840d0a9e3c34085932727da0c747548b0c8217068c06a80d7021a042c3368ea912b62bb42198dff08e511a6234824b1e1a012c345910f019e035406b89151d1a110474985f50cda1a94360904304a111a6220846892b735dc4a4cf5f219111a61259385141a3a4c0158f0d0096153c39a910f01ae04348318659282a11a439a805d034635dc2398aed04ca2fc22f6c0d903e204bc01741578d1217b40ab490786f24162036c4d501d500fe849803f08f201b2464c2b31d9112be25785588e534d5c394411f823e22c241dc1d1029120168d792728fc310dc29988048f77034c06a80cf18aa320c1d3478da9463c6a393c9d70406256a363cd430d6d19d634486cb22b518ee3458ab88b8750cc9e3859f1bcd12ae33e80e288df19541c582e5240602bc41d43e987563d9433a437b81620fec25542458d5206ec2cf8e30842f094c18e903c841327fc555813712e105fea5e866c825b04b4977838b2102048404980b502fe29549ce90ef237e51640c785c3262505fe09692ef071642040908209012602d4345817f21de0fa4a2c8d49279e0dec68c930282ff04b4977838b2102048410480931062085c77b8915277e0fa4017829702fd085e41882f9071604b484092ef02420824345818129864cfa0bfd1bf031d04b60bf812d04121a2c2e68fec841308242e68821253643bc41f802e84130fa44f4412d841218ec1c58583016a072c0bf929b0d161734122812d228505fe32c94d7016a160c1c5868b258a4f6410b8ab90c7611bc36388130e4e12946288ebd02fe129c82581cb0d7a512410e81230fc24e72393c7370be64e1a363c583258a453425382448c7702d42c18659005a00ac00d8f7f07d2494c726872714c1085e8068111042d09168779386842f40346a483ef0a05068e63f8c4b048a2a1431d86c719a2068c3c68ce6834718ec0d186590d16312c1c3898919c1068e1228a850d8e334431d8c7f19d61eec5ed8a95103238f41e683d7042e327c9f48099034607fc4f947bb99ce091454286c719a218ec63f8c4b0f1b2f6c54a8cef19da21143b7830f0e623d4404c89068d8f33843c6863b189609143638e670a7e33ba363c2450f1a32dc5428c7f0d8e0e3c3dd854519cd1b1e31d8c4b0ae61e3465b8245150a31fc4a48d4f005a00ac9d78c9f09c61b1c67384fb040608646ae46c78d9a4d542c9949b0d8e41423c6c63b18960384677463b96162dac1228a8518fe0c4431d8b9d13e518ee5b58bdb047e091454287830ed21e3419c424597b6312c31d8f2101c633842b681810aee3c7c5b58cf719d60e241228ef1071e180c7ca8217280e23246b54f1f989618ec7908f1f01c53c866258cef19c226ae2bb8181135533de6778c4b19ee32dc78fc67d19c133de5ed8c4b00422dac63f863b19ce1394a39876d0f0e13740fd8ce119ee0cd231dcce1189618ec6774ef198fe2dac7db831524493bbe35386a5071602a49098eee9477196c276826724a51e3609b89f288ef08fc7784451890613ec2a983fe876b183c184933a81430ed423b84510f1a0282097c6810d0604ba300cb93062a2c6a291c5230809010678f8690800f28ec7904005897e18040038041001e001490e8412832b065476d4e9184a635c4584cb0922cd2da677c8c9096132c248b08e9116412c26584916116d146063479499019945761c4932b073a0fb41b790b302fa3be4648829f052e038a8a4c68b25b13be61fd937f1ded324632b89151df23242815c6590b9a008414d937f20564e84a2f513f84323c4a823cce50622411a407c13b101d44ce3658880a25700840cb5119862609948238ce49fef1b5c249415b82b61fca59fc2431de21d7489f8ce495a70dbc1ce8ff69537)) (q (ReplayFast.packedGroup 6 0x19743948fc480f7164c03290cf20c2069441d4069821e044c86740658922040c867917b26e601942788b63263a51c42c986cd1c0601ec03485712006163c78186af145912462c985710a9623a203dc4c9064101a62c98103219e15c48c580690f0a124403d81490aa244dc0e8407b80d201ec284814880f71e1431e806926aa01ec344868680f71b342b883210f0a164c2b3863900d2040c86784911c1e4dcc5e9807b1ea2199c27889eb0c7a462c3a98145120203623c2c1031bb6433a3bfd0331c0901a608190cf088e15c42c9937300ca0c842878567214216540d784f109de4a0c20484650c723f3c6ea80690d1618b486a803d0dc3344c10acdc1084e36ea081d3730b261b340818e03042a033c2a591a086170db455f42158642133c93a40ed81da4c2c8bf41038206492a108cbc307262182081c2110efe085406a80d70206121c2a6911d0cda3d4406c421583d24dcc2c9911d1bde0c2c26783a70dc208523bfd37328e23dec39c4211a4ea084488e4777834e2e7a108c68b26e6133c3bb82110cda4d542e68f288eef133c9b980d51cf91d4e86785930ae2377447486dd1c091cfe8129021084e38da2abc4ef116912ee1218b0087df522c5bc42a3826e29f20ebc7530199056e0eb89a302b611c42ab899d05461a5c401878b13220fbc25d896883af075c39f815b26420dca39fc9931322056c4b483170a9a266c4c784e7286a19d44a8415b82b6075e39f899c82b7075c4d185490eee075c4d1815b132a1dfc2a6899b09ca153c4cb8995132613ec1e990d920e23c246f1477f83ae1dfc4d1477783ae268c3bb877f8da20dca3bbc25d03ae268c4cf877f131e1b2c701839d064e453a27ac36304d33c1c136415b932a075c4d1862b132609a41c789691322056c3bb426983ae268c386865f1bca161c4ca924b13363b7c3f887cd0965075e0eb911d0cbe3f2c134899083af26544cd84e5104a13d40c88697072a09a40eb43ef87de25a23bfc98d04ca25a239fc557134615342ab89a30a921cfc4cd855713461b2c3448997131e297c39189948e7f155c4d1873f133608644c887ad09ce263c1b994751ac235744cc897d01c250a22abc37313321a3c2ab94331329155e4d1899108e2155c4cd84e504d20e522abc77f1326155c3bf8993132a268c02183d90aa2265a3bfc991132a4eb43e987e90eef138c13486788e7f153c4c945fda0d247ba2fcc2650fcd17de34585cd20562084126829b1f5e21aa27ac0cd105213d41b98999055e263a27ac99512a2033470d897d013a26544cd84e51a5e50a469543ef825a25f418983951326139c4cd86970ffe1b9c7dd8f4e8547265434887ff0dce25a41b9833f054604b44be8f4f1e7e197c26c90671c810a8e4ca83ef06e60a8c4cc44d583f6505a25dd19d282e0e3c92587ac894b015492644739ece17da0cacff1032a405a234c3272091049627a8124888314e493c43df825a195c34590fb0d9a12aa1eed2a507ee4b548aa4207808e428a07fc20701fe16d219fd34901990bc662a8f28855f17349d5824d049e4a7c232802e84eb04b402e83271dce22b20d6c04f024206b40a2426d84ca35da134c31712d100960128095002a025c12c86550c99078e05782e083b7221c73241d9986607641ce81db16a207641938817198d07665fa8af118c60c5c1348cc303c62eec0ed8b510cb20764912823b0756444c3c2905b0eee0cfa0f1caf103b20e3c36581e30d8509a65788f771775098611d941283b32eec66481db16a2331c61981d919863bf481541db98c62bc4188826103b60aac1b2831d1b21098657881db17ea078c386838f1d122eea0f1ccc70cbe198c3c88cc483b7076c6198cbb073a1c3485989d70cbe470453341db999230cc1938cc7073a2eec712831519861a2c2e686510d0e32ec5a48fca83b33ddc578417f84860c5c9a58aa6823b0c541898aa481b305fc08e90f301b105fe08e80d90f1e05fc18a81d9153215148de89cb14b61dfc9688a9283b316ac3c7817f062a0c5c544811d01b2076431b8a8b09ce0db427a90c5040a3c6480b41d98a8e13d472291bc82ff0c741b68d90824b261c4ce823f12ed047654d831d023a18bc6d0411d9536036434b88030f1604743c783b1063a17fc1b690910c6e10fc21b84450896108c844908b211a393c022949f076648142588ecb0f2e49f439f816b02d20f7c79d8fa10a323a5a08eca9b0217094c18e8d6681bb15ec2be801081b32a841298b09063a0db481a40cf842201962c9832106160982019cf8f1c7605a47fe400f806601946bb833b0216108c73180d9001e3b6c06e907c8067019405d80cf141a1a2c02889151d1a44bc641903906b9003e06c810b1cc6019478680bb019e35dc19d85df084608a48da8c931db63a4c85a80331f4a2d048bc86ed0dde424486091730e7e0ba41368269001e0f742388dff05a6252206cc0d901761a2c08e822d045640e208ec0cf00ca283478680bb023a093c6848e8c823b0194085831d20350366032810b2036033c50688a31d1a0c72067c0651aee0cec0858093012a021c04880971db6398c83e90c11fe203b417780d9019e3ecc86481d9023a12ea06ed15f1f4903660328f0d024a35dc067853b1291033e06e80db01b2033c0328f0d02fd049694d894480cb02ec0858423044e04942ff841b10da) (q (ReplayFast.packedGroup 6 0x16342a787770d9625cc7b9929327724b923c6c23b079a1e163fa815a8eef15242c6c97b0b1a056c77e87768eff08ec098814701991dde06687639d0651942a386348b1b25ec2c680cd047625ec3a9d15302b516364bd897102b6384c4a6812d06da0c7412c8d9081a31a94068903089571634255430da5360c320f2c1e50eed09d633e8274807f109401f41e38716078a1bdc58306f5148ea12878c877b0ef4291469b825650b22ddc6550b750f2e28383ca8cd707a44fe465d8cb61f5a22fc50908bd175e2eb90b0819f4b54067464b8cb6378231ec50f2599180e85d90068c03195488d45e78b9a4f920c5d4830315170633d8c768b7f5334816445f8056117a164c575059116563128f148b273504435458f871241cc9d38e8a8a3f00dc44590ae8197204c06544f796e6300a244ce1303b10e563e293ac834b01ec0d28bd1072a0e141b944558a1215fc22a868d070e2a7c1b78e01030a060c14981fd01d511f61b981a509122f420d2c07b034a2e8c1ca84f7179e11f45d88373072a03845e2447d89c60f549d6901f0fb21f4c32f87b10fd20dcc33c865505360c3c3258f51089e026423e44f7872a06942ff851f176252c427b8bd5095e2dd41b994850cbe17e4557451f872a22ec2fb8372834b153c5ea807b034a2f3c27bcb93072a2abc18b8fcb06e6197ca4241a5872a01ec2a78bd50d2243cc3fc823b0fa613dc5d883f9034913de1be8372895f1b2c27b43958b1e056c257860106e60e545ea854903b2147c5e78595079a164a2cac4231d264dfc34f912f27fe0c7467e8b548b270e545ea86cb17262c6c0a887e9178a50ec798451f87ae147c5e2807b1dfe3b422c7cba3072a153c5ea44af86e60e545ea86d10c020e545ea831d1532094ca538601063a2a64129903c872b0dcc257858f179e2c6c348804321e62e4c30083cd047634f41ca8bc500221a9426c91308b1f0dcc2578a2516361a443fc875b178a50cc5d880cd013a08ec76782bc8a430d9413644f98d221fe43ff875b0dce13c6873890b1e6112be58d869110061e2c1b98b9300f63bec26e8389071e07ec5e293f30aee0604497860302463dc2248cba925ad122652b8bc488670f949c540e98b9a194400d83fd103a4c1c9bf9323273e03a4233440f9c0e4a1a1ccc68d1c6a0dc695f93cc86cf1c4494b43219ffe18d2186c2af2055096e257821884b325fc4b641bd87324762084c047010a4334415407b821231142a7807a834b151c0ec41098212151c03d410997020764084813b1365042656c81d880f7069408481d9183a2b1c03d8b31062626cc039828b0e961da47968b8080f7303c56381a500f6307418b89b300e60a2c3a8874f0fe61e1c5ce8a41025a472461441a597020694563823b00f608fc5988659025a0e2c0668c4500f61a2c61d86cb27f906965c0810903b2290409e807b183a06f412c81a513662b1c8d880731bf5069611d8a41034a311403d810903b204f40de8ac7047e2cc412d830d0d3624742df857518750c36563807b183a26cc0398df1008e4bb4219425b958e04240ec8c1d185214844d9425980f6196483c8b30837b04240a441a5821207647098b80821301ec2a48c45021208ec59280cc82132e042a491531889040e11d8332819f15fc4b0407b9366310c0678c4500f62e046078e250d2e2cc43fc88030ed21e2c879823b0206388409883348207434452040cf98862e046078903158d01ee60e8c4318520f545c08c0f158e090c2f387db0ea226cc039948080d30f54121937710e101963128f34800f151408185930d9a0194362838f11a24dcc003805d1c062d8c0fd82131825001e08180cf00f6153403283210cd6164c36688d10d8a414c9b9850f214207bc07584ef00d2433c5f58bc3034a04240de838d04b600a400b84f904b2001c59b41098a9a4dcc03283210b261b3436290530cd6040c85081ef09de433c07581090ae2159c067935500f627ac1b883671a724ca493841a5819e15343668103178601ec2b881a513d617041b38d38834b040c2b885930a1e1b3403288d1064219ac9b986c5214207bc2779053219e2fac32d80cf01d601a43b1824505c1040e93a806520a6164c36688d115c21b140678a0703de50441b8805d25ee0c3498e935500f615341478bc3241634e2067c07b00ca0c8433585930d9a2344362905326e615c42539061019e4fcc08186850ace42842ca884709de0d4c087cdff28ad040e03d806526e6414c06793f320c2164c93a8103104e12247d14103a4ea0194830807b064219ac2c986cd11a21b14829937315c23dd40f786af1e0501ee93a806500f6172c34585710b26462c2a683210cd61b3446886c520a64dcc458810320c24c54223907f021e209c8bd8e0315c238147ba8dff09e24f046ee90f506a2103c35b85f103ae40045508b5515c5043e56f810380ca01ec2e5935521da052203dc5710b26462c032832100f622c408781a526aa05140a480490d1a14240819270834b01ec56f410f80f615c42c9918b20a215ac0a48181108d040e03283210cd6164c36688d10d8a4dcc85081ef282213bc7dc877e80f70194190866b0b261b349b9917b1c0601ec27781030b261b3403288d11bba381493a41038b261b3403288d1064219ac8bd93731c0601ec277905315c24f047d6810700d215c48c5868d0a12) (ReplayFast.packedGroup 6 0x151c2a28549083317642e685db0caa24741fa80550092013c0a190c304e30864319827087eb00bc750814487c32aec2a482ce8243195448e85070d1a41cc967829b024206b45d490c284e30db49a2905f28a509162a38549002e0f840418545043200240af832b0d1a0b3c1b6827106b621441228011054242ac01e424583ee0024014891d0b4e09121f0c15f065600ac00b802300522474346933707c22124854854906da0b3c4c1835b06f251321f0c0291ca2196c85f435595ae28241018b0486173c1416742ff97863c4a167c15f065600a41859318854331e487042718a260cac99c8a0c848b196c17290bf015a305a0edc68b156e3a720c6c5cf1f8d043e3cc8c22817741947b981868147493c170400f801e4d1c72e88dc801f02ec00794d126fe153c1b680a3021e063419380e31d1e12841ad86b5048a4d149ac815f02c252720c6c0bb001e4dfc2a7818d0bf6195c0668c4c831b02ec00794d10a9e0db405185d10b824e4c81785390d91043e48e93bf0cb209c49c940a38176003c9bf854f073a043c32c8c0720b2028a087c36d063a304c1ac8d90814724747c3400f801e028c345822d145a028c11383290a9e0db41ae40a38176003c05182a10d161734749818d0ca24e2c1d1933b23e2151c1d2839d0a9e0db408781bb05e6076c35f86bd1c821adc89e858507c243ba150c68b0b9a28b20edc32106150636287859f245a3fe2087c0a323e2003c1d283a3073a41940c68051021e13b47f2418d801e028c2a7836d017619449c583a31d264cec8f8818d073a0e3c11d9149005e09441a98fff0832161c35f8475180202a42258445057e070c0fd82670346076c7da88c302ce056c3b589c484cf1a5c40087cd0b6201ea087c01b049e0a8498340a38a9e151c007839d0146043c61f868b0a1e167c7948f73245a515c7fc94a51bfd043e345854f0176151c007818d073a028c80a83a50432061c16782670a1e167c79492c1245a043a167c54f0d161ff432b94a5059e40e418542cf86da0e941d184ed073a40540c381bb20b20d4c19085a708ea0b3c00d805128290b3e128807d015a3bd40c9896284cf003c1ce8c3e831b151c2a7868b01464054989400f8a8e003c2a780a38b9a08ec0518373031a038c10c814910ae2f0c4d08d32831b454c62640a38b961744127836d1a11003e05d800f014500fe35386a9280d003e127831d0a9e01542a3805104761a2c1b6800f086e17c422282cf031a2a8417f90891e76422c8468ecb04ce4a2423c803f02762eda0c6c6850d2e1fe43ff87690dce06342cf87cf06661b2496481a50cbe19cc76f811d16290b3e81c835a831b0c9c31340a381761a2c80a823b0a9e0fd401685111e8610647e393f1225e1964746818d0866028c8e3933b04960d541a390cb01aa232c2a38f531bba08740968ef50ea60bfa0c6c68b202a153c1fa80bb08323f1c8978e8d0cb2247428893f11e860c9c016823b1e1a175c36286c90a8e0b4c2678ddd031a0b3c31e80a9291631343ebc6970ff21da43e7c33306e518f636286a706da18f417f86e38d2e1fe43b4862786662dfa17fc21917863c4c7a28f3b07521b8a0c6c36d05c20bfc8828b0720622bac0c68193147d175e2a785391f810fd63459015190600bc113906c8177153c3e7843f01750f961fa83e519061a2c20d86270b96175c6a847cf8be60db4007406d83d601b23c9c79324e51f2e1139490892b08bc24a82dc8f8b052498990fd20c51efe06a91ba8f7b139c9e147b987fe10140298814875f427487483ae8f5b04a4433479b80124c4a24bc49709f5162e2c58f4e8f233fac8c9472784321c9c01e478584ca2fba3bbc4e50bc21fc43e689348e9b1d443f94727940637ca320c727137918ae1eb87bc8b8704ec71e451d862201cc102828b0e9a451a0f2c17d0e0250dc28e8653192a1aec32441a783ca069c76b439589360e542a6807a872b26dc24d854f0c56170c1ca89b48b87126c2a48e93079a103411d85c312a61e144d7462b8c82126c3bb89b50c5600f427385ab08e213ec34f8dac8eef0e5432089b10eee151c4d7477789ca126c36583d9287640221cac3950c8326b4a1989b0872b00f42e1849b07aa0e543e589b1138226bca3d86408b871ddc24d87910b861b2c34489b10aee4a04953850f10fa167c4e184091c21170e3bb849b0b8626c23c8c54f09351e361c588f88eef26dc24d86cb0da223444da85870eee26bc7c985e48eef152424d45e58a9e00f224dc9b925521fac4d8849b135a26a4003807b0b1a178618b947c893726c4a1989b68413126c3e78f4e8273082409c813b13ed16363bb86cb0d1217940ab89770b1a15244b88a21263617844b981250aee0e2c47c89788eef055c4bb858d12de25ec1b689cb1b624b6c4b845e58bca25ec2a4815712ee16340ad8971144238f22f2c69302b516364b5815b02ae25dc4b9897901c2516c4b344ab8afa4c520abc58d0a9a25d42c6877712e2055c315803d09ce12ac2f2896f07a605443e391e68bcb16340ab86250b8625ca255c58d02ae1ddc315803d12ea25c4255896f0f72387c4b944ab8b1a055c34c87b712d5055e3bb858d0f22195c3c6812d12f21034749815712e612ac2f2478d8eee25c44a68979081a1e34749479192f21e443bb840d1d2608ec1e68a368f231e4432889788f23)))) (q (q (ReplayFast.packedGroup 6 0x151c341807f004a19642fa85fb04762074036854506560ca4193801f123a020c27d863506da269c528841d031a1e6405180130262167c84a80a5035a197c8b682e1061e19cc3f487eb0ed21fec0e540a39ea611ac26780a4804b15242a3802500da03ec48e85811f221514072402580da03ec012891d24ba0ca4195850700fe461c0a1802f0b023e44193853b083a18cc1b69027072901b603f832b06520c9c00f806d014503ee03f8327003e053c61f406d8afe196c85d806d0dd600bc0a283c11a91028e03f802506560ca41938683003e141c2bf865b217601b4375802f028a3f1c8418459031d01fe2a4807f06520cac0518091005e43dc2a283e30772011c1f380e586da13ec31b80b3965200f2051c329065601fc64583270d06009448e852d0a5207342d0801f187d01fe0128329064e007c48e806d00ae01640298e750d6215240e68011189900961948327003e2474012854500fe01640298e750d4a0c0c4aa944905b501fe012854500fe050c10c407f8a92151c2a2825a80db2474283865b0166083402a92fa804b151441a806d004a4f6400f85070d1a01fc05140a586520cac017841d27ea21dc09f40a386560ca434186c10d8a19b4916854080ff01fc32c8329064e007c927802527b207ac5f58c1f259501fe03691e10431009648e8545004901b62a2891d00da0094641406d8652009c0ae86a506560c9c341801f123a1a3410c806d014606dc03f80e502c207ac0f4924f06be150472b40a38d4e08640ae86a5064e007c48e85070a160f0c22f866b037201fe10e944901aa028a036c6a7065208643528327003e2474283868d25f6276c75381a70786117a012cea10435007e28381770d060c9c194832b003e009403680a5012e322c0178545078211842a3854901f607ec03f910703f2150c2c3836d04ce043a0fcc3490a21072e19b8baa81f705dc341865501f6141c052802506520cac04b802f078211940c7801f028a24742c081c9058a192405492ad02ee1a0c32a80fb0a0e029401283290656025c01783c108ca063c00f8145123a16040e482c50c92478435c854281f7141c01281770656007c19480a5012e00bc1e081450a9219542c08465031e11842a2868300da072c324829506da24740fc80fb05c907e648e82c1039219aca2441cb812e195448e86432406430c83480fb9d4e02a40fc40a5803e14b4012817706520cac32a86830c9a02540178fc7083a3d5c2a2801f00da247428385490a6e14ec27d80fb0c5a00f4052808106da2c9a07dc6830caa0c842fa40a586561a34394406d8caa01b43268095005e40cc1f38d4880db025c3d14025803e195402b8055009e151401285470afe314c256845720b900962a48177064e007c02a8143039615cc2a392372005007e0bb832b06520c9c34186550a0e009400d820d0316007c03685a10026399c71785372186074499789050d9101b600f865502ee1a0c2838025041a440c32384d3064e006c2a380fb0c9e108200fc177004a1a0c40e8507041a151400f80590096151c01e84fb0f32488412a401f8caa05dc34180250036141c106843307c20a542a48327031600542a2801104e202940ee80530a8e325c250864709fa1e641a4854300da0a8400f44a1a11e503c87843e1a5fa1922138c0250caa247417282710a52151c976805a84e300940bb83270316151410c80250a0e14bc0268545041a05dc193818b002215242198547192e1a0c40e801b0caa247415084a10c8e0f8413844a1a11e503ca2b83491fa910ce0bb8327004a062c2b993091195062e00a8655123a478405790991cce3bbc2dd8e7a804b15140bb832b06521a0c32a891d0a0e0094477802f0316322c1dc864d052a10cc2c091e11dde323c0c7845f9fae19dc6fb418f86560c9c9f08677031d10ce0bb83290656247432a802511de00bc193845f0a1615240e54271a8ba09c21f0d0b91cd509c63168df28103011ca67808083970044620418b82ee0ca4195891d0caa0094477802f0a8e142c9bd85450a0e1a34009852f230e1a9c2a489c90316020c468827083170c9c48e89c906560ca4477802f0d0614dc7e3894701061b0c8e88270804b05dc34180250a8e062a012d29b0049062e0bb868306520cac0c581cb064e1954283802f0cba117c1f0852f0d4e152421984a10be914463cc803c894318d42df8663242d10ce194825687c305dc194832b07c1072e32a891d0a0e16048c381cb19160b1432643e1a1ee095a0cac6f32189062e0bb832b06520c9c34185070d1a024c017819503e2058433b85410a8e0ee40099187031506560bb83290656024c0178327030e160483d825682ef24cc21985490a8e0f842a2873b0b9a2aec0bb857f0b0215cc2948219031648e4028804b06da18cc0ca8f4d216a398c80b816b101200f41ea895882ef10cc2a383e10a8a1cec2ed8abb0caa141c29780590bce50cc0bb818b10923a6a0bbc5070a5e151448e80b519ae4bbc6c181772326512432584a88867152455d8655123a141c34688ef08660b3c47f44338a92151c1f085450e762aec32a891d0a0e08342198013230e096c7918011192e0a8432a85d9094248f427d801e894317341384433923a195447785490a8e15142e6868d0a52014c02688f927ee16ec861864504e224747778c8f21310f8639d8abb07c2) (ReplayFast.packedGroup 6 0x440423383f71c3904862a285070dd614bc27d86a70a223eac21041138d1a007c07d80d106e22474283804f027e1baa011c01f01a203ec34685490caa15142a3891d0a0e044c09091f7027e0dac29486b7021e1cec19880230a9203ec32a85450a8e1cec83491510252515c2d485a70d72442499a86491c3a0afca11413fa22e176c300412180921a3400f80fb01a20dc42a486550a8a151c48e866323e6402c2e99185057e00bc3d68fed01030dac10c80811dea0e52089c049003e034407d868d06e2152432a85450a8e2474087873b0226198c8f9900b230a0afc160802f01021eb40958fed06d6086477a86eb032600444b24113803e151c2a280fb0a9203443468371021e012432a891d0a0e47dc1b591590dd614bc27d83e10d4e0afc7d5808108421442087c5cd27a201361b58219202e0a841c98808809303442a480fb0a8a151c00f85070d1a006400b83310d0e2aec0248419041901262a3854901f6007c0688019002e0cc455d868d0a0e1a1c01e91f727a2151427d80491882004402c810e8093141c025804d009207745de852e821f0dac59340d181f60a6c1c286550a8a151c00f891d0a0e1a34068857f205250cc1be8701222e398464a923d1dda323435e81132305034607d829b0caa247408791e101a24b3c1c086831ed1034607d810f1dfe01fc2a3854509f615241c280210c5a007c1b5891d0b023a54155817901a21a0c34d8493275618141dd910301523b62068c10f02fa03ec48e85450b023a5432a91e10a0e1a349e688ff024202bc73080d0821f03ec14d83850a9219542a28547003e141c346853f06d6043c27d813f029e1a1c9e6911f1bfa4f4491e8189007a39449fc414f8d1a141c88b80fb0d060cbc891948f2756382c29786a7032d04fe48e801f01f6151c1c2810f02260a6c32a92cf20de0e0488183752305044e14d8cf9259e0e0419783a102c5043e89a92c681f7152405cc01f00ba007c283868d0172338c9ca8eff124e276c88b82c88173151400f836b04320a846ac40a1a3720b9203fc02d009f19542ed804e80db195412b822d009f0a641f04025805e31548ee401f8a8e1a34283801f004a0294027806d0dae49ba036c04f014a1524012801f0a0e1a3439d806d014200c42a2805900aa399c0258051041a461c4f7836d0432228c29c8cf9032618dc03f90b48143141c34680a52446013a036c507004a1a3497c804f014a01b42bf8c5d0a0e007c052804f004a1a3439d860b00da15fc2bc80b9049605da03fce631db6431c8608bdf014101b6346804f0a0e445c05280579cc2095a027c54701f6015c0528549004a013c2a285070d1a01b4358865b25f214bc24b8403009a0db47a690c51cc6271c0b38fb30a7602ca036c0fb0a92013c2a2850700da461c375825b00220a841b6901680db14a448e88ef00ae009405285070d1a01b4172805325f205cc2018831048901b648e88ef0d1a043c35b8057058208e40528b9900a6041402380fb004a013c2a285490a0e1a3439d92f902e6100c0af8499016a01fc089806d0bda14dc8eb862080db009439d861700d9044e2d3841e80ff184c30a807e821f141c027891d11de03ec02b80250a92007c34690c305f21cec97c86b7267e043c54f839d14522b746ad815f02c24ee40fe8668821f0be499f8bc1021e01b499c836d24520c8c08980b280db188429d806c821f184c30a810f27e219a454f92811dde0622087c15f1092241c1b04057814a15243198057007901fe1b6905f0e4d015e03f804f0a16007c05280250e7617741198549021e14ec02b410f80fe196c02786eb0a162474283820d010200940528549003e1a3439d85dd2682430c24c836d165101fe2a284fb007a013c0528025003e2474283868d0e76474c8c3852f021e1ac4934807e821f009439d804f014a007c48e85070d1a461c29782550d62020400d807e809f04fc027865b014a141c012868d25f2151427d8e73021e15249d98637298904fe087804f0cb602942a4862d0a8a13ec9d9852d2989043e012804f0e761a941e240b9a4d2455c99c85dc80af0db4451404f809e24740528549004a007c283868d0e76015c05c91570bba185c29586b70d7a4c6205cc04f004a1cec451891d0d1a14ac34e86b680af009439d804f123a1a3429586b700ae01b634e88a280af2474012873b0baa00b4923404f923a23bc05280250a0e1a340af804f00ae45a4201802f2682295499b404f827e057c00f891d0a0e1a34027806d0afe4c24087814480db01b405c404f827e03ec2a2816102be24744778549029e40cc0a2804f05ca470c0c6857f00220a8480b418d8a8a15240c6801109f606520c6c91d009e0b940b0815f11de009400f9175278e07f40de414f804a1cec0af80a5003e141c346834f233211a4a4d857308824d0429d93cf1c1a188422a8904827f03ec2a281430a7614e409f814f123a3524040817789f653120a7c025003e1a340a780b513dd053e0af80a5003e2474283868d21860b944e88e7911120a5c706413f828616040b0815f014a009400f85070d1a43b41ed93250ace074470693c92682430a087c57f22e903ee05285490c6d02960ae80a481cb154400740a58a8e247434680250a0e3c1439d85d10b9e19642a48c75134e3292051c6cb0d6d01fe2ee926f00db006449d40258a92)) (q (ReplayFast.packedGroup 6 0x214c42c80c9109e08fc9e240c98002217406088530622213a060c0c10a92039c45c810101821b2c073891b1246032447641018a9a0302073c0e7018200040038859115e069495782030e621e2445f887c81cf0304045808902021b2c07388cd070e041447592b5027a2062073c10101ce030495782030e661cc43e88789075a0e3ca3b8de481cf04040458089025e1dbc39880e7034104be073833482030304000885b0d960e1c0808105893a465a080c00110ba001c43480c10d96218c407881a81cf001c0d281371079031646a830d1225030649588fb000221cc044808d0182229c67880c50ec103064a5892b011e0224060872f0f5e239c070800712324ac449e40c1925623ec00080c110e5031639880c1a55e001c49e40018002231400080c1114e00044a5800111ce26ac49540c1800223ec044808d031e06543b640018a9a000406080c50d96248c45c849d24da246c064c80f1071031e09d81d8818b00041c4818a8183000434488ed093a1b2c38240a3811a1d6c678407f847e21fa000c07f0d12021c045808d0d96028c77080e7000237947608757079203147f480c1090e0b446f78fd126663a1c045808d0c72130c26f8fe71fba16b44788315113d03061d280c0818b190c9b540c1810e03ac19d808b011a3a1c7ef8beb020204141a6834b0fc50006097870d01ce01fc05181651d0e3b843658689010e022c046887d20ea152424e81711fa200040608911257e4452060d48b06e202ac2334001811a022c7438ee110fa4f5c7f0870d0d121cd470c80010c7e137c80a8fdd1eda09640b58f00800302340458fdf1d0e030406480c5018e24449749121222a0d247f184d71bba3bac000412f81ce01fc05181651d0e3b84344808703ee04bc2cf8ee31212445405590d7257d04be051807f01ce1afc0b28e871dc21b2c34480870b3e1274324935d0bb6160c8ff80b1214a06fc29c812e82cb3b84365868901160224383936b0c8a190c38681f7227a305c1e380ab1d4a3abc29e86230e363aaa073c0a30d9601fc34480e726d6190c760870d280244f2073c1650112023468e40a38d9601fc34480a301ce023c0458fef0116023c34f8ffa82cb1b2c34480e7836606d40cb40a38d961a240478089011a3b1c756936b01463794386820b21f21c3c73840a38112023c0468ec71d5a44e40f78029017501fe0dc88db0cea06e40d3868900fe3b847718f330536028c1bb8e8681474fdc010866127723fda03fc1a7011201fc68b81b9011e02347638ead06f23ab41c58689011e02243658de5093a1adc0d58eb51072023c04481650a723a7a03fc07f034e3ab40d8838b0d121274051407f8372069c03f80e7099a06b49fb802108c20154036407f88d64fdc03f8021253106e61c5818b8d121b2c0c541a787161a24365818b11b61b2c0d380a9015e02d41c58689010e022c04781b703723b8c6a941b9815202bc1c58bd30e0a0f6c16585a307020e7c07541b7a59e0a6c197838107420fba0d3c6cb034d06b644e846c834f06d41c58689032f127435b41958ebe33c20c7cce511190636307902e831712749fe417782ee04840a780ef03162d1459c8b4d0d2220043e689811d3224d20c5c0230313053c01e818907ae010a0c4c0ef02ee1a543fc8bad106e2b920bbcdf5029e00f20b9c46f052a02a42d288f482c30e2c2bb846f25be06620a7c0ef0726151c0a781a503b2010c1ec87c102e632a20a7c14f02c2151c0bb89cb00ba03bc1c990f30d2208ec3ff86e7071623bc3d98edf061e197c17280c305ba461405780a918620a543fb417780ba03bc0a78161072605dc34890f30ffe08ec3738b7b1dfe0a6c061830f0ce6197c7bd935c82ef03bc1c987c115ce05ce77f8ac082c303bc090816115222c520b0c1210726272c2a38b2d1dfe2d3a0a7c12100ba19541c98fcd01de2d2c02183d90a8e2d3a09fc3cf0caa0362095c6711f5216ba090c5df02270aac087c68f01b103ee2ef80d881a326e409d8c38809f298c62f8203196901268268e5a8047151c00f891d0d1a151407d865501a20dc401185810092013c093810f171a062c05a82c10bce47cc96383e0821f013c48e80230a8a160407d86551d2a1a3400f80d106e2141c0a18141035a0fd45d482992185013e48e80230a8a160407d8e950d1a007c06883710a0e116c84a810f02820fd45d4883f009d043e2c085450225012648e80230a8a160407d8e950d1a007c06883710a0e0124087845b212a01fc017814102273c9c6fb8fd71d863fcc1cc86c8821f03ec32a80230d1a007c06883710a8a24742838113021e461a089c143028206b405083f4821f012448e80230a8a160407d8e950d1a007c06883710a8e062c2f38fb10e7604ac19890ef0532480a024c0230d1a141c418812d124e488a011c68d003e03ec06883710a9219542a3891d0092008c969810f0cc62aec9479185005e04ac09190950226440c37580fb021e2aec024801f0a8e152434680d106e2247401192d30ba6198c8c2802f0f5a04ac84a81130caa4a3c09191030a6e3fcc3dd854504320dac24782e5032608ec8f68ef502b6454c4b241138caa47cc33191db256e18da087c0d123ee247407d802325a6012400f868d06e2152432a85450a8e0dac087873b22b2044c01781290106048429491510d6e515c2d386b90c8e) (q (ReplayFast.packedGroup 6 0x65c0d3812d033e296470980231911069e06e86910ffe1b9c03d8c0d158a1784613419f8d221fe43b4819f02060cfa0cfc00f00b903760cb86cd01ba306c2558551034d053e7de805c81bb1a2c366865911c23bf406e400b81f6068401e854b0015035e06a80d70eb1002e0cb800b19aa30f40a78cab19ba1ecc5689152829f30f466e8efd06f9002e01e8197029e002c4998c0d21e60d04349823b0262151c61889cb1c26309c7108a3e801730fc0a7800b0f82010c0118ae707b22bba005c38706de0a4c14b8a9f064e0e74759865b033e1a4c02183cd0f8204c40d5857f0016142c86941ad9c2629c20d5caef1c2628020d3c48b147d06862f28c9701f6065c0d0854716023ddc66f85cd0caa33040d38c41070e0a6c010929f06de29dc12f8365027a34ea0d3c92d0bee31020d0c5e519c5067e65c817d147503ee0cb85e501f631cc0cf81a719c62d7c720828d0341069e5af8c730cbe069c3b48ce51601069e3f48f3083433c742b090e6833f179406c40fb81f6065c2f2803d01b2454c11d823f067e2bfa0cdc28d08ed03ee0cb8b4701f62d6c5ae8efd067d03ee2f280fa832f17945d08195979a2ab40ca8baf032e152c0d2419797220c5c3d94195979a065434b8b91155a065c102815a832f200c3c59417172106565e68aad17221a44401878b09aa11f43668bcd155a065451184f30d222e442a883f11fb106565c883170d22200c3c58b9d02b5063e7aa8f171679062e2738f9c82ff033477c8a1503ad05b610284e7063e059609d8f2a828f3b1492082b1206904ce0f38c98825f3df498941058a76408a077d1cb02da18d2073ca351412446450b40d1a2a62e0a064ca8f1569031641680cc811f08140ec408d95de32f4121808d21e63302046c54f197a3224630817f00e62752045c4c728c502264f389f5000e126c04589f10b9a0234047832706d63bfc044408f811627c43458f28811b126c04589f10ca21734345884b0ae6142448082f10ae641ec2b690328117056c2ef808b13a602344ee83d91c7a04c45e180d10aee27d48598389030226ac1b5898b1e162d9c81f408d811a3bfc1ca408d8ae6022c4e9800713da0a842a3803d25020f542278f80811750cc4fa40898292086415082fe810f1fa42f0407f976e28ac04e8b20800300043fc80c88003032406280010eb601fc044808d19e2223a000c0e70ed20ccc04380010476033446f824310f5021e3b48103011e039c062800101161d6c044808d019a00440778389020a021c00981810ada050c0a08c5521be00ba047c0e7018a00043d5875b011e022404683cd02660334097870309022252099c7690205039e3b4810301cd040632984570ef6191a077c9250e06226a073c0c50002022c3b4868f066a04c40a380d8818b008c04540c1820640aa051c30d1bf9022e08280e70146022c48688d701c2246c045c0e70146200c3c587690e560414000808b01120304062823b020204cc49288b911b64ad419c829b070e03bc43281311cd24e7488292ee826708ec08280e11c2e22aa080c08b0e560414044890f11664ad446a89ab10bd03160828001018a004448789ab11a903160628925020a000403f88db026603ba062c10508ba03844558101016a20c41c5900d0b764952060c0a3020a021c34585cd018a04b441080c0818b177c08280c5121d03062fb840f11b5028e0c580c10476063c0518164831f1d6c03f8089011a225c15a83111109062e3ad807f011204bc0c58897273222120c5c12f0eb601fc044808d02ca1c0c9cc887882cb2254447808b11361cac0828089256a224433e885281831cac000808b0112033406080a38112028c03f412f8eb601fc044808d0315039e3ad800100fe02240468471025e059407380cd031733c445040e78ed21d6c11d80e70666223a0b2c471031608ec0b2418b820a00040668011124a26ac46f416588e21da41998105010e22f445c82af115504be3d58001025e062c0b2818883171eac0978105000222dc71288d71266225a0b2c00712350416082818b122e000402e8121114a272c0b2418b8002017408283731c4a22940c5886f1c2605920c5c001020a01fc879823b06823f0c3494165803e247a082c8e312821a2c06487f90f561d6c395807f0112023467888a50dd20e1c08291fb12724abc959886f025a245a097c08f01124b82080c72b0116022408041058f56023c0448929000e15d449c92b1122d040695a885a81cf022404682ba8183223c44b92b51122214c13a889a80ff22bc06088930112023406487f90eb601fc15d40c18182233449988f681931a5c00040c1915e000402e808b0112023406088930b1223cc2e692a90e5a1d7415d88cd047603340eb88eb256a21741ef88ec8183000402e8087018223cc06488cd20d60c3447640c980422332060c00100ba0e4c46689ab11d9000600080c9105e030409b88ae81830004045808903421cbc3af80c910fe03044498089011a0c4c15c40c98182032444780c9000203040458089104607fc09b819b0e621e24a0b88748193000406480e703fe207a073c31500021b5404580890e56067a064c00101160224064819f0e621e248a340c9819208fc00081ff02b5032618880010112023415a80e703fe03240ad40e78ebe1e1c8a340c9862a022404693c4800303040008089011a) (ReplayFast.packedGroup 6 0x654021417180c6035c0a7859d052e3d741c583ed02fa0c9c65c8e5d073a1a5c40087cd0ffe1b9c3fc8a3b007a05c40fbd3a502a607620b8c0d7029e42cc66e415389ce04aa0a7cc47029e1a5c3ff86e70411053e6238043186e0f6461640d780c6038c06b8b350242311a06bc06301c62e1c59a81f700f5026e34b87f90ed204b4066823b0f9d018e2a5809b00c600f204dc14f02e21b342be805d0f1a026c98a868f06d61dc2031c14f02e2108c2be86cd262a001c7de80630716326c1ff8ff5016a054a031c423029e15f43668171262a1a3c1c58275000e45ec06b8fad0c5a018c2cb893f1bb6490c12a8851008e436c0a942758afa4e02031c93322f6001c06b806282e3053c003817100161a443fc827505f20c7c19193a516b50c8e00386910d9a389469e8c6e85f31b3400382f884eb001c0b882750d210c7e003805d05fe1a4459787f90ed2001c3668d3d0da50bfe3458651088505c67de800716fe043c0cf814f0cae1a2c8bd86cd2496165c88e83a305fe239427788b52762133c0b8937c85ff165c366929b1f56155a17ccfd9172106561ec8cac829f053c347819505f23ef41c6932b01b10be60a786cd000e1a443fc876905f20bfc69e8b191c26284217fc59917210be6003814f04eb1b3412f8d3d169d0656008823b029e001c0ca827500ba0b441c98bc684eb001c008823b1f7a1b8a0cacefd0021053e0a78655032a45ec3668fab2496165c48e83a305f215ec392932b0a96018c27780ad0b9244348888739077609d217cc195029e24cc003801105e308ec371414f800e053c61f4195832a0e4c0038bc70d1e0844349419580ba026c9ef823b22a6017404d868f06ca001c3478db1032a18d216dcefd27bd0b465c884f916310b2e2be878c8593002c5af8c7314ee139c18a94348583321c01e42a3854606920a3cec5028e3ae476542bf856218d215dc5cb27d6486c2fa42b9a3660f820e4c1c927760732158c423001509d672487b884e34dd4521425b8b9a20b412bc23b09e1051612b8aa481970d540d184f704ca2fa41018a348027069458f837317922e1434887f90ffe1ed43738013177e146c1e6937f047613e45cb4013963e004c5d38e2b172d004e2e681d71cce0fcc8318013028a173458f88c115664f7ca0e8f3f1e82418c32f84d901962eca120cce525e2451a104d0f309d6010a100cc0b00d20ae412d820918ca2cec1008c67159a3d641208b8f042e50bc314874b04ea313a12dc20918ca2cec6358e25171d082659d8209181631ac034811d1f7a07dc0ec42098402319c3688c68840301a4100865f0412096c635420984022e3c32f820918ca31a477e80cd162e3182119c5cd04650806100827118d508062ff8069159a08045c780691e9e08fc2c587e9109a1d6c23b828d0b3a302a138cfcb056209c403442b9926631a2104cb8f00d208246358e25167609c663489331815082603482090cbe096e386839d1815082603485ff159a0824100cc0b095e2cea034c20118ca097c6358be300d2096c633420184e2313c1008c5709c6097c635806918ce2f8c5668f0704ca09b434f86cf09f641c2100c06918ce080459d8be3159a44645c74201825a097c63582010a9a076212fcb8f04e201a4633868f04bd0ad61c4859085633d6459d406980d231ac34887f90ed201745c78c0b070a2cec6728acc80d301a456642759f4e26f2034c271189e09d40ec806518ca1a243658201171e302c8ad806918ad09d61388c4f00ca31945c78acd04ea2cec59f806918d20a344ab8c5684eb026c634427184e2153c635427184e2017419f823b22a62e3a138cc65171e3ddc5664267a6fe1c5c8f880cd07f6322a12dcb8f04b62b3212fcacd1eee31942ff8c6b0c6a1a443fc8769066608ec2068c6884b720dc3ba87df228a3d6c7c642018b5626f40ec8a4b171e509c1008149043234ca12bd29516e1092e23991b2848b502c0664239873a4992119c3870d160a6ca4993ab0bee0a3c799422d8d0a1b9210ed3ff219a17ea106c6630ca2172c193839d25423c12105c24f104203320fec3e5271506d63be81b483f330d42cd8b7c83375074954865f0eba066a0fbc1f703f23bf419f803c83f3139c47e86971e7e0c543ff88010dce1f3455e839d025507de0fb84e711fa3cfc18a8ad483ef16ac007803c823b0aac06c811d03f2069434b87f90ffe1d6c373867909ce0dcc0fb803d051a0cfc11d82b683f31b340fc8d3d0d2107e60038b9083ef0dcc9de8fca83e307c461c8eff198107c60f881d918d629b41018cd303ee07c463583ad0f0e1b9c0ec8315198250cca3e8ca683ef31ac0f881d914da080c155838f09ba1e0c660872b0eb650cc95c8ca727061aa47378fd319e107c60038cc083d71a2c5d24001800245ba0f3c001231d077600092f483a3000464e41cb800245c20dfc0011de506f600091e8837300043d341b580021c2a0d9c001100d066e0cd8e40836342d469290bc835b10b424a41ab862e1fa48e441a79ca61a9488941a1834208040ff8c6c834326fc10189de811b07bc0f88de4803b15242ef801d011a2ee200ec00b07ae00720cbc9e1101e32f207dc37319b231c465f880f13c903760d68cbc8017065c07d81a1001603740cfcefd0199037606e83870cb204b401e87fd134e17dc02e839d06de4d1423440dd81ba))))) (q (q (q (ReplayFast.packedGroup 6 0x912040c0510136198c38b94bf015a4adc26580810d16506405791390a6e3fca057c2350fc102b60408051013602a401f866300ce52fc32885cb0d161a5c3fc87b5015a067c06b80af04520482057c6970ff21da40818266815b198c11c8d5b0d520d9c1f6408180a2026c33185cb0e2e402c34594850416461404090a904ce119417840818136198c8c280510b96082ca4280a9007e019c34780630ca207ac805868b06e224746ec802f0252454c11d80808153198c29340678d1e014404d8063034a00fc2e5865103d6198ca5f80a9256e102c056869710021f340338b8b09ce1de43d285b50b0e0f340fd831b26fe0d948da819280cf080c03340ad80c6026c0d2803f1436287434a84e70ffe2864373838521d6282a054c1a50cc61a5c40088030f9a1e2c01e84e70b6a16bc2c38ff31ab60e3c5bb8203233a27da04dc37300c6014402e800f007a018c34b88010f9a00fc05686970ff229ac0b2896280a300fc028803d01361a5c40087cd01520dcc5408063015b12247098deb040102a604d805d00a200f405686970ff201449d2803c8137014401e809b0d2e1fe43da80a91c9602b6031820103b21a5c40087cd0ffe1b9c3fc803f09ce07dc2da839d040628f2054c69710021f340318051007a00fc05680a9034a289c6f440ad80c600fc0ec82011bd629a2054c09b007e014401e8ad9027a02a45098933148502a601f8a4f00c632cc53c409b813600fc1c991530476004452b80dc813700fc1c98063034a289c5ca8067842605d428240518d1e019c09f803f00a20044129803f00a2004411d8067126601b687980d080cf00fc028801104761f5a028c03f00a21a5c3fc876900da019c087406d970e1f0c19a4067807e014402e839d064e397454f949b052602a403380ad00da380c353809b03063372056c03f00a20174054839d064e526c1498e5d0cb6356c361839b0d4e13b425480ad08e902a61ce832729360a5c1498a9f1cba108c0548d5b0ac6002a054c3870cb6133c05484ed0cd202b46f68bdd030a437401740a9a0ae060c23f406780a201741ce832729360a4c3478a9f070e397401f806700da380c353809b03060db467d409b8cb613b4971866880db0e74193949b05262a7c72e865b07361c442768669015a12a416386ad26d211a2033c05d073a0c9ca4d82931cba196c34b87f90fa6356c361839b0d4e13b425140518846295c00540438ada3154766403f8086018c02880250712017434780d9063a1a2c94d806718f60a74036867d22b600fc0be81790136079414f83792366324204dc5830ca20dec1fd8ef90162204c96f84570c06257a01fc05d0cfa1a3c06c80670712026c01f8ef881371a3c06c805d18f64a6c2e6868b242a0e44062918110d501b6021805d00a2009434780d925360e24066912f20c601b42bb81812252501c017406d80860144012868f01b201740338c7b0b7e0afa033c6512536173434583891d26103423981ed2076418c8d98c0107060a3c33281e527a900961c4805d03221a3c1558655004226ac14d838500ce3d4417193430c5e0d948d489a70dae002483e8edb1aee0bbc112917d1cc6012c03681e50049019e1c48091015202bc0db817d02f20fba028c09b0716010c02e865500ce04042bb82a700c6062402886910ff21da407f8135029e199c0b0823b05c602a473d4161831203420a7c655094e1b243248c010d02078c825930e826b195425385770c860a5414c86c9210e0e9c0f781e9281903fe02e86550aee0a9c2b58fc902f61a04a08864729162e0c8a980ff066904062cf806681ff08ec0988eee8137043c028c0670d1e010c02e85cd0ca2026c028845d14ae4e7c390405180ce010c02e85cd0ca2026c066939f08c61a2c0288e55222d014683187dd04a20cc402886870abe159401f8f60813701742e6812d04160334126859f0331019e04d8067025a0bc4066409b80c6010c0c48c3c80cf1a3c06c806700c601ea033c6970ffe1b9c021806704be002c7158b4e80cf010c02e86510b9a019c16b85fa80cf017411d915305a1010e04d868f008624cc06c809b0b3a018c7ae8327073a1a3c03380cd041a4cec83640678ca21734345859d053e0e241f6817d064e32e472e858322ba385408080eb01563934842404381361a5c3fc87b50086194c033812d0b9a035c07f812194f617ea07fc0430136019c09685cd0ca608ec9cf845d0dc5035e100806303b21a5c3ff86e70ff21d6c5968e2b04b63062033c0430d2e1ffc373806703f2082461a40678136010c03186530d1e01ec03380d88087010c11d80d722a62dea06bc14f00c6010c11d807b0136272c068869710021f343ff86e709ca12cc96e8edf28fa04ac2c381fb0cbe0c3c1d183a51c821b0499182c304520b1435381610391010e0a780630136033403d81210716195447780ff01ae0c3c3d9804321e630aa07fcc27139630f2021c69710061e2c40087cd0ffe1b9c3d98c0916f6234c615867301fe0b641d88693047a091c02183d10cf212d417b81d5026a072a090c07b0d2e1ffc3738121185605c4a3e41218d2e1fe43e9812107f22caa0b8cb33062a30420a7c06301361a5c3ff86e70ff21da40ec8c3111b22df4612833328fa08ec18780cd03f2035e1c5920302e64de204dc14f0136035a0a7c0d7029e42cc0b88cdd197e) (ReplayFast.packedGroup 6 0x1a8c344868d0d5602a403b805f0c6e367c6b88d5f050e03dc01b8071042a36ec10f8adb01161f9404b913b00ea05a43638daf236e353204bc5ff098a000c6cf86ed0dde45cc37d92310e7a360469683070c32041c27f8dd301d6371c17681cf2545022e2628d5f0006367c29b8421081214ec6e8802d1b8e35347c59055097205a40ee8d8080e3000c6cf82870d161a341ff849900e211c44648d2c80ef1a2c34486371a2500360068d13088a496a006c00d0bfe000c33d8077023a108c21a843b088a187c6e08e431b76367c18483b3050e03dc87186ed0dea1e543b38413076e12f46e38dd1012e2ed40458d5e81531a2434685c50ab101de002868b0d124d446b8400d8d461b1433d86a30d56003404a809701b6193481b400d898e0014001800d008a49ac6dd8d131b3e35c407b828700ee044488585bd0a02108c23880790dde1bec39e8d2d0986371c21a82a51b8101de9358d13000a35c46da800d008a357c29b80768117000c6cf8db507520bac33f86af05be1bfc0548d8d055634b41808707020e022c1bf407783aa000c6cf82eb050e03dc6e0821500f206fc37a84bf096e1d9c6e98dc705be0b4c6c640458206342c0228cfe801b1a2c3448431001a10f4316400d800a000c6898d9f1ae236d46e080f7050e00dc006910b176a16f4211923b00f211c424c86ef1a5a1bec39e400d9a2600dc0018d9f050e0bac356868b0d5e1a8c34686ab1abe075400684b71b8e48641dd84831a5a4fbc3b286c6801b344c0018d9f01ee01c40e84005824203cc21a80f30846047c00186ad0d5e1a8c3558101026a367c6dd8dc100720ecc00686c7000a353408b8d8100ee1bbc8cd411780061a2c35786ab044e0d3c117809fa17e094a03bc0031b3e03dc6e086ad0d161abc344868d1b020a141668dd300ee363490787450676045c0e281271ee2084203bc6890d1a04cc0288d5f02d60222006c0031b3e03dc345868d234a04bc0a48d8126260aac0c8919b022e1bbc3a286fb1b1a027c1628d2c800b000c6cf80f702ce01dc3768713000a0cec0ac40059b8204fc002842d1b0100160b380031b3e03dc03b86ed001a37443898119050a001493b8dd30d7e36d209fc67b1c8651b430f4135888a03ca080c0f3088a344a079c03d24b61b8408f925b00061a2c35786a30d5613146898d9f01ee094c36b84210bfe14dc29d8dd11a9a078408086191b020a1409a84b91b8e13fc17080a1267a03cc48386c4826b0ba48c481b2820307840018d9f01ee017c356867b0d5e1a8c3558dd30c3a0bb42608101037a1b1c38c8167041d048602c80030d161abc34686ab04a61b5c94884070932028208fc68b0d124d446d74103807200dc6b4410180aa1c22038c6ad0d5e1a8c3558d131abe05ac0b486c7023e3532001c0030d120d94679403b80a22c22001c67f0d12000c17e82fb20d9000e88281030d161a2406c925523de092415581010bfe1a24346842308360db49888d231aae36ac6d384b100e2000c20a8da51a8e1e5c0af86fb1fea00ec98f411d8d12040634586370201040e34586890c5e040a085c68b0d123a42081c68902030db46d740ff8d1a014207acdcb1a2600f4942920d085636ea000c0f502d60002078d41b25dd037677281a481af454c3bf869281a3151402840b180460142057c3890b0607340e393f3013205f467882bd051a08ec8d38b68815b04dc04440a981e20acc18c409ba94e085a040c06f00a21534667406f81020d8c0408051199e44b404d806f0c5200f2037c9d903b22bcc037820081372fdc5798051199e09a4665408180a2333c3658081199a08e461a408184022bcc0408317199a026c378810a813724cc61a408195e6332c0288ccf09ea2fda036d19d0f024512031d3750f921ef2028c06300ba0144347806d073a0c9c836934506de2b4c35483091c4501b601f8a4500c700fc0318013010201b40ec820115e63a04534406d80260204036868f007e014404d83651c2628c453f8a4f140a0994823826d1486284c13e827b0462205a04dc08100da004c01f809b1c26290a040c081002600fc1c9809b0d2e1fe43b4806d10e22b0a04dc68f12660362040c06d1c2600fc1c986970ff21f4c036868f00260364499849f13f101b6031803f002601b45588a2726ca2e52036c68f0026036401f8393126601b4a198b7e80db004411d806c8027004c02882da8027004c34b88030f1600fc031868f034a0474040893316ee00fc009869710061e2c03181a50d1e04740408933154600fc009869710061e2c03181a50d1e047404089330b9a082c3ff86e725361a2c2f094170406287c2078a2281032a2458894511415004e347805100260d949ef943f1aee08ec8a984528027020414f8e410cca4a6c1968233005a018c2e6868b00a23ca434785cd075e0d949ef8d770476004a040c5cd0ca24a6c34580812456026c239859281371a3c02886350102014413f868f00c61734062823b06ca35dc00985cd018a3904328929b0d16014401f80630d1e41ac11982af070e161435b86bb0d720e0467c832081030a6c028827f0d1e018c2e68081018a08ec1b28d770027454c009814509f22c3c1328a888103014414d80678ca2173434793df0c6a092a028c0510d16172c04d866320161944a5f87170152019c05692b70782020414f886b1dfa)) (q (ReplayFast.packedGroup 6 0x1165c8876918e2273c6728b3c8083014400f839d00161a5c40087cd00822cf45ac8deb14210106005869710021f343ff86e70082054c636404180161a5c401878b0ffe1b9c19d90eb1e6213746c58e2b096a13a417b81d5072e24840da403ba53647c42e685070afe24045244039826e04ec5324037848618aa01ac33b07260d0c19d868f006a17fc02885450a8e18b40264035806a0cec02e9153047600441c986910ff21da4347803704e20e5201bc37d01b100d619d83930d22200c3c5805d006a2f5c1d583b1071e1824513403586760e4c0288ab10622008c58e4005821a16dc92f4003800a1aac35780030d16094c0259291045201f2001c11d01fe001400186af0d56112c39a82e5021500c60ec8811034900360869454800b003400280030d161a2401c85ff006e010401d8d051b0e35d493d874122e61bb401884230c6e367a018c0030d161a3487180791aca00c401a8009029634d201dc689008200dc01c85ff001a0014001868b0d5e1aac01d8253001242fc00c8221008a49ec02c8d7f243e45cc376805f084618dc6e54059800649ec03586890d56000c357868b04a642fc1108019001217fc02f86ed22e6487c02c406b8d161a2421186371e21017e3468079006a052c98f4045806e1aac00186af0d1600ec12990bf04420b843448041007217fc00680051a223404337921f1a2634543a486370c1a1e7c211806a808300dc01c800d000a000c34586af0d121aac020825305c2011402f8d111a02341c6818d130c6e108c2ff868906d20cec13787490f3e19bc68a860d00d5017e344828500b30db46bb4045806e000c345800d007200143448d9b1b0e35d46c78d9f0c6e011421f8d94808b17fc00186890836365c902879d22c60da419d826e806f0014001868b0d1200dc1298229236a0aac948803100b201146cd8d051a3e365493984790856367c37e803d086e365a022c045006e08a4948805900621a2c12982ab236a0034002868900be0a146bf8d1b1af2360493984790c6e1bf421b8d7a80bf001401b91b504524a4402c80310d16094c15580390d1201d2022c037236a0014114929100b20154018868b04a60aac01c800d0d12011402f80759a2233d4685866f24e611e46898d150dfa1834686405f8d561ab4256868b0d121a3402f8d291b7234fc10f842301da01c602880c880bf17fc337805f1b7635e46de83250c1a36da02fc5ff23fa1bb437787950df648149398d2d1a62183469340458006366c6828d1f1b2a20148fe4037800600ec6cf8003007635940068d750446341401b800524f6366c3448041007217fc34586370846438c376917304d648cc30687551b2d00ee344800d008200e42ff800500061a2c35786ab008a017c6888d010cde48c46898d150e9218dc01d860d0f3e108c172806b9a1a0edc9028d0e80bf00e4344800d008201142ff800500061a2c35786ab24f6017c6bf866f1b02361431b803b0c1a108c1728d7b21c61bb43ca91cd240a35f490c8d7880bf00e4344800d0082011401b85ff000a1a2c91891730dda466c211805f0c6e372c03891fd082236ea022c5ff001a001467f8d631ade0c943378d6d1ae218346b940418082011467f82851ac50116143806a8083000c6828d65050635d201dc0390bfe1a2c3448637084601040068005000600ec6828d651aea49ec8718b090dda3f2c8b993dc807717fc337803b19fe358c6b983250c1a35b2020c00d000a000c6888d7f1b3635bc93d828522ca48c201cc00d000a000c34586890c5e344c6cf8dcb1b020a143378dd301ea108c01c82d31b8e01046b8851f067646a2020c68b04a646d41558d2d1f4a46bc38e40398d121a2c31780031b3e0a1493d86ad0d5e1a8c34686ab1b1a00e48d4833b241e00d43cd86c68073000c34586af0d121aac16e80d8801b0014001868b0d5e1a24355825d001a18bc9a28d131b3e372c01c80451ae20b741438b09153a19bc020404580061a2c35786ab044e027a01cc68b0556094c0018d9f1ae20ab46c6400d80720034022405f800a1a2c34484230c6e4a12022c6890d16036201cc045000a184430c8dcb0cde374a006c045000a0034689860f1a2a19bc688400d808a00140068dbf1b82183c3378dc2801b01142ff800500061abc35580390c1e372c942803d089a00341728d71243200dc03a805f1b8d00e615580450bfe0014345867b0d12186c31b842300ee022c04b8dbd007248143cb879f0df61bdc93980751a621f2c6b940978cde0112045c00324f61a246e78db905da079c6d5836906960d3c6d981df1a9501de00186af0d560034172921900ee35bc6e28037276e01d203bc66f1ae6372401b807500bf478c8e640458bfe001400186af0d56367c6cd8d050c22183c07c8d971b4610a402f80771a3e022c16e822f1b1e037c1a78d931a8a0bdc0ef81e70dbe01146ca408b800600146cf86111b2e366c02f8d6500771a2c344868d007501de0018d9f1b36017c6b2868b0d5e1a2434686ab01320b9401d405f80061a2c344800d0e121f2c1298d950062347c1558792808b48646cc400d80b21c22002c0050006003402f8423086a10ec22280451b76344c6cf8d711b8201d43768795246a12f425f8dd10d7e374a03ac287126d01c6001868b0d5e1a2435582e501b1017e01e800d000a000c356868b0d5e) (q (ReplayFast.packedGroup 6 0x12c100802518de0ac401e8acf0b9618945c88013137e01cc09d80451bf63fb49898ff50b29011610e8f790d620112025c00b0002009463782b1007a1894986855309f645dc6e6400b80021794005803f034a2ab418b818b02b501061f583fd1905009600e8000804320dc18b93a28017000c00086cb003a0094009805f001633745ad82cb0caa4784037880f19a9002e02f802500021b2c031854d0a9203ec0058b59101e2d3a005c65100021b44012801d0082002c211801307162dbc01081ad09f645dc02581f306c61c541c7833c80c7000c000801d00821b2c0098b2317fa0b2c440806280bf0aac000801d0082017a026c54900010096000804d130a007401289e1134a279436889e322321632026c0010026002c00e86cb16de27842558881139a277c02689d480c700043658bf3134a203c5fd405f831e0c741b18d90808b1acc1034041807e010401280010bca01145ac818f03162612022c0010d961794009812d2266012c02289cd101e328a022c0010bca1b2c02680450eee2752026c80f07a605440d5858c8097076465489df07a6170a020ccd500021b2c0128b5b0046065a012c025062a002c57d803f15f2062c0ab4025862a002c1558013047e009401f8041001608fc18a801313be38ac3f4875b056e0a342ce8394808308fc18a82ab0a3a01cc145874b0ea201ec3ad87f309e2038a01fc54d0001009618e800104a6026a000c04b01b20004012804100ba1a5c401878b0ff21d6c0098c7116ba30fc6c590e707120c9c97940258082004c11d817f00a1000602080250002013455640018082009400086950ff21da40098b9119ca2cf40108c0c800301040128001002600fc0bf823b00be454c27c91ad16320974132812d0b7e2f2202fc0030026010401f817f04761944954875d0fd613c4591838b025a3f3c5f685e117f500960018041000200940bb80131fb60362012c00101b230f4009802500810006000806300821a5c401878b00be31bc57d831707560e3c4e78c3c80bf004c0008021181a2b1418b80410d2e004c09687ff0dce019402f8bae80cb067c020400180821a5c401878b0ffe1d3c3fc87690026063c06c929b0ca217340328b3d16322a5ca0b83ab071e0004034823b067e4dfc20682450e42460455b82b515ea41b2034ca9716320ce4145816b13090006020869710061e2c59e83ab282e075444c87ff0dce1d3c3fc8769002606440668b4b0476178433c867306720a2c26d82f70001019606c80410d2e1ffc37387f90eb601a4032825701990196020869710061e2c0c7806907560e3c032801280d303640208b9103362b3a032c0d90b9a194494d86970ffe1b9c3fc875b09e23cc412d823b0cbe4dfc12291811c822adc15a870720d9018e2ef80d9009702c4020cbcd0096337c25d8041195e012c66f800b07aa220c5e6404b8096004c620802119c5017e8e4800a80973104671804b0082002c211801305fe336c27d83652489012e0208caf0016138c211801300960bfc10684fb0c6a3732025cfbf002501060058c4100961b346398cdb09ce017c3f480410cf1017e009805f16be04b466f8bcd106e2c0202fc00b0026310402586cd19b6139c63986a500be2f34496831500c6337c1fb91551c563e647cd85fb0fd20e3c0fd823b0eb61da49c880ae80c71f5433c405f988202240058cc1179a012c3668c7302da336a025c00300261c8c3db8cde806b138c01e4013806a012c009854d011101661eb803c8097012c02840398bbe043a01ac00b009600d401c8051179900e601c86d9006a01446398cc103fe059438f9200807300d45118a77009600e456c8a648097151400940358a9a004e0098c0d002600d402580350016280418b818b12b9012e00584e7286a0c5c56240458a922bba020c317160100d603d8013802600d457c8041003a3352020c1a500820ccc672823b16b240ac66c404198da0c5c3b687690dce1e0c7cf919c806b011400580351722018c4df40358026002c211801d008a010402585ff006a18c479a4035808a002c02c806313ca0114005801300b2080c01a8769066608ec273902b031e50d202cc4e700b1012e273804b00b3513c556404b8406139c025944f15f9012e0328cdd15f60e141208b5a806b1e0c3e383ad071e002c6f284e7271d004e022804100be01640098be517f63a045ff401380be01640228069006a012c00981a480971a54401878b009651445c8406980be01640228c73179a336c101945104821e0c5af8769106e030466f405f808201746714059808a010402c8b9118e62f94709803501ae01a202cc00b00b22feca108bfe80b3002c02f8059006a337c66d820309ce3e6c187831516be0984061405f979a50840d240599602013606b8050808b01045118a2f008a29dc02e804b806a004e06b8012808b01045178a0114ea288c526801d0d9629c43688a73223201b4508838f22550106001839d00820c9c022804b19b629bc3868de50cbe013402c8b58809b068451c404b808201141ce804b009a080c02f8ce3139e0b2202fc0030016139c1ce83270e1a37942c385b30fa21e2c1d8818f00b32a7ca4d8469095e18541b3404d8ed20e745118a75139e28046728a1080971f1c00584e7009638b4500404b8fd2139c4a1404580160e745268c6d159e01143e387bd137d) (ReplayFast.packedGroup 6 0x197c1c783e8807f173494d803f253e40ac9d5815921dd00fe0a181390b9a1ad4353803f00f604b41018135023a1b043628165071e190c93f80f280371ac42e6814303d6014408080f701f6006c05f94a100ed006e2e6804d04c60e1429180a5021a148400d412d8d4e156c0ab86c5291e0192079c5cd01e503fe09681a481f343bc07740e99be205d47a4407180e203a2031c0630729029e0398e3a806f03e409b80cc805f05cc862401d81ae069401b81770026080c056801d007203fc012837302d20584329814f02be03b418a8681029649243238305053e522c406802f014e12a200ec037034a080c009803901f239bc3988789003905de0d28013007205bc1b9831502d203e403f84e5017a36741738d2082d300940b081688027004c0564001826a0474000403d884a00f20bac427007905ce214803c82e310ac01e407380e600f20b6c4e7007900062b4800082d315ac00041658ade00020b0c45d0001057e0c1800082b3119400041578aba00020a9c5a3000105462b18000829f0614000414b8a2a00020a2c5170001050e2bb8000827f15cc00041398ae2000209ac50f000102ee0f780ba82674a6c119400d88920032097c54d0ce9004e1b98013000100768a3801c825b139407c40bda38a00dc03f80b1040602f48e18f631d6d004e1c2893300261b6a027c0f901ee013c421412b8172080c03b41218d3e4042035c73f0079015e0358056823f0004a198006823b167c000411989c200f208bcbe70079000e001921081c3000c07040cb8006032a089c00303e1044600182a280ff000c03f40e78006039a044c0030111013e001804e821f000c150410d8006068a085c0031519042600186f28207000c55041018006283a07fc003118d03ee0018c1481f3000c5db40f78006317a074c003141103360018a62818b000c53e40b98006285a058c003173502b60018b88814b000c5f4408180062d5a03cc00316c901de0018b4280cf000c617405f80062cda02ec00317c101460018a52807f000c523403b80062b2a01cc003164100de0018a2a803b000c55a401b80062b5a003c0031902000c00d8ce9000e338a00dc00306e6006c543801d19a633b43b4878328a22c3200ec0030a8a33a405c800300362a1c1018373015a017a00dc003189a004677f800080170c9c03240038016017434780510162004400180d90ca217340eb8081225e46cc2aa83e0800702c434780d9002202c40288003001601740408a3301d1004607c8050800703dc02e800b00a2000c3478039006e0364033859c801702c40084003803a017436e805d0ca24a6c01f81fd23e2174c00d840d1d2611cc87b800b03b62adc13980028017002c03c83470575006e01d80cd00ee006c7338050803700ec0668077049e006c00c805d0ca200fc2e982a907c2014473c8c0514b901de01d80cd00ba194494d803f03fa174c05280c500ee0ae2052c651253607f434780a50ab100ee02e803f00760142062d12f230100ee32883cb007500fe01f85cb018a21b41138f0c80ef17ac9b3912f00ed03e62a3803680bb0144011868f01b2004402e8051010203342aa8000810301442c0868f25aa0f743b18657162644bc28389010131004600080510d1e1554008876301b100e60288933006d007601c868f00a214642a3801d0102036207bc54700a103d6a18800081e7195416e85fd05c500e60288023007103b62b3800081c70f4c01e40e181122f640708a83026e31f40ff80d7043220640ce8d3302de000484a814881c3000477f8c4881bf05bc7b740a1816a247432d80a105ca171c00492528103007c04040dd8c16019206dc1392635035e00380008007000c6c440d180061f12067c0031ced032600187e08187000c24240c1800648ba05bc003145902be00190388153000c91640a38006456a04fc0031c29026e00193308133000c650409780064742045c00321f901f6001901480f3000c93140778006321203ac0031fd901be001915680db000c9e9406b8006445a034c0030d6d0196001868680c7355451e813b1431017e1b98b6d10863202026c3270145012e01e85f5164e06c42e785cb24c100fe0288037806e4ffc2a2803e8087008c252403f807e13ec01b823b0d1e454c06e9496807f010c01b801d0d1e00f432b83f70afe27ec01f80b7224614941b48f050c6a42dc0d8403f8006173401f8c7522b2033a01fc9fb20c600fa022c00326ce094431a822b1c71010e0018023003a017432885cd253601142c0803704761a3c01e836b0a8a13ec02582910d2e050c0a093b30ff21ffc40087990ed21b9c3e68533266208ac198822d0086069406e9103262e04aa025c6510b9a0fac1fe804b005208a41158f6b07c1012e1fe8250808b007401b812d20c644bc01fc00325aa141c2484037803a01742e681d700a100962ba8000803b014400e854502ed007608980d100a200f40118b611d0a20ca009c0e10619002e01e82bb09f6486c84d400180160ac45c8803d00022b3c4df8073002600fc636804d040200dc63784e702ca1e8421783cd18e21a7c749401380160004009854d18d9004e00182b1007a002c4df85ab159e01cc0128b910002004c00e86cb0a9231bc100813b09ce05943d0842f079a3164638937f0b0604b432b867502121f1487282371d45009600180010016)))) (q (q (ReplayFast.packedGroup 6 0x20c7bc93b301aa034c00c811b15ee09dc4e3802d108100d601980d700f600c401a831d1e7201340788736809b0c741c582ab1e7236b44e3807301a2013477a8e091c52511403081d301fa144472c86110c1a35dc80c84b505ea06e437c927300aa377a01ac0331b5a035c033803100ae02844e380731c9e00d406f4049803e012202bc25301b62a64053403381ae019c03d803109f65254a4687bf224e3c642c180bf0066196c05a8831210637e405c850d00ad00ce12980db153200ca033c07b0062035c0338023013a033418b816d1b5a52543df9127212202fc727805d00e6038a05fc06b017e178c80d40cd89f6033204ec0d7004605b46d6949501b2019c018858d1e320814802807700ba028c045835880cf019c00f820080cf01ec01880d7013a1634033816d1b5a449c27d94950f7e038402e806b01c7022c06d40e19cc6406c84882870bc64112033c06700ed027601185190139034635386a900ba3e44026409d80f600c406b816d1b5a449c27d8f1900e23bd404c808b01a21e3c019407b8046035c03d84fb1b5a038404e8d7680f700c407180b900f5038e01880b900e2035c0b68dad291a0474a0840e1806a03640b68785196100c600f803081b7094c0928259206901662e5806b254900c606b80590046086406d803102da36b4893949520ee056c42683171b21036e0a48d3a80b3035c01040438c6201da010c1490432036c5018f12800f0864003803110c2036c0b68dad224e41dc0ad80211099001e0a482190086280c404800700b23d1c91490772752056a06fcae9062e316a06cc2c109f636b2066c16d1b590236268808c80f7035c03d40cb82da00c2063c31d0229019603c834500c902369ed807e807f053401f8bf88007023400140c59376000a05fc1a7000502f63c88002817304bc00140b188a2000a056cb53000502966f38002813b3c1c00140999ca6000a047d443000502263ab8002810f3e1400140819dc2000a03fcec1000501e66f2800280ef44b400140758e1a000a038c6cb000501ae312800280cf18a4001405f8d42000a02ec699000501560e082d500d101466f18002809f22c4a0d85e900e901360398e628097000c035869f0242233c0ba900e8093076402c804583b206940168e3c8087000c2a6913e8083410481f81751c7500fe2f481ea80273eac009403b89ca3cda01ccdf102e63d2201bc129005f07d40b1402d818e0692011c54f0005004e6eb84fa802342f480d94950025001e100808f0c81000e08f80070006001c03380ad00be00ec189823f01ae0ccc03d94c90ed9001e00380d70caa008c016801112660e1c1c2829b035a18bc1b28d770196405c3f78bca805b038406b806700f600ec056824301f64d2c043402381ae19542e6929b0046019c056807b005e00b4015815928ba1c5c077865f04763b7c70b87e8805f035c011807b00ce139401d929b0b9a1954017864d28ba1c5c14c810d0cbe03e400b8145013217e402e402f8046035c03d806709ca00ec94d85cd005e005c0a2809901f60d9418b8dad296e3642017c44f00ce139401d929b21de4dfc1e6847b0f621fc42f080fa80474a6c2e6813327560e1494f832d02b203e200ece3b1f1e059c792401b82da2a62009c02f1cc5003e0748f468007004400e8013064e006c1ce8fbd003e044c06c810320da003c12e8023020201c4001823f02da0a243a690ea80470c7408180d91c7a0f34071804f0b72512c69b401b803e020405c8013003a01dc7de80790256037c0098fbd00f2007c040801d07da1aa440780888027007406b801f002602e4040807900ee040c4224013803a004c00d811d0002001c18d80e70219006e06b801f022604f440c8135023a0004076800702de058495a809d009d004e00e8013004a006c00340138d4e035c00f80130172042c03c833504061da43c183ad071e047436240138d4e047401280070d8a004c1c78ebb01c10076058811d0039007e2a4801f0046036200fc549003e0da42a480390a8e00dc2a292d7021213ec86240398a92007c1b48549006e04fc04485070a5e17a41fe85470a8a4b5c08484fb003e020c7a593e71cbe02bc0b58129291100de2a4852b0a8e007c01c865707ee00dc9868f7f216e0da485e90b5009600f422390c4806f00dc01f91230a92151c2838f050c6900fe01c8549006e01542a385070046050402640398a92151c2a2810909f6141c01c8141004600dc02a815d008a431201cc043006f00dc296937e806f1524003401f8a9200e400f803700aa0ff49bf8006806f007c01c83fd0a8a141c2a392d7230e0864087803f006e0db48939012807f00e400f83fd0a0e15148c3810f04324b5c2a3808909f600dc80e8e33009205d4082401f8072141c00f8545007e461c66b8041061643da01fc039003e4b5c2a2803f0432043c0284037821e08640449479006e0464088405189f604246ae401f8072141c00f81231e0a0b3c00f404d808a0f7200fc039003e001c94d937b225e292201fc0e50073152400f80d8803703dc00980e1028604fc08091a30401004e009813f0035004e09c8143007e069407f8013017e00e403f80bd062a348201fc13f028604e401f804d0d4e014436086c50cbe0e3c7cb831500f250140404051828604e4774404d8d4e031406680b909ca0c5408e86c10d8a) (ReplayFast.packedGroup 5 0x940058081010e054c076839d00fe031434283bd030e45b40608053011647540a38b348017000c000801f193601c4004811d0016380c0c3400b823a01e4000801f07fe326c06b8071014602ec000801f07fe000c002811d011203ac05580710116009405883bb091a1dcc03481a9018d00160008015004e001400f8404800b001404880950126000403b80d7258a4b5432b85f326b6160c713803f028e086c0c98854800b009c00a8001003e1002000c01f026a002406b800102620014005851109f61efc01694870a06041c758800d001e0d4403b806f01ba4152007c077001201e403a85390a62183c1da835b00de19b402d832b064e489c852400d80120034047835e801b035c0048a0d0f520084002800b0a2200b42818107008a07ec0008131001a02ec0e18062801b035c0168503020e523427d807700e2002406181bb038605449a780130a86029430380a8801701c400483c50a6614dc017800b00fa01e41e080bb02c9001600080d700ee01c400490ff000a36b40069243087214ec017835f078252ec0aa8017138d003603b912524b200346bb92570106035400c818d04f201fc03a860b0a62025a006c0d700ee00146d6800d007a36a2006c0d700ee00146d68011207e42240c882810019000600093b31a75000606b80710002003c6f88f47248614dc0178171011201fc20e8dad0cda03d427d400181ae01c40a48ddd005e144401584fb0b0618ec0d78000805f01dc046860d0a6e01fa015cf3d0292035c0388035008a022c8a0802b008100b62d384c900fd00ae06b909f00530c7406d4021801214d41794017805a13ec0198dad027600ea006c2e90046011c004833b28d21d0c37d87471daa3b4c01e84171b5a003476e40118046007c0a480cb1e8d0026018804b003e008c29d801100ee01740048511193600ba004c04b00ee017400880310a6a14ec01180d7003e52343df84fb292a058c0368c9b00120114800804114061634045909e802300c401180d7006e52340b1802922d61efc093853b003e012c13b801700be004435386a91bee008200bc0310046035c01b948d02c604a402580af0b9a52543df802904ee00ac00b84fb0a72007c02e85eb20020084045858f240e012201bc0310a76008c02580b30a2201742f48037015d012e05680308093023c01840458a223c640254005800a003403f403589f6045a009c4fb004a01c43298161002500ce27d8ee51b5900c601180d700ce01ec01880d90b1a00cc2e5806b00b2195c2fa83cd008900ce06b8067006216340248b028063035c033807b006200cc026803500e20262026cdad24521cd4976808527fe)) (q (ReplayFast.packedGroup 3 0x1dc00280030bd22adc057835c8007000c04780070002007c1ff8f0f00e20024021936f23de0c7400592eb0006003c3d4800d00ee0d4c06494b30606430a003c0090002007c9758003001e1ea4021800d000e002c03b900100220d4c06494b3159100460478002801f01dc004818d06ae01d2006c0090006000400f8c9b25d6001404f8353011d001e0018001003e00243b9808f077e02da001c001003e4bac03b8009000601d40c6835e800701c4004801f000239b4005800307fe001406b94bb2836001c914808b015600a40e1801d017a006c6d6400b8b4e01dc7c4807e8007000400f8c9b25d60ffc03880090006) (q (ReplayFast.packedGroup 2 0xd8c000800700e20014340868300064d7c1a6811d0a85001e000802300e214dc1e2809b068a01e2002c001023a04d4032400380020d2c06780748003008c038800301320004028813500dd0006000807100060264a3f80770012001455485ef0bd2035c00384fb1b5a013c10e89c7002e00e2003c0090002) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33481 : (runProg 6 (evenMask 217) (s33481,get4 s33481 0) p33481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h96 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s33481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,Z7415,(R u1 Z4 1)⟩,⟨Z771,(R (R Z4913 u45 45) u84 84),Z771,Z771⟩,⟨Z1760,(R Z5490 u53 53),Z1760,Z1760⟩,⟨Z2632,Z6750,Z2632,Z2632⟩⟩,⟨⟨(R Z190 u84 84),(R Z4142 u84 84),Z7667,(R Z190 u84 84)⟩,⟨Z971,(R Z5043 u53 53),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5648 u53 53) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4483 u45 45),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R (R Z5170 u45 45) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z5978,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3380,Z7056,Z3380,Z3380⟩⟩,⟨⟨Z635,(R Z4773 u76 76),Z635,Z635⟩,⟨(R Z1497 u125 125),(R (R Z5333 u29 29) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2393 126),(R Z6442 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3614,(R Z7192 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u76 76),(R Z7466 u52 52),(R u65 Z27 65)⟩,⟨Z811,(R Z4942 u90 90),Z811,Z811⟩,⟨Z1814,(R (R Z5528 u29 29) u53 53),Z1814,Z1814⟩,⟨(R Z2664 u123 123),Z6776,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z269,Z4231,(R Z7716 u52 52),Z269⟩,⟨Z1070,(R Z5071 u84 84),Z1070,Z1070⟩,⟨Z1969,(R Z5703 u53 53),Z1969,Z1969⟩,⟨(R Z3119 u123 123),Z6912,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4621 u45 45),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5206 u90 90),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R u61 Z6059 61),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3437,Z7083,Z3437,Z3437⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4795 u53 53) u76 76) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1595 127),(R (R Z5355 u45 45) u90 90),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u107 Z2440 107),(R u61 (R Z6527 u52 52) 61),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3653,(R Z7238 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4027 u76 76),(R Z7524 u28 28),(R u1 Z43 1)⟩,⟨Z877,(R Z4972 u29 29),Z877,Z877⟩,⟨(R u108 Z1859 108),(R (R Z5564 u29 29) u45 45),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2758,(R Z6808 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z302 7),(R Z4296 u90 90),(R (R Z7757 u28 28) u52 52),(R u7 Z302 7)⟩,⟨Z1105,(R (R Z5104 u29 29) u84 84),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5766 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6964,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z473,(R Z4679 u53 53),Z473,Z473⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5243 u53 53) u96 96),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2230 107),(R u61 Z6151 61),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3498,Z7123,Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R Z4832 u76 76) u96 96),Z696,Z696⟩,⟨(R u65 Z1698 65),(R (R Z5378 u53 53) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2493 108),(R Z6646 u52 52),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3754,Z7272,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4082,Z7598,(R u7 (R u1 Z99 1) 7)⟩,⟨Z922,(R Z5008 u53 53),Z922,Z922⟩,⟨Z1909,(R (R Z5609 u45 45) u96 96),Z1909,Z1909⟩,⟨(R u56 Z2831 56),(R Z6845 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4403 u29 29),(R Z7830 u52 52),(R u71 Z328 71)⟩,⟨Z1126,(R (R Z5134 u53 53) u84 84),Z1126,Z1126⟩,⟨Z2041,(R Z5830 u45 45),Z2041,Z2041⟩,⟨Z3327,Z7009,Z3327,Z3327⟩⟩,⟨⟨(R u107 Z538 107),(R Z4745 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1393 u123 123),Z5292,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2334,(R u61 (R Z6343 u52 52) 61),Z2334,Z2334⟩,⟨Z3533,(R Z7156 u52 52),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4877 u45 45) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,(R Z5429 u29 29),Z1739,Z1739⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6723,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3787,Z7335,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,Z7437,(R u1 Z14 1)⟩,⟨Z779,(R Z4919 u84 84),Z779,Z779⟩,⟨Z1764,(R (R Z5510 u29 29) u96 96),Z1764,Z1764⟩,⟨Z2642,(R Z6754 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4171 u84 84),(R Z7689 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5057 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1954,(R Z5664 u45 45),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4499 u53 53),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5181 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R u61 (R Z5991 u28 28) 61),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,Z7065,Z3386,Z3386⟩⟩,⟨⟨Z647,(R (R Z4780 u53 53) u76 76),Z647,Z647⟩,⟨(R u126 Z1536 126),(R (R Z5338 u29 29) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2423 u43 43) u45 45),(R u61 Z6471 61),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3618,Z7199,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3988 u76 76) u90 90),(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R Z4948 u53 53) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R Z5535 u29 29),Z1825,Z1825⟩,⟨Z2700,(R Z6783 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z287,Z4248,(R Z7734 u28 28),Z287⟩,⟨Z1075,(R (R Z5077 u84 84) u90 90),Z1075,Z1075⟩,⟨Z1974,(R Z5725 u45 45),Z1974,Z1974⟩,⟨(R u126 Z3203 126),(R Z6922 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4635 u45 45) u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R Z5223 u29 29),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2173 108),Z6082,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3446,Z7090,Z3446,Z3446⟩⟩,⟨⟨Z681,(R (R (R Z4813 u29 29) u76 76) u96 96),Z681,Z681⟩,⟨Z1614,(R (R Z5359 u53 53) u90 90),Z1614,Z1614⟩,⟨(R u127 (R u107 Z2446 107) 127),(R u61 (R Z6543 u28 28) 61),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3666,Z7245,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4042 u76 76),Z7547,(R u65 Z63 65)⟩,⟨Z885,(R Z4979 u96 96),Z885,Z885⟩,⟨Z1863,(R Z5575 u29 29),Z1863,Z1863⟩,⟨(R Z2767 u125 125),Z6821,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4322,(R (R Z7768 u28 28) u52 52),(R u7 Z310 7)⟩,⟨Z1110,(R (R (R Z5111 u29 29) u53 53) u84 84),Z1110,Z1110⟩,⟨(R u71 Z2013 71),Z5772,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z6980 u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4704,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1370,Z5258,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6202,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3506,(R Z7130 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z702,(R Z4842 u76 76),Z702,Z702⟩,⟨(R u65 Z1704 65),(R (R Z5392 u45 45) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,Z6670,Z2504,Z2504⟩,⟨Z3760,Z7278,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4095,Z7612,(R u71 (R u65 Z125 65) 71)⟩,⟨Z938,Z5015,Z938,Z938⟩,⟨Z1920,(R (R Z5613 u53 53) u96 96),Z1920,Z1920⟩,⟨(R u127 Z2868 127),Z6856,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4422 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5141 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2049 56),(R Z5848 u53 53),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3337,(R Z7029 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z551,(R (R (R Z4752 u76 76) u84 84) u90 90),Z551,Z551⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5301,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2344 u125 125),Z6370,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3564,(R Z7165 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z739 71),(R Z4883 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,(R Z5441 u96 96),Z1744,Z1744⟩,⟨Z2589,Z6731,Z2589,Z2589⟩,⟨Z3827,Z7340,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3915,(R Z7446 u28 28),(R u1 Z18 1)⟩,⟨Z788,(R Z4929 u45 45),Z788,Z788⟩,⟨(R Z1787 u43 43),(R (R Z5515 u29 29) u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2649,Z6759,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4199 u29 29),(R (R Z7695 u28 28) u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5061 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1959,(R Z5681 u45 45),Z1959,Z1959⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z6899 u52 52),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4526,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,(R (R Z5195 u90 90) u96 96),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6010,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3415,Z7071,Z3415,Z3415⟩⟩,⟨⟨Z652,(R (R (R Z4786 u76 76) u90 90) u96 96),Z652,Z652⟩,⟨Z1558,(R (R (R Z5344 u45 45) u90 90) u96 96),Z1558,Z1558⟩,⟨Z2429,(R u61 (R Z6495 u28 28) 61),Z2429,Z2429⟩,⟨Z3633,Z7208,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z4002 u76 76),(R Z7502 u28 28),Z35⟩,⟨(R u65 Z851 65),Z4960,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1845,(R (R Z5543 u29 29) u45 45),Z1845,Z1845⟩,⟨(R (R Z2715 u84 84) u120 120),Z6787,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z291,(R Z4266 u90 90),(R Z7742 u28 28),Z291⟩,⟨Z1082,(R (R Z5082 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3207 126),(R Z6936 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,Z4651,Z440,Z440⟩,⟨(R Z1282 u90 90),(R Z5228 u29 29),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6098,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3456,Z7100,Z3456,Z3456⟩⟩,⟨⟨Z685,(R (R (R Z4818 u29 29) u45 45) u76 76),Z685,Z685⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5366 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R u61 (R (R Z6563 u28 28) u52 52) 61),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3677,(R Z7254 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,Z7571,(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4987 u53 53) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1893 u45 45),(R (R Z5590 u45 45) u96 96),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u126 Z2803 126),Z6832,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4376 u29 29),Z7798,(R u71 Z319 71)⟩,⟨Z1115,(R (R Z5120 u84 84) u96 96),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z5781,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R Z6990 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z496,(R (R Z4735 u76 76) u90 90),Z496,Z496⟩,⟨Z1378,Z5270,Z1378,Z1378⟩,⟨(R u108 Z2279 108),Z6266,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3515,Z7138,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4855 u53 53) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1720,(R Z5398 u90 90),Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R Z6702 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3764,Z7295,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z160,Z4114,(R Z7625 u52 52),Z160⟩,⟨Z954,(R Z5030 u45 45),Z954,Z954⟩,⟨Z1924,(R (R (R Z5628 u45 45) u53 53) u96 96),Z1924,Z1924⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6861 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4443 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R Z5150 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,(R u61 Z5907 61),Z2061,Z2061⟩,⟨Z3353,Z7040,Z3353,Z3353⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4758 u76 76) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1476,(R (R Z5314 u90 90) u96 96),Z1476,Z1476⟩,⟨(R u126 Z2377 126),(R Z6394 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3570,(R Z7178 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R Z4892 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1751,Z5462,Z1751,Z1751⟩,⟨Z2599,(R Z6738 u28 28),Z2599,Z2599⟩,⟨Z3831,(R (R Z7360 u28 28) u52 52),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3974 u76 76),(R Z7452 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z4938 u29 29) u90 90),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u107 Z1793 107),(R Z5522 u29 29),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2658,Z6767,Z2658,Z2658⟩⟩,⟨⟨Z247,(R Z4221 u45 45),Z7709,Z247⟩,⟨Z1056,(R Z5066 u84 84),Z1056,Z1056⟩,⟨Z1963,(R Z5689 u53 53),Z1963,Z1963⟩,⟨(R u108 Z3114 108),(R Z6907 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z389 1),Z4547,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R (R Z5200 u45 45) u90 90),Z1203,Z1203⟩,⟨Z2136,(R u61 Z6039 61),Z2136,Z2136⟩,⟨Z3427,Z7077,Z3427,Z3427⟩⟩,⟨⟨Z663,(R (R (R Z4791 u45 45) u76 76) u90 90),Z663,Z663⟩,⟨Z1590,(R (R (R Z5348 u53 53) u90 90) u96 96),Z1590,Z1590⟩,⟨(R u127 Z2435 127),Z6510,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3645,Z7220,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4019 u45 45) u76 76),Z7515,(R u1 Z39 1)⟩,⟨Z859,(R Z4967 u29 29),Z859,Z859⟩,⟨Z1854,(R Z5549 u29 29),Z1854,Z1854⟩,⟨Z2748,Z6792,Z2748,Z2748⟩⟩,⟨⟨Z295,(R (R Z4283 u45 45) u90 90),(R Z7749 u28 28),Z295⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5097 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5748 u53 53),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3245 127),(R Z6949 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z453,(R Z4659 u53 53),Z453,Z453⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5236 u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3471,Z7107,Z3471,Z3471⟩⟩,⟨⟨Z690,(R (R Z4824 u29 29) u76 76),Z690,Z690⟩,⟨(R u65 Z1689 65),(R (R Z5374 u45 45) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2486 108),Z6610,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3712,Z7262,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4059 u90 90),(R Z7589 u28 28),(R u65 Z71 65)⟩,⟨(R Z915 u90 90),(R Z4994 u45 45),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1902,(R (R Z5600 u45 45) u96 96),Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6840 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4384 u29 29),(R Z7810 u52 52),(R u71 Z324 71)⟩,⟨Z1121,(R Z5127 u84 84),Z1121,Z1121⟩,⟨Z2030,(R (R Z5819 u45 45) u53 53),Z2030,Z2030⟩,⟨Z3322,(R Z6996 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z517 u43 43),(R Z4740 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1389 u123 123),(R Z5285 u45 45),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R u61 (R Z6311 u28 28) 61),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3524,Z7149,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4862 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5406 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z6715,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3782,Z7320,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4127 u84 84) u90 90),(R Z7645 u28 28),Z164⟩,⟨(R Z966 u84 84),Z5036,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1937,(R Z5636 u96 96),Z1937,Z1937⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6868,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4462 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R (R Z5165 u45 45) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,(R u61 Z5959 61),Z2074,Z2074⟩,⟨Z3372,Z7046,Z3372,Z3372⟩⟩,⟨⟨Z628,(R (R (R Z4764 u53 53) u76 76) u84 84),Z628,Z628⟩,⟨Z1487,(R (R Z5328 u29 29) u90 90),Z1487,Z1487⟩,⟨(R u126 Z2386 126),Z6418,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3579,Z7185,Z3579,Z3579⟩⟩,⟨⟨Z754,(R (R Z4907 u29 29) u84 84),Z754,Z754⟩,⟨Z1756,(R Z5469 u53 53),Z1756,Z1756⟩,⟨Z2610,Z6743,Z2610,Z2610⟩,⟨Z3859,Z7378,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R Z7421 u52 52),(R u1 Z5 1)⟩,⟨Z774,(R Z4914 u84 84),Z774,Z774⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6751,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4150 u84 84),Z7668,(R (R Z191 u76 76) u84 84)⟩,⟨Z973,Z5045,Z973,Z973⟩,⟨Z1951,Z5653,Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z6886,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4484 u45 45),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z5172 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u120 120),Z5982,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3382,(R Z7058 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z641,(R Z4774 u76 76),Z641,Z641⟩,⟨(R Z1498 u125 125),(R (R Z5334 u29 29) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2394 126),(R u61 (R Z6443 u52 52) 61),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3615,Z7193,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3983 u76 76),Z7469,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R (R Z4944 u45 45) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,(R Z5530 u29 29),Z1818,Z1818⟩,⟨(R Z2665 u123 123),Z6779,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z270,Z4235,Z7717,Z270⟩,⟨Z1072,(R (R (R Z5074 u29 29) u84 84) u90 90),Z1072,Z1072⟩,⟨Z1971,(R Z5709 u45 45),Z1971,Z1971⟩,⟨(R u126 Z3200 126),Z6914,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4623 u45 45),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5214 u45 45),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u108 Z2164 108),(R Z6062 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3441,Z7084,Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4797 u76 76) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),(R Z5356 u90 90),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2441 127),Z6530,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3656,Z7240,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4034 u53 53) u76 76),(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨Z879,(R Z4973 u29 29),Z879,Z879⟩,⟨Z1860,(R Z5566 u29 29),Z1860,Z1860⟩,⟨Z2761,Z6811,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4299 u53 53) u90 90),(R Z7760 u28 28),(R u7 Z304 7)⟩,⟨Z1107,(R (R Z5105 u29 29) u84 84),Z1107,Z1107⟩,⟨(R u71 Z2007 71),Z5768,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6966,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z484,(R Z4695 u53 53),Z484,Z484⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5245 u96 96),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6162 u52 52),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3500,(R Z7126 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z699,(R (R (R Z4834 u53 53) u76 76) u96 96),Z699,Z699⟩,⟨(R u65 Z1700 65),(R Z5380 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2497 108),Z6650,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3756,Z7273,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4083,Z7605,(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z5010,Z924,Z924⟩,⟨Z1911,(R Z5610 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2862 127),(R (R Z6846 u28 28) u52 52),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4407 u29 29) u53 53),Z7834,(R u71 Z329 71)⟩,⟨Z1127,(R Z5136 u84 84),Z1127,Z1127⟩,⟨(R u56 Z2042 56),(R (R Z5833 u45 45) u53 53),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3328,Z7011,Z3328,Z3328⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4747 u53 53) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R Z5294 u53 53),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3534,Z7160,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4878 u45 45) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z5433 u96 96),Z1740,Z1740⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6724,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3789,Z7336,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7442 u52 52),(R u1 Z15 1)⟩,⟨Z780,(R Z4921 u90 90),Z780,Z780⟩,⟨Z1765,(R (R Z5511 u29 29) u96 96),Z1765,Z1765⟩,⟨Z2643,Z6756,Z2643,Z2643⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4182 u84 84),(R Z7690 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5058 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1955,Z5665,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6894,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5185 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,(R Z7066 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z649,(R Z4782 u76 76),Z649,Z649⟩,⟨(R u126 Z1546 126),(R (R Z5340 u90 90) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2426 u43 43) u63 63),(R u61 Z6475 61),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3619,(R Z7200 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3994 u29 29) u76 76),Z7494,(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4950 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R Z5536 u29 29),Z1831,Z1831⟩,⟨Z2706,Z6784,Z2706,Z2706⟩⟩,⟨⟨Z288,(R (R Z4259 u29 29) u90 90),(R Z7736 u28 28),Z288⟩,⟨Z1076,(R (R Z5078 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1975,(R Z5726 u45 45),Z1975,Z1975⟩,⟨(R u126 Z3204 126),Z6925,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4643 u45 45),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5224 u29 29),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2175 108),(R u61 Z6083 61),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3452,Z7092,Z3452,Z3452⟩⟩,⟨⟨Z682,(R (R Z4814 u29 29) u76 76),Z682,Z682⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6550 u28 28),Z2454,Z2454⟩,⟨Z3672,(R Z7249 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u76 76),(R Z7550 u52 52),(R u65 Z64 65)⟩,⟨Z887,(R Z4981 u96 96),Z887,Z887⟩,⟨(R u108 Z1864 108),(R Z5579 u29 29),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2769 u125 125),Z6822,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4342,Z7773,(R u7 Z314 7)⟩,⟨Z1112,(R (R Z5113 u29 29) u84 84),Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z5774,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z6982 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4715 u53 53),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1372,(R Z5260 u45 45),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6214,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3509,(R Z7132 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z703,(R (R Z4845 u53 53) u76 76),Z703,Z703⟩,⟨Z1706,(R (R (R Z5393 u45 45) u53 53) u90 90),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z6682 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3761,Z7284,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,Z7613,(R u71 (R u65 Z126 65) 71)⟩,⟨Z940,(R Z5017 u53 53),Z940,Z940⟩,⟨Z1921,(R Z5615 u96 96),Z1921,Z1921⟩,⟨(R u127 Z2869 127),Z6857,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4431 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),(R Z5142 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2050 56),Z5855,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3339,Z7037,Z3339,Z3339⟩⟩,⟨⟨Z557,(R (R (R Z4754 u29 29) u76 76) u84 84),Z557,Z557⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5305,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R Z2345 u125 125),(R u61 Z6371 61),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3566,(R Z7170 u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4885 u53 53) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,(R Z5446 u45 45),Z1746,Z1746⟩,⟨Z2590,Z6733,Z2590,Z2590⟩,⟨Z3828,Z7346,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3927,(R Z7448 u28 28),(R u65 Z19 65)⟩,⟨Z799,Z4931,Z799,Z799⟩,⟨Z1788,(R (R (R Z5517 u29 29) u53 53) u96 96),Z1788,Z1788⟩,⟨Z2651,Z6761,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4203 u96 96),Z7698,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R Z5062 u84 84),Z1051,Z1051⟩,⟨Z1960,(R Z5682 u45 45),Z1960,Z1960⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6902,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4531,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1195 56),(R Z5196 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6022 u52 52),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3422,(R Z7072 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z653,(R (R Z4787 u76 76) u90 90),Z653,Z653⟩,⟨Z1559,(R (R Z5345 u90 90) u96 96),Z1559,Z1559⟩,⟨(R u127 Z2430 127),Z6498,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3635,Z7210,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4006 u76 76),(R Z7510 u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z4962 u53 53),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R Z5544 u29 29),Z1848,Z1848⟩,⟨(R Z2716 u84 84),Z6788,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z292,(R Z4271 u90 90),(R Z7743 u28 28),Z292⟩,⟨Z1088,(R (R Z5083 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u7 Z1986 7),(R Z5734 u53 53),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),Z6939,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z446,Z4654,Z446,Z446⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5229 u29 29),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R u61 Z6111 61),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3458,Z7102,Z3458,Z3458⟩⟩,⟨⟨Z686,(R (R Z4819 u29 29) u76 76),Z686,Z686⟩,⟨(R u1 Z1663 1),(R Z5368 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6582,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3679,(R (R Z7255 u28 28) u52 52),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4989 u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1898,(R (R Z5594 u53 53) u96 96),Z1898,Z1898⟩,⟨(R u126 Z2806 126),Z6834,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4377 u29 29),Z7800,(R u71 Z320 71)⟩,⟨Z1116,(R (R Z5121 u84 84) u96 96),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z5784 u53 53),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z6993 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z499,(R (R Z4737 u29 29) u76 76),Z499,Z499⟩,⟨Z1379,Z5271,Z1379,Z1379⟩,⟨(R u108 Z2280 108),(R u61 Z6271 61),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3517,(R Z7143 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R Z4857 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1723,(R (R Z5399 u53 53) u90 90),Z1723,Z1723⟩,⟨(R u121 Z2544 121),(R Z6710 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3776,(R Z7297 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z161,Z4115,(R Z7633 u28 28),Z161⟩,⟨Z958,(R Z5031 u45 45),Z958,Z958⟩,⟨Z1925,(R (R Z5630 u45 45) u96 96),Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6864,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4447 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5151 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2067,(R u61 (R Z5915 u28 28) 61),Z2067,Z2067⟩,⟨Z3355,Z7042,Z3355,Z3355⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4760 u45 45) u76 76) u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1481,(R (R Z5319 u45 45) u90 90),Z1481,Z1481⟩,⟨(R u126 Z2380 126),Z6398,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3572,Z7180,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z748 71),(R Z4896 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R Z5465 u45 45),Z1752,Z1752⟩,⟨Z2602,Z6740,Z2602,Z2602⟩,⟨Z3832,Z7370,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3975 u76 76),Z7461,(R u65 Z23 65)⟩,⟨(R Z808 u96 96),(R (R Z4939 u90 90) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u107 Z1799 107),(R (R Z5524 u29 29) u45 45),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2660 u123 123),(R Z6769 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z262,(R Z4223 u45 45),Z7712,Z262⟩,⟨Z1058,(R Z5067 u84 84),Z1058,Z1058⟩,⟨Z1965,Z5691,Z1965,Z1965⟩,⟨Z3115,Z6909,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R Z4559 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5201 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6050,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3428,Z7079,Z3428,Z3428⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4792 u76 76) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1591,(R (R Z5350 u90 90) u96 96),Z1591,Z1591⟩,⟨(R u127 Z2437 127),Z6514,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3647,Z7222,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),Z7516,(R u1 Z40 1)⟩,⟨Z864,(R Z4968 u29 29),Z864,Z864⟩,⟨(R u108 Z1855 108),(R (R Z5559 u29 29) u45 45),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2749,(R Z6796 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z296,(R Z4288 u90 90),(R Z7751 u28 28),Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5098 u53 53) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5761 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3246 127),Z6952,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z456,Z4666,Z456,Z456⟩,⟨Z1341,(R Z5237 u96 96),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2224 107) 108),(R u61 (R Z6131 u28 28) 61),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3472,(R Z7118 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z692,(R (R Z4826 u76 76) u96 96),Z692,Z692⟩,⟨(R u65 Z1692 65),(R Z5375 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2487 108),(R Z6622 u52 52),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3713,Z7265,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,(R Z4067 u29 29),(R Z7590 u28 28),Z87⟩,⟨(R (R Z916 u84 84) u90 90),Z4995,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1903,(R Z5601 u96 96),Z1903,Z1903⟩,⟨(R u126 Z2818 126),(R Z6841 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4391 u29 29) u45 45),Z7818,(R u71 Z325 71)⟩,⟨Z1123,(R Z5128 u84 84),Z1123,Z1123⟩,⟨(R u56 Z2033 56),(R Z5821 u45 45),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3323,(R (R Z6999 u28 28) u52 52),Z3323,Z3323⟩⟩,⟨⟨(R Z518 u43 43),(R Z4741 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1390 u123 123),(R Z5286 u45 45),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2325,(R u61 Z6323 61),Z2325,Z2325⟩,⟨Z3528,Z7152,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4864 u53 53) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,(R Z5410 u90 90),Z1734,Z1734⟩,⟨(R u121 Z2551 121),Z6716,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3783,Z7325,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4135 u29 29) u84 84),(R Z7647 u28 28),Z165⟩,⟨(R Z967 u84 84),(R Z5038 u53 53),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5639 u53 53) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6876 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4463 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R (R Z5166 u45 45) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u120 120),Z5962,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3373,Z7048,Z3373,Z3373⟩⟩,⟨⟨Z629,(R (R Z4766 u76 76) u84 84),Z629,Z629⟩,⟨Z1490,(R (R Z5329 u29 29) u90 90),Z1490,Z1490⟩,⟨(R u126 Z2388 126),Z6422,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,Z7188,Z3610,Z3610⟩⟩,⟨⟨Z758,(R (R Z4908 u84 84) u96 96),Z758,Z758⟩,⟨Z1757,(R Z5481 u45 45),Z1757,Z1757⟩,⟨Z2611,(R Z6746 u52 52),Z2611,Z2611⟩,⟨Z3860,(R Z7386 u52 52),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7434 u28 28),(R u1 Z6 1)⟩,⟨Z777,(R Z4915 u84 84),Z777,Z777⟩,⟨Z1762,(R Z5495 u53 53),Z1762,Z1762⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6752,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4151 u84 84),(R Z7671 u52 52),(R (R Z192 u76 76) u84 84)⟩,⟨Z976,Z5049,Z976,Z976⟩,⟨Z1952,(R Z5655 u45 45),Z1952,Z1952⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4486,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5176 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u120 120),Z5986,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨Z644,(R (R Z4776 u45 45) u76 76),Z644,Z644⟩,⟨(R Z1499 u125 125),(R (R Z5335 u29 29) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2396,Z6446,Z2396,Z2396⟩,⟨Z3616,Z7194,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3985 u76 76) u90 90),(R Z7472 u52 52),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z4945 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,(R Z5532 u29 29),Z1819,Z1819⟩,⟨Z2694,Z6780,Z2694,Z2694⟩⟩,⟨⟨Z285,(R Z4239 u53 53),(R Z7725 u52 52),Z285⟩,⟨Z1073,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1073,Z1073⟩,⟨Z1972,(R Z5713 u53 53),Z1972,Z1972⟩,⟨(R u126 Z3201 126),Z6919,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4627 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5215,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u108 Z2166 108),(R u61 (R Z6063 u28 28) 61),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3443,(R Z7085 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z679,(R (R Z4805 u45 45) u76 76),Z679,Z679⟩,⟨(R u127 Z1598 127),(R Z5357 u90 90),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2443 127),(R Z6538 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3658,Z7241,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4035 u53 53) u76 76),(R (R Z7529 u28 28) u52 52),(R u1 Z45 1)⟩,⟨Z882,(R (R Z4975 u29 29) u53 53),Z882,Z882⟩,⟨(R u108 Z1861 108),(R Z5570 u29 29),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2764,(R Z6816 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z308 7),(R Z4307 u90 90),(R (R Z7761 u28 28) u52 52),(R u7 Z308 7)⟩,⟨Z1108,(R (R (R Z5107 u29 29) u45 45) u84 84),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z5769,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z6972 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4696 u53 53),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1368,Z5247,Z1368,Z1368⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6190,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3501,(R Z7128 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z700,(R (R Z4836 u76 76) u96 96),Z700,Z700⟩,⟨(R u65 Z1701 65),(R (R Z5390 u45 45) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2498 108),Z6654,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3757,Z7275,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4091 u45 45),Z7607,(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,(R Z5013 u45 45),Z926,Z926⟩,⟨Z1914,(R Z5611 u96 96),Z1914,Z1914⟩,⟨(R u127 Z2865 127),(R Z6847 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4408 u29 29) u53 53),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z5138 u84 84),Z1128,Z1128⟩,⟨(R u56 Z2044 56),(R Z5839 u53 53),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3333,Z7017,Z3333,Z3333⟩⟩,⟨⟨Z547,(R Z4749 u76 76),Z547,Z547⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5296,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2339,Z6358,Z2339,Z2339⟩,⟨Z3546,(R Z7161 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4879 u45 45) u53 53) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R (R Z5435 u45 45) u96 96),Z1741,Z1741⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6726,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3823,Z7337,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3895 u76 76),(R Z7444 u28 28),(R u1 Z16 1)⟩,⟨Z783,Z4926,Z783,Z783⟩,⟨Z1768,(R (R (R Z5513 u29 29) u45 45) u96 96),Z1768,Z1768⟩,⟨Z2645,Z6757,Z2645,Z2645⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4183 u84 84),(R Z7692 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5059 u29 29) u84 84),Z1023,Z1023⟩,⟨Z1956,(R Z5668 u53 53),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6895,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4515,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1177,(R (R Z5188 u53 53) u84 84),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,Z7068,Z3390,Z3390⟩⟩,⟨⟨Z650,(R (R Z4784 u76 76) u90 90),Z650,Z650⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5341 u90 90) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),(R Z6486 u52 52),(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩,⟨Z3620,Z7202,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3998 u76 76) u96 96),(R Z7499 u52 52),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4956,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5538 u29 29) u53 53),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2713 u120 120),Z6785,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z289,(R (R Z4262 u90 90) u96 96),(R (R Z7739 u28 28) u52 52),Z289⟩,⟨Z1077,(R (R (R Z5080 u45 45) u84 84) u90 90),Z1077,Z1077⟩,⟨Z1976,(R (R Z5728 u45 45) u53 53),Z1976,Z1976⟩,⟨(R u126 Z3205 126),Z6926,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4644 u45 45),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R Z5225 u29 29),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2177 108),(R Z6094 u52 52),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨Z683,(R (R Z4815 u29 29) u76 76),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5363 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R u61 (R Z6551 u28 28) 61),Z2463,Z2463⟩,⟨Z3674,(R Z7250 u28 28),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4050 u84 84),(R Z7559 u52 52),(R u65 Z65 65)⟩,⟨Z897,(R (R Z4983 u45 45) u96 96),Z897,Z897⟩,⟨Z1867,(R (R Z5582 u29 29) u53 53),Z1867,Z1867⟩,⟨(R Z2770 u125 125),(R Z6827 u52 52),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4371 u29 29) u96 96),Z7776,(R u7 Z317 7)⟩,⟨Z1113,(R (R Z5117 u84 84) u96 96),Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z5775 u53 53),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6984,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4733 u76 76) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1373,Z5261,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6226 u52 52),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3510,(R (R Z7135 u28 28) u52 52),Z3510,Z3510⟩⟩,⟨⟨Z704,(R (R Z4851 u45 45) u76 76),Z704,Z704⟩,⟨Z1712,(R (R Z5395 u45 45) u90 90),Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R u61 (R Z6683 u52 52) 61),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3762,(R Z7285 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4106 u53 53),Z7615,(R u71 (R u65 Z127 65) 71)⟩,⟨Z942,Z5019,Z942,Z942⟩,⟨Z1922,(R (R Z5625 u45 45) u96 96),Z1922,Z1922⟩,⟨(R Z2874 u120 120),Z6858,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4439 u45 45) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5146 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2057,(R Z5858 u53 53),Z2057,Z2057⟩,⟨Z3351,Z7038,Z3351,Z3351⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R (R Z4755 u76 76) u84 84) u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z5308 u53 53),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R Z2346 u125 125),Z6374,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3568,Z7173,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R Z4887 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,(R Z5456 u45 45),Z1749,Z1749⟩,⟨Z2596,Z6735,Z2596,Z2596⟩,⟨Z3829,(R Z7355 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3931,(R Z7450 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z4933 u53 53),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1790 u43 43),(R (R Z5519 u29 29) u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2652,(R Z6762 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4211,Z7705,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,(R Z5063 u84 84),Z1053,Z1053⟩,⟨Z1961,(R (R Z5683 u45 45) u53 53),Z1961,Z1961⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z6904,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z386,Z4535,Z386,Z386⟩,⟨(R u56 Z1197 56),(R Z5197 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),Z6026,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3424,Z7074,Z3424,Z3424⟩⟩,⟨⟨Z654,(R (R Z4788 u76 76) u90 90),Z654,Z654⟩,⟨(R Z1574 u29 29),(R (R Z5346 u90 90) u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2431,Z6502,Z2431,Z2431⟩,⟨Z3642,Z7212,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4010 u76 76),(R Z7512 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),Z4964,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1849 108),(R Z5545 u29 29),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6790,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z293,(R Z4274 u90 90),(R (R Z7746 u28 28) u52 52),Z293⟩,⟨(R Z1097 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1987 7),Z5736,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3209 126),Z6940,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z450,Z4655,Z450,Z450⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5231 u29 29) u53 53),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6126,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3469,Z7104,Z3469,Z3469⟩⟩,⟨⟨Z687,(R (R Z4820 u29 29) u76 76),Z687,Z687⟩,⟨(R u1 Z1666 1),(R (R Z5369 u53 53) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6594 u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3708,(R Z7256 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,Z7581,(R u65 Z69 65)⟩,⟨(R Z913 u84 84),Z4991,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1899,(R Z5596 u96 96),Z1899,Z1899⟩,⟨(R u126 Z2807 126),(R Z6837 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4379 u29 29),(R Z7801 u52 52),(R u71 Z321 71)⟩,⟨Z1118,(R (R (R Z5123 u53 53) u84 84) u96 96),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5817 u45 45),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z6994 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z514,(R (R Z4738 u76 76) u96 96),Z514,Z514⟩,⟨Z1381,(R Z5273 u53 53),Z1381,Z1381⟩,⟨(R u108 Z2282 108),(R u61 Z6307 61),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3519,Z7145,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4860 u45 45) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z5401 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3778,Z7300,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z162,(R Z4123 u84 84),Z7636,Z162⟩,⟨Z961,(R (R Z5032 u45 45) u53 53),Z961,Z961⟩,⟨Z1928,(R Z5632 u96 96),Z1928,Z1928⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6866,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4451 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R (R Z5153 u53 53) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2069,Z5954,Z2069,Z2069⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4761 u76 76) u84 84),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1484,(R Z5320 u90 90),Z1484,Z1484⟩,⟨(R u126 Z2382 126),Z6406,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3574,Z7181,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4899 u53 53) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,Z5466,Z1754,Z1754⟩,⟨Z2607,Z6741,Z2607,Z2607⟩,⟨Z3854,Z7372,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u76 76) u84 84),Z7463,(R u65 Z25 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4940 u90 90),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u107 Z1805 107),(R Z5525 u29 29),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2661 u123 123),Z6772,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z267,Z4226,Z7713,Z267⟩,⟨Z1064,(R Z5068 u84 84),Z1064,Z1064⟩,⟨Z1966,(R Z5694 u53 53),Z1966,Z1966⟩,⟨(R u108 Z3116 108),Z6910,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u1 Z398 1),Z4563,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5202 u90 90),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R u61 Z6055 61),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3430,(R Z7080 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4793 u76 76) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),(R Z5352 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u107 Z2438 107),(R u61 Z6515 61),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3649,Z7224,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4023 u76 76),(R Z7520 u52 52),(R u1 Z41 1)⟩,⟨Z873,(R Z4969 u29 29),Z873,Z873⟩,⟨Z1856,(R (R Z5560 u29 29) u45 45),Z1856,Z1856⟩,⟨Z2755,Z6798,Z2755,Z2755⟩⟩,⟨⟨Z297,(R Z4291 u90 90),(R (R Z7752 u28 28) u52 52),Z297⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5102 u29 29) u84 84) u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R Z5762 u45 45),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z3247 127),Z6954,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨Z1358,(R (R Z5239 u45 45) u96 96),Z1358,Z1358⟩,⟨(R u107 Z2226 107),Z6138,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3488,Z7121,Z3488,Z3488⟩⟩,⟨⟨Z693,(R (R Z4828 u76 76) u96 96),Z693,Z693⟩,⟨(R u65 Z1694 65),(R Z5376 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6626,Z2489,Z2489⟩,⟨Z3715,Z7267,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R Z4071 u96 96),(R Z7592 u28 28),Z88⟩,⟨Z917,Z4996,Z917,Z917⟩,⟨Z1905,(R (R Z5604 u53 53) u96 96),Z1905,Z1905⟩,⟨(R Z2821 u120 120),(R Z6842 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4392 u29 29) u45 45),Z7820,(R u71 Z326 71)⟩,⟨Z1124,(R (R Z5130 u45 45) u84 84),Z1124,Z1124⟩,⟨(R u56 Z2036 56),(R (R Z5824 u45 45) u53 53),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3325,(R Z7000 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4743 u45 45) u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1391 u123 123),(R (R Z5288 u45 45) u53 53),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2328,(R u61 Z6331 61),Z2328,Z2328⟩,⟨Z3530,Z7153,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),(R Z4866 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R (R Z5413 u53 53) u90 90),Z1735,Z1735⟩,⟨Z2556,Z6719,Z2556,Z2556⟩,⟨Z3784,Z7332,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4138 u84 84) u96 96),(R (R Z7650 u28 28) u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z968 u84 84),Z5040,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1947 u54 54),(R Z5641 u96 96),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2952 121),(R Z6881 u52 52),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4474,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),(R (R Z5167 u45 45) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2078,(R u61 Z5963 61),Z2078,Z2078⟩,⟨Z3375,Z7050,Z3375,Z3375⟩⟩,⟨⟨Z631,(R (R Z4768 u76 76) u90 90),Z631,Z631⟩,⟨(R Z1495 u125 125),(R (R Z5330 u29 29) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2390 126),Z6426,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3611,Z7189,Z3611,Z3611⟩⟩,⟨⟨Z761,(R Z4910 u84 84),Z761,Z761⟩,⟨Z1758,(R (R Z5484 u45 45) u53 53),Z1758,Z1758⟩,⟨Z2612,Z6748,Z2612,Z2612⟩,⟨Z3861,(R Z7401 u28 28),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,Z7436,(R u1 Z7 1)⟩,⟨Z778,(R (R Z4917 u53 53) u84 84),Z778,Z778⟩,⟨Z1763,(R (R Z5509 u29 29) u96 96),Z1763,Z1763⟩,⟨Z2640,Z6753,Z2640,Z2640⟩⟩,⟨⟨Z194,(R Z4162 u84 84),Z7673,Z194⟩,⟨Z982,(R Z5052 u53 53),Z982,Z982⟩,⟨Z1953,Z5661,Z1953,Z1953⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6890,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4491,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R (R Z5179 u53 53) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5990 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3385,Z7063,Z3385,Z3385⟩⟩,⟨⟨Z646,(R Z4778 u76 76),Z646,Z646⟩,⟨(R u126 Z1535 126),(R (R (R Z5336 u29 29) u53 53) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,Z6450,Z2401,Z2401⟩,⟨Z3617,Z7197,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3986 u76 76) u90 90),(R Z7481 u52 52),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4946 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1822,(R (R Z5534 u29 29) u45 45),Z1822,Z1822⟩,⟨Z2695,Z6782,Z2695,Z2695⟩⟩,⟨⟨Z286,Z4247,(R Z7732 u52 52),Z286⟩,⟨Z1074,(R (R Z5076 u84 84) u90 90),Z1074,Z1074⟩,⟨Z1973,Z5715,Z1973,Z1973⟩,⟨(R u126 Z3202 126),Z6920,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4631 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1274 121),(R Z5218 u53 53),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨Z3445,Z7088,Z3445,Z3445⟩⟩,⟨⟨Z680,(R (R Z4809 u53 53) u76 76),Z680,Z680⟩,⟨(R Z1600 u96 96),(R Z5358 u90 90),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6542 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3661,Z7243,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u53 53) u76 76),Z7539,(R u65 Z62 65)⟩,⟨Z884,(R Z4977 u29 29),Z884,Z884⟩,⟨(R u108 Z1862 108),(R (R Z5573 u29 29) u53 53),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2766 u125 125),(R Z6819 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4308 u90 90),(R (R Z7766 u28 28) u52 52),(R u7 Z309 7)⟩,⟨Z1109,(R (R Z5108 u29 29) u84 84),Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R Z5770 u53 53),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6976,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z488 u76 76),Z4703,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1369,(R Z5250 u45 45),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6194 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3505,(R Z7129 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z701,(R Z4838 u76 76),Z701,Z701⟩,⟨(R u65 Z1703 65),(R (R Z5391 u45 45) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2499 108),(R Z6666 u52 52),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3759,(R Z7276 u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4094,Z7609,(R u71 (R u65 Z115 65) 71)⟩,⟨Z930,Z5014,Z930,Z930⟩,⟨Z1919,(R Z5612 u96 96),Z1919,Z1919⟩,⟨(R u127 Z2866 127),Z6849,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4415 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R Z5140 u45 45) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),Z5845,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3335,(R Z7020 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z548,(R (R Z4751 u76 76) u84 84),Z548,Z548⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5299 u53 53),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2342 u125 125),(R u61 Z6359 61),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3550,Z7164,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4881 u45 45) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,(R (R Z5439 u53 53) u96 96),Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6729 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3826,Z7338,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3903 u84 84),(R Z7445 u28 28),(R u1 Z17 1)⟩,⟨Z784,Z4927,Z784,Z784⟩,⟨Z1771,(R (R Z5514 u29 29) u96 96),Z1771,Z1771⟩,⟨Z2646,Z6758,Z2646,Z2646⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R Z7694 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5060 u84 84) u96 96),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1957,(R Z5680 u45 45),Z1957,Z1957⟩,⟨Z3071,Z6896,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R Z4523 u45 45),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5193 u90 90),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6006,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3413,Z7069,Z3413,Z3413⟩⟩,⟨⟨Z651,(R (R (R Z4785 u29 29) u76 76) u90 90),Z651,Z651⟩,⟨Z1553,(R (R Z5342 u90 90) u96 96),Z1553,Z1553⟩,⟨(R u107 Z2428 107),(R Z6494 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3632,(R Z7205 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3999 u76 76) u96 96),Z7501,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4958 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5540 u29 29),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6786,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z290,(R (R Z4263 u90 90) u96 96),(R Z7741 u28 28),Z290⟩,⟨Z1079,(R (R Z5081 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5730 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3206 126),Z6931,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,Z4650,Z436,Z436⟩,⟨(R u121 Z1280 121),(R (R Z5227 u29 29) u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,(R u61 (R Z6095 u52 52) 61),Z2187,Z2187⟩,⟨Z3455,(R Z7097 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z684,(R (R Z4816 u29 29) u76 76),Z684,Z684⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5365 u45 45) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6562 u28 28) u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3675,(R Z7252 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4051 u84 84),(R Z7566 u52 52),(R u65 Z66 65)⟩,⟨Z909,(R Z4985 u96 96),Z909,Z909⟩,⟨Z1871,(R Z5588 u96 96),Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R Z6829 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4374 u29 29),Z7777,(R u71 Z318 71)⟩,⟨Z1114,(R (R (R Z5119 u45 45) u84 84) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),Z6985,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4734 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1375,(R Z5269 u45 45),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2276 107) 108),(R u61 Z6247 61),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3512,(R Z7136 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z705,(R Z4852 u76 76),Z705,Z705⟩,⟨Z1718,(R Z5397 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2541 121),Z6686,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3763,(R Z7290 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z159,(R Z4107 u53 53),(R Z7616 u52 52),Z159⟩,⟨Z943,(R Z5029 u45 45),Z943,Z943⟩,⟨Z1923,(R (R Z5626 u45 45) u96 96),Z1923,Z1923⟩,⟨(R u56 Z2888 56),Z6860,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4442 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5149 u45 45) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,(R Z5864 u53 53),Z2058,Z2058⟩,⟨Z3352,Z7039,Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4757 u76 76) u84 84),Z599,Z599⟩,⟨Z1475,(R (R Z5313 u29 29) u90 90),Z1475,Z1475⟩,⟨(R Z2347 u125 125),Z6382,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3569,Z7176,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4890 u53 53) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨Z2598,Z6737,Z2598,Z2598⟩,⟨Z3830,(R Z7356 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R (R Z7451 u28 28) u52 52),(R u65 Z21 65)⟩,⟨(R Z806 u76 76),Z4935,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1791 u43 43),(R Z5521 u29 29),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2655,Z6764,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4215,Z7707,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R (R Z5065 u45 45) u84 84),Z1054,Z1054⟩,⟨Z1962,(R Z5685 u45 45),Z1962,Z1962⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6906,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4539 u53 53),Z387,Z387⟩,⟨(R u56 Z1200 56),(R Z5198 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2128 121),(R u61 Z6031 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3425,Z7075,Z3425,Z3425⟩⟩,⟨⟨Z657,(R (R Z4789 u76 76) u90 90),Z657,Z657⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5347 u90 90) u96 96),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6506,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3644,Z7219,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4018 u45 45) u76 76),Z7514,(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R (R Z4966 u29 29) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1852 108),(R (R Z5547 u29 29) u53 53),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6791 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z294,(R Z4275 u90 90),(R Z7748 u28 28),Z294⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5092 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z6941,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z452,(R Z4658 u53 53),Z452,Z452⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5233 u29 29),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R u61 Z6127 61),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3470,(R Z7105 u52 52),Z3470,Z3470⟩⟩,⟨⟨Z689,(R (R (R Z4822 u29 29) u53 53) u76 76),Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5371 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2485 108),Z6602,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3710,Z7260,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u90 90),(R Z7586 u52 52),(R u65 Z70 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4992,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1900,(R Z5598 u96 96),Z1900,Z1900⟩,⟨(R u126 Z2815 126),(R Z6839 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4383 u29 29),Z7803,(R u71 Z322 71)⟩,⟨Z1119,(R (R Z5125 u84 84) u96 96),Z1119,Z1119⟩,⟨Z2024,(R Z5818 u45 45),Z2024,Z2024⟩,⟨Z3321,(R Z6995 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),(R Z4739 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R u108 Z2285 108),(R Z6310 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3521,Z7147,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z4861 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z5403 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z6714,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3780,Z7313,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4126 u84 84) u90 90),(R Z7641 u52 52),Z163⟩,⟨(R Z964 u84 84),(R Z5034 u45 45),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R (R Z5634 u53 53) u96 96),Z1931,Z1931⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z6867 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4455 u53 53) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5958,Z2071,Z2071⟩,⟨Z3359,Z7045,Z3359,Z3359⟩⟩,⟨⟨Z626,(R (R Z4762 u76 76) u84 84),Z626,Z626⟩,⟨Z1485,(R (R (R Z5327 u29 29) u90 90) u96 96),Z1485,Z1485⟩,⟨(R u126 Z2384 126),(R u61 (R Z6411 u28 28) 61),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3575,Z7183,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4905 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z5467,Z1755,Z1755⟩,⟨Z2608,Z6742,Z2608,Z2608⟩,⟨Z3858,Z7377,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3979 u76 76) u84 84),Z7465,(R u65 Z26 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4941 u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u107 Z1808 107),(R Z5526 u29 29),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2663 u123 123),Z6773,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z268,Z4227,Z7715,Z268⟩,⟨Z1067,(R (R Z5069 u53 53) u84 84),Z1067,Z1067⟩,⟨Z1968,Z5700,Z1968,Z1968⟩,⟨(R u108 Z3117 108),Z6911,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4575 u53 53),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5203 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6058,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3433,Z7082,Z3433,Z3433⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4794 u76 76) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),(R Z5353 u90 90),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6526 u52 52),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3651,Z7231,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u76 76),(R Z7523 u28 28),(R u1 Z42 1)⟩,⟨Z875,(R (R Z4971 u29 29) u45 45),Z875,Z875⟩,⟨(R u108 Z1858 108),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2757,(R Z6804 u52 52),Z2757,Z2757⟩⟩,⟨⟨Z298,(R Z4295 u90 90),(R Z7754 u28 28),Z298⟩,⟨Z1103,(R (R Z5103 u29 29) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R (R Z5764 u45 45) u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z3257 127),(R Z6957 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z462,Z4675,Z462,Z462⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5241 u96 96),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u107 Z2228 107),Z6150,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3489,Z7122,Z3489,Z3489⟩⟩,⟨⟨Z695,(R (R (R Z4830 u45 45) u76 76) u96 96),Z695,Z695⟩,⟨(R u65 Z1695 65),(R Z5377 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2491 108),Z6634,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3750,Z7269,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R (R Z7595 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,(R Z4998 u53 53),Z919,Z919⟩,⟨Z1908,(R Z5606 u96 96),Z1908,Z1908⟩,⟨Z2825,(R Z6843 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4399 u29 29),(R Z7825 u52 52),(R u71 Z327 71)⟩,⟨Z1125,(R Z5132 u84 84),Z1125,Z1125⟩,⟨(R u56 Z2038 56),(R Z5826 u45 45),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩,⟨⟨(R u107 Z535 107),(R Z4744 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1392 u123 123),(R Z5290 u45 45),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2332,(R Z6342 u52 52),Z2332,Z2332⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4876 u45 45) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1736,(R (R Z5427 u29 29) u53 53),Z1736,Z1736⟩,⟨Z2560,(R Z6721 u28 28),Z2560,Z2560⟩,⟨Z3786,(R Z7333 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4139 u84 84) u96 96),Z7660,(R Z189 u76 76)⟩,⟨Z969,Z5042,Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5645 u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2953 121),(R Z6883 u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4481 u45 45),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5168 u45 45) u53 53) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u120 120),Z5974,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3378,(R Z7051 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z632,(R (R Z4771 u76 76) u96 96),Z632,Z632⟩,⟨(R Z1496 u125 125),(R (R (R Z5332 u29 29) u45 45) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2391 126),Z6430,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,Z7191,Z3613,Z3613⟩⟩,⟨⟨Z770,(R Z4911 u84 84),Z770,Z770⟩,⟨Z1759,(R Z5486 u45 45),Z1759,Z1759⟩,⟨Z2613,Z6749,Z2613,Z2613⟩,⟨Z3862,(R Z7413 u28 28),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33481 ok33481)
