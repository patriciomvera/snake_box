import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s31626 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14630871130) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 119860458373196) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13758980293) (lf 1130525562327777302) (lf 13758980293) (lf 13758980293)) (node (lf 206716307161204) (lf 891794094777827348) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 79174032212100) (lf 10200875032) (lf 79174032212100) (lf 79174032212100)) (node (lf 91880723694654925561987088) (lf 981886979388538938) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2040021) (lf 138001863180336) (lf 2040021) (lf 2040021)) (node (lf 3277079) (lf 101166076002340) (lf 3277079) (lf 3277079))) (node (node (lf 14161207443) (lf 1008900880973791272) (lf 14161207443) (lf 14161207443)) (node (lf 105016045559963) (lf 8486457149184428113996) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321375) (lf 666607519023661064) (lf 15101321375) (lf 15101321375)) (lf 3391835)) (node (node (lf 253979) (lf 918828887084433452) (lf 253979) (lf 253979)) (node (lf 6644392003) (lf 137997836992520) (lf 6644392003) (lf 6644392003)) (node (lf 7315742821) (lf 6125012663782550487052) (lf 7315742821) (lf 7315742821)) (lf 116557292929035))) (node (node (node (lf 1204359) (lf 918834388870463542) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 14630600794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695947) (lf 1130525562596212762) (lf 1695947) (lf 1695947)) (node (lf 2056381) (lf 8191264177221939052564) (lf 2056381) (lf 2056381))) (node (node (lf 112711552868493) (lf 119856968712216) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 918839882200711232) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 16443179118) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457321) (lf 999900283486847014) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 17046683688) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1144026463994724428) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 828753600028393480) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 999903581552459926) (lf 1026915280154820652) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042086981) (lf 137998104920076) (lf 55531042086981) (lf 55531042086981)) (node (lf 974899) (lf 7305658327697637818380) (lf 974899) (lf 974899)) (lf 1116976279532273688))) (node (node (node (lf 2483134469) (lf 1144019866924613643) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 17046683754) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698586323) (lf 1103475378334548006) (lf 14698586323) (lf 14698586323)) (node (lf 140204511576254) (lf 855785094336987158) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1433745) (lf 9150449835259330035736) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 9150593972437638709312) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224362949183415074970) (lf 1130514570432561222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391803) (lf 108864000081990) (lf 3391803) (lf 3391803))) (node (node (lf 1677910025) (lf 1117004865827602472) (lf 1677910025) (lf 1677910025)) (node (lf 140200686117047) (lf 137998776573974) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369543845) (lf 891813890416492552) (lf 15369543845) (lf 15369543845)) (lf 3359091)) (node (node (lf 11476967587) (lf 136351656640566) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1130493676355878932) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056419) (lf 7231799298206673846292) (lf 2056419) (lf 2056419)) (lf 126452897726504))) (node (node (node (lf 73735) (lf 116557561544788) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 7822338321638029361206) (lf 3288719399) (lf 3288719399)) (node (lf 14295802005) (lf 137999850258470) (lf 14295802005) (lf 14295802005)) (node (lf 3227913) (lf 765696602269892634) (lf 3227913) (lf 3227913))) (node (node (lf 139273) (lf 9371927857734559154200) (lf 139273) (lf 139273)) (node (lf 136352328261814) (lf 1035944469373550664) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 630578717843881992) (lf 15101305045) (lf 15101305045)) (lf 3342663)) (node (node (lf 50031738707987) (lf 123156845821996) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 16711999717) (lf 7231790286609372577804) (lf 16711999717) (lf 16711999717)) (lf 3416479)) (node (node (lf 125355399856260) (lf 123158187999296) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918090) (lf 1130493676490096662) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 828752501322055700) (lf 8121147447) (lf 8121147447)) (lf 1116987274648551468)))) (node (node (node (node (lf 155659) (lf 15301640203) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 13691076684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 1130494776270176282) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056315) (lf 882806691967041556) (lf 2056315) (lf 2056315))) (node (node (lf 106507) (lf 1143997876691861528) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 8265096210403906191418) (lf 1466419) (lf 1466419)) (node (lf 2039961) (lf 138002265882672) (lf 2039961) (lf 2039961)) (node (lf 3277083) (lf 882806693040783396) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 1116987273641295912) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 8265123241897275113548) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587355) (lf 828747002958528520) (lf 17114587355) (lf 17114587355)) (lf 3539291)) (node (node (lf 2080595991) (lf 8265060173910305767468) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1130484879725854732) (lf 15235326147) (lf 15235326147)) (node (lf 7315693613) (lf 7010456379322219577356) (lf 7315693613) (lf 7315693613)) (lf 774702707851493400))) (node (node (node (lf 1335435) (lf 1026920777309929483) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1103475378200330276) (lf 14966972619) (lf 14966972619)) (node (lf 137455329837244) (lf 7305604289999667413014) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 7527046280383705464964) (lf 10201415704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161687) (lf 8486421113790339317824) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584816600607743361050) (lf 1130512370872401982) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260715) (lf 909818391576526886) (lf 3260715) (lf 3260715))) (node (node (lf 10256524826167014998022) (lf 1144016568389681192) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956087) (lf 9371972926716181774420) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 532497) (lf 9371981911925203976236) (lf 532497) (lf 532497)) (node (lf 125908377182403) (lf 1130511268005314572) (lf 125908377182403) (lf 125908377182403)) (node (lf 811059) (lf 7453250294686092181516) (lf 811059) (lf 811059)) (lf 94567328481320))) (node (node (node (lf 9463472261) (lf 954875280248963148) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 8043618185729653817398) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728707) (lf 134702523793446) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 101165136986134) (lf 3219847) (lf 3219847))) (node (node (lf 1695883) (lf 981868287690866712) (lf 1695883) (lf 1695883)) (node (lf 135802505322663) (lf 1116998268758081600) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869909) (lf 138001997742150) (lf 6241869909) (lf 6241869909)) (lf 3277119)) (node (node (lf 101715094462601) (lf 119853881704488) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911309471) (lf 138003608412254) (lf 105015911309471) (lf 105015911309471)) (node (lf 65428391780391) (lf 7231979435594699227144) (lf 65428391780391) (lf 65428391780391)) (lf 3252619)) (node (node (lf 12013854883) (lf 112162668904506) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 134700106907668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859763) (lf 675621315348185108) (lf 1859763) (lf 1859763)) (lf 136348770959400))) (node (node (node (lf 1122439) (lf 119856096428122) (lf 1122439) (lf 1122439)) (node (lf 4228243499) (lf 9371972910223507357750) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 138001058709546) (lf 1728663) (lf 1728663)) (node (lf 3195149) (lf 855785094605422618) (lf 3195149) (lf 3195149))) (node (node (lf 1187981) (lf 9371954879332323426328) (lf 1187981) (lf 1187981)) (node (lf 136352328261784) (lf 119853881704520) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826911) (lf 8190984947447971807240) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 837756402512576650) (lf 136350985551916) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115624304824) (lf 134702523547656) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030211084363) (lf 666609718046916620) (lf 61030211084363) (lf 61030211084363)) (lf 3539325)) (node (node (lf 30239321546787) (lf 136352327729216) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 134700241125398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114800375) (lf 747678905225494548) (lf 17114800375) (lf 17114800375)) (lf 12214255627)))) (node (node (node (node (lf 548883) (lf 868363) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 138001058578458) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007675) (lf 7305766418486741418004) (lf 1007675) (lf 1007675))) (node (node (lf 1155211) (lf 774702705905336344) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 9371927876426256826426) (lf 3959840803) (lf 3959840803)) (node (lf 16711950489) (lf 16845226032) (lf 16711950489) (lf 16711950489)) (node (lf 3178785) (lf 765703199339659302) (lf 3178785) (lf 3178785))) (node (node (lf 117108257235091) (lf 12885426216) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227824150620029082) (lf 8412724216084984234060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587295) (lf 6272631650169745866760) (lf 17114587295) (lf 17114587295)) (lf 3375457)) (node (node (lf 6375596055) (lf 8265096202707324796972) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1130488178260787212) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324303) (lf 6125057699778824273932) (lf 69826438324303) (lf 69826438324303)) (lf 819738704125280280))) (node (node (node (lf 1597603) (lf 918836587625283642) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 126459138850916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843405) (lf 134702523777060) (lf 1843405) (lf 1843405)) (node (lf 69826438225983) (lf 8191093041535610290198) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 253963) (lf 7084369463003828371480) (lf 253963) (lf 253963)) (node (lf 11437512784544503480342) (lf 8265096213702441074752) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510733439179) (lf 1103490773510832196) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211569) (lf 107764488110128) (lf 3211569) (lf 3211569))) (node (node (lf 12282175639) (lf 112155286896680) (lf 12282175639) (lf 12282175639)) (node (lf 96114251527134608856825886) (lf 9371981937213971415130) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1035953273856082082) (lf 7453250292487068925960) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441003)) (node (node (lf 10625756967207314849808) (lf 105565330604086) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125908377182341) (lf 1103503963892465676) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 855785093665898508) (lf 2056437) (lf 2056437)) (lf 102263641554984))) (node (node (node (lf 10000375941) (lf 1026932874287022156) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 8043645207327418089526) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 8191237156723686408214) (lf 3318163) (lf 3318163))) (node (node (lf 1433759) (lf 7822338305145354944536) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 981896874993221704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 138002266177610) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 10268876937) (lf 139646433312808) (lf 10268876937) (lf 10268876937)) (node (lf 140200551833775) (lf 1130484879457419272) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007335) (lf 5534689831825006821388) (lf 15504007335) (lf 15504007335)) (lf 3449251)) (node (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 180324806459400) (lf 1130507970007253012) (lf 180324806459400) (lf 180324806459400)) (node (lf 958565) (lf 693635709696950292) (lf 958565) (lf 958565)) (lf 837764098019508268))) (node (node (node (lf 1122313) (lf 123154631311456) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 9372062982216054931510) (lf 7449600047) (lf 7449600047)) (node (lf 2023623) (lf 1130514568553513002) (lf 2023623) (lf 2023623)) (node (lf 3211535) (lf 7305793443383040573466) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 9150620972045170425880) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 125351439925320) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 6051198663690790535176) (lf 69825364451359) (lf 69825364451359)) (lf 3490125)) (node (node (lf 8043618172539877081226) (lf 819749697295401004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953551032) (lf 1130511267736879112) (lf 12953551032) (lf 12953551032)) (node (lf 59930564976683) (lf 675616913140924428) (lf 59930564976683) (lf 59930564976683)) (lf 3441023)) (node (node (lf 88858040197222780681601030) (lf 14630469704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982089117834) (lf 1130507970141470742) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2089207) (lf 7453232284685629177876) (lf 2089207) (lf 2089207)) (lf 12886007872)))) (node (node (node (node (lf 1138821) (lf 17046683659) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 136353669906516) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 1103490770692259866) (lf 7449731147) (lf 7449731147)) (node (lf 1007725) (lf 882786898207604756) (lf 1007725) (lf 1007725))) (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 9371972912422530613306) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 134703731900490) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227943) (lf 855785095410728998) (lf 3227943) (lf 3227943))) (node (node (lf 116558434312338) (lf 14630469672) (lf 116558434312338) (lf 116558434312338)) (node (lf 12953559227) (lf 9150611993433217990732) (lf 12953559227) (lf 12953559227)) (node (lf 15101321437) (lf 7305649318299359805448) (lf 15101321437) (lf 15101321437)) (lf 3375461)) (node (node (lf 14966579355) (lf 981879283881033772) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128323) (lf 1130494775330652172) (lf 46734412128323) (lf 46734412128323)) (node (lf 13503584176538181550126) (lf 7231862344203410636812) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 981868290710913048))) (node (node (node (lf 1409359877) (lf 1026922978950807610) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 15435907174) (lf 1417261) (lf 1417261)) (node (lf 123159128408208) (lf 1103490771363348516) (lf 123159128408208) (lf 123159128408208)) (node (lf 14093884496544365527102) (lf 8191102048734865047574) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 81605370723245044590002182) (lf 9371783742546483036184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 9371900858127027437632) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 1130525565414785092) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408183) (lf 891820490707484740) (lf 3408183) (lf 3408183))) (node (node (lf 6715326495144419672198) (lf 136347495497768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691405471) (lf 1117018059967381604) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076771388835266596) (lf 891787497708060680) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3285391)) (node (node (lf 2886000675) (lf 123157516910646) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 1130485979774369812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056439) (lf 5682272796012252938260) (lf 2056439) (lf 2056439)) (lf 116557292929064))) (node (node (node (lf 13221666949) (lf 981901276328181844) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 9371810780636921724982) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726246480931749908) (lf 1130514568285077542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3547567) (lf 828752501724708890) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 918817893981454360) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1117004865827602504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761933) (lf 5534653800828964536328) (lf 761933) (lf 761933)) (lf 3211591)) (node (node (lf 1269787) (lf 11543314476) (lf 1269787) (lf 1269787)) (node (lf 9371810785588751548574) (lf 1130488177992351752) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 127008828350631) (lf 6272559594774731063308) (lf 127008828350631) (lf 127008828350631)) (lf 3187075)) (node (node (lf 125905692565637) (lf 12885491776) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 1130514567077117972) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007253) (lf 7305604288900155785236) (lf 2007253) (lf 2007253)) (lf 1026915282100977708))) (node (node (node (lf 79791760533807327459983364) (lf 1144039658134208523) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 104465350082726) (lf 9150449853951027707962) (lf 104465350082726) (lf 104465350082726)) (node (lf 14161600663) (lf 16443179056) (lf 14161600663) (lf 14161600663)) (node (lf 3326223) (lf 7231871364596804927524) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 837764092583575592) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 1144050653250650184) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12913288357382577569822) (lf 7231790284410349322248) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473749)) (node (node (lf 172045) (lf 7527136367765052981292) (lf 172045) (lf 172045)) (node (lf 5033746499) (lf 1130514566271811592) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609034) (lf 7453160222693544607756) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 9060024331)) (node (node (lf 100617059360931) (lf 868424) (lf 100617059360931) (lf 100617059360931)) (node (lf 59928551710733) (lf 1130512368188047382) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023607) (lf 828755799856988180) (lf 2023607) (lf 2023607)) (lf 13691347020))))) (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 123158993305676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832738507) (lf 134700241633302) (lf 14832738507) (lf 14832738507)) (node (lf 25233924212) (lf 909808493555744788) (lf 25233924212) (lf 25233924212))) (node (node (lf 83572078723204) (lf 864774695634141208) (lf 83572078723204) (lf 83572078723204)) (node (lf 11215841098488869093392) (lf 1026922976333332538) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1745049) (lf 134703462531120) (lf 1745049) (lf 1745049)) (node (lf 3293463) (lf 855774093315014692) (lf 3293463) (lf 3293463))) (node (node (lf 12013756563) (lf 1026915279751708712) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 954875278302806092) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862863) (lf 5682272789415183171592) (lf 140202833862863) (lf 140202833862863)) (lf 3440987)) (node (node (lf 253975) (lf 1144008871808401452) (lf 253975) (lf 253975)) (node (lf 13356277955) (lf 666609718516678668) (lf 13356277955) (lf 13356277955)) (node (lf 7315742797) (lf 6272586616372495335436) (lf 7315742797) (lf 7315742797)) (lf 123154362793995))) (node (node (node (lf 1335431) (lf 954863185889493046) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 136354072559706) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1695943) (lf 137999044952090) (lf 1695943) (lf 1695943)) (node (lf 2007261) (lf 909808495971876884) (lf 2007261) (lf 2007261))) (node (node (lf 112711552835717) (lf 123155503644696) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307680279) (lf 1026926274868215872) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961290) (lf 16845832302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162411) (lf 101166210727974) (lf 3162411) (lf 3162411))) (node (node (lf 30238247673875) (lf 981886979388424232) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356244535) (lf 8265123246295321624660) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 7010510420318724866056) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 532511) (lf 9150611975841031946284) (lf 532511) (lf 532511)) (node (lf 97926090784102505085681668) (lf 134702523580428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007715) (lf 7453232280287582666764) (lf 1007715) (lf 1007715)) (lf 1143997877296545816))) (node (node (node (lf 4630618117) (lf 1144019867797536832) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 139654620758136) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1130496976098770982) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 882806692101259286) (lf 3162371) (lf 3162371))) (node (node (lf 1695889) (lf 9371810764144247308312) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 9371954901322555981888) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 1103503967784779846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522875) (lf 999903578263633982) (lf 3522875) (lf 3522875))) (node (node (lf 1677893641) (lf 1026937269984591912) (lf 1677893641) (lf 1677893641)) (node (lf 140200686117039) (lf 137999850315814) (lf 140200686117039) (lf 140200686117039)) (node (lf 1099004218327990436) (lf 909828288926007304) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391859)) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 1103473178103300116) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2056403) (lf 7305586274501646270484) (lf 2056403) (lf 2056403)) (lf 126450682626059))) (node (node (node (lf 188423) (lf 1144030862913814612) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 9150566945342316298294) (lf 4228259887) (lf 4228259887)) (node (lf 9003002017000365523092) (lf 134701583302698) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 828755800259641370) (lf 3260681) (lf 3260681))) (node (node (lf 3288473609) (lf 8486511163792654336024) (lf 3288473609) (lf 3288473609)) (node (lf 1116998273120780440) (lf 116555346772040) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305037) (lf 828739306377019400) (lf 15101305037) (lf 15101305037)) (lf 3457353)) (node (node (lf 85232590957989897410068490) (lf 125355869110316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 1130496974085505032) (lf 4362592305) (lf 4362592305)) (node (lf 2040039) (lf 7305577262904345001996) (lf 2040039) (lf 2040039)) (lf 3441021)) (node (node (lf 1026915284114751620) (lf 125357211287616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1103473178237517846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800679) (lf 7231862348601457147924) (lf 8523800679) (lf 8523800679)) (lf 1116987274916986924)))) (node (node (node (node (lf 286731) (lf 15435874315) (lf 286731) (lf 286731)) (node (lf 26940786663461) (lf 136353133035596) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738501) (lf 765696606900404250) (lf 14832738501) (lf 14832738501)) (node (lf 1040507) (lf 891813891221798932) (lf 1040507) (lf 1040507))) (node (node (lf 221195) (lf 94568200896536) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 8412670162993851039802) (lf 3959873587) (lf 3959873587)) (node (lf 16711950549) (lf 134705073340464) (lf 16711950549) (lf 16711950549)) (node (lf 3391773) (lf 891813892295540772) (lf 3391773) (lf 3391773))) (node (node (lf 5704425491) (lf 1144008871808172072) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276699) (lf 8412697194487219961932) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070879) (lf 7305604282303086018568) (lf 14967070879) (lf 14967070879)) (lf 3277151)) (node (node (lf 4228112411) (lf 8412634126500250615852) (lf 4228112411) (lf 4228112411)) (node (lf 13624729795) (lf 1103464381473275916) (lf 13624729795) (lf 13624729795)) (node (lf 7315497005) (lf 7231817308207136849932) (lf 7315497005) (lf 7315497005)) (lf 10200743943))) (node (node (node (lf 1597579) (lf 100064887128118) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 15033253984) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 1130496975964553252) (lf 14966972615) (lf 14966972615)) (node (lf 2089087) (lf 8191048005539336503318) (lf 2089087) (lf 2089087))) (node (node (lf 918828891648401546) (lf 136349643374616) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437260579116744491030) (lf 918839884214009920) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610379350227) (lf 1130514569895690302) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326251) (lf 101166478655530) (lf 3326251) (lf 3326251))) (node (node (lf 10256632915856673923078) (lf 981890277923356712) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 69823350956063) (lf 9372062998708729348180) (lf 69823350956063) (lf 69823350956063)) (node (lf 15369789603) (lf 765686706665242632) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 794689) (lf 1116987273641803820) (lf 794689) (lf 794689)) (node (lf 125908377247941) (lf 1103490769752735756) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 101164465389580) (lf 679987) (lf 679987)) (lf 1105960))) (node (node (node (lf 10000343173) (lf 954875280517398604) (lf 10000343173) (lf 10000343173)) (node (lf 103915460059301) (lf 8412553067204515938358) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728659) (lf 138001058676774) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 7231979443291280621590) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 1008889885857742872) (lf 1302663) (lf 1302663)) (node (lf 135802505322647) (lf 1144019866924957760) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869901) (lf 1103503968053215306) (lf 6241869901) (lf 6241869901)) (lf 3309887)) (node (node (lf 10268893321) (lf 1117012562409111592) (lf 10268893321) (lf 10268893321)) (node (lf 140200551866551) (lf 1103458883646619656) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029808136231) (lf 7453340364479616499720) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 137998641790996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 6051225691885624573972) (lf 1728691) (lf 1728691)) (lf 139646432772107))) (node (node (node (lf 1237127) (lf 1144034161448697946) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 9371981917422762115126) (lf 7449468971) (lf 7449468971)) (node (lf 1827015) (lf 1130507971483648042) (lf 1827015) (lf 1827015)) (node (lf 3244301) (lf 882806692369694746) (lf 3244301) (lf 3244301))) (node (node (lf 1187977) (lf 8486529178191163850776) (lf 1187977) (lf 1187977)) (node (lf 1531963) (lf 1035951066443415624) (lf 1531963) (lf 1531963)) (node (lf 69825498701915) (lf 630578722004631560) (lf 69825498701915) (lf 69825498701915)) (lf 3293515)) (node (node (lf 981871590588432522) (lf 139649520484396) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115624304824) (lf 138001058430984) (lf 106115624304824) (lf 106115624304824)) (node (lf 61030211084331) (lf 5682272791614206427148) (lf 61030211084331) (lf 61030211084331)) (lf 3359103)) (node (node (lf 30239724216359) (lf 139650862661696) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 137998776008726) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 828753600833699860) (lf 16712130791) (lf 16712130791)) (lf 12214951990)))) (node (node (node (node (lf 548899) (lf 1138794) (lf 548899) (lf 548899)) (node (lf 1333088032240467976) (lf 125358553464916) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695823) (lf 1130507970409906202) (lf 1695823) (lf 1695823)) (node (lf 2089211) (lf 7305793440084505690132) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 9150359763266782461976) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 8486511182484352008250) (lf 12550856883) (lf 12550856883)) (node (lf 136354475966616) (lf 138001461477438) (lf 136354475966616) (lf 136354475966616)) (node (lf 3244321) (lf 828755801064947750) (lf 3244321) (lf 3244321))) (node (node (lf 117108257235077) (lf 589864) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150619963546) (lf 1008918473831350348) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9371954918371161129118) (lf 738665108900970504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3440993)) (node (node (lf 6375858207) (lf 954857686116761644) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 1103472078054785036) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291535) (lf 6272631652368769122316) (lf 69826438291535) (lf 69826438291535)) (lf 83571943997464))) (node (node (node (lf 7158066364012550996100) (lf 981886982408585274) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199746654346) (lf 15301689444) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15101173905) (lf 138001058660388) (lf 15101173905) (lf 15101173905)) (node (lf 14093884496544902529118) (lf 747680004737122326) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 385055) (lf 9371765728147973521432) (lf 385055) (lf 385055)) (node (lf 105015777091763) (lf 8412670166292385923136) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733373595) (lf 1103492972534120516) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244337) (lf 108863999754288) (lf 3244337) (lf 3244337))) (node (node (lf 100615985488019) (lf 116553870278696) (lf 100615985488019) (lf 100615985488019)) (node (lf 96114251522628260181950494) (lf 1117012562409242714) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1876069) (lf 101164196954120) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 1335331) (lf 12214403126) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 1130525561656688652) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007267) (lf 882806691430170636) (lf 2007267) (lf 2007267)) (lf 102263909990440))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 11074117765) (lf 11074117765)) (node (lf 103365704237220) (lf 8412580088802280210486) (lf 103365704237220) (lf 103365704237220)) (node (lf 46734814781461) (lf 1103490771497566246) (lf 46734814781461) (lf 46734814781461)) (node (lf 3350935) (lf 882787997719232534) (lf 3350935) (lf 3350935))) (node (node (lf 1695903) (lf 8265060162915189489688) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 1008918473160097864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794717) (lf 134705073471582) (lf 794717) (lf 794717)) (lf 3178821)) (node (node (lf 12416393365) (lf 100067101294636) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833759) (lf 1103464381204840456) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781959) (lf 5682263784414951669772) (lf 16577781959) (lf 16577781959)) (lf 3473785)) (node (node (lf 1351717) (lf 12483117114) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1103489670777962516) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 828747003763834900) (lf 958549) (lf 958549)) (lf 918828891312324652))) (node (node (node (lf 40134926016521) (lf 1117015862219309152) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452199) (lf 8043645209526441345082) (lf 11745452199) (lf 11745452199)) (node (lf 1630359) (lf 1130525563669954602) (lf 1630359) (lf 1630359)) (node (lf 3244303) (lf 7453376403172240179226) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 1116976278525526040) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 1117018059967332424) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913153249393756454942) (lf 6124985639985762959368) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375445)) (node (node (lf 221205) (lf 7084387488397454164012) (lf 221205) (lf 221205)) (node (lf 1597507) (lf 1103490769484300296) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 828744804203675660) (lf 61030076801099) (lf 61030076801099)) (lf 3473791)) (node (node (lf 88859811084653856798556166) (lf 15033172040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 1103489670912180246) (lf 1679437) (lf 1679437)) (node (lf 17114783927) (lf 8191102047635353419796) (lf 17114783927) (lf 17114783927)) (lf 12885426187)))) (node (node (node (node (lf 1204357) (lf 837769595577647158) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 139652204838996) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1130512368456482842) (lf 6375989319) (lf 6375989319)) (node (lf 893021) (lf 7453376399873705295892) (lf 893021) (lf 893021))) (node (node (lf 5167751181) (lf 10201137176) (lf 5167751181) (lf 5167751181)) (node (lf 12550824083) (lf 9371981919621785370682) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 138002266783818) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260711) (lf 882806693175001126) (lf 3260711) (lf 3260711))) (node (node (lf 954846693886673028) (lf 15033172008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107373) (lf 9371972922318135263308) (lf 12685107373) (lf 12685107373)) (node (lf 1843423) (lf 7453223270889304653832) (lf 1843423) (lf 1843423)) (lf 3391845)) (node (node (lf 12819095703) (lf 8412724198492798189612) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 1103475376589717516) (lf 46734412161093) (lf 46734412161093)) (node (lf 1007735) (lf 747674507178983436) (lf 1007735) (lf 1007735)) (lf 1008889888475185176))) (node (node (node (lf 2483101701) (lf 1035930178205564986) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130514568150859812) (lf 1728595) (lf 1728595)) (node (lf 140204511772894) (lf 7231889371298733047830) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1187979) (lf 864774696171208728) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 8265123235300205346880) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675210) (lf 134703328641092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424567) (lf 107764488454212) (lf 3424567) (lf 3424567))) (node (node (lf 1253401) (lf 954875276826345512) (lf 1253401) (lf 1253401)) (node (lf 140200686117051) (lf 1144039658134257764) (lf 140200686117051) (lf 140200686117051)) (node (lf 13134604257418382180388) (lf 909801896485978120) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309935)) (node (node (lf 3422904355) (lf 125356540198966) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172895966150788) (lf 1103466581033435156) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 6124994653782087483412) (lf 2023651) (lf 2023651)) (lf 119855827861544))) (node (node (node (lf 13221798021) (lf 1008922874092453972) (lf 13221798021) (lf 13221798021)) (node (lf 103365704188044) (lf 981884780365283382) (lf 103365704188044) (lf 103365704188044)) (node (lf 12544308438262509764628) (lf 1103503965637296166) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3383707) (lf 7305649328194964455450) (lf 3383707) (lf 3383707))) (node (node (lf 1140957193) (lf 9150503878454858579992) (lf 1140957193) (lf 1140957193)) (node (lf 106115288719513) (lf 981901273039798344) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305051) (lf 5682227753418909384712) (lf 15101305051) (lf 15101305051)) (lf 3227975)) (node (node (lf 3959644179) (lf 112161729380396) (lf 3959644179) (lf 3959644179)) (node (lf 9371810785588751483038) (lf 1103472077786349576) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135805189808295) (lf 666609713886167052) (lf 135805189808295) (lf 135805189808295)) (lf 3219847)) (node (node (lf 94569074278532) (lf 112163071557696) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 134700107415572) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 7453178241490100633620) (lf 2023543) (lf 2023543)) (lf 1026915279751708683))) (node (node (node (lf 79791760605864921497911300) (lf 126453166194790) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416622121) (lf 9371810782835944980538) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966907031) (lf 16845832240) (lf 14966907031) (lf 14966907031)) (node (lf 3162391) (lf 765702099828031524) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 94562832187432) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 8043735291414593568844) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321435) (lf 7305577260705321746440) (lf 15101321435) (lf 15101321435)) (lf 3490133)) (node (node (lf 761877) (lf 7822284272944942678060) (lf 761877) (lf 761877)) (node (lf 5570617411) (lf 1103503963624030216) (lf 5570617411) (lf 5570617411)) (node (lf 109412288176133265261609002) (lf 8191029985643268849676) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 100064886702087)) (node (node (lf 127005338427555) (lf 16643981384) (lf 127005338427555) (lf 127005338427555)) (node (lf 12249124504285601153092) (lf 1103492969447112726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2039929) (lf 7231889370199221420052) (lf 2039929) (lf 2039929)) (lf 14228185172))))) (node (node (node (node (node (lf 286725) (lf 15033171979) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 125358016593996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980237) (lf 137998776516630) (lf 13758980237) (lf 13758980237)) (node (lf 2040055) (lf 81371242823700) (lf 2040055) (lf 2040055))) (node (node (lf 83572548509830) (lf 1008889885857480728) (lf 83572548509830) (lf 83572548509830)) (node (lf 11215908654132681342992) (lf 8265060181606887161914) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2040033) (lf 138001997414448) (lf 2040033) (lf 2040033)) (node (lf 3326231) (lf 882795691481890852) (lf 3326231) (lf 3326231))) (node (node (lf 14161240211) (lf 1035922479140667432) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 9150539935839179931724) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862815) (lf 828744803935240200) (lf 140202833862815) (lf 140202833862815)) (lf 3473755)) (node (node (lf 516127) (lf 7822338316140471222316) (lf 516127) (lf 516127)) (node (lf 13624713411) (lf 1103463281961631756) (lf 13624713411) (lf 13624713411)) (node (lf 7315742765) (lf 693631311650439180) (lf 7315742765) (lf 7315742765)) (lf 83571943735320))) (node (node (node (lf 1597575) (lf 981884783653765174) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 139652607492186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1827023) (lf 1103473179177041956) (lf 1827023) (lf 1827023)) (node (lf 2007229) (lf 828747003898052630) (lf 2007229) (lf 2007229))) (node (node (lf 774698310208405636) (lf 125354526933016) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 1035933474257174592) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 1103489673596534846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195179) (lf 7453367402570055188518) (lf 3195179) (lf 3195179))) (node (node (lf 30238650343447) (lf 1035930175722176552) (lf 30238650343447) (lf 30238650343447)) (node (lf 35738356244527) (lf 8412724220483030745172) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 7231871349203642138632) (lf 7181492323) (lf 7181492323)) (lf 3359079)) (node (node (lf 532505) (lf 9371972904725949218860) (lf 532505) (lf 532505)) (node (lf 97926681079912863791333380) (lf 1130507969470382092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007699) (lf 747674511339733004) (lf 1007699) (lf 1007699)) (lf 94560953106439))) (node (node (node (lf 4630683653) (lf 112159246352456) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 7084387493895012302902) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 134701314867238) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 891813891356016662) (lf 3187075) (lf 3187075))) (node (node (lf 1302667) (lf 918817891968155672) (lf 1302667) (lf 1302667)) (node (lf 100617327796375) (lf 9371972915721065496640) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1130525565549002822) (lf 1810525) (lf 1810525)) (node (lf 3162431) (lf 999906876798517316) (lf 3162431) (lf 3162431))) (node (node (lf 101715094462613) (lf 1144030862041055272) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200686117023) (lf 138001460928574) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892455) (lf 999900281473581064) (lf 1892455) (lf 1892455)) (lf 3424627)) (node (node (lf 15235063971) (lf 105565599039546) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1130494775867523092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056371) (lf 7453160227091591118868) (lf 2056371) (lf 2056371)) (lf 9329000488))) (node (node (node (lf 319495) (lf 1008926172627337306) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 9371927874227233570870) (lf 7449485359) (lf 7449485359)) (node (lf 1827027) (lf 138000118186026) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 7305676349792728727578) (lf 3293449) (lf 3293449))) (node (node (lf 401425) (lf 1008889886529028120) (lf 401425) (lf 401425)) (node (lf 136351858475160) (lf 1117009263874179144) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832804045) (lf 7305541231908302716936) (lf 14832804045) (lf 14832804045)) (lf 3490121)) (node (node (lf 120409073901723) (lf 126455380754476) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 134699301601288) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040037) (lf 7453151215494289850380) (lf 2040037) (lf 2040037)) (lf 3473789)) (node (node (lf 125355869642884) (lf 126456722931776) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 1130494776001740822) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800631) (lf 8191093040436098662420) (lf 8523800631) (lf 8523800631)) (lf 1144008872412823596)))) (node (node (node (node (lf 548875) (lf 868359) (lf 548875) (lf 548875)) (node (lf 22542605918217) (lf 139651667968076) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931085) (lf 1130496975293464602) (lf 13758931085) (lf 13758931085)) (node (lf 1007723) (lf 909828289731313684) (lf 1007723) (lf 1007723))) (node (node (lf 352267) (lf 7527046284777389129752) (lf 352267) (lf 352267)) (node (lf 3691405347) (lf 8486484160886587736122) (lf 3691405347) (lf 3691405347)) (node (lf 15101239449) (lf 138003608223792) (lf 15101239449) (lf 15101239449)) (node (lf 3490077) (lf 909828290805055524) (lf 3490077) (lf 3490077))) (node (node (lf 5704458261) (lf 12214255656) (lf 5704458261) (lf 5704458261)) (node (lf 105015911211163) (lf 981896876067078220) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612367) (lf 7453178234893030866952) (lf 140202699612367) (lf 140202699612367)) (lf 3318163)) (node (node (lf 6375596059) (lf 918828889097732140) (lf 6375596059) (lf 6375596059)) (node (lf 14161600707) (lf 1130485979237498892) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324327) (lf 7305604284502109274124) (lf 69826438324327) (lf 69826438324327)) (lf 10201653272))) (node (node (node (lf 1335443) (lf 1144014370239397942) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695949) (lf 134701180649508) (lf 1695949) (lf 1695949)) (node (lf 69826975227999) (lf 828752501456273430) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512784544503578662) (lf 9150503900445091135552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 1130525565012131902) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522861) (lf 882806693443436586) (lf 3522861) (lf 3522861))) (node (node (lf 10256632915856606773254) (lf 1008911876090232872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216705591) (lf 9150593986731289870426) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007363) (lf 828755799051681800) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 4362280977) (lf 1144008871808679980) (lf 4362280977) (lf 4362280977)) (node (lf 117111747289221) (lf 1130512367516958732) (lf 117111747289221) (lf 117111747289221)) (node (lf 111830139851395718072385586) (lf 882782497342357516) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 100064618266664))) (node (node (node (lf 11074084997) (lf 981896878281670732) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 837769593363054646) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1130507971215212582) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7305766419586253045782) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 1026904284635660312) (lf 1433735) (lf 1433735)) (node (lf 135801968320663) (lf 9372062987713613070400) (lf 135801968320663) (lf 135801968320663)) (node (lf 761947) (lf 1130525565817438282) (lf 761947) (lf 761947)) (lf 3350935)) (node (node (lf 12416393367) (lf 1144034160575987752) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866543) (lf 1130480481410842632) (lf 140200551866543) (lf 140200551866543)) (node (lf 13208400242012121219110) (lf 7453367386077380771848) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 12013887651) (lf 123157785346106) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 134702523645972) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224480056518695862450) (lf 6125012668180596998164) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 11543863340))) (node (node (node (lf 1368199) (lf 1026943867054456843) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 1116992771199942710) (lf 4228243495) (lf 4228243495)) (node (lf 2023647) (lf 1130511270018580522) (lf 2023647) (lf 2023647)) (node (lf 3293453) (lf 891813891624452122) (lf 3293453) (lf 3293453))) (node (node (lf 1204243) (lf 9371972893730832941080) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 123152416637000) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701855) (lf 5534689829625983565832) (lf 69825498701855) (lf 69825498701855)) (lf 3440973)) (node (node (lf 981886983952621706) (lf 8264961094718503436332) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953567420) (lf 1130507969201946632) (lf 12953567420) (lf 12953567420)) (node (lf 59930565173323) (lf 6051207673089068548108) (lf 59930565173323) (lf 59930565173323)) (lf 3383707)) (node (node (lf 56628540153895) (lf 13690830920) (lf 56628540153895) (lf 56628540153895)) (node (lf 981897982156300426) (lf 134702523662358) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040055) (lf 7231871355800711905300) (lf 2040055) (lf 2040055)) (lf 12482723851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1103489671180615706) (lf 5302214727) (lf 5302214727)) (node (lf 2056411) (lf 7453367392674450538516) (lf 2056411) (lf 2056411))) (node (node (lf 1400971) (lf 100065759117336) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 1008908578226700346) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 134703329247300) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 101166210220070) (lf 3277089) (lf 3277089))) (node (node (lf 83572884127876) (lf 13690830888) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 9150593979034708475980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 828752500516749320) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 10671579287) (lf 8265123224305089069100) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 1130493675819008012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503516619794991923246) (lf 738667307924226060) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 918817895927611416))) (node (node (node (lf 1089541) (lf 981886982677020730) (lf 1089541) (lf 1089541)) (node (lf 837764100167843978) (lf 136354743648356) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1679505) (lf 1130507971080994852) (lf 1679505) (lf 1679505)) (node (lf 14093884496544902529086) (lf 828753600967917590) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 647199) (lf 7084387477402337886232) (lf 647199) (lf 647199)) (node (lf 101717107957927) (lf 8486457142587358347328) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 1130514570298343492) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 111063023042608) (lf 3309873) (lf 3309873))) (node (node (lf 12282159251) (lf 125351037042728) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405495) (lf 1144034160576118874) (lf 106115691405495) (lf 106115691405495)) (node (lf 13134604257418382426180) (lf 855758700152225800) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506539)) (node (node (lf 2617548835) (lf 112162400469046) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 137998105427980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007251) (lf 891813890684928012) (lf 2007251) (lf 2007251)) (lf 105562176487464))) (node (node (node (lf 13221601413) (lf 112159515033676) (lf 13221601413) (lf 13221601413)) (node (lf 95119165653132) (lf 864791191127326774) (lf 95119165653132) (lf 95119165653132)) (node (lf 12544308438262509879364) (lf 1130512369261789222) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3449251) (lf 6272631660065350516762) (lf 3449251) (lf 3449251))) (node (node (lf 1695919) (lf 8412634115505134338072) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 1026932871938015304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 138003608354910) (lf 6241820749) (lf 6241820749)) (lf 3195205)) (node (node (lf 12416393353) (lf 102266124582956) (lf 12416393353) (lf 12416393353)) (node (lf 7084410014100092207262) (lf 1130485978969063432) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927)) (lf 3506553)) (node (node (lf 55528357437477) (lf 136351925076026) (lf 55528357437477) (lf 55528357437477)) (node (lf 50032947060803) (lf 1103490770289606676) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 7010456383720266088468) (lf 2040053) (lf 2040053)) (lf 954857688062918700))) (node (node (node (lf 40134926082057) (lf 1144037459110920203) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226795) (lf 8412580091001303466042) (lf 12819226795) (lf 12819226795)) (node (lf 2023575) (lf 134701583810602) (lf 2023575) (lf 2023575)) (node (lf 3260687) (lf 6272640672762163413028) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 1143997876692402200) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 126450951569480) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 105785658228184424664121374) (lf 666607514862911496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391829)) (node (node (lf 221197) (lf 8264979109117012951084) (lf 221197) (lf 221197)) (node (lf 4765294659) (lf 1130512367248523272) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801067) (lf 7231799293808627335180) (lf 61030076801067) (lf 61030076801067)) (lf 3506559)) (node (node (lf 88859811120685952419553286) (lf 15301640264) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710789) (lf 1130511268676403222) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023655) (lf 747678909386244116) (lf 2023655) (lf 2023655)) (lf 12886040640)))) (node (node (node (node (lf 1335429) (lf 864791188308672523) (lf 1335429) (lf 1335429)) (node (lf 58827831861283) (lf 123159932829786) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1103492969715548186) (lf 7449731143) (lf 7449731143)) (node (lf 1711434936395595868) (lf 8191246162823429537812) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81000834017446539126980612) (lf 112160387203096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 1144016568390074426) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909905947) (lf 134705074077790) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 891813892429758502) (lf 3309863) (lf 3309863))) (node (node (lf 116558232961156) (lf 868392) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953559213) (lf 9371981929517390020684) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 6272640657369000624136) (lf 1843421) (lf 1843421)) (lf 3424613)) (node (node (lf 14966579351) (lf 8486511174787770613804) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 1130496974353940492) (lf 55530505183301) (lf 55530505183301)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947)) (lf 1026904286984699928))) (node (node (node (lf 4630585349) (lf 1144016569262653498) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 139653412798566) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1130525563267301412) (lf 6107603027) (lf 6107603027)) (node (lf 140204511772862) (lf 882787994900496406) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1187975) (lf 7527136356769936703512) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 9371927879724791709760) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 138001863524420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522871) (lf 909835988728627270) (lf 3522871) (lf 3522871))) (node (node (lf 1677910037) (lf 1008918473160097832) (lf 1677910037) (lf 1677910037)) (node (lf 106115691372719) (lf 9372063007504822370404) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789637) (lf 855785093397463048) (lf 15369789637) (lf 15369789637)) (lf 3342703)) (node (node (lf 6644129827) (lf 126456051843126) (lf 6644129827) (lf 6644129827)) (node (lf 1026937276964839556) (lf 1130488178797658132) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023635) (lf 6272568606372032331796) (lf 2023635) (lf 2023635)) (lf 119856096297000))) (node (node (node (lf 7231862348606289805445) (lf 1026937272333533268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 1008906378532159542) (lf 1433647) (lf 1433647)) (node (lf 14295916741) (lf 1130525563401519142) (lf 14295916741) (lf 14295916741)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 139277) (lf 9371864807339775852568) (lf 139277) (lf 139277)) (node (lf 136901614297241) (lf 1008922871206674504) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832853205) (lf 6124949611188743929864) (lf 14832853205) (lf 14832853205)) (lf 3260743)) (node (node (lf 6107389979) (lf 116559775957036) (lf 6107389979) (lf 6107389979)) (node (lf 9371810785588483047582) (lf 1130493675550572552) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1108012517094375590) (lf 828743704692031500) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375485)) (node (node (lf 125355869642914) (lf 116561118134336) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 137998642298900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 8191048004439824875540) (lf 8523817079) (lf 8523817079)) (lf 94567060553772))) (node (node (node (lf 684626317392527492) (lf 1117019160485757030) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737416605737) (lf 918836583665827898) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568218308758) (lf 138001460478000) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3211543) (lf 828755800930730020) (lf 3211543) (lf 3211543))) (node (node (lf 10403111059) (lf 918828887084204072) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559987) (lf 8265096220299510841420) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202833862875) (lf 7453151213295266594824) (lf 140202833862875) (lf 140202833862875)) (lf 3539285)) (node (node (lf 1279072873453092876) (lf 864785693569187884) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 6644359235) (lf 1130525561388253192) (lf 6644359235) (lf 6644359235)) (node (lf 109412288167125515646877738) (lf 675616917301673996) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 102263909990407)) (node (node (lf 127005875298467) (lf 17046683720) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1130514567211335702) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 206716307161204) (lf 101165002260500) (lf 206716307161204) (lf 206716307161204)) (lf 14227767307))))) (node (node (node (node (node (lf 548869) (lf 15033524320) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 126457528238156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 1130493676758532122) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039993) (lf 855785094202769428) (lf 2039993) (lf 2039993))) (node (node (lf 1138699) (lf 83569997578264) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681310224) (lf 918836585679126586) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1843353) (lf 134703730999344) (lf 1843353) (lf 1843353)) (node (lf 3195163) (lf 855785095276511268) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 94565113888808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399583387) (lf 9371900864724097204300) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070927) (lf 7305586267904576503816) (lf 14967070927) (lf 14967070927)) (lf 3490139)) (node (node (lf 778271) (lf 8043699245025388494892) (lf 778271) (lf 778271)) (node (lf 14161584323) (lf 666609718919331852) (lf 14161584323) (lf 14161584323)) (node (lf 7315693645) (lf 828747003226963980) (lf 7315693645) (lf 7315693645)) (lf 83565568262155))) (node (node (node (lf 1204363) (lf 1008906381418037302) (lf 1204363) (lf 1204363)) (node (lf 96218878664867) (lf 125359358771296) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893198023) (lf 1130494776941264932) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 7231817313704694988822) (lf 1810621) (lf 1810621))) (node (node (lf 918813498284261508) (lf 126454038577176) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65425170161703) (lf 8265060184905422045248) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357895706) (lf 1130511271360757822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244331) (lf 882796793812254758) (lf 3244331) (lf 3244331))) (node (node (lf 84022336846697872777953286) (lf 102261695397928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 9150611997831264501844) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504023779) (lf 7305658325498614562824) (lf 15504023779) (lf 15504023779)) (lf 3408231)) (node (node (lf 794649) (lf 9150620983040286703660) (lf 794649) (lf 794649)) (node (lf 125907840311491) (lf 1103489670241091596) (lf 125907840311491) (lf 125907840311491)) (node (lf 811091) (lf 828755799320117260) (lf 811091) (lf 811091)) (lf 94560953106443))) (node (node (node (lf 4630814725) (lf 125353386082376) (lf 4630814725) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 7527109351664846848054) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794259) (lf 137999849750566) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 999900282413105174) (lf 3195139) (lf 3195139))) (node (node (lf 1433739) (lf 954846689523990552) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 9371981922920320254016) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 134703462858822) (lf 6510321755) (lf 6510321755)) (lf 3244351)) (node (node (lf 10268893333) (lf 1035947767908483112) (lf 10268893333) (lf 10268893333)) (node (lf 105015911309487) (lf 138002266234954) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808365607) (lf 101164197462024) (lf 61029808365607) (lf 61029808365607)) (lf 3473779)) (node (node (lf 11476983971) (lf 12482838586) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 1130496974890811412) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795)) (lf 136348502523944))) (node (node (node (lf 581639) (lf 1026940568519524363) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1026920777712959542) (lf 3154468903) (lf 3154468903)) (node (lf 1728711) (lf 134702523826218) (lf 1728711) (lf 1728711)) (node (lf 3178765) (lf 882790193923751962) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 9150593950447406153752) (lf 9731940489) (lf 9731940489)) (node (lf 1116998273120780440) (lf 1026940568519524424) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1008927827197329612) (lf 7453115184498247565320) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3195211)) (node (node (lf 120409073868947) (lf 11543593004) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421881) (lf 137997836484616) (lf 106115691421881) (lf 106115691421881)) (node (lf 16644882660) (lf 8191020978444014092300) (lf 16644882660) (lf 16644882660)) (lf 3506557)) (node (node (lf 1368103) (lf 12885770304) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1130496975025029142) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 6272640663966070390804) (lf 7986798647) (lf 7986798647)) (lf 1144008872681259052)))) (node (node (node (node (lf 286739) (lf 1106026) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 119860995244116) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738445) (lf 137999044444186) (lf 14832738445) (lf 14832738445)) (node (lf 1007707) (lf 101165002768404) (lf 1007707) (lf 1007707))) (node (node (lf 614411) (lf 8412490000317058220056) (lf 614411) (lf 614411)) (node (lf 3691405331) (lf 981886980462428218) (lf 3691405331) (lf 3691405331)) (node (lf 16711852185) (lf 16442572848) (lf 16711852185) (lf 16711852185)) (node (lf 3522845) (lf 101166076510244) (lf 3522845) (lf 3522845))) (node (node (lf 5704425477) (lf 12482723880) (lf 5704425477) (lf 5704425477)) (node (lf 9224227824150620029098) (lf 9150566957436944203852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587343) (lf 6125057697579801018376) (lf 17114587343) (lf 17114587343)) (lf 3342687)) (node (node (lf 4228112407) (lf 9371864818334892130348) (lf 4228112407) (lf 4228112407)) (node (lf 15235342531) (lf 1103466580496564236) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 7453178237092054122508) (lf 61030076833871) (lf 61030076833871)) (lf 10201686040))) (node (node (node (lf 1597587) (lf 864793387331960843) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 139653010145376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1843407) (lf 137999715532836) (lf 1843407) (lf 1843407)) (node (lf 69826975227967) (lf 7231862349700968775702) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 253969) (lf 6863008534118911098904) (lf 253969) (lf 253969)) (node (lf 11437512784544503578646) (lf 8043735284817523802176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 138001460871230) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178801) (lf 104465953177648) (lf 3178801) (lf 3178801))) (node (node (lf 10268893331) (lf 1116998268757737512) (lf 10268893331) (lf 10268893331)) (node (lf 96111964126363120197550110) (lf 1035947768177016922) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 7305676339897124077576) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 6510092313) (lf 9372062976718496792620) (lf 6510092313) (lf 6510092313)) (node (lf 125907840311429) (lf 1130514566540247052) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023669) (lf 891789696731316236) (lf 2023669) (lf 2023669)) (lf 100059182333963))) (node (node (node (lf 13221568645) (lf 1008918476045942860) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059277) (lf 9150422830154240180278) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1103489671985922086) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 8191210135125922136086) (lf 3260675) (lf 3260675))) (node (node (lf 1695879) (lf 1143997876692123672) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 954875276826345544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 134703731294282) (lf 6510321749) (lf 6510321749)) (lf 3440961)) (node (node (lf 101715094446217) (lf 1117015860944044072) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200551866527) (lf 1103463281693196296) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504007367) (lf 909801898902110216) (lf 15504007367) (lf 15504007367)) (lf 3424633)) (node (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (node (lf 180324806475784) (lf 138001058529300) (lf 180324806475784) (lf 180324806475784)) (node (lf 991349) (lf 6272586620770541846548) (lf 991349) (lf 991349)) (lf 819749699509993516))) (node (node (node (lf 1630343) (lf 123152416636939) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 1144014369366818870) (lf 7449468967) (lf 7449468967)) (node (lf 1826967) (lf 1130512369530224682) (lf 1826967) (lf 1826967)) (node (lf 3162383) (lf 909828290133966874) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 1035911484293300248) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 1035953265466703944) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451407) (lf 5682263782215928414216) (lf 69825364451407) (lf 69825364451407)) (lf 3457357)) (node (node (lf 981886983751221386) (lf 8412535047308448284716) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953567416) (lf 1103489669972656136) (lf 12953567416) (lf 12953567416)) (node (lf 59930565173291) (lf 6124994649384040972300) (lf 59930565173291) (lf 59930565173291)) (lf 3408255)) (node (node (lf 56628540137507) (lf 14227767368) (lf 56628540137507) (lf 56628540137507)) (node (lf 981896882577490058) (lf 138001058545686) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17114783975) (lf 7305658332095684329492) (lf 17114783975) (lf 17114783975)) (lf 12483387450)))) (node (node (node (node (lf 1106053) (lf 16644137080) (lf 1106053) (lf 1106053)) (node (lf 32438613270563) (lf 14227947604) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989323) (lf 1130511268944838682) (lf 6375989323) (lf 6375989323)) (node (lf 2056379) (lf 8191237155624174780436) (lf 2056379) (lf 2056379))) (node (node (lf 1663115) (lf 102264782405656) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 9371954898024021098554) (lf 12282388627) (lf 12282388627)) (node (lf 52233044189211) (lf 134703463465030) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162407) (lf 882796790993518630) (lf 3162407) (lf 3162407))) (node (node (lf 954846693886673028) (lf 14227767336) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 1026932872340865100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 193520556818524) (lf 7231862342004387381256) (lf 193520556818524) (lf 193520556818524)) (lf 3514795)) (node (node (lf 12819095707) (lf 8486484153190006341676) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 1103473177566429196) (lf 1613893) (lf 1613893)) (node (lf 13503584176538449985582) (lf 828752500785184780) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 954846692946640920))) (node (node (node (lf 872488965) (lf 1026922976333217803) (lf 872488965) (lf 872488965)) (node (lf 837765199679471754) (lf 139653278580836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843345) (lf 1103489671851704356) (lf 1843345) (lf 1843345)) (node (lf 14093884496544902398014) (lf 7231871356900223533078) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 647215) (lf 837753100688637976) (lf 647215) (lf 647215)) (node (lf 101717107957911) (lf 954868681233039424) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 1103503967650562116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359031) (lf 12348932144) (lf 3359031) (lf 3359031))) (node (node (lf 12282224791) (lf 7114129448) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405487) (lf 9372063005305799114848) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604257418382426148) (lf 882780298319101960) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3260783)) (node (node (lf 2885984291) (lf 116560447045686) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 1103464382010146836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007219) (lf 7305766414088694906892) (lf 2007219) (lf 2007219)) (lf 112159514787880))) (node (node (node (lf 11074183301) (lf 1144026464867303500) (lf 11074183301) (lf 11074183301)) (node (lf 103365704237196) (lf 9150449851752004452406) (lf 103365704237196) (lf 103365704237196)) (node (lf 12544308438262509879316) (lf 1103492970520854566) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3482023) (lf 738675004505620506) (lf 3482023) (lf 3482023))) (node (node (lf 7600842271574581133446) (lf 8486421091800106762264) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 112157300195400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761941) (lf 5460866824533992112136) (lf 761941) (lf 761941)) (lf 3162439)) (node (node (lf 828746454143238280) (lf 105564659515436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371810785588751548590) (lf 1103466580228128776) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15503777959) (lf 6124985642184786214924) (lf 15503777959) (lf 15503777959)) (lf 3539321)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979623499) (lf 1130512368053829652) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007269) (lf 7231817312605183361044) (lf 2007269) (lf 2007269)) (lf 981879286095626284))) (node (node (node (lf 79790579942186610048679940) (lf 125351439925259) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226791) (lf 864793390150582330) (lf 12819226791) (lf 12819226791)) (node (lf 14967005383) (lf 138000118693930) (lf 14967005383) (lf 14967005383)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 11543085096) (lf 10403094675) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 136347495776328) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913288357932668928030) (lf 828743704423596040) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424597)) (node (node (lf 761883) (lf 837764095804915756) (lf 761883) (lf 761883)) (node (lf 5033730115) (lf 1103492968507588616) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 7305586270103599759372) (lf 61030076604459) (lf 61030076604459)) (lf 83571943604235)) (node (node (lf 88859811120685952352403462) (lf 15435874376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 1103490770423824406) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 765693303735009300) (lf 16577781943) (lf 16577781943)) (lf 1105992)))) (node (node (node (node (lf 1597573) (lf 864791193341919286) (lf 1597573) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 125358956118106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1130514567479771162) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 891794097462362132) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743109) (lf 116558433779736) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 9372062984415078187066) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 138003608961118) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 909828290939273254) (lf 3326247) (lf 3326247))) (node (node (lf 116558434312324) (lf 16643981352) (lf 116558434312324) (lf 116558434312324)) (node (lf 105565801365676) (lf 1117004865827848268) (lf 105565801365676) (lf 105565801365676)) (node (lf 1859683) (lf 747672308155727880) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 14966841503) (lf 1008900881645305900) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 134699570036748) (lf 55531042054213) (lf 55531042054213)) (node (lf 974931) (lf 7231871351402665394188) (lf 974931) (lf 974931)) (lf 1035911486239457304))) (node (node (node (lf 1409392645) (lf 1144019866924613639) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 16643981418) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745107) (lf 137999716040740) (lf 1745107) (lf 1745107)) (node (lf 1148555360443547838) (lf 999881586956959766) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1302673) (lf 864774698452910104) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 1008911876761583680) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1103492972668338246) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359035) (lf 999907981276201030) (lf 3359035) (lf 3359035))) (node (node (lf 13745439023113) (lf 1026932871938015272) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691372703) (lf 1144050653250650218) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789605) (lf 882806691161735176) (lf 15369789605) (lf 15369789605)) (lf 3482023)) (node (node (lf 11208532131) (lf 12214681654) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1103472078591655956) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 828744804740546580) (lf 2023603) (lf 2023603)) (lf 123154362794024))) (node (node (node (lf 1105927) (lf 1026937269984591883) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1035927976699035702) (lf 3288719403) (lf 3288719403)) (node (lf 14832804037) (lf 134701315375142) (lf 14832804037) (lf 14832804037)) (node (lf 3211529) (lf 7305658335394219212826) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 9150566928849641881624) (lf 3288473613) (lf 3288473613)) (node (lf 105565532897432) (lf 1026937269984591944) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832853197) (lf 6272523563778688778248) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 50031738740763) (lf 119858310889516) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371806279240076607646) (lf 1103473177297993736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892581) (lf 7010429357724455305228) (lf 1892581) (lf 1892581)) (lf 3391869)) (node (node (lf 1026915284114751620) (lf 119859653066816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 1130488178931875862) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 693635713857699860) (lf 8121147495) (lf 8121147495)) (lf 94567328989228))) (node (node (node (lf 684626317392527492) (lf 139647305891946) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055115281) (lf 954865381221662778) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843413) (lf 134703328297008) (lf 1843413) (lf 1843413)) (node (lf 3227927) (lf 7010528450110397169700) (lf 3227927) (lf 3227927))) (node (node (lf 12013723795) (lf 981879282806915112) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559979) (lf 8412670172889455689804) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114603743) (lf 8191020976244990836744) (lf 17114603743) (lf 17114603743)) (lf 3359067)) (node (node (lf 1302559) (lf 9371810775139363586092) (lf 1302559) (lf 1302559)) (node (lf 5570650179) (lf 134699302109192) (lf 5570650179) (lf 5570650179)) (node (lf 109412288176132714901618730) (lf 6051225687487578062860) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 112159246352395)) (node (node (lf 127005875364007) (lf 116561923440716) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601103884) (lf 1103503964563554326) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 206716307161204) (lf 882786895388868628) (lf 206716307161204) (lf 206716307161204)) (lf 14630469643))))))
set_option maxRecDepth 524288 in
private def p31626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8da321c15b187e3df47bb8c610c8608345c089af80d20124040464382b630fc63081b500ca05b411c86210c2e184c32180af016605fc648825304ea0d7c1ad8983853e0d8478646439922056c61f8c61036a3df4048816d0472188430b825304ea08dc0168f6d1846022c32180e506b1190e30b82751efa024411b80231eee104c4d380d7033e33521acc26100ca185c30980b91eae19cc1b0864d06ae1a6414f81f082b73df47bb816d0472185c309824d00a631dc648808d04be056c065817f033e066c0cb8cd5180a308c4d3806301ca02e4339864d0d323cf463083591eae3d6c1b0829f06ad0d661078b8100fa04ec4d7415b8c42185c309815b04ee0d7c1ad82b906e1056e7be816d1922260c5c080e3049a31dc63081b900ca3e147b08c2300a63ddc04880a704be023411c86170c260d641ab836105021abc322840d080a190c3518cbd19a2087c01e837702b600527c3c4330d2d260e7be8f611846014c7bb89829f0b3d846118f7d1922014c7bb8f3d18c2083c5c08983994601a403e814f13053cf60368277037e3cf41004f838312049a7b5c6450cf604a21accf7d02da3244107824d18ee06e412f829f1ed60d62786c2811e1a07c27c0c7590d2d3dfe034807c9efb3de40b64f7b8eb61a1a7bcc6210c2e095c12d809504ea3d8a7bbc16d0c42185c05d80c101d2095c7b8c25b1ec7070411b46d78eb21b5a7aec75b0ce105b60b68ca2935f03cc0318f708dc7188430b86130dc5086e4d7817501222ed20b6cc911de631dc10d823b187e08f45da80530122097c30b86151eba3dbc5c080a5017e1f940b6829f05760ae46118c0518c203cc0dc8f629eeb03cc7b9c0b91ee319cc326867f02513dbe029809101ce02927b6c1971e853dae03281f10d2e191432e80e31eba3d8c0a0800300ed3d9e0a7807c9ec701940a0820f024e07c47a7c6810e721a6a79fc12700ee16c633d84338eb2197210dcca3192210cc10d85b10c2e184c0ee8c3f041631847a782b906bd10ce2198f3e9e9f086c2d8827718c2324410581dd187d3cfe30a87d7017e065c7a74ef38c2e079604a81e491ff10141f648f9812e3bca3d4c6510d3910ce30a85c30b72067c0cd8432843718542e185b911fe3cfc10d819f0867065c66a8c23093e334410ecf1308f9086e483861711f21ea47b18c77043608742d889630b02148c3d287a70c2a23fc309890b1eba0c84219835706b60a7c13b8c61192207c434c864d0ce63d9c7b4c0e501713d9e30489a707b218e42bc8f518ede1cbe3b0872e88670d84483861711f21ea47b18c7704361e943d3861511fe3d743098c9101ca3d5c20989a707b23d4466a8cd10a2610cc1f64f3f8c2e23e43d4861511fe066c7ac8f3e9ecb1a7405c86510ced3d6630b86151eb13d8e30b81e584ea08ca0eec1dd003a07927b0c6170c2a3d7e049816c9ebb05fc30b86150302060c6118c0501263d627adc1b903e10d661ac8c049eb303f40b84f5785023d5605c86af1ea71d643374f518c2e18544d7816d18453d3e61189af82e605d45ee8bb51353014405249a78c2a106c20b8cc91e2633424c1c17317b91f9630b86130fc302fc060835e8e5301b413b8657837e080232ac461023516c62d88607194516c632b8613135e26ac30483210b622e04484855f134e14942f187e10e5219543b886348fc33d3c2a645b18fc216c431086170c261f9232bc6130c120c847a686570bbe157c4d447e5810602040aa80bf0dc7030432dc37106b516c62e085b1009a013c2a14657864218247a68613130626b43f285fd0e961d4c32d86570e4a1b8c2af890b135214942a68f4f170217042d883d101d60e5c040804d0a853d3e1078c909e9b177479d86349e97007c01881da9e93013c7724f478c6a3d163b5865b0ebb1d7430e4f438c2e18547a0c09302e13cfe0ae8c229d9f17747674f3d8572328a1acc2bb19450d5e1ac80d106ad1af6069835a8cb3196435e41cb8392072c2e64f3b8ed6196c3a585fc9e7304c416a4f378bbe17f279ac5dd1e593cce3a786550d9e0d92798c1c500653cbe2f286368d6f1db435b4f2d8c1618da795c4df0c511d163a285ac8def1d4437b4f298c2617a431e4f278de61bfe3b686fe9e4b12942d687030ea21d12791c5cd1e4300b401785309e3f09d41174f1d84e608c2389c5170e9e1d443894f1b803600bc1da4f198382092c1174f1786760c4278ac47b08ee041a776c38b1dd93c4e04b842707160fc2788c115005a0782787c2831e1b1a5c3ac86ae862b185c18d83149e17185c18a46c58eb21b12784c6131e0f0c743144f0580de17d41e54f038dba3c0639c86809dff01bc2138efd8796154e2a785530b993bee06480cf00653be62e8853b1def187438e87510ec507160e181c50b993bd604b8b7d1de710a41f84ef18c26185c54e4eef80d20202776c097084e0fa2775cb79093e2df2770c097070a3b82774c4231dcf01bc1c183ca9dcb01a407580809dc701a4075807e9dc3100421083e89dbf132c30783d70b063b76251861d0dfe3b6e3b6875c9db3173c2ff85371daf1d3438dc7610e353b5627186289da7183c26583d709513b4626384a49d9f17fc31a874b1d9b1db43b54ecb820a05aa301c5cf0c053b262e785e10c011116221844500653b1e308828b06460bd2104c1c704e608222fec5cf0bf9) (ReplayFast.packedGroup 6 0x2f9c0a080771112221c002858d03e53fbe0328265017219cc32686990cde19143578fee9fe3025413a8617046608dc11c81b306b13fbe30b86131eb60a7c1ab8361050d3fb60328f5b03ea152c6374feb8e921a627f4c0f31f213f9e105820f16b92f1e121823d185510ce30b861303360aec3f2835f018e035413a80e517de3df40358433181a053409c80f502e62f1a5ecc7490cc110ce5f78bd91fce04ec0a4814516b23f945de84331fa53f9e5f7806b0c2a04e400d802f01ea01f41f88bbd16b2307c10781430aee221a5ecc06b0c2e18540a68139003600bc07a807d07e205cc5a88bd9041e15dc493815d12913f9603282650c2619bc34b80b9083210747f1820f1f62163c2c989509fc718545bc8f1316e93f4e032820f1fa53f660b68fd900d6066c5f782bb18123f9409c81451fc53f965f78c0901ea3f8e0b98bc49fb305b47c9cf9301ca2f940c18fd89f27185c043808b011a302462181971f253f660b68be500c6056c7ef8265017219cc326867f1fb204ec0a0813d16c22f14041c0690096020a7eccfd91fc3018c0944fdf8c2a106420e8fdd98b23c4c62a4f9180c63e427ecc0ed01e63f6235fc76d0d7d3f6e07180df11fe2d327eccf6d18113f5e30a80971e260fb42028bac9fab08ec5ca4fd3807201da7e8cc590a963302334c75b0cd13d567aa82829e8b18546048c1f0a963c4c60d4edb8b5a187476d87408c6f3d1431b4fcf8b9e3d1479a4fcd975a11ec5d94fcb811e0394032847b18e6185c309818d1f9602e47ab867306c219341ab8699053e07d27e5c19b08f631cc24f818d011e019411c8fc90172036407180df16c63e745ce4fc98472023c03286170c2619c433986490c9a1b9c34c81f503e60a7c00987e506be0f7406383f3013602ac5ce4fc78eb61a927d4cfa90d313f160328fb09e1f31645bc8fb101c63c3a7e1c66f0eb2199a7e0c0df04860a0a7cec0911f3923fe21088fe9f7f106420e8cc08ca71b8405c86530cf1001e34b869d0c8a194432e86df000d3ef63268fbb8ce602e27dcc0b90cde19cc322864d0cba1b6c003c00700f53ede3a486da9f6b01940338c549f6706cc11b4fb1837207ca7d7cc851f5b152c7d248ff8122185447f4fa586f20f227c9cf4304ea00b411b4f8d8c2a106420e8f5999123c4c6424bef81263d6232dcf13198905b60b68f791de6056c32d8bef18d131ee07680f31eda30325f7c15b02da196c13b806d0c42185c309808d18f60dc41ab835b053e0b1c05f817f033e065c5f78f931f4a04ec09e807d00962f3a7c5c0770006049a485c04d1ddd1e96309890712161e942c88f569ed319a43ad86b098f7056c0b6865b18f53cf6025807c9df7025c64dc42101ad196e7bc8ef304ee01b430b86150c260ae41ab87e506be08041b080c501a605fc0cf8197003a00c40d981bf07e2196c64d8c0f02ea2e8264dc0631efa3bec64d8f69047608f45ca4c9b84ca018c61d8c1f199a3cf4072841f19363dd409e8bd89df72e74494c1751819196e0cd80c51de624a45f3416d84ee01b477d81bf1f1a3bec13b815b0c42185c309865b1f1605fc0cf819b032e0dc41ab829f02d93eae7d580b89f473e8c05c4fa78e9219fa0b6c09102da3df463d8fa700a601b403e813b1f2709945f78c1100c603cc07281271f263eae33f8fa98e9219ca7d3cf7d17de3e965b5806304ca038c6088f93028203cc7d1c6751f433c040934f8b84ee196c77d81bf012201b430b861306be035c16382030aae3e2a7c8c0b90ce6193433f812c9f17170c2dc842508f93e1605c8677050a1ad632886b4800f001c1e24f7d811602346064f67837e014c0ed4efb84ee02440b6806d02b6188430b86130b8a170c1298f671efa0d6c1af836105720b1c32d80d71ec23e147c881071f1631a45f78c7b182209ac0c48efa9f3f16344b24efb8116104c04885c30b82018c7ab80e316d60124210842301523bec20683949f3730340c48be69f1731ec7c58c329f2302444d44f8b847631a27c4c7590cf53e1630982770c2e0d7c15c8f8900923e127becf670c4209dc048816d04a601b40ad80bf02fe067c0cd81971f1602341358f9b1f22080415c8f7d1f3b01240524f9b80da30bc5f08c07187a039420f8f75027604f40a08bc116ba014403e4f99812205cc052805117813e460ad8277012205b47b38f8b04d602340cb819b033e05fc05f862104a618547c88c0f17d6323420f8f9716ce01240548405191215dc24f89489eeb018c7ba4f9780c600ec07081411f2b01dc7a9c0b91ea619727c8c15b04ee02440b68f671f16066c0cf817f00da08ec7c680e504d602347c886af0c8a19bc7c9cbef193e018c20f80b89f2309ac1414f8f84ee01b47c6c2b904013e2e13b806d04020ae46344f678c4209dc048816d04a600747c480bf01491a2639c86889937084411d8f6919363d9c5bc4f6984d6023420c857704421a9432486711ed13e263108277012205b412986170c260d7c15c865b01493e166198f7d98f608445b54929805a3db4018861501a6067c0cd83f117d62f845ef8bfd180208ec2bb849f1331196e31086170c2602fc32d49258c2e184c10c89290b1a24927bbc613120e242c2c689049e7b09ac0468c891876333411d80e5083e3d5a0b6c6171e79056e310861702da3df4048815b0c8609dc1298f3d838e)) (q (ReplayFast.packedGroup 6 0x19aa5dcc0f3024d1e1e178821e8e9f00b40b746cf811a087a16ec64905ba0d947f986cf03c22fbc2e285b91772032c068819705b2157c101466d8b9e3fd216ec64917de0b740498ff300e218842e285b90cda1e1c3a782d9200e094a3a7c621032e164c13a825285bb0b743248ff3123a01c43a7866d0f0e0b6c7b682b9184e083c6174f6d986a26b4617827d13cd1d3e3248ff306ca076c367cbef0b8a16e401681bf1eda0b621b2c0930c2a185c7fe42dd9fca0b742e7891d042219247f980710c2e3fd43a787510d9e19b43c382db13a6279c1938364a013188412d42dd8c923fcc038866d0f0e0b7451f50078c2e401a3c3cbef0b8a16e40ab878705a54016076816e97733d8432446c18ec21b02336c64911522fbc0a181411e1e2ee2324cff3123a188460790050c922d641078c1118120ae415e8c1306da2f7c0a0866c8c9340143248083177940163248bbd02a630423d3c65d0eb219ec095466d8c26185c45b464d8e1a19b2324cc0f0212192c0728ff30c92304409d829f123a05340aa8bdf0c9a2d6403187a70422083c33d8c0718121d6402982b9037e1abc60981db04c60d8c11c8284916f23d445b8327117d19263248c110c0e0ba2324cff3123a30444548649180e1884607820b18120ae41b64649982204243249004a00f071c1398236a00b18841b65003841e303a800c3cd182d17fe2ff861d0e9a1d843af46a18e7e1a827ffc55708f93ff600d816e9ff31ce433a4ff3937e3fe47f98613065a29027fdc60705c93cf605f80cb1e7918062e786009ff3185c4e94ff38c2e274c7f989be9feb17742ff4fd99fb2311a380c7610e013fce7f28ff5147e18247fc8f2f1fe61dba7fcc615144213ac2428a2a9feb179430485cf0bfe1d347f9c7610d822f1a324cbbd027a050c5ef8b59009a19227f2c61314813f762b18a389fab1d443a74fa18cee02e2778cc1317de2fc2565c5cf0bba1806300843d09921d3422b86f58ec21bd252ac23718d529361b0861714aa29347784a6f8c2e29ba4d6c6130c2e25dc4d6832712f929be53b8a558c262954191832d159529563098a6f064e2952526c32914993dde6558419195d3dbe0cb835e97df06545f74f0f81263bd630a861718f53bae04986150c2e00e45e88c7b81ee05ba5e3c28b065a0bda3b5c76d0ed63cd20f4c1e911ed1b8e6068577183d07a60b681e91896082c1078c3316d6242c05f86e297833bac5ac415f82be13c46104b9184be098462149a980c631cc63d8191025907a60f48fd8910f106c20b8fdc8fcb184c30b819b05760d7a3c3c0f71ed91a9e05f80c51351192e3258b8902e62e42325c17902ea2ef22c9c6130c2e0d7c16d835a886701ac0cd86a683d307a4219864b02fe3d0c01780930c2a2fbc4b3815b1de6164c2bb87870f4b10841f8478783062ff2325c06902fe192c00d864d02921a9e15d81388c9701a4325464980d21922325c64d0c93052415d87e500f910ce0f480b102fe09840328ef30c2a184c30b84331332241c4bb89ad041e3f9c0af84f116c62d640dc8f43044200b400d802f01da03dc35381df1dea2d443a4854116f2192c5b88377008a0052219c1e902fe056c13081e700ca3bcc30a85c10b72164c2bb86490c9a3d0c016801b03b63f9c219464d830606045ef464982b63bcc0f485930aee05fc5f7818103ce18542e085b916b2307c1078f130aba3dda2c9c17f0302060c6068bef17cd10ce7bb854506b315747898f0e83d31e94107815b1de603940f48b630c9219320f4c7a5041603940f483590f0e04ec0ad843304c20194779814f110e30ac5f08bc1011a06e40778fa10b25221e7798887011a02247b78b9c910f03940f483590276056c219826100ca3bcc4438be718f6049c34087390cea02e420c841d1fed221e0268359029e03940f487870276056c219826100ca185430b81b91ede076c014802d02de164c39c86810f4e2ee40bc8b8c8f4f049c07980ef1779164e03286750d3602e42c981f68f4b1e1c0ad826100ca241c3d3859101ca3d520f4c78702b609843098617053e0d5c1b081e90f4e03943d241e98c2e184c14f835706c21f94779820b041e07a4072888716c6242c6154889844202e47ae86a4910f023413080651f0a0a142c886af04421a8e3ac86a28f0f184c4b54651978e3f545ce435986b2191603480eb01090d660ad8fd9086619141ac8649883210747f1435982b63f64219864501ca0194132835916c6023405c8fef0ce219dc32486510d4a1b9c39d87870c9a08f45a68091110d1936032815b04ca023405c86730c9a1a6433886490d4a06e430b8613044215dc7f1854b03ee0a7c7c2836106ad221e7f3808d04ca014c47f8b790aee16542a2854b16ea01bc074842301520f2c1f9837307bd1e1e0dc808d04ca08e47bc82210aee23fc5bc43598c2e025413a8233046e08e47bc824d005a06cc7f38f6d06b2022c5ac464581ca185c1078645012a09d411982371ef2008c01680311eda221c7f8808b0f0e05045ef48878c2a104c20c841f07e23334074819f01ad191610780e500ca184c7fa8ff30826106420e8ff71fca191432e8ff917fa05044448591110d3fe630a8f131fae2fe401b814100ed3fde30a8c711e2631ba7fac08d0f0e05045f34ff3841e039403282650c2602e433786730c8a193432e86991fde) (ReplayFast.packedGroup 6 0x207606980cb0a8a152c1e58bf887033d940f9437f84f6301413d8be504ce163c600901714a208745ef808b168205fc03086150c12184c30b881d17fa127c2bb8b35151e18b417980e1017219c43ad86a50dce08841f083e302ef162c1bf838102ee3b6a40ec21d17be022c0bf80d3018a018430a8f1307e22fe41b983850a962fd41e683c50db61d2433980e10171163e13d819d17ca163c1078bea8b1f09ec0ce819f17e2163c1b18bea8b1f09ec0ce8be514a2067c5f8826d0b8a16e416c8061103a07cc5f5821d17be022c5f8817f0c420db45378c050b1e1d0a528c0d1018a185c0d981b9046e2f9a40ec06104f606740cf8bf1043a2f7c5f280e1103a09b434b87590d5e0a1c80a481d84da05fc06880c50c2e207434b86990eb21d2435786c7065e0bc45f3823304720a045f54a49847208ca443c57718d51d0e137806101c6406234ec7610e8616b2326c64d0d391d3e1078c8c8d031854309861714920c8c1948a908cf71854309861714a22af41968a7284f7221c13d867b02423e4c623467b8e9e05040708061177a19ec34087590e72197435786751dea01dc01a8037007a2e441308286972302fc0628ba11722320277ac0e1043a05fc030820f03d6303c0458ef4977b05fc0a08fa90c2e184c3a7829f06ae18841b8821d00c23dac603812901da03bc5de805702a604527d4c6170282038410e80d1018a01841068b990cba19843ac87490cf61acc7b58c0f04c20a0411c823b046630327b5c17f01e604a25ccc061041a00ec03b4887910e3dac3a748879ed6087413d814101c205fc0308c09189a2ee4443867f173205cc3a48bc50d8e1a9c7d48c4304d23ffe178832e9ed7087413d814101c23dac6048c4d110e2e640b98bc50d4e3ea410e8c09189a310c1348239011605fc0308c4718c23f7c7c24fa9847201841268c47184e098c108803b050201dc7c6cbd90d65221e10e8175181109ee309861706c209ec14f8357110e3dae1528f8d043a304c079814101c205fc0308fa900f23dac32e4fa9817e031401a8037007a2e945c88ca694ab03440628617036606e452a4f8d824208740d08f8d194e0f342358ca89f1b087460980bf018a05cc0ba8bd1174a01445c8c40d014d221e1b086170c2609ec14f8357028231341918329189622e410e8c0902e6054c5e2427b8282038410e817f00c21d3c604808b177219ec34087590e72197433a8887017209ec613803b00ee0844623427b81c202fc062806104f601dc01a803717320294623824d172109ee13d8c46910f221c62e819f189a0d8c62347a78282038410782611e7d1d3e0a080e102fe01843a7808b177219ec34087590e72197433a87a7041e08340bf80d1185e099c77ac0b9105f3e3464847a7828203840bf80d100c23cfc03b826104ce00ec617474f8282038410e817f0e9e3cfc1308c0e8e9f400c10ec0d1018a185430b81990f4e08743a78c5c843b06645f78ff5105e08747758ef4843b18542dc85c3011a023c10e8c709deb3fd40cb817f00c23ffc63580e11f523bd405c4fa99fea407a77acfa902823bd27ffcfa9028203847ff8fa9032e05fc06280610c2a185c0b780ed024e1a0439c867501724096134825f18f93bd67ff8fa902fe018433987490cfe04aa417cff51ffe3ea40cc819702fe01846568c7301c20234134882f017219cc3a4867f1de920be0cc80d3018a185430b9021105e3332810c41919a93ffe7ff8199053e1e9c62e8ff518e6056416e80d301a2032c0628615040200c41f88cd50aee33327ffc7a701a2031430a86171ffe1d3e810874f188540863d38887032e3134070815905ba05fc030808d04d202e433987490db64084811cc590aee3182810c7a7110e034c06280610c2a3c4c1f88c5506e60e141e183cd18a1221e30a8886a03f09c463b501b86c60a1a7ffc29f03322fbc06880cb0b72170c7ff82068caf03440658656a0270f341e24fb38a8a080a7d4cbef0f4e2f947fa8be702b20b7406980c50c2a185c602857717fa20be1f8802f02dd207606880c50c2e3d6c0f88fb317cd1e9e5f781970f4e2fc413680e1105e17142dc81e705b20184310836d17d6083c1b1881d20351e9e070882f02b20b740cc817f01a201843d3820f041a30bc8098739203d1e9e417817f0f4e09b40a08f3f80c23e2c386869d03e2003c0028f3e9f17018433286831f153bae20f89a694cb3ea40fa47a7905e065c0bf80611dd603840a087a700ed292630a86130c2e29941938a48a03f1a040bf901d80c2050409550058e721b2277ac17f018a018430a861702824014093482f832e20bc1528ef5041e31f2417c19717de018431086130c2e2fc4070826d06da40541078363203620bc1968840a0372fbc0cb8bf106c60664600901702fe406605c866f0eb21abc14350178c2a105c20d8bfd1e262fe277ac19700c20a9477580e1028201dc32e87590cf63bd23a7c74f046d3bd60cb814102fe018477a8bd101de04a277ac0c51de9405663e82a517d5404e13381b9011a19d434d80b903ee163c4d38cd4949b293453b4f5d802a02e47ae8646985f185c6178c651ec702547b1501188de31ca807c1c104ad10ce07a84328dc31b343704fc39f8602e2806c053049a07040ed500b8ce202e27fecc6505e231f27fac095200d3e3e0df8f8e9fcb05d45cc4f6d97b2))) (q (q (ReplayFast.packedGroup 6 0x1ce43648cd104d60634178863106620d8c6444c35893e3344775818d0116328c61a8c3a9947038c6444c9f98b23224649c20f1fdd30ee0308617012a401c11b8c59004600c40d981c104de30ec10683810a8a0f2c7e84c8180c23d6c1078c88986b033c064849f19a23bac0c6808b02ee01843098617200e08dc62c802d036607041378c3b0172083401d866f0ce61d643a4865d0d3201dc0f8813b053e04e41af8b47054a32aa5fac06108363ef45fa4c2b81c6036c5d04bf580c21b6c34c83c5079a314464081b9041e07ca5d4c49f031a022c0308a9d18ca3fdc6218c6d01b600dc20d820f079a2ea405c4bf1879a24a25f0c61517c12ebe0ba8bae97c3025c1f8802517c12eb630b8095046e008c5d64743975e095c11e874297c3185404b8bbd07d92eb63108617012a08cc11b80d703822eb25e5c23b03d12ef621a80d6975b03a412d4ba98ce62f6403d4b9d81c632325cac8ff17652e4647f8bb4934f32b45d2849f134d2a766398b9d093e23fc638417781c205da33ccc05195e03cc17881628aeb15d442043db97e22ff41ed897e844719e405c41bd899a0bc430486130c2e15dc24f84a107b62a74111822507be2d2431781bc968f300424f8bfc968b3fdc20c8c76968318546548cad1e26127c6554a559fee127c63944f98c6213e2528c3f307d904a60308141025126b616e86e38dc6308a4bfc57707c51a9e134901e8caf16e42e1847c843b19cc3a486db06e600c403083cd1f660f120d0c175176505de0bb81a1043a05b463e421d834220bc10e41bd837a06ec2c58eda87b709a417880110026058c1ed8224843b08740bb8ff51efa0684632826902fe018405c86750e721b2433987490cfe08740d08c0f02ee3fd40bf80d301a2032c06280610c4232444bf8c8d033a2fac0a080f3024e0a7c0b9817517962e8432b82530d4d25fe7fa8c6504d20bc430a86130c2e18c45488333093e0a7c64483f100620802494c0611f710aa61b9838520020f0a151c2a905463b6a32dcfe917cd068610e81771fea3df40bf80d10196018431081a102da0db42c7865b0472094c12b81bf11fe080c1008557053e210405c8f850ce60d8c3a48c13125219fc0a08bb890833efc664841519a1196e10e81771fea3df40bf8061108205044948a5112fe26b411d865a94a340445f349ad847a25fa494ccad033a2fc2420c21d02ee3fd47be817f00c229444208929047a25fc0ba8c1292ff184c30b83630e8626b47c2897f0b22308a494c21d02ee3fd44944a5180c200ec10880770cc21d243598283203608ec6354841843a02fc4208c071f322e52420c17701a2032c42049738cde02e232dc17712e6067461e865b193d269e47f8caa92e705045c68f6717c11d0e1b182f112e5068677581a08aeb05d47eb41a189d208740bb8ff51efa05fc06880cb00c205b40d0858f017219d439c86c90aea08443a183631f0a08e44208c3f180e30ac31882f1066121060df82030abe07723a1c743186915d605c866f0eb21abc7fa8575203606fc10082bd19251d0e649865b857a195a2c7d02504c631aa2bac0b91eaa19bc3ac86af203631ac11d8c34893b3df460681b9070109ee30a8417083632ac7898ca882ef09ec0cd81770437086c13782711899086e630826d195d05de070827b0336163c10e817f01a20314030861702ee31846118caf19aa269c04580b90cde19cc3ac87490cba1a6410d8c77046e06cc0e08c3f041a2e640f8813b053e3fec651421b843a308c045817f00c2269c05c86710eb61a9405f82f10372087c11c821a82ef038413d819b0b1e087430a817718ba32b4610849d18e60bc42ba8419083a18b632d8ccc8aeb127463981b9043a3084045817f01a603140308615017219c4339875b0e921a9436d82250aee333478983f1198a0dcc1c2854b202632e224ec21d1842022c0bf80d301a2032c06280610c2a185c11b8031036607041f88c3d199a083420c83810a8a152c1e58cc482ef038413d819b02fe018431086150c26107c1b681770aea022c05c86730e921b6c24e862d189a316462386310e8520761b18abc8c5b034440e862d041e0834617481d8c42066c1b680d1018a18543098617036606d452a8237185e18c4638874386c6127c55e462d883e05fc030808b017219cc3a486990cde1d64357862103360db40f8829f0c5a0344062861718d631f41198239050518b6318874306c618b434047438116107c30a8613157a1d0c316c49f191115d6310827b03360db420f821d02fe184c6048c13181e18c4107836310821d0a0bbc27b0336107c10e817f011a05dc6048c13181e083c1b18742893b034c06880c500c2185430b83d307e200c41b98385046e31b462184971fed05de20f80e102fe018404580b90cea1ce436486730e921b6c338875b0dce1a9413d819b01a6031430a81771e260fc41b9838511fe3f9424e817517591276030854b078a0f340ba8ba8892f152c80941778116107c0bf86150c12184c30b8497189a29545a28cab093e15dc5478221166a0f841f182f30c5a05da24bc6150c12184c30b863105e22a441998a9d093e127424b85750ad631645a382a705423b6a1bfc577151d09ee2c7827b043a05fc06880c500c2185c5ef8be51802022c528901706fe2f9c11b803103822f841068c0504de20741c080e317d5) (ReplayFast.packedGroup 6 0x15246428c7d1922062c0af846b09f232322a4cc7d0316022c0308c9104e202e4338875b0dce057c0bb86150c261d3c7fa8c650f4a1b4c2a4474f8e9e2e5232ac0590ca92ea630a8f589353083c4d44b9d88e605846024b95877e16e42e0855d0c2a184c63e8c4719223234318854b16611e9663e8b491921190e10d87a50c852d1e06a80c90c2e08dc11981b304723c325a0c42516822d1c5c88b4906fd2e462118ca896931854309861705e218c45484b47884633225a0c42318dd0dfe30a8617198a31cc66a8f1305e20dfc666454982be022c66a8c730a92333454ec37912fd07be0f78c7294cb299405c4a7784ce3d6a443c615012a221c4344575882615d236cc6d90eb61b9a1f6c09707d9295603080b90cde1d6432e807b000a0e02528c47f0769269e30a8951812e0fc2494c36314ed05860c5808b02c11a5e0bb86150c261a5a493c46b18a91f9604a86710eb6191c33787590cba022c0308617046e007401681b30382309c01d8211002a01dc03d80f102760f345e2865518a109161bc8061017219cc3a486db048906f6138808b0316018405c86730e921b6c6388c430fca31bc23d81bc8fcb01847d6415f82be1d3e0bb86150c261b4e21286978a36144a33bc2a51e7d151e131826d188d06f65f3816181e60a947c8415f8c2a05840af8f13198a06f433b8549195a060466a854704d6107404580610372152c3a783808a9319dc045818b0a9119de06d8b948a93335413586151e26331420e809700c202e433787590cce323447f842106662eca0dec16119aa18540af8f13198a107404b808b18e6401c62e826f0a9615240f78cad031606f22a4c161173906f604b900718ba06f430a8f13198a1d3c49441bd8c2a3c4c66283cd1dc232e20afc161173a058466a8ccd083206f465681ef18e615dc0af854782da31720afc16119aa07bc639808b02b2184c30b8c8d041e25447f7815f124d07be0bb80610c26185c04a900704ea3bcc62e823706be0d6c11c826f0366070414f8361187a08340f886970eb21abc1408c8c837b058466a8419011601840c58271017219c43ad86870d4a1b9c0f78ff5037a31ca0f7c16119aa1064045818b00c209c405c86710eb61a9462e81ef18e615dc17881b9044907be0b08c5d19aa1064045818b00c212642508c8d041e07ba24bc0b90ce60cc63a486db1f5909162a583c883df025413880b90ce61d2434c8b490c12185c7aa8239046a06cc0e0838103e230f42a485470542091476d416182c207bc24b83310cee036c0b689a68cef07bc0b0849706621a9c13580971dd6063404580610c2a02e433787590cce05b463e87e5134d0cce11e86d28663063404582f1168e025c30a833101aa0fc401882691dd6018405c8a510cea19dc31887390e1a1b2439d83330b320a7c036854504092946775826900c202e433787590cce324404b861517221f9611e84210da7294454d449782c22d1c0b081ef0da6295435380970c2a03541f8838506e609747898eeb031a022c03080b90ce61d2436d84970fca2fd42a589a8892f1a9c0308b41189a125c6534a55842a0c8413c49a99fb2312a3f2c6a7195231546498c848da70584198c17708422f820f7c61502c23c4c0bb85b90c26185c2e181ef06623fd4635827706be0b1c23e433183de1a9c0b080971dd60634045861506621b4c06a825d04ea0fc45a08c4d18fa0e142a580e3041e2fc465346d386621b4c0b047a584ca09bc62346d38c2a025c30b87a48d4f056c657433183de0584775818d0116018463b8c4318d609bc35383311f7a1942353cc77188609bc0b080970c2a03541f883851751194633f81770c26185c1af829f13522f9c3f28c6883df058404b8eeb031a022c03086210c2a07bc06a825d07da0fc41f98031003e0dcc1c286a71fea29546368c65007a0f340718a9d0172026433782570eb2199c369809d074a194429981de8d4f05840f780d504ba03343538b4791fe30aa353c5b90c2a0584789809707e20e140178eeb031a022c0ac817700c2170c05c866f0cea1d6439c865d0d92087431888ff02ba0ccc14f847d0272051c325421d80c231846648c91197a083c01e83cd00f507be0b080971dd6063404580610c2a0cc40f7806d1fea295435380b91dc21084636821d07e10cc604b81770c2e036406d8a9d046e008c64d41ef8642086c30a8161012e3bac0c6808b00c2185c05c866f0eb2199c0f783310f4b08dc01887a4953700dc04e43318c6216e430a81611e2617042ae86130c2e2954621854b02ba2a6a0f7c0970116185430b8c77046608dc11c803103820fbc61f83f3080a00ec04e8bb482c3127c775818d0116334461a816118e207bc65582771946327a0f7c49f02c231c461a825d19a23bac0c6808b00c20bc43188c8901c602e433a87390d9207ba0b0cc3504ba127c6688eeb031a022c03082751956322431880e3017219d439c86c902c207be1b1833082c33bac045818d186a0974030849f1912038c05c86710eb6191c063900718b2334413a8cab0c6203540668161187615147e88ee9196a00f41e58373002a07bc2398f91168d30ee05c86770e1a1cec2cc4c35893e334461a8c7104d63bac0c6808b00c230ec65180b89877127c6688c3518e209ac0bb86130c2e19cc3a48699187632ac1af829f190205b462c4c3b8cea)) (q (ReplayFast.packedGroup 6 0xb742e085b902b615747a28925120a23fc7bc413f86b203c405780b3000e02dc0bb80610c26185c6048c0f041e087c04a8ef304ea08dc11c835b06be06cc4c140f182ee3d840bb8007027e05c41ac80f10c2a3c4c00380b700c217042dc8c091836303c107826102b6157420e854b093a1f0c7f840f182ee3d8400380f102ee05c6309861704ee0d7c15c80b7182103c6078813f86b2038c05b8c0e81e30d640038321016e303c60f8c0901e2106435340f1841e02dc60f808f000e3fc410f4007816e001c1ac8c12800f03c40038ff506fe061430a8f13012e02dc0bb85b90c2e170c09f83dd183504fe30a8f13012e05dc2dc86170b8605c412280b700c204fa0b8c0b700c22fbc09fcc0f1efa308c071841d017219cc3a486db08420aa44d34007830a151c30a80f11e26025c1e980b702ee185c0038ba9183631540718bef02e2083c07b813e800f03c430a8f13012e05dc2dc86170b86001c1eecbef048b05c401783f1085211f2003c54707a602dc0308c23181e30247a2841d01c6083c21089a7070a305c1e68a55000e002c0f940f187ba086c1228359016e308c10f8c0f183e306c604808f08320f840c780f108f62f7a1f0c20f01c6025405b80610c2e02e433987490d3211cc5ef82a50da607c2122c24507bb3fd41ac821e83df07bc60243db991231942bb8c90848b086c1ac83bf108202dc6118c1f1812061404780b7181e038c122413f97f22f5c152813f1e7d0dfe812858f18c90d660bb8f60843f02dc4d641ef8aee2f9a0afc6d70cb903c60c7819318022fbc61040b781c2057c0bb80f1082602dc0f7815b02da20bc20e8fdf0e9e2d14107821e83df03c40af86210c2a185c0f7882f06b20bc41b6836314e50d6607886151eee1a9c789841d0ae90cce340867a83df03c40af86210c2a17142dc8eeb105e07bc20e8419168a025480383330aea0db4789847b05b232ac1b1867a8667185431641ef8c4218543538c77012a401c630836d041e0d8c49540f182be1524078815b02da190c0f789a9043f018403886150b8216e43098617124625344a4858d043215dc1ac894683df03c40b6864302b615240af808b02b205dc03086150b8216e430981ef0e9e310c107894d129216344a3855d077e3fdc7e58f9b01723f247aa41ef81e205b4321815b01160184212821f017206340f7421f82ee184c078861701aa0d7c14f835b06c21524211842502da190c33987490ca208743d28c54843b01841078b46837b03cc0c48f9081e315240af808b00c218540c081bd1fea163c05c86710eb61a1c35286e7043a0ccc07886a719523c4c65588870aee25fc1f0801307e6088411c823d174a03a405540f19682163c0c0808b0c2a185c1788a8f106a058c00780f101e6087c11c823d04763f5c1ee83db169215dc1bf847b19810cce10e8181011601842a481bd1fea163c05c86710eb61b9c33787590cce057c30a865b0d4e2a74655809711fe10841998ba48cb708740c0808b00c215240de8ff50b1e02e433987490db619c43ad86a50d0e057c30a86130c2e0bc45478a91106a058c008800f01e2087c11c823d04760f742c683c887bb2f745da8c3f00ae2cba10ec1bd1fea31a40de8ff518d606042a4858f02be188410e868106da19ea10ecff501160a7c15e865a837b06042a4815f0116018430a821b017219bc33886730eb21d6c3a4865d0d5e1a1c35286e70d3208740de83dd195231343538f13041e32ac7d8897f0a8a0ddc7748ca687bb057c10a8b410436060404586150c2e0bc45478163001e087c11e8fd720460604045815f05e2058c00180ed0c2e18544198613152205dc030820f1eb63ec403b829f151a04ec09c8678837b08740c0808b00c2086c05c86750e721c2c338875b0dce15240af81770c2a06f46548b91189a31ac7898bad041e32ac06086971dd2329c1bb83dd07e610e4235851509e632b234bc0950c2e15144cb41bd843a06040458061043602e433a87390e16057c0de8c61124e1f920dec21d0302022c030821b017219bc3ac86af0a92057c30a8613041e06f434b881d129a2a3630a86170b1a2a3c1938286903b2e7466441bd843a15240af86210c2a184c63b8ff707a606f41bf863106da207234bc095017219bc3ac86af0c2e29941c0829f03661a0411a8239050108760c0808b00c2086c05c86730e921a64338875b0d4a1a1c33787590cba15241df8697043a0bc462686a7041e152c7d8421d8b7217042ae815f011618543098617151e2a4441a8163151a003c078858d043e2f7410e8239047a01645da8b2f81d2029234bc21b0302152404580610c2e1a5c6268c6b0d4e083c04a854b132f0e04369c1b3046a08e47aa469782be06040458061043602e433a87390e1615243698c6118861e9434b87e589f231723d2c0d508421f941bc8c588da7057c2dc85c1077e15740c0808b00c2086c05c86730e921a6433787590d5e152430b820f0da602547aa828704721a0411a829f036607c2369c3bf0c2a184c30b8c771fda152c546832d166115260af81770c2a152464886d3190a2ea4211874f18ca15dc510474f84ea2eb2369c16d188e324431086150b8216e430b83bf0a9615745978a8d128e083436982150aee0864644899711fe095a369cc6504ea30ba2a4c08b00c231f40c58c9104e202e433a87390e16) (q (ReplayFast.packedGroup 6 0x1a5638b87068d1b1c5c37d46878e2e1bc2340c7170dc919fe38b868c8cf71cfc39946798e7e1caa33ac73f0ddd19ce39f871e8c7f1db431f46718eda1cb2337c76d0e49199e366873c8cc31b34387465b8e1a1cea328c7390e15193e39c86948c7b1d6c31e464b8eb61b5230ec7690c3919263b3861c8c8f1d7c30e46438eca1872320c7630c3916b63a385ac8c7f1d042d640158c9e005231ec647002918ee178818b04d20cba317c275067608da316c06514ed182607980631f05164607380491efd163e04a8f1c8aeb025478f4573812a3c621f4c09707d102b604880ac81530244054420180da08021f5c09707d50fbe04b83ee840b01b4102420380da080a103c06d040d08de04a8236845f02541174231812a08c2119c095046508d604a82348a93184c32045478c2618f2188c6170621150e309863a89eb184c31f44bd8c2a12f225fc615097d130630a84c08977185425d43cb80de0f2a09cc06b027102160348084814f024405340a581220292055c091015513ce2eb854288c7176423143178c2e0c5a189c61706250c3e30b830e8987024c765416b812605aa0b4c09302d105be049816e89431854261449d800e3f8a219c14508651266075890a841301b410443f1800e2e021f0c00716f90f760038b7887b7001c5ba43d9800e2dc21bfc00716cd0d960038b6286b3001c5b04333800e2d72198c00716a90bbe0038b508553001c5a642a3800e2d6213dc6610e921acc143421d81c63f4a0f7c31d04a506860ba81731ac903c613180e506c60a0205cc18b00ca0a945dc40b78a26111c26040818e1a1b2a03fc62706d101f603e813f00fe0d94034821d017e020203ec07f02b2001c05b8ff506fe01f47788b6d195631f403181830342023c0728bd101de04f410e819901e23dca03ec07f000e07bc05b8ff506fe01fc03e80b8843b3d8403f40b9811e2fbc0038b6701ca2d54031818f1e1e2d44077813d1ec206645be84171ee502de03f8bef02b2001c05b80b91de22db46558c4d18fa060c0d0808f01ca09845e880ef027a3d840cc8cad04f63dca05cc07f000e02e40f7c07d16f102e603f8bef0b8a16e416c862106da02e403ec15506ca01a403e80bf1ec1068607b814f1e7a3d0a05cc33302b23fcc1ec808f0a8e2fbc05b8093000e185430b8b6116ce03945aa82a5031e02e433987490cfe056c63d8b5082b703bc09e8126827f001c5b540b780c601945f2407f80fe3fd405b807f00da001c09f8b6d01d6056a09fc62106da01fc7fa806d000e04fc5bc82ef0092039c040413f80fe18841b681a1027e03ac0368080835b06fc0f041a19fea001c1ee8b6682c302e433a87390e1613ca078c417204101fe03f8c0900ca307c0478c130a8e303c0c280e51846106405c866f0eb21abc80d800716b203ac105890b180d013e0278ee280ff01fc655808b03023ddc63e80e5189a019413080b90ce21d6c35286a7000e2db403480eb01e20204635801902c103c6130800716da06e42bb8221047208f4078416181d601a431086171216020400e804904b608d2078cf9d174901fe2a3818b011618842e285b90c26185c1b6807f018a03440788c5919123344032836301ca0cc4666819d05b22ff453782a5148a2964178859118e229247c240f180fe02fc06880c50c420db430b80f1033a058411982370552093411c85c50b720b6419984990942151c0c5808b0c120d641b180e514de0f640d685730ad207bc5a18be5054606820f7c0651f0906b66308c3f00ca082c7ab41a18666126425086090c26185c10e8a6e82c317142dc82d90c420db42a381a10666062c045836301ca29bc1ec81ef00c602e433a87390d9206b42bb8161188506b60c58c6118ee0a947ff41a18c2e0f6c7fe8a4c81e318841b6800701e22d9c623882f1922323403281ac80ff18841b680070c2a184c0d08b7919120d8c1988ccd00fe2eba198ccd10c2a184c30b8631157a057453d41a187c203c419881a0843b15cc2b48a45043a2962198c547000e1854309833100fe2d82198c6150c260cc403f818b011603940328419017219cc3a486db000e05845aa847b1f5a2dd2198c0070c2a184c03f8b80834313a42a380e51fca062c045806502ea2ed420c816101722e3433983311f9903c6310836d01e20684122c0e7135d068600386150c262e045e08b7d06c618c455e40f18c420db4309824506c606840788065107e18c462e41a181e210640d681a087c318841b68547000e18543098b67188e20bc6488065035a32341f0807f8092039c212807e87c301940c5808b1742037405c86730e921b6c0b08beb08f63eba154c0950c42185c7b88232835b151c0c5808b0c2a17142dc8613093e18c41548333157a0b640a488e1035e06b427a80b91ff21c2a1eec0070c2e2e045b1857705e224a21acc023003a001c0408b6680ff144c034807e85df31c464486210c2e1d0a16ec67501710aa631085c50b720b441b4833280ff121c03f4245800e05d45a6421f80460074040421d85de18bc76d4177884a035a0b8cfc30139056e040813f8096012432540f182ea2ed205bc6e30c91001e05b816d000d02de1ac813f012e03c405780b3000e02dc0bb86150c26185c6048c0f02b6303413a835b06be08dc1b0829f006208741f8415b816e303c604820f0c2a04fc78983d3000e) (ReplayFast.packedGroup 6 0x514190881f0c4e0db2623c091012a024c6c181791b9d207e3f781450642249440f48438cf615ea40fc843105a0c9c40f484386460cb44214c4390560cb443f4bf18a4e1732546c019005207823abca8d0af50abe048809504ad051606280c70fde30bc5f8814506be1d5c15747eb82ba21a2157c7eb187e131409085cf0c22191c30e86b90d4a0bdc0ae82af104930fe04b8093187b111c28484a097f3184432347cf8f9a16144094757985e1fbc3e7812105161d5a3e7c6270122025461082570f9d051601380c502722fd4313814506d50abe2f082ae97df18445f74bf1818a031c1aa8027027202445fa814517e2024c7344bf58122024c5fa8bf8985f1fbc01380c50272051c0a68c2f18791fae14587ea987b11d42378c110fde0484412828b0eae0c8419684f510d51d5e2f08756986b1b0435c4c2f82ba30ae04880931b0e05e46e94757855e17f432cc6590ead309e0138019023930862c2882a982f009c00c85d90239304e27584a49823025c0498c0f888e13021b8c31d06e12d165a28640980f2dc422a4c058c4e0dc2600c5cf0bfa1d3438d86470b4614da5fecd9702ea39625fccdd502f236225fac17302ea357a5f8c1751b61250e13981c7040524ee2d881269267250c49d839d12652fbe2c282190eba1afc17a41cd839a073c2e646d9837e080a1f1c41506f20f2436c83e297d710641bc8be78a960f225f2c54b078d2f8626f8a9c97bf023c20b86a697bb065c186816897af178c31a476b8ed61d2a428ced70bf9211e2918538908b2f0406b80931e150ac61588845073e2142158c3a10736211a155c2ab0b420ac25e8c26104ca37d25e3c46b0a852f1674b8ea701c610645da45978aee165a5e0c09504ea035a5dcc0ef01e6354a5dac0631ee52ece02d854103c12ebe02d8032975b14b42fb85cc97530c745d2c0a104ad2e8612f81b7047608825bac42716e92e760c18fab02552e560cb830d04ea0d525c8c30d0ae92e362bd8321042a0c3a5c0c33505260c3a5bec5210a6d1dd634b877496f31384314411f81ee05a208cc11f003604625bac38b07950ef6356873087670ecc00f83bc96e31a343244a738b0229ca5b6c6f50e3614d42d3845496d711042314b67864e0be25b1c3ab08c52d860988b5d8bf211f25acc5f905a52d56321867b0af92d461d584f2969b17e409882d296930c841884b4789d6129a5a2c6f708ad2d0e13a835a96831d342fe4b318a5614a40194b2f8b4217f255ec44109752a7622384bc95370c6c3144a4d89922932548c3010c512a3633d864294f7142427a4a77838208c2539c08f011a2952537cfd50e6129963818a599faa17f252ac5230af9293621e84a8949309d41868f6e8dbf019436f8fb70f523eec00581f2948b023c20c86a6935f006c0ed49ad89be13024d4c055014d057e02b81e080f70f140af807a8de3018c3788f0302590cbe1318363065d265e2eb81e09307098c1b18fa101020cba4bfc0df07ee010c0b84973807a0f341e2815f00f1252607080dd19cd012602480a6928f00840b5492b8a0e24a622384ba924f065407e8168924b17c42a3492388d212ea482c18f054a049a1dbc541076d238622384db09f612ea443c5310b9921062f98542871b0e3c1c685cc907f108c1e54835887a128a419c23903b920be0da8b991f0e07c240ec06b0336035a3f2c5d703b91f0e2f884ff09e91e9e0ce81388f4b05e46c7414f8096053a3c3c4c70c811db606a84388ed3139431447678c0e124a1aec35d05263c2a3b2c33901ad1d8e1ba83c285970e1c1dc42c385960b0c2e641f59e9e07d200acf0100291d8621184388ebf0944314475b81d2103c05347598d7e1d7239ec73d0cb91d4614f82e0829f053c7bf474f85e63b6a3a4c1c503c51d1e2f885428e8b03d409c47438a820ee23a0c6ff09451cfe175836106a91cf67c48128815303a420680a887130e0c1dc438787120e1c2e6460980ee16c4304473b8be213fc2a147398c921a5c28b47338d363c04096472d82821822395c0e901491c962fc82d88e3f17e416842cf859e16fc16b471d8d5240141974171811205c21c0c06507011c5e0328a648c6f182c31b471580de3bf2387c1831f2d1c361c58efe8e1702343c3470784c6406a37dc08f12fd13e620f84f88de3105c7d246ef8c163f3a373c60b1d9d1b9602b8f1082b7060c0ad4129830604a2371c1830f4d1b6e0448a9a8dab18445e346d380ae076a368c60b1e991b363058f2e8d97185c78b407b80c201ea03bc06100ed01e603080788aff18342bf457d8c1a15f22bdc60d0af515e63068578894f183c25344a38c1e128a29cc5d10a7107c603281f0813b022404e4221811a08820b1c08b02c50f1603383c487bf023c1ef43c380ce0f0a1e4c06707910f1e03383c683ef01940fb41f380ca07ca0fac06503e904b6031812c8257018c095412780c6049a22dc5d308b511662e9845888af174c22b4225811a08921f1c08f07c518ce305863285eb184417a44a98c1e12a2252c60f09491b263078ed085f7184417d42f98c220be217bc61105ed11562e984548c6b182c31a46398c1618e229dc5d10a7514d62e885348a6f174429b46c38ea21d1235dc7510d751ab63a8871c8c8f1d84323468b8ec21a2a353c75912e51a9636886c28d331b44356468f8da21a3a34bc7170e29))))) (q (q (q (ReplayFast.packedGroup 6 0x25ce1528fa290471eb466b817519dd1eb60bc817319b51eae1378d46821f1624087479380d601a43c9479f898e18da091c12502463d723cec37512e51e5e10787aa85af01ac03482d702761204303811b0f271e1467b806b00d21e4609e8d048f0b05040a18dbe8e671ccc0fb411b8042005c08d47118c2a033c05e8f2b08710b5e3cf86050c0e1eb4036806b004a005c24484810f361e8c3c987970bc6133c28b87111d9a3cb419082d70f2215943c2879d077207b41cf8e9a8f3f12242b1879e8ff71a5c26985168f8303bc5da47ad8c0e1eb23ddc31906d91e363fd878c8f5b12043d647b580de01ac0348e45028235023d6c489002e008c2f4856503c2158c2ea80691e52150c23285090f5a0d043da87b1188634541058d328f6301b40348d211d2a084473b47ad802e008c0f086130042315419d829d0b9a147c62387b90f761f043d687b10ba610f42f3882298ab005c01181e10f6a311e036806b188e310c71a81410f19311e0108017023601ac0348d0519ee04f43c647b58f6a1e12621c20f041a3a0261fc3811857004c1e447b58f7e06bc3da4c2180de01a46a0820f1d65304600b8bf5804607825f7c0cf004a100c25983e8865f061419745b18b6204aa5c0c2610dbd24ae130838090ff08dc118829310f70c6c1884871836a21a613781f28dd7155c36c465b8be6151a2cac26501be3eea1efc3df0b2a196c3754863893e058a430c4490726173242cc18f0259215626f83e512551ef6033854b0443023c2bb81b9044207cc13fc7bd0d3d088613f82210d561ef6333859484ff09fc3de859490770ec402b84f29073190c33d857890570c645c04827914a043450947fb821a1fea412c74d0e3614d2411c4cd0c1e0a2c0ae8f249043185c18c8628903717bc2a147eb887e1f5e2fc85cc8eb3161c3ac47d1873e1f3e29185348f9b04c42fc877a8efb17cc1a084f48ef7111c25d8b7508f91d661ce853488a7169c229853887ab190c33a83fe86bf131c27584a2849316240ea827d049107ae75d8d47079a3b020a7cd211d360f3474e41459d263a7c2bb8ea282171fbc03f40878b9e134c2ff407f829e01fc3e8881b028a031c05d8091003200a410087b3021607ac0f6883b1dde157c41c81df03aa34546cb80db1c5a024c72c80971d1a1df440d80c7018a021c1528e8706be0624315887b1d1d042e3e88091012a3a4c6ce823d1d2901fe03f810b102d09062f78546842f090c6d3410f83aa14ea085c481029e009c00c810b0912045c615815d004e00643eb84810912045c434410b829e031c0628c11187e189c1af836a80ff053c0a280970f9a1f3c03f88270482318441184d718421dec2e786110122021c04a809302ba18743ae868f0dfe2934218882101360f546c18d6b02fa085c087810b002a056a120cc4d104a057404a80931cc60864415407f828a053c3e6807f18e6173c0638091012a00a404984cd02ba0a2c3088e631b0e3894120861d0d4a0bdc15282011cb901fe3e687cf029e01fc2e787eb10aa216c3ac84d90862212a3acc2190b0a0a2c5f78759065a05744318c4710b1215610c85850516024404a84d70eb205d46d347eb8f9e201c43087cd029e01fc04b80910126135c21888550b16026c6c387eb188e12fc43f8c4318ed01fe0a787cd10e20a2c2e784c517de0c8403f48718f9a1f3c0a7887109c6136c42a87eb17e921c62628c5509be21940ae8871051616146384c55829e213c04d8091012a024c6d38c551b0d31ee346845498d7162c6354c7789d21bba3e7c7cf0f9931be323882d8e9a180a3e7c4d30b9e18443e78c211056191c3a685fd0bb616842ee8bef105a314619085468f9f173c3088ec90e9a1f3c3234c279ba605d46ae4bf5812e024401580190126361c73783f7076a39aa0a7c14f17e9305e2f08c0b8b9e17fa3efc5830fbd2fd63f787cc971f024400c80950052078412c47ef863a0aba0a7c14f0fdd21ee20c8c3a8f7b196c7d047b782ea35520a7c091012a024c5c7887b029e305c6138c4d09ca1ef43db815d0136360a0a7c029047200640ed814f018e00a410080bb0032025473a8c0b1cf5053e0638029040202540a78bf51a3a08447484bf5812a2fd20a7c0bb029e305a605c20f1dde3442373c5cf065a1b9a43dc219171e181c40b80c70052080411c801918aa31dc62881df0da620ac3e28c0b03da157c43d4c558432131430885cf10561fac2f084df10aa162c2ff4bf5841a082c6954bbb8bae18a25c7cc6f171e024404a809317762fd462a8c778122024c11f823b1b092fd61b3815d18ee2fd460b4bbb86ce08e400c802903b631440ae8bbb18ee2fd61788bf498ef309c639cc4d100131c610c875890d321a410c8c16988f025c04984fd097d305e6238175188e024404a81731ab12eee048809502ea364a5c7c097012618a42da8c1709822004048809302ba2e3c0bc8bba98df031c06280970c260d7c03e4c6d81220254049815d013631446c2823b1b0531ae2c2885498d30f5c2bc4c65887a115a626c097012613746264c6191c2209262ecdb902ea354262cc3d70af931566c182431cc131460488095012635fc72a823d1cad313622084c0985f00dc03b4145828a009c06281390912205a605c091012637340bc8d808eb3184404a809305f6302c3ac481f8c8619cc29a4145985e) (ReplayFast.packedGroup 6 0xf34079841b023601bc036806900be0f040c8822f1d3607ac758854b01c6083c5c08cd4845f0f341178153090e0f7a117c3cd045e10c43bccc6107bd0f060358e4310fa3702117c3cd023603cc06780bd078208bc24384388783106c036806b00be37046f68191198237fc6b0814101123352117c0cf017a32e421c411b804a005c11783b50906005c012822f0236181c1da845d01e613a4037806b08fa17e4172422f8236008400b8cad086201a417780f3078221741cb822f00d2106c0358ced0ef21004206819119fa335c034806d19e6017c6808cf517d63edc2ca47798112023c66b840719f91dde036806f1bde0984700474384323b1a24bc06f00d6171c2dd847c8783046c1e08caf0a3a01bc03483db10ba18a406580bd00d60094010801719f6370c0a08431014e0ed46b1848d19521e540b4809b06361e221e0c06f023603cc27480cf017a01ac21c840b080232bc6e18e1b0322105c1e0845d0976120c037806b1b8601a467d84e908fa05042f887990f3613ac3d143c180de033c05e8439195e10346b1860700d201bc67d808900d6370c0368def00be124c09d8cd51c01046e037877719361ddc08d80690e861de468a411b8782009400b877707720e5c3a1811b0aca1ec43dc87c70f7e180c26784968237121c08d43c1804a005c3bb83b5081a0fcc079806d00d6017c6df8deb1aba064401b80db0e86378410683c11bf91dde079806f00d611847058dbf083606440368deb00d636fc0348cf700be05040ab877719aa37f264dcc9b1c153356071820f04c21a9c5da865d000601da668c54b10e133360dc83809993099c7e2476b8ed619b2662c31b02d1330605e8017014d0f0613081b504860f02335c0bd002e02921e0c171013a0f043358cbd9fd607ca5e5c20b1255217601280170bb2175c1dc484997960d92158c2b110920e7442e4c6589923192326c153197103ce3268cb501e532e623f811a995f11846574cb588fe326a657c153023532b6230880382a6045a326c64d1005125e3a686f508b503ce03780f31c3a146c24b4ca980de30466ec81751ac5125e32680f300d201bc67d806d1bde304470040f3892e0f3407983df87be01a4177822e9823083c3df40f3892e0f34036806b00be009400b847f0a3637cc6e38e17090e29443a18141080237940708b990eee2384710803b036a197c4a383791bba03cc31e4497892e121416b449780d233fc608851b092d1c46034806d19e609bc680464d8a2a193416b8711092e304609d8bd180d601a4676818300da33cc0378cfb00be33d46808bd101ca10742a58949079200340088bb492931b747db8f011f7600247f04497819e02f421c806900da33cc0358ced00de33ec02f849309ca10fc2318401081a060c67e8cd7011e105406e8cf51a022f4424b47118a2a193403780690e2221f46a0471198c20b5c326894900da01a40a98d211a2a351c2a587110abe304264fc5230b0214da623c6030f412526326887d0ef301b403580691a4234146a38d33036a060c20e854b041603943bc892a87a3180c1e886818d021d52326c64d193e21f60a98c608ff7148429a47dd84da19da388c7fb10f9193632687108f2f10146b1471180da01bc6f787971c01193662383cd045e0f7e01280170bb2175c1dc8bd2845f033c05e843907e601b400b80230fba37b470c8dff083a038c107822f07be385420184050c52358418d8089195a090c0ed8de287bf01b46f6854b04de10740358dc1019e02f421c83f3019a032c02f80210046023c1bc83df0aee37ec118823906363d54388818902d6375a117c06d1bda38642a5826f083a0fcc0668023045e38541bc83df0aee08dc6fd422f80da37b46ff820f01c6386413783f3019a008c2028d61011232bc1178dfb047a3f1432686da8fbb0fcc200840d081618a465487dd196a35947118089083a252265acca9011e10544a4c949195f032c010823902d232b46ad81751ba132b6035805f01c6083c1308f5505061ac433486db1957060c6a847dd80da01ac02f8de91b7637c46ab80e317a2105401b87dd0472060c0b847dd80da37d46f880cd004608bc6f3823d0aee1f72654c06d00d6017c18d89491bd236ec6f88d5701c2060c5e88415006e05c40ba823d1b9a0c1c6f3494980d6017c4a48dc91c0a388c6b480e3041e09840a08183011e1054653c0371f292526035806900be107465489491b8a380c6b281410306083c0448037194d32a62a5826f083a0334035805f0046023c1bc83df0aee08c46de8d591bee00dc06d820f0282060c653c07717b2165264fcc47019e033405e806f00da008c64f8e0b179a37ac21c83cd07e63824200840b1c1a18a4707841506f209bc2a583df0aee37e411b831b0461327e16b806b193e04ec3da83cd092611840a08e42993f0b5c64f87a10ff7180c3fd8754994701bc03683cd007a3a74759826f01c201dc33286b503560a1a64fc48319351d0e01280170e851ec662187b097032e0400683c8984301bc0368c211d39326e01080170239324e2a08c10992305e4646c1731b19322626f894696c710fc2728b62990b17743194c81854a09b45ce4c7d82e6342a329c653079131de0a98461092531ce1938f3498e305cc6814c618042005c08a4c5583123dd24a3c0cb128d311e06780cb00d2184c30a851307c1)) (q (ReplayFast.packedGroup 6 0x5c32680a7080a34323cac67d1fc11e4e14f8b948eef3c0c1e44657819e02f40128017087212341da400782460f34023813b019e02f4003851d0872102c20787950eee1e8a003c123079a011c003813b0f261ddc32b8783008e31fc314864d02e6399a32bc777079a1e8c3bb80e10cae3c0433181791732324c6ca47a382f236b23c9c123079a011c09d84870f261e5406780bd087210040c1806d0f6a1e8c0bc8d9a8f4701b43d887ab0f451ed620e84151d511ec6044808f1b451eae036826502f236923d1c0e1007201b402f8fbb17b205e46498077042236423cac06d02f2367a3c9c0cf017a10e40c180ef00da10342028ea5011e3a9c74b826517891e2603487ac8e7b09841e0c0e5176907ae0f5804702121e4a0f5c73d07821e2434286e1024601a469f837500da348403781eb083a2f9a3c4c0690e7a011c03587991a090f06023806900d61cf468280ef00da34845b4813f02461e0c671803f0f120fcc200840b1a860de43d1867d120a1e5469e81891a120f0431447a380da01a469080cd00be008c33484971a5a08c411c809d01be34ca3cac73d00d2011c03587971a091e2606780bd004a005c3c4473d8e7a038c06d8123079a3ac43c18daa8e7b011c39e8123079a01b43ca8e9b043a3ac23cac04700721cf403b8c930f611cf639e87948f33060c3cbc0ef1fc11cf6023806b10ba033c05e87970872103439e81791ae51e5e034813f008e01ac28e86290e7a05e40b98d730c9a389239ec73d008d1e5609183cd00da3a6c33286b50cba3e04066806f00d2008c0f58eb10a96099410782831f8a08e41188eac8f13294421c4783817a005c20680a68eef03bc3bb473d81de1cf23bbc73d043919de10e82611ea519ae0bc80468c9b032c05e8021002e33140524123819601bc03580210246060c0c081851c5239341178123030601ac03781811c5219dc035806f17ee01a41ed80cf017a10e41bbcc890c51048e3268047019e032c05e806f0042048c21c83770eee1e0c3c4866b09be05ac648478980de05e45d54783819e02f421c814300de01ac02f8405081e19ac5fb8cbf011e320c663841919a919ae037866a8eef033c05e843900de01a41ed804700da314c0bc8da10e23103c31443778c9a011c037806d06ee1c440378777041e05e46d747778286038401c80cd019601bc035805f00ee19743328f890d6a05e46bb8daf02b61c1c1308287053e36dc1b0835506023232388c1791b41195e077812886ef033c05e812308721934023840d080a0dda091c0bd002e195c09187108eb7147431447118c9a011c0a1869317b205e4037806d1b4208746d746578a2a1934023814301c2032c0378021036205e432b8c9102d219dc1808db706c636ba33bc0cb004201bc023864d0cae32440b584db02f201bc5d5866b80d20f6c314465782e6032c05e8021002e029c271840d080a0ddc32b88e102d5195e037806907b630643144377817a005c05281730286038401c80cb00de01b4035805f0042093c128831b02d239cc72d8e651ce2397c7148377173203bc24b865e8c9b01a4037804702f23394034806f00d6341c0c180ef027a3f8434186b5017a005c05282390cae1934697465780d201bc0358d07030603bc09e8fe10cfa3f1c0368d270196008413381b90d9e0bac0b48c7c8c9b02f400b80a5047201b403780691a4e193468c8d390416098407282828c9b02f400b824d0149125e04681b90c790f060658021045f0c040b4411b802e008c3af81da81e7171c2314047823608bc02380f3019e02f421c860710fa2f4409d8493037b139421f846281e7033c02380bd087208bc08d80f300de01b4035806900be005c09f8b691a8234846828d3f083606441ba87ab03d634cc2a583c90dc206f4671875b080a18a46a1866b0f7a093c69641bd8112098406f8222808f08bc0348047196a33da023c22f00de01a4023887d19f5011e28e80f3023608bc0de84970782011c314449789d201bc0358656837b01a401080170bb2200c5a7404780d601a40238cb519d9011e20d8187008e06f431386250c4201a402f80170046181c43e8cd70e22076c04480dd1e0e0b7417482e11e0204ec14f812a837b005c011825103b5011e274841b030e02f400b8047024710c40534047808e01a465a8cf4808f01a407282610c9a011c43e8cf8808f032c034805f00420dd424b831b196a05a46788cd719de06d40238089037a048c7ba4497892e11fc27987d5073e1f62326c069196a33c41218cd6878308bc03680691a421934679422f80de01b411783c11d3a21f46f743c1845e03cc03783c1030e19dc65a8e0a8cef1474003806f00d621f45ea8dc30c521e0c33b83671c021e24708467780de02f400b80a51ac601ac6e181410eee038418f8e01041e19dc0ba8e11060237623c1c06f00d6370c0a0877717aa038400380cd01963c1c18d8e01041e1b8c33b829f06aa38421e0c3c1007a08bc079806f00be03840c3879518421ed403b8ec11946197420f826f0f061a9a3cac18701c2033c05e843900de01ac02f887d1b8605043bb8e1f1c02107c10780770cba2f7c3538e1b01121e5a3c4c2a50dc51de62fa847c87bf090c04e43c180de046c1178eb910fa384a117c22f079a046c03583c1028237021e0c3c1045e04ec65c43c1845e04ec1e68778845f) (ReplayFast.packedGroup 6 0x65c01080d69007284c50b87ad0fbf17443ef47eb8c1a1f7e2c0852316a91f6630587d58bba17fa3e8c06b00de11f23e3c5dd0bc2270a3e0c57d0b52148c17d89ce8f7f1ed43dc85fd0e9a1b043de8581139e2d9c51b47bd93a62d9c52047b9946a160451f47b593ce1ec62c089e28f5b184430689d28f5719b476489c28f47182c3068a408f4327a44f389e313d619b42918a6f0af91e6e2388bc6876f016c1db46f180a21caa2cac0890b290f7e0c886f086631604198404180820f7a3cac18d10c51e362c087d08f1317643f54783883a2f92385c4c7168d1c1e134870a8df70394383463d88321bea27cc19309f107260e4863c817b066405e424f8332093a39ec0e9014d1b6e06d86da8d970c6436545b9811618540478c1f1e26306c0468c0d1fea302461185c10b721cf23c0c6150c2e05bc0178f5f01a625440cb807c823709d408d477f8b161f7a3b3c38508c51cf62a5855d10151a4e0df82008cfb0a4c16846778682196a335c3210cb5195e0ea858916f91936016801b03c118f615a82048b2706fc102458f94de17f222ec5ab08a9102e07480aa81e308ec07843678a122a721aac05702390cc61d08846836b0e841cf89308297052c2c840e7836a09b40f8404981ce0122158c441097907ae0cc811e837b14bc019415b8bba056a0bdc1c70b1d048e0e68236817b10a425b8512816700e40718076815f007c08a405f8b0e14d2023c5df0a4220942fe40178a9621a2003c0b3002e001c0918047079a017c05e817b015e01ac26f8947081635d40ba8e2682f702f420783cd00be02ba05ec0cf017a10e2023c007008e01ac03481eb000e02cc00b806900d62d4c19880cf017a1c4421c40b3800e048c023806b00d202cc1e6817b00d201ac0f540b3800e048c02380b3037907ae0bc8cd8837b01a4003806b037a011a059c0b300d61e0c0368c9303d60ac410682111c650ac60a180e1007201b403580770cba3e040bc8d6f19a235f20f5c06b02f235b2059c06b019a01b471b80e1028638f4729820f04c208742a5865d0cca3e0435a8fc510e21c1c71d8e2f0236392a00bc00703d6048c02382b1079a005c02f851d015f01ac03483310c51017e035885d17e5005e1e6851b019a032c036806b002e02cc0578143030206140c38e511c56393c71c8c9306020d9c1aa8e3f1c620a7c107882e802f0f3428d806d00d6017c070814302f2005c22e8e511c6e35d420d864d1c7a389c130821d01163d4a22ec06b00da017c3c184011ade35ec6bc841b011e19dc6b84017817a01ac0128017014e29446ba42b180d601a40038331008e2d4c3ad81bd837a19ac66c41bd80d601a40bdc64d18e1001e003804702f607ac08480cf017a0ac421c81bd0ecd0f4627284628563001c23f82b082f7001c0f58047072e181c09e87a107a207ac3038007008e04f4037806b0b261e6c2498c4708ba1d5434b817b0a2e0b942748b5c8b271454070804703d6181c003813d030603bc7f08fa70d2606c41b082e88ae7132421e845485631e34023415b9e7618ca011c1b51795001e0918047000e008c0ad82b0892f3ccc30142b182f204ec077806d00d21e0c6738cdd011e10543c08ce082b7056c011424f896e05aa0adc4010cad008e003813b008e048c3bf802302b6033c05e8439080a01a4127841d02f233aa127c0cf017a10e4202818300da01a40bc8cdd19c2098407287c0845f16d42d7847c82b704ec3bf851b02b601a4202822f083605e4674422f80d208bc0bc8ce0845f03bc036806902f2337439e8ce882b7033c01283ea814b100c31440238246001c3bf813b008e03bc036806900be008c052841506f2056c6928d371a9209840c180e512e5056e02280ef00da01a402f818302b634d468f8905054a09b433e8fa30c7a125c06e81b51a5633848068d1282b703bc036806902b6348c13183c082b703bc3c040a580da01a402f8d291a76352c0c180e504c20a947d1841d1a9d008e09180070efe04ec02380ef00da01a402f8023014a34a46a6818306ea01143ca863d092e06d46988d1b02b62e440b98d0c82b709340bc8ce682370bfc2b940a583d6164c09180070efe04ec02380ef019a032c02f8379056218943138367045e1e2402280a506aa0a7c08d824f0cfa056a127c06d00d2017c31e824f0f4606e40db8d0e8f4701b40348d1d036a3442127c0cd0046093c11840a5817a005c18d80a48f131054077806d00d2349469b878184c20f060c183c0845f032c010822f0f110dde0ed84f28563048c0f58593000e1dfc09d8047019e02f40348377056210e420884df128e1eb2158c5930a3a123431480690bae2dbc20882b086ef1054077806d00d21e041bb851b0eb62dec5af8b650e7b064439e4377819e02f40348439081e060c3d587a301ca2d941bb47ab80da01a43148b5f04c22d923d1c41517691e063d1806d00d2146c3ad8b7b16be2d945ab81910f011e8e06780bd00da01a421c840f0c522d7c5b28b5703061e0607282611ee9164e06680cb0b2601f23bfc0cf00d20094047877f134e0f723bfc7ab0f46023c034877f081e10145bb86288eff1e8c06780bd00d210e43bf848d0eb61e041cd8b6e8f571e8c045808f011201a45a582a919b6339c5f786288f47022c044808d019601a401087a319b6337c18381688f47022c04780bd00d2))) (q (q (ReplayFast.packedGroup 6 0x1efe4a385d30f7e217450483a10b0e192434383fd0132096c0e98ef88f7f174c5028a330b06192434383fb07361efa023c215007e0f4c5c08c611036251c5bb85d3188e21745048a390742161c0234c89869617cc27a4c47940a28cc5188ba58b0632225b8cb7108b52e0610a803f0636185c1e987a3128e174c6238bc509b62e0424489470e0a174c5d287eb0c922814413868d0736116a623c3d3007e08545bb89470ba6311c5198a4119262822623c5d3188d2eb630b82931759324e2c387d8988f2e943f58c0d8fb228da5fac38b084e0faa5d2c58310ba28125c0cc4713f12dde51a885d147d0d760b5835c9537160432346ef82b2129a222ca0f142627744db8a111432285c50d84eb0b020ca4377403f807e1114204c31b0c2e094c12b842d08121d7c4a885b7005e0c54187819702d5111622284df0bae1f0241cc83903ae094a222c4310889295630685230b021f4677b8536888b00fc18d84df088a1f443828617178a2d1c3d18a55144e148c2c0864304a619cc52cc1d30a6d295601f831b0c2e137c5e284450fa22d1c0d587b490fb16043ec47b593d61ed43ec89e8907300cc05182568fa3137c1f2831b0c2e025c7838ba90b6a16dc1298257097a0c3c0518165066e2fd406b44458c2e0c6c26f83e5007e025c6068bdf069a1f042da85af0fa2111231ac60d0a46160441c4445974a035a125c81110ba20220e7c03f09ca025c30280cf10fa200c31a81cf14aa2d441d5824b0382111424c8463022a13942ec8153027e18a252ac03f14b22952412c61310492966240803e839f025c0e78393170129563028f13100624c427280cf0c6a120c43e843f0ece073c0528566920b173c3068a930c82167452c4767812e00cc08a876690fb007c5bb48258be21732401c4e50fbf17643e0c61715351efe4fc885d13e91ef618e8bc48e131cc435687ce8cd7173c2e88a348c0b110427284bd0c0a03dc20084628c0b110427284bd0cd624141f385d90c2a025c5c081cd0382073c5a88f070e12056410a83d3086218142ed87ad0e0a217451a85cf0f7e1f02384c4e5088212f433583e5012e21f441285488e0b307c4f3466b8c2a13942ec8a9a8c6b00b4017823701aa25422bfc19706b512e679b8a3c819f009406743e1889200ca1dec58114a90bbe0ac8a4c844f17941948634819f033c4a840a58bea157201fc0a50972089c2eb89311e260fcc11c8c930182034406a825d1ebe2544017801f07260e1408e8eef09e6093412584030c520a8c17783e11f6a0dfc1548fdb1dd6060401f8170844f24c410a83d31006174c11387df0cd60ef43f589cf143e28dc0ae8a4d0e0a1c2433d86a5173a0be417d86d514620c8419385a9051226ec2fb89e30afe0b4416c863105b6249c08c88271bb90ef64e98a21077a057438486a50f7a0be43da8c7186422f9618e836c8fbf174c3d6875d0dfe0ef43f587c1139e057450f43bd93a60ef4510466b8ba61eb440d87df0fd6273c51a8a1f1462057421e85250bbe293438187090d861a9414582f90cd626ea3efc9d3147e288451c815d0bbe2f921dec15d1499089e63085d507a6085440185d319260354113827512a2007c1c28431080610142b187df03c2402478383bd18e1324e11b803116ef10b44a843bd983e1fac1de89cf143e28c419384eb0b1a3b0a5a5cb4b0ee11cd62f1858d173a1cd433d832116ed1cd621e860d0a4a178c5ce87310e6a1b0c34a828919262932651c19501fa05aa43fc33510fd163e2ee858e99373f543014c9382b221ea646c48902310ef651b8a1b077a27f2644c5251525029621680a486bf10f41af4a658bba299263ec44b0b9931c64ef89e713c627844ec89eb13ca13ac1cf858d1d8931862f48542877b160429183bd0f19311e3f589f497a32f442a14c23889604d45ae4c218b1a1b4260fc1ab1455306e2e38135020d302609a844b020d029618d8617014a302260cc6171831302611584b912a2007c0f08c089833173418484f4981b185c1a78bde98130c6c202825a97df13ac3b540a58bae0292300c10d0c012f9e00f81e097cb29945264bdf89ea2f462d7862897970c6c1148097085a25440128bcb0806185c78385b7086a1d9443d4bcb861a0db25e2c5d50c510ef61de857c8973137c25c8a9c973b14942c6857e973307042794b81846e03340194b778ee618d25abc3af16ab076427944b9886212e25a5cfd50cd92d1e2e785d31431218e2c6882f8abe28a225cc4b909be18544178927168e175c314824b0802218c2794b4787a608543ef4a9780c62e72549c60d16a929be2ee858d0a4a163c2bf48638b76218a528c74d0cd91f0630e86430d4a19ec3e049a78bba3b624b9c3af0fef00cc003c0070fed251e5098a1710bb17443f547a18356277225cc82f08020f9420284df07ce185410a84b90b5e16ec314831d049613cc1e985ed0be206ac3d044b9924e185425c85d70c52092c43184f28973241404b89270972185442e8625039a08dc066803302061c5423e47a18f6a1e82498c1c704e608da482c01d003608dc068816890fb030405f8237005a05a2438c5e909e921a607b811c90c7149c3bd485d84b607040f0482f8972137c1f28615012e0c6c314885d086a20ba42ec5af0fa1211e549858d152d1f7e51387ad0fbe28aa417c22902ca035a412c27517ba) (ReplayFast.packedGroup 6 0x2e662958b9896db0e7c22a458f8842163a532c05b077128c62c685e30c65251e21e8c0690ff0e845b647d583aa3b62177c0470faa1cd4177458f88620fb2177c2ef008e1f5426b85d307a628843d18a411466259c2c785890eba1bfc1af843114551f5626b8047007e24123d5c02d04610d7608688ac85df135c02382ef120a00fc3d5835d0c1a32ba1aec04705de241426b803f0f5618342e983d30c821d7437b86ff0ce21f542b2835c8f5716146758ce486bb157c521857914750bbe26b804707a60d741b08319120a00fc3d589470a4618342e987eb19be19043ae82150d5a1bfc3c68a310bba21fc4f882ef1e1528c62e9875d0dfe28944e1843d149a178476d815905123c2a4a3c04706ba241426b803f0f5618342e983d30c821d747ea86f70dfe1f542af84b98cda12e23d5c3d30b0a33944b585d71042138c53287aa920b10841f6435d8c1a135c2e9835d0b0228c243fc5d305121b0c21e89f08f57257c1af896086bb183426b85d3008e0f4c1ae803f0f5619043ae86f70dfe1cd43eac4d7143e28dc21e835f144e121c41384568f57339439ac377084225421aec60d09ae174c1e983ed07de0354069802f06ba1cd41bb8cac8e6b0f4c1f680d501a60fbc017835d02d6135c2fd860d0ba60f4c320875d1faa19c439a87d50f560f4c1498315042a24123eac60d0ba61f5451b4735941a28142bc894686bb05ac2e98583188e30345068a010abe0c6c5038735042a0d74189458f89ae1e8c2c744b190fe1c82023c0470962137c5484cf58c5217c41b3830109e933be29085df1db12a4630b85490a8616f42d78a91097933962c0858512c526f6323874d1e6d17fe2ef89bc808f12c42188ce50aca17fc023895d0f46285c50d8a11143216142ee808699cb17fc02383d319de257450b8a1b142633942c28c9f0e32158c3388579142933be50d895d142e284c50c866d0e9a1c6c64f8ce583aa245a2ffc4b10862011c67285ff19d233bc6754cf38af220ba677ccef19e3159451f4cef8f46135c2e983d30b0a190c33d85790aca157c51d4ceb8aca25a2674c5651485339602384b109be17fc26b85d71042174c6758ce519da06ac6748a2a99db06ac4b04ce58f46174c4b58a410b0a19047ea8ce499d7135c2e989eb12ae279c674c5850fb1339679b855f14792fc62fc8bf0980f174c60345ff808e1e8c2ff896719ca2902673cec9137d3396519858909ae174c32086ad0dda28fc48e86571fb933862e583168bff1e8c2ff4bdf97be27aa66fc5810ba61fac32082150d5a20ac66ec78d13b117fe2ff858109ae32be2e986410d5a32ba66dc1ab196b06944514caf8ba629543c6895903aa244a58bcf9f12d528c632086ad0fb21e344fe46ed89ae174c3ec45ff89ae174c1e98a3712c61614321867b0af228c458b85fb09ae174c51b8a3512c617742c285fe8963011c2588cb90dda322440d895d13fe285c5098a15136e161426c860d1926318450c4c938bce17442ff46ed8962011c40d83d31926135c5048967131a28cc51c83a1013614841fe8caf0dd9324e40d8c931316135c66d8cb518c228d266dcc611415324e4c5860d09ae174c323874d192632d479b8a3099273cdc50344b189622f4626b8bd0896312c450b84b1008e0f4c649855f0aca286c3068c0d142a2d1c6604c938962011c1e98c931436284c50c85d10c6a16342b18a1499b318346054cd18b9e1f52649c5cf131618344ff8a130a4619043568c928963011c25885d307a61e8c50489670b16026c324868707fa33161cd89f89983190c33d8578931716044c544b1808e12c465cc85d06ef00c400f83768af314942c68578981b16142c1895a896330340238c470c1a0f4c65c8523188e18342e986410d5a12c41d0805e896328345058563096132e62e983d3195b28144b1809b0c921a1c1fe839b13e930366238cad0ba63032656ccb5188e18346564cb58742148c30685d30c8232be356805e995b174c32086ad0f1a27b25e8c4d913fd2c5e2b18a3493430c641498335062126364d085890b0e26324d0c9a10b162c5a4c5c5850b06262a2c7c5d312ce28cc504858b0742026c324868707f90dde1c9838506ed0ed61da84f2808f011c2698bd10b1e10c45084bd189ae011a2c7c0470636185c2c78bd11953135c26984d915f9163e023858f09ae0c6c26984d915fa094c12b843716ef014c053458f808e0f4c10a8617063613145e284d715fe163c26c8b0495ff1364581458f89a6136457e8b0716ee175c57f858f0779324e3ac89ee97a3136c5e84c478b06160450240478636011c01f82531833095c39ec0530e792f7e2c689e494df160c2c08b1890ff1a3422d44b383a6026412c44b1940a281c22ec58d0c69011e01f80470bae11743e084b10bae10841f583930be2306222ec047007e159422e8a170abe159410a83d3168e27fc5d28a1488bb011c01f8a6f0bae2ddc1158229063628fc5158a41141217743e0855f096628e40d589e710fe26fc336891d13f20db43a6874b03da0e6c19086f50d6e11741564b819bbe05d46b44b7789b61f02537c047042a00fc1e98a6f120b160c2e98ba50abe241451d4a6f87a628345058a6f128f157c50347bf889e059c25e40478636011c3df861706762f7c27a84b30d9716fc36547bf842a00fc18d83d30f461efa42ec42107d5)) (q (ReplayFast.packedGroup 6 0x8da6b8cd7112d121260f2884887c30e441f4406b80d604041f04d77826235ac5ac8277040534ce21583ca988730342604a578bee34fc2e64a4f949e295a4a6cd331a2a310c73b4945928a15cc4a64d75818202fc1ad4d7193aa086451f4c7d8bf231f269fc2951ae1033603680cd1a7d02a602a80a89ae70adc2e64d6f88ea11a42e64d339ade34ca6b8c297006533562128438844309bc1104bdf80ca335253cc2e9027d295e53c832d14ad2a565ef89e6908f211c54a43fb8b060fea6b7c211041634826b6c5f908960a5c2e64d6b8bf23ce26a7cb610925353619382f491730c8c45c4d339d2a310c6994d4b853a0e1a527c329064e293a09bc13716b9352607c80fb0b9934fe03580cb06b60b3a3b2c3370ec934ee1cf8cae9a73148c3ac4d379cfa3a3c2bb8e8c9a6b10bc21b88449a630d2c1204d2f86961f0a56cc3a115b134ae27f881a9a17342c3ae4ad9873e2b62087c39d021d349e1d08d269a530d342a34d27873e2b424a3c5250af514b630684cb128d06f629681bc9a4b16ac25247d58a4616043ea49ab8b1216044d54d238e5e0f4c1de4d1f87420e7c56947418e821c6268ec5230af532be3068cae9a3707544404d19873e15ca421c6430a46210a4c6c1ed0a99262e4c5898c94ab174452a43318c1a174c77b83309a27034c21c4c6189d23182688c3211e51112622488249a1f173c3ec43ed88520fb2686c4490b99342e37f84a49a13183c3068b0c9a0f0ae41874d058c8e1dbc3194ac786762b1a681c60b0c1a2cfa680c6470ede18e2606c42907d52c0e16d8b4c87f710f41eb839b08aa0fec33a86f893271c4c2fe4985930a162c2c18992930b2c0c2c28984975b30345d689668d9310f43644cff82621c9267ec43d1da5304e2cf8c0697e3175c5f84add959e134456e47058c1a1c12589c43d1825262658985830b0a2622589cb130b16267a67ac5df147932b614c830e94d717742f085df14d52f5e307860d14412eb62c58a08971b13442638a00966b024c04a8312965b10fc412429985320a6c01941d18a560742563c3110b7e2b1a365c6cb15212b1e19d854695230cec27a49478eba1bfc769487d875620e61c283ea900714942c68b8d17ad1fc60e281da8e0b182c3078b348b7b0a4c1a58310888b0a4c1a5830e87df183c4a34393870a0fba01fc03f0b1e0e4c482803f807e11fc01f84dd0bb220840128704872700fc012848d0e09073e30b81ce804b00fc24080250b1e1d1c01287f107de0e4c1c8803107da03542de8f13007e17641e98a23141628b4521858309d633e42228a3a8fe316f4516803f091a06ac4f4452f8bee14bc2e647df89a6133459647359406132c50e45bd804a1cd448241fd8b8e16f40fe4735807e200c39a47bf9e160c4413a82308e6b00942c7860d0e6a339430287678b9e31ba302c4d3099a2872246c5d909ca20820fec1fd0ab911762e7887c888b2eb422241cf85261e22012c03f0bb21374410803f09ba00942468767004a00fc0e7845d09ba157c30d83d30862134c51486050e9a1cbc2bc8a91145d117601f845d1971073e012803f0c1a1f7c0e787bf0c1a173c3208fd50abe13743f88a91158d1fc63068cd08f7f157c2e784310c823f540d586059e6e28a20e7c0250fbe161430283e7007e13743df80970fe2255c0e7831b107118163ef80250c0a16140d5843112c1181601f84dd07ce1efc04b831b0c0a001c41c4ac79e6e2b1a58ec5dd0bbe2c723efc03f09ba123401247b58abe2792246c7df1971009601f848d088213743df80250ecf10c4381c67f13d100964f480250cff06ac516448d8e06123401f844109ba1efc3b3861b09a619fc21884dd0bb2185c4b087b519ea28ba3dac5230cda1d3438d853703aa246a3b3c025081112363818ce5007e110426e84bd0f7e12343b385cf15221ed23b3c5cf09ba18343208fd503562a44218866d145d19fe23f8a26891b33942e781590c1a0f4c01286490cfe1a1c67e81ab13b632b44ab402588420fac0188025003e12343b34cfd92c2280c656c09b07fa05f41cb810908c5311e2698a2c96930a4c1a3830e954f13642698b148e13134c384477189a61364553470989b22c42381c03f08bb13743ef440989a6136450142ef89b22812067c4dd0882016c02b8462808f13ac38187710e163cd40ac8b48807f0bbc50b803f0aca00fc2b182ef0812011c50784cd0842284c50a80cf0ba20f4c22e8a1a881300fc2b2803f05de158c63083d31436284c4ff8c47142a27bc2bc839d0e1100fe177804707a600fc66f8cfd0bae2084482840909c6157c6564b99973208c2656ca0f143625745088a150b0a32b25e5c5850c8d10265e5840899fb33f401f8cdf05de011c5078b471432286c50984311422131c43e4cfd808e2412656c4eb19f12c8e26684d316451fae389866c8ddf0a4c18b46378b0221443e744458bea32b201fc0470b1e1d1c02382ef141e284426383d3143613ac22286ef007e25742c286368ddf0f4c4ff85830c6f157c67c8a14888b0bbc5088047141e286c2758a190bba131c5a3860d07a6284c2c086370fd611143248321042a0a4c34a86ef062d33e62bc8f51146133ae2c4864698f70e7c2a487ce8e430e7c3c6854998f61c82067c0cf012e15241a6834f1779337e19d854885df1d1c1774caf9dee1f3a656c2010ab9) (q (ReplayFast.packedGroup 6 0xa7c15e832f0c7635441758d53028236ec0768168830b060c0c28d51058e357a706c13b02821cfe09c8d508d9f097c11d8e0d0e7e1b3a0f9c00f03e539861058d5a84c7061413186a6975f354c1758168974302341348fba870f0e1c5d746b180da2e245c28e0300ee355401a81bf007a00cc1c38d608d57357415e8d508ccf09946b445758aea3b8a2cbc21f018600c42ab83ca86570af46ae42858aee097c0468ba104761aac7e386670d62402c2cb832b0509397e3498d54872310a41c84e5b838e37fe15c8d5c999b02346664b95972a354a5c8c20b041e355424c8cd68aeb05546ae41b3880237fa08dc26100ca0e040118f55036606e46aa82391ab2046c5c8857506121efa72ccd5108f6359a6c3c2111aa9309e0a68d5c958b06046a9814d1b112ace0a480848e6f194439b414982923572547c54b06ea10741e44a8b931a035a53ac60d151d223e4478a698b1623524c7c5890b0e263a446c5871119294e6c38c2694972acc1938a8a918729a45628323153122e645c8a53065a29d245cc329064e292a459c8af1172230a457c8af11652d6669f8b589bb7222c086895c951f183c3088a8e9b97372c73d82631cfd372e12f82691d0506b62eb81ac992305345b44c6d8aba159a580cf890f2d260620f86a6925b016408e48b180a204722cbc26b0b2d22be45788b0910b03a42078cd49107220c0d381a51259220e44281ab1105219628980b701ad216e0aa8644909f040c0b4484b8b0e26020f1c3b90062078a400c4d709b22c02296c5830a591fe621e810d08ad068640087f910260f5c0d047a589ae1364269884b0862216a0d0c0970122024c0d087a5012e024404981a11bb5213627283ab1b590326064884f098e2132064c4cb09a2219205bc6150192031404b8093016d1f0e1a087c28c6b174431a43ff81360ffa608c1411c811ede3db8dca90d73edc1e14315812a024c149831490af3244608483d8636095a3f3c83d10d6215c63687e69caf0254049834b0ddd395623083b89ca7111c2504e51806200bc14e40f389ca0eac0798b509c9f18342c184d90c8d2a2626984d7151137de017844d135a37dc25d4e4d89a62ac2725c6130c512aee26984cd15752d561d88b548e8f14243a34e4789a6191a721c5570acd38fe7b686da9c7b2b6450c4e3b946a247c0ea89689c73246c51381d512c138de0bc8ba69c671764508426f84de09846474e31802607ca716c0a104b538ae20689a89c53148440f4e27807e12ea657c581195d26362878542896b179c4c64391872212d44a84e23935a07ae0f584ba858317342ae81cb04ee0b041004e2180a202b25c6cb8d0065387e2f8851109e9196619685e11bb219643364d9b8332366a1f0c44707c137660f68dd89c1b380c1088e0c9c3b176430a84dd0c51386e2758c848e83189c12b405f899210f429183a100be0f5c3a0485190a21e3270cc32d05160bd270bc5d3113d03ee07b80fb0979361e0bc8d869b0305e40b98d809b8f179c0f68dc69c2b174c26b86469b1705cc0bc8d8a9b9b37346ab4dd782ea375a6e6c1751b99361e0b98d869c0700ec701469b841e1a6a709c20704060afc0e54e11805a0452707cd49022938367c682809c0b15442e64e03842201da151c7810545380601b80789bff108441c4dfb87a612ea6fcc28b05ed37de0cc81689a9700c40178d4a838f071c139820095870034009838091d323a456181a7118523a60d581a511d10d9e26e836683c7016c0f14df5821a116a600c5d1180216742cd87d08c67177c2c686329be70cfc1b74df18cf21dca38ec4cd0c8d0bb62e784d90fb106ee17681bb0e3a1b3a6e1c5230ce619ec6e185369bdf173c26c8c6e908717444214b1f9672161c58f4ded839608126f4c5571dcd379e0c8879680d303ac034819f02ed379604a827301ad0f0e20a83790785377e07e824e9bbb064409643e981d2108420280a7003e0fa2158c4dd0561351672381411a89376614582ac9bab056436a4dd1888e142423e4dcf8b9216ec16a4dc99a42152c6a04dc785160c8c1564dc58b021c6c3978b7d1b8734740e9821504a537062e482d89b7f03cc2794799827a1e6268ec5811a3936f63098bba9647135c59147cf8b021f3a020c0df00811e4626d87909b3f182c6cf4c8180ca32026ddc0631f45260e0c289829293018c4a4469b8d36198c03b800503e531560458c5499d7174467547758a2e1dd47964b718ba62dc26dcc4cb0c81045e02c8f1b022d140e28185429b6f0d141a180d69b5f13ac3664dad8122025c2084c7d8126025c2604b8d9a7e31f239acb8d0e690fbe26483ee95bb0c9c4e348af864e22ba1adc19f06b52b4e56e84cf09aa2b4a6d3c4210871369610182ce876b14ac1da4d6b852635aa686c5f91a19368e50885731439091e10c82468f2313ec54e47858f0a1e4467b41e986fe07a41544da1890e0ba26cfc61113ad110e1d4844308c52aae2c585851555291e6c98a46842f3aac10b8e7c9b07025c6c14d9b833e0c426c9c6151b25212619382f686670dfc03e8849066536561688cff05d1364e69f87d7888e1f5a05bc0b7097d36461bb83ea9b1b086417a4d13817e344a0f4cef303d208f41b24d89832a03f409c476d81821db26c2c1971e8126be01689ae9b070e1401943b5803a00c41da4d7d84a635ee1b68d7984ea) (ReplayFast.packedGroup 6 0x46c6b18d69083a058e0098d510116062407681331f2104b608d8d631ad210740098d510312022c031813301da00bc016829f1ab6039410081c72016088c06a8d591ef61b841788163092a25446b283790791046e0098d51005e2e245c2811b032206246b38d530856040c082871482370b146ab8d5b0266039473382250a8a0a9c66b820f199a35640098d51025a0a946af829f02360dec045836117290dee072811b050e002c65e86b2858b155c11242a7803615d2150cd5f17823562112c02f107d04b6211801b025a3b9466b412d9ab600bc22583cb00263544076846b1ace06440968f01028203942a280131aa204cc5c48b850d36355c0fe81031ad2354c20f8c54833704cc076802d1f22040614f8204802735a46ad80131aae357407f8101005a0af40ce820480272e44072846f1ace107c0cd806501fa354c04581331f763edc7d087a90026358c2a580179856005a009c01301aa040407f802f17122e1438a419b81fa354c0c6818a802739cc6b48225004e0084006801301ae03640cd8d5701fa354c04581330a9610740c086df187d08960cd81f71aad004e0cd8d57002607de5c88d5a80271ddc0098d590826066c6ab80fd1aa604cc21184251ac635a46b3854b031a3332009c0131abe07dc6ae82bb158907de0fb8429005a00fc11b41f781fa354c04581330826066c6ab806505ba1a24076802d1aca08dc1758795031711bc6b3401381fa354c0cd8d570042009c0068d690026036406b8423084a10846b18d671aca127c5f5865109f1004e6b480fd1aa6062c0cd8d5700ca022c0998b83170e08942ac8fa11f761ea47db812f08e6358c2a58a8f0f060f246b0801306fa0dec1c081f7054e0a840278d5d0c7e335c3a580750bfa181c47842258bea15146b480fd1aa6062c190819b1aae0194045810101fe04cc076802f003600b45c48b850b9a149c1628d59062e06e417883870e0e089411c85771aca156416e8ccd0d12058c0ef84951aaa23e40ea8d6709ea18c454c455981fe03f420f841d1ace3c546b14387811604cc07686a91f8e1a248058163083a106424a8d631e263592162c23710f608c20cdc32b033507f62ac855b0b9906765c28b890bea38120cdc02d040104ce099825d005a08040998d6904e21822073c87b02f60c5a065c29503fa14ba05cc0ed02d22ee2006c00d1aae356c13080e50196335c05f8949001a355c05c8d67043e0b1404580091aa606540cb8d511abe066c15280e6817302e40ce8d50817306646a9819f1abe00346ab82a50172039e7a78d5f001a355c0658cd70932355473080e6858b032c66b800d1aae01940bf82dd1e020e1c1628d50870f02fc55942c5801a355c0cd8bb9032e32046af419b82fe3f820a4c85b1ab9032e0658d5f0336065c6a88bb9029209b678081288293032c6af819f1ace065c070821f1aa6022c0068d5700ca05fc0a482dc843f107c6b44149801a04ce6ab82611ab5032e6ad80cb1aa203840ca8d53011606746b3800d1aae083c0068d5704da01940bf86fb1ad2260435740cb9cf600346ab80cb041e356a065c00d1aae05fc73887dc818b038c701400d843e003466b832b0291003673d80c5043e03840cd8d5f001a034403b86650d6a032c10081c7037e35646aa80f11ab5032e195821e818b087c06880cb018a2e245c2803b007a35546b081bf040608042fb82c502660e1a10fc21f017e25242cb46099bfe357a2cbc1491ad235442cb87371ac5165e06885970aae080a10fcd511ad2335c0a08e65043e00ec3ce8d54843f0504006892b01c205fc10f8077001224ea10fce3100c200340bf80e1125618247ca8d5304e2065c6af414981a2080405f821e801b02fc06886dd1aa239d40068e7d040200740a48f7e9cfb1b743554e758dba354405f80d1027639ec66b8f7f003a0cac10046dd9cea1b7466b8e7b001939d605f80d10402007473a813b1efe335c73dce311ad139d60688201003a02fc777800c8dbb1b7405f85571ad2358c39b89498276021239bc41d053e1cdc6af89490eef03946ad46dd817e034410f8202825710746b4400d81a2335c00686d900e701cc6aa400d99ae01840bf85450aae35a46b1841d001a35440cd8195033a357c6a98d6704e218c404580e1187500366b485571ac6107466b800d01a208040df8d5519ae01ce1088d5a801b358c6b4854502fe0a7c09586850dc20f1c1e48073001a00446dd827104d61ddc6af46518ca21b72718c0d117122e140a08d511aba38c46ab82bd040e08042aa8469039538c673281411aa211cc6b180e102fe01840cd8d5f04e206546a9808b1f763fac7db8e750f060f2403a8e309ceb152c739c4731ac539c60718d5a92570a7c0e38d5904d602340688201037e355400e8207017e3bbc66b870f083a24aa4a4c17f04e210744a48a97011a39ae0068d59079215144a1479d99ae038406881bf0dd61b646b185451ad210743ce8bb31ac139a60e3808d1ab1396e14f82009257155c6b147779cb6356239bc27701d6060c7a48eef1ac200741ba82030a8a1ddc09545998e6e16620fac1f502551cce0c78063054a1ccc7dd8f911fd6003c0fb47338012002c3994023811a06e4011892b1aaa083c4858cd69ccf35a4732c41d083e398e6b1846b1acd088620c822091f7095411d821111f50b1e1b18fa10102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1406c800b002600347068f948043052466b803d0045002e0048d5f002e354400280c1011a00040058d59004235540e08027004619747c080350d26355a01ac2a503e1009e00280c10292335c10782011aad008e00280d90292335c009800d1c1a01da010c009002e35446af814919ae08440108d57054a1eba010ce690013357c6ad80210116354c004829f002e35440c7814919ae004c0068141024e1a0c04080b880430a7c00b8d51031e001406c814919ae01847dd8fa7002e354400280d90292335c0308013001a356c3968baf1305005e7398d5b002e355c0c582610292335c107841b030e001406c8162802f004c0068c27065604e2002c0211ac6108c037814919ae356c00b8d57041e03940068005006a2f046ac807b0a8a3ba46b0803d00461ba45ec8feb00ee009c31640238042358c211807b0a8a0f2c1b980231aca35a4006806f000a00d45e08d59002618f424a81251ace06340b58d52824b11ec655407b804635946b480211ac6108c006806f000a00d45e08d590aee005c6ab8e671ab609840a48cd7041e09fc66440058046359404780211ac6108c733806f1ab6005c6ab82610292335c10780e5001a01ec6668005054101ee6ad80171aae098407280231aca023c0a48cd700c2399c0108d63041e15147748d61007a11cc7ca81411aa100167338d5b002e355c130814919ae083c0728061002600341c08717000a0a7c1528f95025a354201acd5f031e064c72c40238042358c5ba8545002e00340108d6300de3bec6ad8d69004609e46af838b012e108c7338d5704c203940098b89170a3c143998d5108f211ec0e684f5006600d40118d5f0042358c7338d5b01ca005c6ab82610e66354423d8d670c62064c23c838b0846052466b820f00c22e245c2871500f61f2c7ca407b8026003409d8139056e3572011c0211ac6108c733806f1ab6005c6ab80e5001a2f046ac8b750a8a008c239846b1aa206446b34021804201ec6a8846f030e359a03dc1830041009e14f8013001a04ec092873e8043356c00b8d5704c203946b4841d0311005e01082731ab235a46ad8b89170a005c6b18557107e2dd41c78d650aee009c2c98d0d03923572013cd590292335c6aa8255042204ca00bc017004e06cc6b24027804209cc6ac8d69002e107413b8d5f1ab603940a48cd700c2009c1428d54804f06fc5d940178292335c6b083cd002e00841398d591ab6009c2c988fb1aa9009e0a48cd7004209cc6ac8277004e357a00bc0211ad210741398d59011a09dc6af825d1ab603940a48cd70a8a15440fd81771aca06cc6b0803d06ea0f3400b807a82ef35a46ac808d0292335c2bb8379002e24dc1e68d611766355412a81338476241a00bc545083a03940a48cd700c2004c0068b89170a08446aa8d5d176635841e683c51f6e005c7dd818f1aa100860368d5b01ca052466b8061001a3bec6b2808f0266358c010841506f208446aa8d5d1ad21b647c78693057a09942a28d5f1aa2063c329413380da003421180d70056155c41f402180da00340108d67084a379406b81331ab100866ad8d69030e09941bc8415011e03940a48cd700c23eec7db83c904ca03940a48cd700c2291432e8013001a151436c8d551c06008470641339ad215dc3e2412d827604e208dc1cb040504061328fba8173046c0b440279ab609a410a808d00420614070829f00da0184009800d004e08446ae8d55058e06fc20980b9026601e40808d6100b604b2099c41300da004c01a803d1ac204b66c18de91aca10546b140b986c6197405c86c502370bac1974101879a087c73140b98026003432e86c50c7605a46a940278042061414f8d5b01ca004c0068dff1abe04040138d5d057a0afc15a8d510d6202e449d41019abe35640498d530dde0bc43d940278042061414f80e500260bac149832f0d8e02045ec8f8b0d620b346a8402182821aaa00bc14d027211a423a8d72802700bc08d8d63002e354c0098413083610546b38d65096e2542009cd691ab6046c6b180211aae152c0968d67004e05dc0098d5102662e440c18100804f00846ab811b1ac6004c6a88133004e1ddc6b4854b0e66357c13a8d5b1ab22e44664869f0dc22fac5478d651dc23582013cd690eee005c6a9812d1ace12dc6b284950042355c08d8d6300263544099854b0e660f8c6af857704ea3562010c021002e354c0828103033900860108d5b01ca004c6a882771abe063c1398d59011a066a010c0171aa60414017801b0042009c0168b89170a0804101855114ad05de0108027001a03640bb412d805a0a9c6ab82c504ee396c1538d57058a09dc0098d510322005c6a9813301da04b47c8808d1ab20c34498412d805a04b42a28202858b357c08d8d6301da004c6a882c51bba1a143708fa7054e355c0c8806302661ddc7c88ba11cd50b161538d57053e004c08d84e9002e354c082802d0ef20812153cd5b1ad203940098d510322046c6b181330313152c5c8810082c704042a58d6882031b7c56183c8802f35a43bb811b1ac610740808d570a96004c6a881890116018c0998fa104461ea43708d5b1722005a096c11b1ac6004c6a880ed0042009c00680d901ae10942108d6707be3592080c777025a0a9c016810102c50a9e08d82258256358a096c02d025a09dc6ff8200825b1ddc2a28d5f025a) (ReplayFast.packedGroup 6 0xba40f9455b863a0b8c0418205129a220a2acc27f157e069447240fb96aa03ec08a454d864e1daa297c5170ef514664e689e118e628ba28bc46f124e2a72286c8b9118513b62fa85ed0acd133e2c18014893f111c28483670be20f7c493847997ea11f2091c5bf0b6e17142e5812282ef05dc2604475820605ba150c587054111a626487f8843f178c10f445783064072225c4cf16d910ae1f38df6848f161412344218a3222120f4cf7903d1104e06d8e0087f701b46f243e385b637ca1efc4dd15790f162f8898c875b03a47154399899e31ea198c58706610e1e1a189248443019411043338c2e0cca1c0c6150fad0df618e825a86f70c64563437389920fea1b5c4c916250b1e14a852e858b173c51142ad80ae3cc2155c4b711f10a3e0c9863118750a3613b820684ff069c0d588be8293173c21e864907de1a540a484a283bf133c6098c0a802b00544f3827f183d06de2f38dd8808b17e454e89270abe1dea00ac36b1482077c51980150abe159451f827f14560b142e787d9058e1fac27581a706e6288445481b7175900560ef8a330abe077c5198a3919e2077c519891d137e07b41b58a410bca09fc51585d7058a203440885cf0cb217f43ec89d30e9a1d2c3aa831910421bd476686b70d2e0dec1908f351b5e0ab415584ed144216ac146828f1c3a137c50b8a0908ae11540868797008a0e6400a437b83be28cc2eb882104fe28ac1b58a4106f613ac51084df17ca2eb21bdc27f14560b1428b436b83be28cc2af8a390aca19dc51f89bf123a177c2fe874b0d6e2494190833b1bb2274a0efc2cd147e0b141b581df06f6259c675874d0cee339a1bdc36b0be22634407881303be0b3451f82c5063a0dcc1b689bf1b6e17846058587086a28220efc5f117ae077c3d6436b84fe28ac1668a3f058a1e8c52082c70bba17f43a68c0b0d8233ac2c3896714120dac2758a21088e137c25e84bb02b200fc4e986d5137e0dce13f8a2b034e0dc416d88a886d731c43b58a4086c714342a1432f89d61dd20cec19d04b50b1e27482c68657056426042f192860c3a168c46f05b10b1e1638a3f059b09fc5158489034e22a2163c27f145629043f582c584fe134c51542bf89c6392a15ec4cd02ba342a150c4d510fd00d62e9803484ff09fc1508485147d0a862188a0909aa27e41cd84871152146c150881b1472177c2fe874d0dea37d2150c2bd054228fa15ec431141213643d189f90aca158c5198a39054f174429085871dee1d62152c5d916f10a8613f82a1198a10c450442a189ae29042ee85fd0e9a1bd422d810d090e22a2142cbad181509fe23f8a16819f033c3a4427b863a0da20f1c05b03c509b66088d3c84c339240a08d4684bb137c1f383a708210896044806101b6329a09cc71f0271087e292858d0a9908062e885d315bd03fe07f829c83f70234444405980b239520fbce51071907ce16982d504ee046a0f8ce35028234820f5c33505262d320efc50915210726308828b0d3906de26f87cc836b16344a3419d83ba403c0f0419b89a2145a0c6c5811a75062e2eb8b571b25062679a876f0d821c0469282f680e710a4039417782d205bc0cc84ba82c7058c0bb893e830b026411e821682ef24cc0b1839b1269058e0da893282930fd439c413380c2083c1308f94825b19042d1853482570c7470e412783d6303a092c051014d040608084811485040652084e5141a137438285830b9e131463740f18b3e302a05cc151010502d6016801b03bd02c60cf8240815f16044214081875a0f4203dc5a31db101ce1c2895080df166c3b3403589ae04345a24027805e02ba011c55716e9008618c836a802f06647a040138882177423183970c6d003e10c8e18801b17242dd82d0801704ec08c8784801303dc0b5400581ca0402001c8af11660ca419688b4800300043338d5a800300046ad814919ae083c0048d56800300040a480051aca04ac6b180171aa2335c0068d57000619747c48f8116ea15140f98128800b10646b44003801a355c00b8d510292335c0a080051ab6002c000812b1ac6036403b802100063584774854504da1a6a006c00b000a030472f80171aa2052466b81411ab6002c00280d901820034701865d0cca1a8c35a80131ab203c40078d5e8027199435a8d5b000a0364141823902f500266ad80010292335c0048d868017000414f800b1aae005c6a8814919ae1b8c6ad400b853e02d400b8d51000a03640a48cd7001235546ad81410b62380a004c00501821bac1124001801200046ab800b1bfe052466b872900e5002e00b8d510292335c0a080230015003e0db86ce801700240008d570016005c6a8800501b2052466b80611f2a000c01d8dbb1aaa0a7c037400b80260234045800a8003005c6a8814919ae0504000400b9aa62f746ac400183ee001406c8d5b00160d8413d81f7000a03640a48cd700ee008c000800e801707dc00480171aa2002c0c1800e8047005c655400f9ab6005c6a8814917be335a005c0171aa2001406c814919ae023404580b11ab2354c3c98f3e8013356c004814919ae002c108820f004e35540df8d568017001406c814919ae018400b8d511abe063c0058fbb1fd63e9c0118d57054a00d40078858804700240a48cd7004600ec6aa806f837e001406082008047002400b8d511abe063c0a48cd700c2)) (q (ReplayFast.packedGroup 6 0x13d4190826d034a22aa1abc1a5115909b606681a511410336632815d0de61a3435f8755165e0bda01ac47f090a000c18d831d019a11fc4ef89eb13ba271444c860f099210f42f884ff09ea0574234803506421bcc37f86bf095204f617c85710029033618e89df13ba27a444c810d1595000e18e8003019a09b409e847f0e8e27ac1ab84d713b90d5e68789e8827b04f413684870e8e000c23f81a503fb22b4376889e827b0334313831b04da11fc2438791124e13ec18e8747088e290c09e85f916ba1dec17481fc85af22ac0868a1883fb046449381fd109e02fc0428785115504f608c835705c6293c4558927027909b618e80cd00061c0c2cb826d0b2e0c7418d80cd05ae17e438185f5145227344dc865912350b5e18e82d70ab512f651783d5835627aa16bc0cd063a0b5c4f480cd0cfd0b5e16b800304d90b5e16b831d13c10b5e313844705ae12f4274831d06361d1c0d5851885af000c1ea84e905ae165c68784d3063a0c6c3a38519969614622cbc31d0ab71d1c4f587470ab515d618e87028a4f1afc2d0884887ab111c31384bb0636249c23e838b084e056418e874700061894310871505120b5c30183d50e9911e62698a8487ab1b042e783d5145e275c2698bf887ab09b44e6884913c10b5e18e80cd0e0507f6312862103f909b62698d0e8397134c3b340cd8bda033428485428317122445141718ba60e6c5b8817907a9033618d80030199037e2e481f2819b122424081190c0e189c28b85ed088e189431085650ac619143bd878509d2142c0668c0f07a600544568cf9114d03364278f2302d1028e26b8e4c80db0e3438a404581be05c2001c06d019a000c24487b88007189c18d818b019a011428b850b09f613a40e587470bf2000c22384930c8a0b5c18e81190c4e0c6c215861b18fa189431086070ac61e140f9884f1a7e028c1368581104e23ac476858d170109b647288ef11ea22dc2f18774831701b406686270636145c0e587470bf2000c2678447141612242b18119063a0c6c31286210c0e07cc14a818b010a1e1446c858111a9062e0608d751b4901b603680cd010317ec2b3406d819a189c18d8517008a13a40e587470bf2133c18e808100da17240c5876b0642154416c418b880e28da040c9db0316153404085811641062e4e78581150d01b6022846b0a16141c0e585f9088e189c63e855d00da07fc5de40cd808a11ac18d84fb09d2072c3a385f9088e0c743108565019a062c1368bf10a4e0ad42ae426d84da27ac54a815a859f2ad42c68ab684db156c3b5815b064e06ac423418b863a011427d8702819b01142b286270636145c28584e903961d1c2fc84cf088e31f418e86250c42033413685c9109e303c23c838503160b3a23cc5c9008a13a418d81cb0e8e133c223862718fa0c74312862109e61d7c0ec8d3f04ba0b3e4ed89c9141a1534505426d97e207ca022c26d0c4e072c18d804484db11e40e584470636189c54e892709762d741368023059d11e623c8487063a101c286ca27093f06ac4f144798c0e14321b3ca4b165109b60e584470636189c54e892716ba12ec3128621032e213c38641cb8e8e127c18e831b0006072c1ab836713860c9c13681ab137109b64db8485090e0464171826d11290d9e24f831d0636072c1b38479034a06ac4568487145d156e0d58a2e86cf127c1b38489090e19fa1b3c49f063a0c6c00181cb06460d5c08c855b090a22ac1b38a188ab7127c65a81ab093f0c7424f89e90912121427cc899034e278224fc31d136227ac18d81cb08f3179419686270ed617f4274874d153a1b046ea436785c609b60868e06839727140e58261835627320e5c48701f7069444b40818e8e2c6a001c4810636111c00180810a120d9c493879b16b9020618e80030636156c06686210c4a189c23c842b039617e42238c7d0aea03ec0408517006634fc5ac82d5020e07fc2bf40fb8aea156c313831b090603ec22381270dca09842cb41fd83fa0b52130c0830a8a125428b846b093e2a746a2811f032e09b4130863109f2107c13885988b2f11e418e80030636156c31384470a2e2d742858597080a09522cbcb4312620b3a2bac0fb0acd156e241850d863a0ba224fc4071149000e18e82e106360c743a3835701f6189c001849f04db04ec28b826d010604f2001c479099e03ec2418002893f1434203c5810029000e313831d06361d1c2ad8357088e000c20386e51d0e127c720892701ea1e9c25e449f810634f411c849f0cba197c7c4866902521b6c0768db10146045224fc0c51d5d101e22383d1080e127a2adc4471c4613041e88483124e013c3c2840d093d04f6703813d1c81127e1ab80031c0e05e46d841cb8bf2111c14a81cb0a2e0b5223cc31d099e11fc4ed846d8356280a07dc483063a133c07d83ab0c4e0c6c240849f07520ec42238c7d0c4a145c230846d09d211e45068a0b0ed6276c19383291062291a23cc4e907560ec42938ee308f2236446e88db11ae16340ad4479863a0ba43c2446d8c4e0f7c18d851701f60eac22384790c4e0f7c18e847f01f6118418d851707560ec424084cf0bf20b8c43e80c31efe1e1445e81ab11a503ee223862708c6120c2ad85bb08da03ea2adc62706361204223846308fe120c28b855b0c4a18845aa8e0e8ab70c7431286210b9214ac293853f0ab6) (ReplayFast.packedGroup 6 0x1d9236ec0071a691b6e0038d3e8533001c14c46d5800e2f02367c0071089035e00380d68d9327ec02f845b040227d426b84070d3619047ea8ec91e6e06ac52e8d3115d51b1e39384b488b71b1c551843108b6121c45d445b95420e8417984d7021a116c37c86731a561fec55246c7890e069444d46b1821a226a355c3a1118916b60e98a5480bf1d1c02f452d97ea1282251c58910950bce2c3858115ad09462f8852e848f14243be405f848e017c4f981a704a1017e218805e848f091c4f742bd846e09d42a34247938e08044fa80150b0227c421e869b13f6385415e874d09d23cdc40d89f681e303c464f405f80be27b20a4c65703aa09f4078c2470e45017e4f7805f040227d407886b115d103c61d0858709aa1b14355856315e9017e100805f159e2b4421e8ad514fa1a6c2b3881b09d22b5c2c082bc80bf080402f8ae715b6349c26a8caf15d1017e36382010d36132c296858700be2b8c57283d70c921a543648ae1103613a407884a280bf0bcc40d84e90b0e017c40d84e909961a6c57b81491a562bb2179c201087a0e842c384cb0d361b3c1eb852300be1f3c27487190ce6150c37f86710bb633f42be82f30b591b3e34d8e2915e91b2634d89bc8a5b132c36382010d362b7c579843d15e2160c1eb852d1dbe13a440d8aef0bbe14943a78ba48d8f2a0c5408a7f0742161c1f746c598c2017a358c3a109aa32ba150c2a110591aae34d8e288d53000c31446a3876220ec231412f853604bc083469f95ca2b64579469b8c1a0052349c4fd0a851a3e2f88a9d1b121dea346c50910e11a2e3078edc8d130c347af468586ea0e8a341c4db177519fe2c18c688cfb0cec5f2420b84162d7a333c4dd16d5196627d877a8ca718dc00a46518c1e36e231dc63b1d1518f67458e770c77152c747462d899a2fe2304c275024517b614589b88b8b10b421a88648b63250c33e459986a6387a2cbcdb7124915c62b887b68aeb15dc75a457182f205cc6bf42478d32091a2b7c09b000115b611d8d968ab7000c12d45198112023c6c7444f86360c3a226cd0d171900ce30a85cd089e1134019404d809a078227fc355125a13ca254c05303c112963058611153d041e0b3844f020d0c2e0cb830b109d11662ec876888870cec18c830e87f300fc1ef43f592420f560ea896a864b150c0758cd48647182c15342e3807203840a1807684c3023412f8fba82fb26ac4d18585167100d629087588007000c01a831d03160984244817c84c306ac0c5c9e1034a062a082c16f1ebe328c082802f01a60f2c23e42518912226a0d4c5d1195d000e01a80030ae906860cc8f5e82fb069c44c41098be20e0c4c683ca819b01047b48fc0800700d418d831d00062734039c1ab1389000e01a800300e6068450e8251142203343798c64819b189c18d8003006a01cc18e81090342278412880cd143a284421e815d0c0a173c37f8a4d094a0f4c27481a90e9a1a2c5fc817d01320fe42088a0283533cdc3368a29103628ba066ca1d142210f40ae88050c0a0e5c22c86f30dfa1a3437f868f0eaa2934252817d082e0264171832302de05746e981a90276053476480cd04c23172191c01b005e17f41dc85df105d0b8e0d4815d027624b407a80f702a63b240668e2504c30c9454b41a180060c740d081ab13bd0686084831d00e605740d581a104a227746328f270d9109462418108834306ac27484eb13d617c427a8321019a120c4ee4109806a0c740848137914606ac44c4109806a0c740d381a513c101ce08480350bf6124c01a810900060c7409b8073027b1e84508413793be06ac50e4073887a00d403980030c0a098430886270c4a18840ae813713e61d9c301874d0dea1c042b98a4d094a0e5c1fa839f07a613a45018a270822094427985c70b9214a4216871516c104de130815d063a04dc301874d0e020dac1ea4137806a01cc2fc80030c0a098430887670c061d343608701149a1b2427484f5064204f2039c073063a00d417141098c42189c18e831b000600d40848073026e10fc3138463072e181400a850d0b9e32ba09bc007087e118c2218b6307620b8c0d0813685c726e413fc1ab136104de21f8d3f0f122fc459881fd1ebe034c0cc83cb026d098618d831d04c101ce18e831b00e609864e2803504c1072629284b480e700d4001831d064601cc55d89df02ba10f414586110bc2173c60585fd0e9a1b040e482fb0ade0052039c03500060c741918abb0c2217842e7831b0c4e302c2fe874d0e0209fc0e48073155e0574254856d156d01ce313831d006a0c8c18d8003087e01ca13fc43b00e701cc55b848304fe2afa039c109157617ec14f86110bc2302c2fe874d0e021b0414584ff02e60c841968abb05f615c403989eb155e17c427a84e9094d01ce231848305c623a42f884f51c3e01cc7af8e6e86470c8c27fc4ff0d8205cc6fc44ff8e9a3b22278c565143d13be10781628993024412a445d82ba288a1aec35d14350d5e23f81188523117400a41fd8b92306a01ac4870069062678d892c81f7036c617403581f600d4242847f00060c6c11c81a51142227c44b88ab09920c9c0ae818909e213bc2ee83270f1618ac0fe85fd0da206a43a686c110920be4148826b0ad607ea07dc03508fe1214001831b01f609b60d2889e81f703ec39d835c81f703ec1ab85f109fe))) (q (q (ReplayFast.packedGroup 6 0x385421889cd014628ba15fc003057e157c2f085fd0e961adc0d589cd1452371c48d426d890606ac2438a10844f00940418227090e09b42c28cec844f11b416786170bae178401285fd0e963b340018ed50a1a1b9c5178863044d1b9e2eb861700063b542f887c51a52201c3a4450d8356009212cc095012209621afc2451a41028e0518ec6859f020c243808304da1604286426d89061e0c13640a38ad6089a012c083004a120c24380a30c1a255c2c28766804b020c24387b10106120c30685e10146009437389eb0bfa302c3a6874b0e023b34167835f0abe1ed21afc56913c20d7c4ef42cf955e2ac41678e1a8dcf120c2f0855f0dce17f43dac7530cf227940e489108dcf17c4051854309d2277430685e10bfa302c3a685690e0220d44ef40258f62000c23684df1b7a020c2f08483014618342fe8c0b0e9a1d2c3608ecd13d600943da86e713891ed62b58e191389009626f84470f6a009464247b58b1a1ed2167cab90abe0b3a012c4e9004a12ea3d8c083090e2114051860d0bc21ec460544b58a4a163425a446d8106121c2364843890e020a236c5e1108618344228ca91816160c23648458906020a421c7710c1a1784605858313b520ee1d38972906316fc3048546905f189c6df481d989a0322409cd431a8e15dc69648118b0637ba407c60d102513e630685cf153511a62208c43056109b62f08cd8810700540418895034a26c4041c26d0bc217f43a685cf09f2020c0d28e4f08622272173c8f9007d020e04184f90bc217f43a6860d12ae161423f8e1513b9020e27c85d70bc217f43a586b70e9a17ec17385cf010611a40d28e4f113a138c3e088970abe371c408468389c61f02234c1a51101020e2f085fd0e9a1bd444c808302322774086846900062f3c34189de8107000c04144f999b613e2270c76d040d020e27082a5101e020a091c0c10246094a136c81d04da0694452480f809e04fa136c81d0bc217f43a6860d0b02203c70a826c903b17842fe874d0e36278c40e8cdd13b9207623f84f888c724440ea895681070a942e1813f0106118a3bcc3d30ef1203e3068581182e11fc407450f8a22143a409c5851c8d20464f281a5114d01ee2cd807a8d13065c344442b89be10aa28cc08b0a31182618486088eaf18343ab412d8ba204b230cc0611f2904ce071813284d30c746be40af8c1a02ba03dc61900f5098e0728262837709a40dd43998b020e62198c4d506611b9659a86e4901f134c65a480d899a2802214c73307d6034c08f8428900b0e7c1ce88d08ff7367c3b346cf89a625b21a6c34f069a1b3a3fcc34d04811e6e26c879a8fbb133457d47d989ae2bfa3ebc165098212fc2e58d9a898305942604759863a1d640f747cd807e12fa3e5cd811b991f161a78e1e8bff17842ff41078536041a3dcc4d709b22c1a3dbc4d909a624f2147c41f051d1ece3d9896f0b0225c23d9c5850b12299a3d7c58516751eb626b84d914c11ea607482568f4f0eb40a984628f3f120c172479d87ae086404d8da88f37133458542bf8bae0afa3cac11900011e4e3ac82528f17250c129478389ae134c508435186a2196a3bcc509125115e62bc84e91bf51dde6058d0f19e9039e07a80f701cd1dae21b842f103907a60f4807c8ed3067c2894765834a06ac471475f981a00fa3accb7704ad1d3e36d87888e9310d421680d68a0b17cc1a9850509e91cfe2c183d719810bc614982f08e6f136c31442f185e233fa214c2b108521cce22084dd024d1cb64938e52833b0c740ce47298bb2185422085cc8e470d1c1a480d68e3f094c25482568e2f339400a470d8bba131c2758992819f11040674707833e035a010c3350041033e2ec8615019d1bfe3058f468dfb182c3068b3a867f0cfc06b46fb86d605cc63246f380be27f2366c5811b85165e1968ecd0d7e1b3427485971bf11b26275879e8b2f0564158432b84ae071425440e781ce0b62179cca305b108062e8881e80bf017c24089fb00be1bcc100833b0bb2208426283190b2e0904179869b182e173c34d89bd14bd08064fa82010b12256437989f50402184c02f831d0d91080637985970df608044fa85cf0de6017c34d86fd138e27cc269875d0d7e26cc145895913e2110426e80150a46086454982fb07a60caa37ec05f0bb21a6c0958f0914b6131460b46fb8de61bec2cbc3410b2d1bee4e389f50b9e1a6c0ae84cd13661d7435f8df90642090464989f68df330d417a42f380be184c22c82f300be184c22c8ad50b062bc2379c6f30906017a379c89b034a2762364c45905e51b162f88a7a8d631c643388d1c8d5b134c4f942518a120942287c50f01ad17166c28e1f1e81080623f805f8402017c19d8f2900be080419d85978482159a22dc3c50b2d110e2a385bf088508064f789d908b61b2402f82010a12128e26f82cd888e389a100c20113ea128c2c082cc8947135c34d86410dee27c463284890d61116e22d8ad30d92017c100869b13ea1bcc25186410d5a1b14284881b03561712379cad30baa184c34d831b178a139c1798509088e1904438803f09421ab4185830d104a094c28f8a588d8b27b44f886c50029171668f87fb15d5001e00385c48067001c019444d800e1132156c007055906f600381bc8b2f001c2cb46ed800e2a2a374c00716611b960038cac8dc3001c6db46df800e) (ReplayFast.packedGroup 6 0x4fe2f9831b069616c422241238bf2136c28b82b480df01bc09185fb0925048e1998003076a01bc3c585fb00420ba42148123025f000c12d8091009204fc09784f306920b62097c0030f1613ec00641238bae000c39b84290bf20a4c18a88af05aa0d1c3b5406f8666000c21485f9076a048c037834b057a094a037c487195201bc0108333090e11541da812f08e9048e001878b19fe0bc42e4812304b626a427944758c061d3437a81ab0cf90b662eb84f300aa1132097c0030f1610a409885f9025e096c23a85c905b213ee6bc825288eb000c2eb84f307020d2609189a8825f10a400185d705260c546b582f107020d24294875f02a604bc12d82530dd2027c18686d50a0e394a22ac4cf13b50cce19985d7004211545d6826d8b9e180c136827e88ab1cdc27d88e1007e0c7a199cbad195222e213fcbd70ecd01be03787a3181507ae06a86bc81bf171c2e080de82df0ec41d4827e81932eb43fd404f85b607aa010c55f0041009e0138666804310a40108189063a096c13483ad0ba50086214802108ea0d041b7402188520b6c0108cb908aa05bc23a861306a20d042f9877d009e189c1998a750852175c21f8e1308de0b642e484f30d460ea436d80c91105013e3be85f306820d4430985d705b610fc709804f08de3704279447588aa10a40b78d9f175a10243b343338c4e18842eb8027088205dc417853d1ad9013e027845f06662eea22ac47f00410da619a8d78804317ec214802106d2124c1da81311aee172414b84f309fe3d240ab43698bf6008421482db0925062619a8be482df0c6419a836c8043008421485d709e61724295816f04d2062215ac4db0cb106262eb8429004213cc2e485bb0b82171c0c481f3026a008427985c10b76175c2e384290b9206240f98131056906260c480210bae10a427985c902de0b6c08c82b50b7607f47af850102090ad60c480210bae10a427985c902de1f0c08c84f30a5214ac2058437010a01743fb87a50efe343c3f341898bae14bc214416f86320cd439b8369063222a445d4021886e26a41be853d0852175c29781891e36102c15a802102de294a15ac4290f86102c2eb852f0e0a24140c485f9072e0b6c027833308aa0ad41498475109228f42ef85fd0e9a1bd42ba44558e0a173421d88490f7228f42ef85fd0e9a1bd422a8a1a8aeb15d44a248498bba19b43a686f5109114be2fc873709b613ec18c852e917b0a4c1c048bb85260cd44d0872599461c923dbc38704651eb614582fa8cfb284450189f30736368a214c67d136a00542c184290f5a22e23cfc487113919f62f0879f0bfa1d4c33c855f08520ed40128bad002a160c5038915096a283433e82688f3f10a45e888b88d97142466f44298d96009421485fb06fa07bc12281c70f3e2532365c47f0f6e10a401285d7123624342f0899309d207bc0958be512321a2438689210d9610fc2f881cc91731a6c3b344298b9e11fc5d686030e9a102434d8646804f009c21448b78676249245ac7c7181522ce727874c8fa334243e88646908f17c4284884715220a7207dce3f01f50ff626c83fc8333066406b48af85e621ea454c9431a0d21263ec8849130a15cc4c38583133115762c3858911f911f623e85c70ab9225e481858b127d11e626c84789113267c2c0899a910f1d9c442c1ab13111d0639e874091071dfc3b3487f91be0f5c46d487d829a11f2438c94101362422358c6b1193d21960e288868d73191c35c8dc690c729bc58f41cd8c26073415e485986860902427c0c104ea1e4c2078256909b13642668b0e909707543e546c78a46371436340d381a605a2424c9850b1616142b98b0c908f111c412469f8fa61a7a27ac46f0a8507960f28546832f3d7c0cb819909e920063ec85df10011f662e78c0b0bfa09b63ec84d704da1d32421c98f108500ae01583b91b59094626e8250908b161c30e48439636162c4d248358b0e16244bc423181a208c418781971e150ca6564832914d91aae46386ab11990e562e5839488a7190c5b88c070ce6114a411c60b1a091f4e4118835164d1dfe635877f0fa520d61cd839f1631208e1ce839f160914b6235852c90271624534480d834e069456047dd91ce06ac46047378c2a1cda3e8c4cd09a62c223e5c5d10fa102de21584df016e1fda3e2cb2507362c42390c39d073e2bf2286c43d0e41051628681448f6b15042b341bd8bea06f42ae47b19192233c27588ca8aeb15d4411474f8dbe35e23a1c85710460f34376cd8b1bae0002373c02f07710fb61f685428d273f9c1ac45d38a5613ca2bac571041a1f2a110c1830441100e2018da68a6b0d0c376450d8a1a083c409450d9d5615d475b4287850e3e3403b44b1807200dc00041b181c206c21cac5c907290b3e26b810d059d11b603a8162859f0e7c258878c831b17440c642bf8ba6190c339839f0a6a169c603427f8dd21d3a136ce4f0fb9089e26c880c825b17cc349411389ae1334507411184221862012c843004903ce42680f316a2044408986e8804b00944dc827f004b009400a40a38bfa1d347ea871b0259020e3088c16804b009404182cf0906089c051848704da17842fe874b0d6e157c0d58975133a371c480426d8bc217f43a686c10c1a16143a18a89182d028e041846d004a17842fe874d059e089c13682bf0e963b34360860d0356)) (q (ReplayFast.packedGroup 6 0x13cc206825a80cb1884129862104ae08e447f849900fa0a8c1b2837f07ba060407283f102da15dc20c806506b10e6621e83988c6f167c36445f58c2e1d24388822904ad0cbe263832e8bcf209c01682d680bf159402f45c38bce178c53845b1884a1c1a2a5c01d1c210f1e3b183c71d76152c74d43f587ea28da2d2c7af1349168e0e9804e8b23164413d432d865a06da2cdc293089d165e2e889f48b232f94170457595ba276214cc1d903ae1fda0e1c299062d03fe0e180fe8adf019c04784151f7515760728243034a0a02265ce39035e118e23189e2838f132c0e34559907611e22a6c86110b9152600d86e68a73164412d4231846205ac3df42d9851a3ca2133cdb519c60f346d941fb85b23a220dcce9d08363a82032c0650372099c0fd452f89be100460740c19286080c060879288f311e427945178a56075c27945018c2a137c3de44fb85261132267c297181102ae44988db02320b5c055856e899314943ab40f381e6003223ec05b0fed11e602e86e888eb0e9c1d786da88a717441cf845288d3346c44541c184ae096c0e0836888ab014c395445388a6168c2d285490a7106a60d48014888b135c44f435386a61d22214c01900550fe652a801487af025426443d180622f9a1b5c1dd009d0bb62c4884a839705741b5402d805a0092093c00308b103563078a24805b0bb406a83f909ca176478483d7002a1604306802d085103561eb80150b0218340168429116e0f5c00a85810c1a03542f081ca81ab00542c083d707f20bb406a84e50b02183460585fd0c6e18143a6839708821cbc1e883bd07a6049a06ac60d010e03544b04429945e1f1c04343f987ae00542c0860d0f06305c0e5c1cb13710ea653a8646805b19b43a6871b002a327c0e983f905da10a4336874d0e36005464f81d30b020fe418e82ed0e5e17ec2e881ef06fa10c410a83bd07a6103c01684590b860dc43d382e4805b19b43a6860b07520c7430a86290b6a05dc016826888531fbc1be80a1085a1b7c5f243f985da0f5c22a84450a660fe421483d51a1e16043d9888913320cb45f7445587ae0bb422a8445891a1114336874d0c1617443c1864688ab19b43a6874b0c1617441fc8429088a385432386cf0b2e134c4c844458a661c5a214c66d0e9a1b0430585d10b12391c00a800f13710fe6336874d0c1617441fc897712ea160472343f98cda1d3430585d10b12391c4e643d788620bb21eac4cd09a626521d4cb230c8d0d26017816a85db0bb44da85e10146074c2fe83338e9a1c6c177cc9f00290bb626c85870146074c60042a18812302a051c291001a028c50242918146003414a80150c1a37ba13fc003063d028e20380a3025b102445c40a388fe028c0968015140609b63068581039504b6150829104fe186c3dc812d04d909fe15080a30522283400a812d0b0209fa148cbd10521092604d82488147136400685871a1e028c1ce86f2856b15142b342a1809e0092051c5cf014616742cd881e85370cd41784295899e2812147c6110f9509c640286aa84a3137423441c78c1a1cfa0b8c4d502e1001e2188006825f09c4147401389ba004a073c29b01cd020e2ec8b2c809f013c041837d0fde03a422d4083809e19dc04140d584322732041c04f001a035445b8409038e04bc48780831219071e06a804f0812071c45b81fd04a20754600425192a617846058c010c2207544aa41c7809e19dc06a804f116e00343848963140a26ec4e7858b010503560278d2b001a0202027c0d5001a28dc50681c7145e013c0d388ac809f161c12889d70f46013c2c384d91169094630881ca838f0354506800d146e0a8423f8a1a821f1a4c1bf40d5821e094414a80d5002a19b43a6872f0e3607bc0958215077a071c501870d1401071e69c83d713e1035614a81c703de0df407480a70872007406a8189046d071e14a866d0ea61d3438d800d0bf600543e7831d03de0df436681c70092163417780e90ec233540b1894d092605342fa847c852b0df40f7831d086e029c00e836d04d209d419c83090db909460068a05099e0bb2087c00d052a094449083d500f628344b588430b9e136477b810f13f9094614a8251066611fc15a425192b6161c12842b5856a0a52177ca070742285214ac00d146e00344b185dd0c160a541778c0a866719b43a6860b081233aa16ccd15079a3a2a15ac1fd17a2343a14ac58b1409094668784d912b507f62c4858712b504fe39087c4825f157444b406f911e204c44640279a1e28da006c55f004e01bc006847f0042120c064812f0b9e180c3e8874c825f173c30188b30ab10326128850907f1009e037848300421154010800d085217cc037847f087e175c2fd888500060ba409f81cd04a50036037802108fe120c474842900de120c0648021004e000c3c5847f0bf60ba400683210da22a542ac858d0ec9009e21480210cda1d34064806f08fe17e42eb85fb0b9e0a5416c81fd090604bc15a802708de0fe216cc81d066507f61d8866d0e9a17e42e786e9026a117c23081fd05b20ad615a83330c361f42199c60b110d0b6630581670ef613a4443854d08f10ad630584d9110d0a56336874d0b9e1dc46878aab12fa393c4bc412f85d2037a064c42900de11fc01085fb09e6073c1d883a9056a1e2414a86db103a120c174812f01910ad67a4848314f1) (q (ReplayFast.packedGroup 6 0x24e208dc0950e91045e30a84df014a03dc08a8629007e16dc3df822d012a366c3a44115896e00fa052c4df0c2a02943148307181d02962da84df09761304216843507f616cc2ea856708d6029207bc0f709be0c6c30a862917762e3c22c87d709462f1408a82290e9104562d985b706362e3c2748257089e02841908431085a1d2439186df069a09dc08a8545014a0b8423d8bed18f2004464c8c670442328208ac783004a28ec2e18d03022a2cf459f8b2b15f2160415f41158eea28b207ec2c9023503e656681ab166d03de251831b09be185425b83e50c520c6c2db8d9b10f63c2c21a86d481eb0b5c3ca409d85ca0272076c1c70029037607684d301ba228a076c0ed1156160468780b9115903b607683f9000611a2076c44509a6122c45140dd88fe111205cc78f017e02e206cc4e509be138c44f88a10732228a05fc35106a6196a05cc0b9115600b4452855f017e229c44a888105ca07b4008828d06dd02fe05c8025115502e644a878f0ac6229c44082d903da004416f8f29086a10b4370409d83da004203cc561114a227c44d839f0e8e0fbc45040718aca2292036cdc91a8d014619386d0809337846fe821119ed00e62ef85c2805f0c346bc4011802237ac03c8051007200bc0c380091d3e00446f580711d3a01b42b780b91f4e01240a7407180a2002474f802f082e061c047847300e238d47808063013a0b7205cc051005e061c0048e9f00da21ac2b740498296012204ec0e106bd00e60088deb075a01e2017c0391d4211ac0088deb005e053c0bc82451b3900be75084250a3600bc21c80111bd6103403cc1791b3900e601c8ea080db0374070835f1b3900e62358e9d00123a7c0088deb08de0f0c01c8e348013002405f8d9c8013101400440399e061e62004c06d1d3600446f58009005e00e47768b750ec2199c2af848704e2209a038c0111bd6002423980b880db01b4200803880db109c5ba802f080210e42af847f076501263cc8e34807300e469080bf009100e60368e9d002237ac03880390cba1b5c0bc8d9d07d20eb425b8e9b029e027201cc0e1002237ac01c807100120b8c03c814f070a0edc4a6406d802201b46f540bf80220a8a05ccde71c6901b60b98e5c80b3108c38a40118022121c1ab40519d46099474a404980923672008c01100a23232008c06d1d360144004849302a2051c6908e3501c200f402c8079002219747c48457053e00b44fd405980a2124c0a38e35030605440368c491896053c211846b006e3a847518e9501f2107c1328d2101c20d5445880591b39004601e80e1001200bc03c865d0cbe1b5c7c4864b025200441d283f30ec2335474e809d83721d8a036c06d00a224b2020c0410acd01b607b8e5d00a23c6c206806c80a30024017805108c202743b0843919aa3a841ef80b9029e120c1e287b0813b01440178da680a313941f9845108c23a6c05c8d210012312462580e100a2053c21186291d463a54132846b006e000c750841f013a11cc72e8c551c690276185830506de0c7a028c0e1007a002403c865d0cbe3e24325868507463a740088473025238d2004c0091a4204ec322400980e207c42398071028637ac0f880f50276002472e811500a201b60ba8d9c801301c407e81b900da3a840c381431bd607c407a80e100c204ec01781951b1204e40048d9d0112069c6518bdd092a3a4c0b0826b1d450026049811f00121c8c42a812480db01c40f8806d1b3a02741498175124e397204ec06d1b3a01c40f8813b1b120272036c071028637ac02881f101ea04ec08a40418a82253201bc47108ce01b2017cea301d634840748d9d006e036401780bf1d4203b40a7804100f203f623781f0808303b474e841d017e3a8474a826501d6348403080e91b3a022406c865d00821a9c0c08e5c81db02fc2358ea0817f03a46ce82a3030e03a46ce808901d6348420f80d91d2a09940178e9b00c216545ec8fb7017e053c07e805901763124625805708e638d423384710782071407687f707163a7c4bf82391e9503f6075847303e102fe690841303e211cc1e38e9c813b05d472e40418cbe19a432e802f1d363a5413280eb1a4201840748d9d006e022406c804104c61a9c74c81831c6a03f404e83f71bbe3a7a04ec09d047a2f74749404181b203ac0748d9d005e3a6c02080c301763124625841d08323a7474f838b02f22dd47828deb08ee153c6a482ac8083199435a865f0cd22f6474a82651a4201844a68e7702f201041218deb07ee05d41408e9f1cba068c07b8595049e107c75040598112348403086a70d5e00dc74a894d1cee157430c402f805e061c0c18ea108de38d2017c24d1d3a107474a826501d6348403080e91b3a00dc04480d9017e16545ec802f0c320b8c09d81f1043637ac09a8654805f03ac0748d9d017625342a0805b00b200bc0de856702f237ac21a84810912045a02cc059054705e46f5424d9d2a09940758d2101d2367401b808901b2030c05d8c4918960e0c782846b08e6119c7508e3503e2107c0c386190782253407681c508f9086e69081f102861d146f5416d83063912072c35101ad019630a8bc4808b131430d85790c65010e30f86150c2e0fcc11c8065126203940eb8541049a35e4208821b07a63c4c24c849d1f6a0f64151837f05520fc420e804303020112072c6210b82) (ReplayFast.packedGroup 6 0x19604a88ab00ca025424288aa80f301d4456889d00f2159407a80ab114d01e603a88ad113601e400a4075817601d444e40bb890222ac04a88a50032036203ac075115a226c1f980bb114a03742b288aa81bb17ec00a88ab012a229400c88a30b9e19b43a68755101e1a5c44580dd01b2227206ec1ab03362264275812b114101e64558095114a006444f860b01b20372032c07900ca22b206ec89d0b0605c203cc071002a02e444e85830f06227c70b860d074201e471488a680cb00544518565114a019407b40d99146005406c88a5092602e445680150902157c45588a70b9e17742fe858d0e9a056c40784eb111622840d5812b1131036604a88ab0902019604a88ab11360374451889f0732036403288a081ef229444d80bb913a1344299860b017603d645280950ac622aa055c8a51136227c26a8322812b17ec0554035812a226c44e80350ce61d4c2428f37115503b61ce81a881770a9c45340ab815622b441680bb01cf13e400a40bb89a61cec45140ab915600542c0860d0bba194c44d839f113e11fc04388a2812b158c453407588fe228a015c5770029006621885d700321cdc4708003085e364200cc015086200ac23f855f0032183403a860d0eee160c58e8a0113fe18043cf40758c36200200cc4310056157c00c85df0c1a20445034019805617f43a986a10e9a1bd43068431001a074c00c847f0abe146c3ec858300ea1df44ed81a50f3d01d648a8a0113fe26d42b98a0703da27b41e68212805715942af847f00ea10c4315802a80eb1cec67440198032157c5ba80950862175c21b8049107e007c05381e90eb6000c7a54019890e159403a85f905ca02546a080191c8a05040b6851b1d7e157c218858f1d7a3acc047841701762f7c0068593002101d628d847f012a0f6c21885d7086e14743ad873b0006102c08c85650abe175c03a80e701da0d7441082e91c1501d616b80ab13f603d467d807510e103b6082885680330d5c23f8565012a0f6c28d84310bae328c07b800d076a03e417282e901da308c4d08269003235bc205853d08f103e616b8e0a81ef0f6c2eb853f1ade03b470581731cd903b615b82e4817721fc4794095890e1912014c5851a1d008614988ae803302ec04a8759003200a40ed8021102d039e1138bad1a1d031e00a858d148502a60248f4b107d024e1bb88f8809320fc774804880572d1c0158a3a80db0c7c5dd405980120c7a024c38f09e500ae5058a4301da288a004c4df000e03dc0ee80090a8200aa004c4df000e03dc0ee85d7104214fc2af8565117a00942c9806d05c228ec04981ed001100ae22a8410800f137c01585d71042001c02c8167059a157c012856514760b84036809303da00441028049003a3b92049c0251381012617082050a562d4427f804908de055c16b406d804a247a02cc4df0056175c4108007004a157c30a87cd0aca0b8451d80590126171c2dd85291bda34cc008806d123d024e2af84df0bae208401287cd0aca28ec17084f3074e0ebc699891f00da00441048207051a031c0e1406d841a18ea02cc02b0aca001c26f802b0bae208417080590abe097441f8025147614bc2e9820500da0494772405989be10146074007800e0a4c26f802b0bae2084216843500b236b427987230b7615946ca40598526137c30a802b177606cc1d383af088e31f44d6830702ce07443fb40078526137c01585d7104218542af80f712860164003809302ca059c07384bb07be171c27f84f30e9202a47a481f90ab1039e04985650abe137c30a8bbb0bae13a43a4835108620e0429e84110de220bc0f3801501ce1e0c30687670b0a33b44ab40e7947603e45188df1043d02960d5897a800f137c25f86ef0696067c1a3800680b3250c2eb8377007e0aac1c886ef068e03f2015c61509be016407383e7007e0aac1c880a51042045c015811505261bbc16483471c0a03f208ac03f072204542028128822b029408a85bf0bd60a3418b41158ac637b2015c4df00b2039c01f83e70556029441080f70056009471d8463022a046a08bc0f700b2045c26f80e7007e0f9c15580a510421e4408d4115834a124408f402b80b2039c01f83e705560454015411780b2039c1f3803f0556045408b802b8dde00ac1a38748822f045c08a84df0c2a0164073803f07ce0aac052862910420e44015874904f20bf427685cd0252158c24085311e42007408e857082530b845fe4117880a039a08ac0e70a1600fa02ec85b02a60172073c0590056137c08a843501a2059407385b1097d00ae26f802a822b016407b84df08621d2408b81150ff20c646078301025207fc13c41298ac600941708e3b1d0e34dc19480f8822b016430a84df01ee2f143148b49022a0cdc17080251c7630c208bc61509be303c08b85b7060a18a208bc4df01ee016430a874909da303c2b385d5178a0c0413c8117040a37b400e84410e560b2c208411789be303c30a8bc50602045c30382d2823f11a4452411b9c7206ac231411788de248a08ac6290b6e0c3a015c019189a00aa073c16519c21302052c6250b6e3c2a02cc0a5007e142c30a811706320bfc1818625014a045401f839101ee05ec1f38095023608b4202840100b213b42e685310ac6039c6ca82e1023e04960258a5281cf13b43fb8ee5023e039c267411f804a0b8471d894d03f6))))) (q (q (q (ReplayFast.packedGroup 6 0xcfa0a8c4df1e11053e1a2853482972ab40d58b148273120409c41498656094a09cc1270272009424182e506e104e6241812705ca04e20a1c6e506920c4a09cc37108fe039209bc45d13a904d6807825a824f120c23f81268253000c1524127808a04960d38034823b24bc0d5894e81cb20343ee406d8a121cb46e84031824a0f142f9803100ba20e403685091ba23224396406d824a017408e80e50be6184c2eb80e9024e14f433b806c824f15042ad406d8a8e35b41a5816f0c26139c036405d86a2157c084805c821b120c273410984061b642e9405d821217cc02e829306960c5c08682f280bb196c01885f30b3201740b48135184637440d0405d8be613d408e8125006217cc2eb8613024e153461e8a7506820b542b2805d05d2054c267405d823a039407485f30aca150c17481290a7e017437441298062120c5a3878309d2047409281270bae11242798299008a2eb439c412781ca03ac2f986130bae172c2e4829709e6151c3a382b3058624141ca82ad02ae049a084c55f06a2250c5cc85f30a2e0af4149834b05a23222018c11d01ca157c1e285f30c26175c08483cb0062007c294838d09e6076c00188310f51049e3c28034824b047405f4123802a16144ac411d8cee1fd40d58044822f14841764115979a2f3c3144111837e12a202ac0550771043e1f58176814b029450840ff8aae164a035c13101fe01ac2e6410d8bf21a341238d94820b135432340e5878a166407240fd898e13ac68040f98b02334207bc10d122d0196032875e81bf16ec06f40ab89b202aa078c87d092503b61238846807700ec08840df8b66037a055c58b07fd0276233852c80f300644fa4013800e008405d8a2d002604ec48d8045137200b41728a270abe28a40f6809c808b02ec516802101da03c451380ab008a1234004801500f22872078c0ed145200840788677145e03d62c6801481e302ec51680ed1452177c2fe874d0e5e03d40038615008603c207ac0bb002604ec51680ed1452177c2fe874d0e5e124c0768a29000e008418e812b08b203c650e8a03002a149433f40ed8abe02ec51680130276008433b8a2f0cda1d3438d85dd1236001c18e8a270156005464f89f303a621441be81ef0a7238cc3888ff5021d004e45180bb145a03b4078802d002503b645180ed0042001c5f28021017628b4078804f000e28a448d831d18320c844dc80bb145a008410a80f5067628bc610801481eb27342f686f9036d03c6003802105b60dc2076c0070042228c0768a270bae02ec5168a290bbe246c40380f1137217f43a586b717ca0c7419081b7139a0ce42fa40f1800e228c010880707c60b6c13d833d0e9103b605d8a2d000e008418e802d0536011204ec27b051a004203cc9f30f0614345084021804228a40098079031628b404e801480f3062c5168015000e008451480790abe289c2c084e50bb218343b386050c2a1aa203cc9f30f0628440c68012804302ec51680250a8a02ec03c8a2d09721d4c33c8a2f13c2001c07680150b1a087c2c180510da2079c50189cd064200242fc802081db001c2a280bb00f228b425c874d0e5e28bc4f080150a4a16342bd80510da208544e680dd8642166a05dc565144e005424089f30f060634508407980f2159400a8079144e02ec4f98a1109120b3c01a40bb80f227842478cda80f328b42e785df00f21e0c2fe874d0176280c00a860d0b06191a06cc58318b102ee4038a2d017e009205cc015012b183454d4079945a173c79b874d00f2280c727801480f3001c30981268027157c5134007800e28b400985631451004e00980070aca28b2009c015144e38e40098a5501762732009c961043214cc0038a2d123638e432b81490d621c644f0858d0d6e28bc03c86771371001e4b080b91452004c5138589002a025430685df19de302c0e98409000e181202cc58b1815004e00980b91452177c4b080150c1a161406c80dd1816131430280591b79037606c8015002602e451485df12c203b406e8b4081db22dc00940dd8e5e1b0429285850c1a177c2e789cd0cee17b410c82fb0d3a15f40ac815d08760f4c4d68a1c81b3258400a85850c1a02e451485df0541004e517860b12c2005400985850176334205cc55f144e00b42af8a2712c2246c71c80b90cee09044f0834b04fa273407880148173157c48d8961144e28bc2ee87d50029025600985cf12c200544e685850c1a289c01685f30172187460586a50b42025205cc7830c0a004c51380150a4625844e682190b0a137464d87310ef215f2009c961002a273410c8a2f017217743c1860501b2289c00985fd0e66348c3a640d992c202e43c18605081228bc00a858516c61ccc1e9866d0e9a1cbc67940bb8812002430240b9802a16146878a2e808b19dc5148a2f09721d343a58ecd080e1cbc4e685cf0c5a2fe450e87830882011400a40ab8cee280c00a85230b0e28b451785a3134d027650184090b5a0a4204acc511b1901e668881b680ab015412d407589fa206c243807909fa01d203cc4fd09b61a3a03acc89024501c65a8800c80cb0024173403580ca02e444e8071114a0254455803511461344076889a80e3227403280190abe228c45384d10aca22ac00685df132613a403a877d0b2601c203ac019026d01c6440809d1129019603a807900ca229400c80d900e2) (ReplayFast.packedGroup 6 0x1594018801b004a157c51d803903ae0c6c06082e100d6004201cc0410062150400c805d0126006400d80310082027c021853f03ae07642af85d70006049c6b68783016e035425e803905120abc22640398c061d34360801500722a542c6856b1a9a274204fc041008600c429f81d703b2175c04dc31509f5024e2b2801b00321c0a024c031003201042a0805c8083159400d80310abe00fe2c9803785c200440128092806300c402185d700061c442ad4031808200342b2855f003600642eb80030062049c07281310f16026c27985c70b8217243148cff09ce213c01f81eb0afe0d6c01b8195094100fe001855f0082049c3c58019003600342b280e5013613cc2e48cff0bae170431484e70262373c0a9803f0b8e096408386e9013e1c8c28380491a9d026e00183ad04b501062b2801b05c200642af84e1008209142ad4041801a15942af809b0082247a04dc55f0a2e08142b2801b05c200340088093947601ae48f81ed138100fe00c851704aa096c18d876d046d00e60ad801309d6277c02889ca8067007405381348037006c0c4831d0032028428b80390eda00cc06182370f2500e605085170036062418e85d700861c446bd82568067006c18e801908722f9407481c08037006c0198043012500ce5f2803f04ea00cc2eb831d0c52006c2b280190fde3d8c19c874909ce120c1728c048037028428b806b0aca157c01f8019002600cc18e85d706fa13cc07485c10b9218a438880a709ce028c3b68d13003628ec11b816b020200e41888321065e298c4a58b3301362c3a050c541075a0df204ec24506f900fe00c8033063a175c0f78565007e024c1b88629021a0b9201fc31d04ae175c02187108067175c18e86150c523cac05685d7063a18543148be5109e0c8400c812b0f063cac03587ef0aca02a4304803f061a08ac0098e5309d210841be81d90a7e00cc2ed87751326290a035c0a10d8a02842eb815102561fbc044861306860cec2f880a90aca07bc1b882e503b2075c29f806b006603b46e88103013902863f7845b027200642eb8f09063a139c5d480a1026a18bc5f240ad8e8207ba054cd791ec60ed2049c615120a01f439e8f78800f00544b28585000e006400a860d181633442ff80311479001e00c84d3000d020e307878680e301c400c8031004a120c24080e480e3157c064808308be020c1d583930aca14f42af87b500e20ec405685d710421edc04640838abe03241c38b9901060cec2214083810619dc03f856500320e1c2af81090bae17c422d843f086a0c9420580a902f613cc006809282f7184c3f840938a7e120c17289fb129a21c413340838cee01fc2b283871732020c2dd85430126116c21a840b0a7e003404640838cee007400d829d01050416004817a81ab180c3a685cf0c8e343c06a40658be20c6466f837b06761b2c694851102d61eac082403b80ca00ea097c065025d04ce0328132800b019400241b780ca18620dac065078106ce0328bde8353019454b41a380ca2ed20d0c0650445067e03282dc83370194353419980ca1c3a0cac3e116b9062e00c85668137160c04d40b18162206a0c2c7490c261754794827500061c4412b41818902121450789f1073e1e0c0d4417b83ba028a0b8c171047e090c6314171985208f4616416d842e061411f8e80809b04d4026410f9e9626bc0874161884a06620a1c01910c504167af816b0036050a04dc4b50e4e19e439787731005023e505809b12d1023600a8a0b144627543ce8968811716140da406580ca05b400a8a7319361cc2032c065011621dc00c81ab10dd022e0b0816d01161cc47ea866d0bfa21e42ef817a811705b40328361004a05840c0880b0bee18342e7808b011e02340b8855f10f2214c33685830e9a15f436087010a3e169c5b38ed3106e219c1498729020a217a0b8c16d00ca0d8401281610302202c0b8851f0b3a16a42fe874d0d821c042af80650116023c04688791a9a20dc0048867149a073c42f417182da05840c0880b011e02342be85850abe21e43ed8a5102e20194045808f011a1b043808b67106e0c6c0048867149a1c2c42f82a510d90606032808f011a2e7443c8019035621d20b0c80902da01941b08025011300640184065811205b40b080650fe605b4336867710310226032808902d905ee2af880a82c300b403288290bc217f40b640898abe3cdc40540658fe601943a6872f101229cc00a406583161d340bd8065011222dc004816d001a1cf42eb8821007e058428c403f895a00fa0b0c31904ae05b42fd8a490b2102263a687010bae208426280190026022c04787ff094e13ac2748cdf103101960b685d710420194044818102c200320c0c3190c2e1c040048459030102260478089011a36a4207840a80cb0ddc032417b866a2684415829302da06240bd818d001a0024392418d905605860b08a7683171fb43a6818b00321d3436080450116023417d82f9034e0a241908b0300690606045808f0301062e360808b011a1fa43d687ec83031ff452687fe82eb16f42578c8882e7174442241718f0216e20b6c16d090a20520b6c16d102905be244803482db02ec2b284d3011e0234125416983562aa20b3c58902ce07540e9816501461d9c30786111232002448741678b1230040b2c4d30025058619b87ba82bb17642494157867a)) (q (ReplayFast.packedGroup 6 0xe2400e862500a2152431184bb0b6e31dc11882350172018c2588493027611cc05783f300be061c011807701f619745c58b010001008e2ab80c0800b01e402f8063000a00fc02c83cd0bae17542ec84310fa602a401d846d00b20f340118bf7029a00d201dc059079a175c2ea85d908621f4c054818701c210dc09081410046331c05b8265083e054c01d8bd5187205e45bb8baa8047175c2ec803d00c2107c20b8ccf004613bc62f4061830e04cc030826504be317c0508c7480c3061c070851500c2175403340a9830e038428a80610baa320c2398c8f17d2107c0a080a9033e193c061818b092e151409740a9991e09bc1358c4518c602862ab8942807f0164031807900be00142eb85af0baa17642da80f1092611cc09d815301c202843e9876d0ec203a405186eb0152323c6228be91792107c13780ef007d02a62eb85d90dd6058c1078bc302f22e5a050c0790baa17642498153027616d42d780f108e6018c02f80e1030e02845db8bc917b6099420f803b035206cc5df829f01fe2f0a050c05f030e17542ec8493027601e42da85af01e211cc031806101420b8c32e8bd91f121e5c5f480d31805028603c85b50b5e17542ec80f108e6018c2eb80a117d2083c2b3855717c502862ea85d9092604ec03c85b50b5e03c4031862301de1e647d3817901422e7c208820f00462e5a050c06301c2017c2eb85d5080a02846438567082e155c01f826f1889028602f818700c6038403085d70baa083c0508e43018102862eb900d0222310462b841704c100162eb85af0baa17642da8c7f000a10c4078849308e604ec0a98bf317a61e64780866302f2031410e8ba7186e044462740058b5e17542ec85b5000a03c4249876102a603a471b8bd2800b145400280a1082e2fd465940a18a2a001465d847317e6050428a818718fe038c03085d504ca019e0cd869101860d846d04005830e31fc07180611962106c65d800504ca3e9c0d0866100ce2fcc05b814102a61e5c5e94067830e175c2ea85d9029a13dc3188ca508660aec2f38bd280bf016403c80630bae16bc2ea85d90b6a017c5ff847301e2019c661405f8242322c2eb85d500be083c2b38c5b0aae08ba02fc1410306322c669826501c601642ea805f196e00f41e681b70142330c20c836119962dd4011854518b61d440fa405f991609942eb85d9076610042068ccb00be2ec203cc07900c6175c2ec8059015210c41d98c95079a11cc64b40a980b2188c2eb86250baa17640ae814708e6045464b83cd192a0ecc0bc80a88143038c143407980c632745f68c7903223284132841f00f2018463c80e3033619740cf8f010c4618940628797036630c408a80a10021019e1e68431076632da031c06716f6175c2ea85d9045e0efc02c806308620ecc5b7869f0c061a041e7406396a617542ec849316d204ec0c8806316ca054c5a787971f4e2dfc069c41f0009019e5bd85d50bb23244239849316e6106c0338b650bae17542ec843107662dbc0c3837516fe0014064cfb7056a0f22061c1870361030606080c316b6083c61240c38422082a060cb65185a083462240ad8bae18940df80ac817305c45cf8b9304762e6a05bc5d50bb2124c28d822e815f038c06d8b9e815b1c7c0ee405b80b6175c31285d903ba0f444cb83bb081a04d2054cc95081a2e8a050c057035901e65f6814116d1017e20c822480b3016403c89f680570c9c275861d0d161b2407e86a50b4200ac17a405980b21a6c05080ad0472017c2f180b706c20c7400a85250b1a02e428089f1015227d42cb8581015e18d43ae88230dfe126c489863f03261b1c0dd40b980b2159400a80b713da160c02f858d015a178c050859718e21bfa05bc0150172244c39380b700be12d44d940b980b215944fa85d1014202e205bc05f0bc602b405080590aca27d42cb8521018200542c08757016e1bfc10a80dc818303d402f40b78aea1bfa056c0590aca028434d89f51226045c4ac40a98aca016202fc05900be27f2050c05909ae12044f740798ac601664fd805901421a6c00a80790a6603e437940a193f6016434d861b0c061d3423f8e1513dd016635689fb00b2173c34d86030e9a048c323405980b200e44fa405993f6173c34d86031faa1ab42038640808b0164022860301421d32022c0450137022404d404580b2012404d849f008902863c180e680b310c402c407582260ea202cc0a100ea044c0548019005a26ec50f8963140a17843078058815301d408980a10c061d346978bad014f173c1d440a18136012400c80a1171e395c13f40a181360d442f885030a0a10dc06b409f8146074c301874d0e360bbc14a409b8092009203fc5210a4a2ce2039c21702da15b46d5404980e6006c02440738092022445b80730be201fc0214007802a001c0e489528127161400a40818c1e1c72039c04900321d1c45b8a750e6a2eb43b3405d81de06d202ac7130c05014653280548093020433b804904820cec08588590bde028c1b58f63063a1ea40a740498cee0204120833b021617bc021c3c50a8e10d4370404189ba11047a589af021e034c128403f8322068a01cc0490063159400d80310abe00fc02080190036159401c855f024e1e0c5a387031b3e12e43a6864700420054039858302d228344ed858d00a10106018853f03ae07642eb86170136) (ReplayFast.packedGroup 6 0x143368fd5005a0c6c02980b5007e008a002c013002e00140228025063a1c3401186150082137c0518be5063a1f844278f630eb1011600b8005008a008c26986150006343c04f84df008101165f7804f064200b40938be506cd0016336874b1d9a3f542ee8017005a1bf418d8005052601140118e1b008e15a40434045800a0494022832105260c6c30b82f119fe111c05e4045800a049400480a30526185c336874b1d9a3cd427485f9088e018402d8b610152003200bc09b008a184c00b8431014604a40ee40178026011409c86031faa01142e7806f0046020c03880450092262c272801680df011402484dd00e20414056404f8cda1d3438086f50df500b6027802d0145013e0e983330c0500b601686030e9a1cbc38d804f002a0bbc3e781d3072e01d403d806f03de0df47168215077a0f4c207842d0082055c03e406f80de0084136801480df01ec01680150b02013c27180b5014201ba03dc003009d01d602782af0c4e36b2037c6030e9a173c0938074809f005403786030e9a1c6c0248533193e0fd42ee806f0c061d3438d8c9f03a6013c2c0860d010e10c4009406f80de14540b380798356255a037c53300261c5c03d806f063e180c3a680790b9e020203cc61500f10206040802280f7180c3a6871b0146074c03d8587018614ea03dc02d0146074c03d86030e9a1c6c29981fd16fa256c5038ceb0bee089c0678bd080df01bc301874d02ce02942e780c5012a22444be81af133d03160378167018a0f52037c47f00de008c266860f0c061d340528ceb0c061d346ed895d0dea3192037c02d05260294030851f0012180c3a6871b0a66028c0e98537106a069403740c3873a0162052c4870186120c0b380a4818b14cc08240c388a2173c301874d0186028c0e9807b03fa2f4432340c38c061d3437a80090046346402c4017802e02b618f80ac80b7016c0f040c18012008a05ec5510aaa00f205cc0f7110100060008148816f00040fb40b580021cda059c001039902be0008864815b000472540a98002154a050c0010f8102660008f08810b00040f9407980023b5203bc0010195019e00082c080c700046a5406180020e0202fc001058d0176000882480b700040e24041800218a201ec0010b99003600e801f0a61001e002855f000a00e400680450032173c53585fd0e9a1d4c33c8013002a00f44078b17000d00f640788f6801b001401e8019001a2d8c009804101e60492020c6d30906152a006c005007a01c400680250082157c535805a8083000426e88210081016e3828227050900f601c8005805a00f400289ba807b0164000802d137600f40248a370cda1d34360805b06d6258c2718821139e003e007801480b70004024802d146e19b47ea831d0e6e008c218803f8b9e281414a8650807b00040248a370c16004c01e831d0e1a008c30a812b0c52284c26f8a0507360a540ef403d809228dc009860b0bc21c5c0434023804600f401f849114450156229805880970e7c02c403f8046012c01f8113008a008c06a85870862280201ec03d0069012e00c8a1e807f11fc011403d807a06944ef40238046288c1628605002a2f5c301874d0c8e00fc2c08039143d00f600a802314460124512804b12be00f400985dd0032287c3ea891880a70004341404b8096006c50f84310046288c02482271402161c06a404b807a004a01fc0150b0a257a01ec5150046288c0248a250bba182c3028015010e03e42c28a1f0036257a01dc24514a5008e0c084f0802f00941a5865a800b0a7c0124001800203ac0008085048a3bbc02581550c4a188c08a8179174500060028b69000a00042ec85d5002e2dcc28d846f16a62dfc20e8b6504ca124c09d815300ba2d3a00bc46b00010016000846b00b2000427485d70baa176400280170fa6146c3c18055027d005e2eb85d9076600042ea8c7f1962146c2498cbb08de04ec132841d17e606d464a80ef02a62f4a002c0590002188c2eb85d50bb20fcc2148005002e0f34641851b0926331c237826517ee008c61c8211019a2eac2028cbf08320662011c3cd1906331c132813b086a00042eb85d90076083c011864d18a605841aa81110e8500ee1e68c8301c600f42eb80770cca1ad441982828047320c107802318a5005e2ec85d70c4610a400085d518fe32c428d843501c6124c65d846f0276099420e8bf318aa30540b080170422083c61b8c4f004709cc056401797e631fc65d8265002e066461b401797e631fc65d82650276038c21a8001084a176400b8ba700a61f9411c828310d21acc5e98bd90165005e63f8cbb04ca0fcc31185d70b6e189404c80fb044a104411c818f017a12dc05a8ca5069a1712002c3f30002175c2ea85d9000a320c28d840d09262eac09d801701f608e412181e31871005e641821100b630e2002c431086a00042ea85d90bae188c21485b30b5e0014492850f04ee31b2002c001084a16dc31280050012366c2894005881a02bc2008001084a17542ec8493027611bc2eb854909d200142898769002e03440bf8023007617643c185d70c4a175402d825b0466372c71d8e390fd60fd201dc379082a175c2ea80c90add008e6438ccf17f63074132841d18a9001620085d90bae152431185b502ed00062ec85d7000a01e42da85af0baa0ecc21880f10706299420684011dd2))) (q (q (ReplayFast.packedGroup 6 0x6c0048049064e002c323875d0c6a1bfc3b786bf07a618e42d084e900a20bda00dc0150b0a16040198028802306ac009400b801611fc04a400d800602d2005c4d70089000600580110002006c39d80bb03562792005c0110aca0034000873b023600442f4854308d60044006856503ba006c00582d90c0e18f2008c92500360004005828d006d0006006800b00ca0002005c00d0cb60d2c00586770159002e2f98bc7003a166402c8627011217cc00d8613004e008c00885bd1082008422c846f001a17cc0f28089003e122430381dd0c8a0054005811f1a6d007e33b800d0112006c39d801e80430074013873b09ce003431386130036166404485f3002216f4205800d0be60794240808c803f028c002807f0042007a013c6270be605d4036401d8e8e025c2f980bf07d900362f8801d000200340138547069e06140044027803a0004050873b0272139c362801d0002028439d813909ce0d8c006834f1a52035c050831b0072006c30980e90a8620f412d84ab06120f44057401d8072007400d8566803b00e439d8613024e000c2cc8bc5171e06143a384e6802305ac2618103004d003601c831b171d000600885e90036184c1e2800d000211942a1400d816e0f2a000c0110bd21594309800d000602cc000400d802200ec01f800d00b2159439d860703ba19140fd84cb00690036008803d0bd2159400d861300c615241dc801d053a003402e403f8912004201ec481002100ee0088481002217a408580430e8e00442f48197007a181c2448119007500f600885650766006c16c87470e76139c04c81dd0c0e25340b18489023202e470440279e4200f2008c01b00220a344924011804e006c051806100d6004417085f10085009e0278027007201c402c8015008a0dcc3a38022806f006c01b40278036028c002866b0b0e009c04f800700a600fc0238049009a184435c403f800e1cec0604027800a161c00d80a30a421cec009804909a20a3a00dc241004e157c00d833b007e158c002809f0e8e00540118523193e1c64338804f0136036201fc01b0ac6001a00dc0270abe00fc2b1805310361cec66a80e900360012029c73b00dd00fe01f856300c100fe01f80270482206c39d80530eda01a2029c56303ba090440d85ef0c2600944a685510aae1194033403f83ba158c1708241013e0ae415d82e902aa158c14f8027090601641d9807d1c5e3a1473c86e31a2d00c62af8005013e0fe2013c053048202c439d8613085a10d42b1855f0daa001400a860d0b02148c013845904ae1e0c04f87ca804f158c2af800501620054291860d0e76189c013874900b610a4546803f189a0f5c0118031098e0bb2013c563016210b412084350daa014c1a1835105c2009c485807304aa00a2013c56306a209041a182e104ee02c421684350daa157c029800303ba01cc4a6802680a7090405880910ac6091405f8749080a0d0c13b827505c200540a2802480a305647294041800a02f4198813c806700e4002401f8a662d1c30787830c82080437b839f00662842004c0150c1a007c0038059001200e400280870a4601bc05e839d0401002600f80590012008c03a8007002a183401c80a7000a19ac2c086410dee004c019c0051a321e82017c0a50991007e18d80b50046183c02980830032001430b82a5002a030c29180930401006e2ad81d307f1001e003843117ca001c18e87ef085e10dc3c980330e9d001e00f8139063a006c1d9800701020f6402084e70e8e2f9400d8567003e04e418e83b3000e02041ec804109ce00bc3c98cd50ec2100c028807706d101465248e52805f04e400d801f01020ecc18e80e904ae0df409a802f02be1bb200fc05702720c7400d8051003e0eb40ce40578272001c02c801b000a015c1cf8044800f0c7400d80070139015e18e83d90082103c1be801b033a015c18e825707b2010426f836d0d121bb2062c0a50145029e2468483014d00160028a3480ff001403f406b800a01aa046c0050119030e0028142811f001404740c1800a047205ec005029502a60028136814f001407240a5800a031a051c0051475027e0028e3a813700146b84095800a311a049c0051c79021e0028862810700144264081800a1a7a03ec0050fa501ee00284a480f3001416b4075800a1f7a037c005154d0186002881680b70014439404f800a282a026c00513d1012600289d4808f00144e04045800a286201fc0050f9100c600287e2805b00145214029800a25a2013c00512110096002891e80430014044817c800f09140264005800e049c0024017806a069c0094005800e0084002801b0c061d2c766874d0e0200943c180170bf6173c3d18015005a009c014864712ba0bac00a8013175a072c011842b088e21542af8965079628c42748d4e805b00543d18bcb12d5009e00a80130036180c3a685cf101e25544ae818d009e03040514021804a001400b8027004200c400a858500f1009e012812d002e180c3a685cf004e035432380091b3d009e0b28025803200160168025000a005c013402d804a001438b8d0e804b134c012847f0025009e3018fd5005a1bf42e785a50c81009600b8025007e135c013403f805a284a013c02d004d0096002802d0126258a002c017000a00b451b4005802a000c00280b5004a10c4336874d005a1e6c04f80a6804b) (ReplayFast.packedGroup 4 0x9e0048007013e157c0518001005a182c00180290f062d1c00d86430cf6008c00a809b0115008e00480070039000e0008019000600446f0848702310086022801b00a9007e03d801d800200b43058017008a006c5a3800b0c8619cc00f80210abe001404f801c80430004062401f8036002c00b8b47000200b4305875d0ce219bc76680090632005400f80250146200c14981c9008d007e0058030803b012c29d40098012013200bc48308fe005a008c48708fe121403c40038006027a004c009003a013c00880290016000400c802d000a182c0b986990492009200ec43100210036223802280130004001c0090092007400a80a50146002c00f8023001a007c0118615007219ac016860b000e006c3ae86bf0c8619d4323876f000a148c02680130006111c01080270b4217946a68047042a017c38f4027805a006c30580390cd6190437b80050d860a2c0238127008a112c02c4021800e013401683270006007401c80050036167c2d58f2d05ee35342748159042a15dc5f082b1009e024c02084b307f9007e00d802d0c16001c01c866b0c8619cc0268327003e004c31b802a803f00e4002847f008a1e3402c401d800e013401c866b005a00740048049064e182c00d800b0eba1bfc0548526803b0054003804d007219ac002802d0c16)) (q (ReplayFast.packedGroup 2 0x74001800d03a600842af8004801b2d1c00480070002006c0518015013600ba001c0030f060034002802700410036012802718660004016860b0006004c03080450012001c0148783168e006c2af80a30046192432080490d0e1a5435d81cb065a011c00685f9092604c406f808509e60e5c23a80ab009d) (q (ReplayFast.packedGroup 1 0x400d801d003e0124016802900261874352800f008e0b6c092400588620064004800703ba027c00880810766378c710808f1b31000e0058009000e) (ReplayFast.packedGroup 0 0x2121400981a702dd000600b8009000e00143c18003168e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31626 : (runProg 6 (evenMask 217) (s31626,get4 s31626 0) p31626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31626 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4284 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R Z5365 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1951 104),Z6224,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7121 u88 88),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4752 u26 26) u84 84) u90 90),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1203,(R Z5524 u100 100),Z1203,Z1203⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6504 u88 88),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3427,(R (R Z7512 u28 28) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z428 65),(R Z5066 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1476,Z5712,Z1476,Z1476⟩,⟨(R u107 Z2434 107),(R Z6747 u119 119),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3735⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5247 u100 100),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u1 Z1678 1),(R Z6028 u119 119),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2777 62),Z6919,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6284,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3199 126),Z7160,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z289,(R (R Z4791 u26 26) u90 90),Z289,Z289⟩,⟨Z1352,(R Z5587 u100 100),Z1352,Z1352⟩,⟨Z2313,(R (R Z6566 u28 28) u119 119),Z2313,Z2313⟩,⟨Z3512,(R Z7594 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z493,(R (R (R Z5087 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨Z1553,(R Z5749 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6808 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R Z754 u80 80),(R Z5299 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1729,(R Z6060 u88 88),Z1729,Z1729⟩,⟨(R u57 Z2941 57),Z6964,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1086,Z1086⟩,⟨(R u121 Z2115 121),Z6402,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z7248 u28 28),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4836,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,Z5636,Z1378,Z1378⟩,⟨Z2346,Z6632,Z2346,Z2346⟩,⟨Z3591,(R (R Z7753 u28 28) u119 119),Z3591,Z3591⟩⟩,⟨⟨(R u16 Z551 16),(R Z5146 u84 84),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1586,Z5886,Z1586,Z1586⟩,⟨(R u116 Z2602 116),(R Z6841 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3833⟩,⟨⟨(R u65 Z843 65),(R (R Z5325 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z6116,Z1771,Z1771⟩,⟨(R u121 Z2958 121),Z7045,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5454,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2177 108),(R Z6448 u119 119),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3353,(R Z7332 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4882,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5667 u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6720 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3651⟩,⟨⟨Z618,(R (R Z5201 u26 26) u90 90),Z618,Z618⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨(R u116 Z2694 116),Z6893,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3875⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5345 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1895,Z6180,Z1895,Z1895⟩,⟨(R u57 Z3022 57),(R Z7085 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4291 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z969,(R (R (R Z5369 u26 26) u90 90) u117 117),Z969,Z969⟩,⟨Z1959,Z6244,Z1959,Z1959⟩,⟨Z3124,(R Z7129 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4767 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z5544,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6512 u88 88),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3446,(R Z7523 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z440,(R Z5071 u84 84),Z440,Z440⟩,⟨Z1484,Z5725,Z1484,Z1484⟩,⟨(R u107 Z2439 107),(R Z6769 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3741⟩,⟨⟨(R u7 Z716 7),Z5261,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6032,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2790 62),Z6923,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4347,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R (R Z5398 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6354,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7181,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z296,(R (R (R Z4795 u26 26) u90 90) u117 117),Z296,Z296⟩,⟨Z1360,Z5603,Z1360,Z1360⟩,⟨Z2320,Z6576,Z2320,Z2320⟩,⟨Z3522,(R Z7622 u119 119),Z3522,Z3522⟩⟩,⟨⟨(R Z515 u43 43),(R Z5114 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1560,Z5778,Z1560,Z1560⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5306,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1746,Z6072,Z1746,Z1746⟩,⟨(R u57 Z2946 57),Z6976,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),Z5423,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3320,(R (R Z7256 u28 28) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z326 71),(R Z4841 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1385,(R Z5648 u117 117),Z1385,Z1385⟩,⟨(R u62 Z2354 62),(R Z6652 u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3610⟩,⟨⟨Z580,(R (R Z5168 u84 84) u117 117),Z580,Z580⟩,⟨Z1591,Z5942,Z1591,Z1591⟩,⟨Z2631,Z6848,Z2631,Z2631⟩,Z3854⟩,⟨⟨(R u65 Z851 65),(R (R Z5329 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),(R Z6126 u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2962 121),(R Z7052 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4636 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),Z5498,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6456 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3373,(R Z7353 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4888,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5683 u100 100) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2401,Z6728,Z2401,Z2401⟩,Z3665⟩,⟨⟨(R Z646 u78 78),(R (R Z5206 u26 26) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5990 u28 28),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2722,(R Z6900 u119 119),Z2722,Z2722⟩,Z3879⟩,⟨⟨Z919,(R (R Z5350 u26 26) u90 90),Z919,Z919⟩,⟨Z1919,(R Z6190 u88 88),Z1919,Z1919⟩,⟨(R u121 Z3045 121),(R Z7096 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4255 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,(R (R Z5375 u26 26) u90 90),Z982,Z982⟩,⟨(R Z1975 u118 118),(R Z6256 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7138,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4780 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1253 57),Z5565,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2287 108),(R (R Z6532 u88 88) u119 119),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3469,(R Z7567 u88 88),Z3469,Z3469⟩⟩,⟨⟨Z470,(R (R (R Z5075 u26 26) u84 84) u90 90),Z470,Z470⟩,⟨Z1496,Z5732,Z1496,Z1496⟩,⟨(R u107 Z2446 107),Z6794,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3758⟩,⟨⟨(R u7 Z723 7),Z5270,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z6040,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2839,Z6946,Z2839,Z2839⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R Z5403 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6362 u28 28),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3231,Z7212,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z308 7),Z4800,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1366 u28 28),Z5610,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2326,Z6602,Z2326,Z2326⟩,⟨Z3546,(R (R Z7689 u28 28) u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5127 u84 84) u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1577,Z5831,Z1577,Z1577⟩,⟨(R Z2556 u117 117),Z6823,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3805⟩,⟨⟨(R u16 Z783 16),(R (R Z5314 u26 26) u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1758,Z6090,Z1758,Z1758⟩,⟨(R u121 Z2950 121),(R Z6992 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4134 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4530,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5435,Z1119,Z1119⟩,⟨Z2136,Z6420,Z2136,Z2136⟩,⟨Z3326,Z7269,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z330 71),Z4849,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,(R Z5655 u100 100),Z1389,Z1389⟩,⟨(R u62 Z2362 62),(R Z6672 u119 119),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3620⟩,⟨⟨(R u108 Z587 108),(R (R Z5189 u84 84) u117 117),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1597,Z5960,Z1597,Z1597⟩,⟨(R u116 Z2643 116),Z6884,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3861⟩,⟨⟨Z859,(R (R Z5335 u26 26) u90 90),Z859,Z859⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6136,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7057 u88 88),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4200⟩⟩,⟨⟨⟨Z141,(R Z4660 u117 117),Z141,Z141⟩,⟨(R u7 Z1149 7),Z5508,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6472,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3384,Z7370,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),Z4896,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R (R Z5694 u100 100) u117 117),Z1461,Z1461⟩,⟨Z2417,Z6734,Z2417,Z2417⟩,Z3677⟩,⟨⟨Z651,(R Z5218 u117 117),Z651,Z651⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6000,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2729,(R Z6906 u88 88),Z2729,Z2729⟩,Z3883⟩,⟨⟨Z938,(R (R (R Z5355 u26 26) u90 90) u100 100),Z938,Z938⟩,⟨(R Z1923 u117 117),Z6200,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7101,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4262 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4311 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R (R Z5380 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6266,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3181 62),(R Z7151 u119 119),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z247,(R (R Z4786 u26 26) u90 90),Z247,Z247⟩,⟨(R u121 Z1279 121),Z5576,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,(R Z6546 u28 28),Z2304,Z2304⟩,⟨Z3501,(R Z7588 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R (R Z5080 u26 26) u84 84) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u126 Z1530 126),Z5741,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u104 Z2482 104),Z6799,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3775⟩,⟨⟨(R u71 Z746 71),(R Z5288 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1717,Z6052,Z1717,Z1717⟩,⟨(R Z2850 u56 56),Z6951,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4400,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1076,Z1076⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6374,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R Z3235 u64 64),Z7224,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4825,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,Z5616,Z1372,Z1372⟩,⟨Z2339,Z6620,Z2339,Z2339⟩,⟨Z3574,(R Z7741 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z540,(R (R Z5136 u84 84) u100 100),Z540,Z540⟩,⟨Z1582,(R Z5858 u117 117),Z1582,Z1582⟩,⟨Z2585,(R Z6832 u88 88),Z2585,Z2585⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R (R Z5320 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),Z6104,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2954 121),Z7037,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4560,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),Z5442,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2161,Z6428,Z2161,Z2161⟩,⟨Z3339,(R Z7310 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z334,(R Z4855 u117 117),Z334,Z334⟩,⟨Z1393,(R Z5661 u100 100),Z1393,Z1393⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6714,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3644⟩,⟨⟨Z599,(R (R (R Z5196 u26 26) u90 90) u100 100),Z599,Z599⟩,⟨Z1602,Z5968,Z1602,Z1602⟩,⟨Z2655,Z6889,Z2655,Z2655⟩,Z3866⟩,⟨⟨Z909,(R (R (R Z5340 u26 26) u90 90) u100 100),Z909,Z909⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7061,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4230⟩⟩,⟨⟨⟨Z163,Z4691,Z163,Z163⟩,⟨(R (R Z1177 u88 88) u119 119),Z5519,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u107 Z2230 107),(R (R Z6494 u28 28) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3390,Z7493,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),(R Z5059 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5707 u100 100),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2427 u43 43),Z6740,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3712⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z5236,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u1 Z1672 1),Z6008,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2740,Z6911,Z2740,Z2740⟩,(R Z3903 u84 84)⟩,⟨⟨Z954,(R (R (R (R Z5359 u26 26) u90 90) u100 100) u117 117),Z954,Z954⟩,⟨Z1934,Z6208,Z1934,Z1934⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7108 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4272 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4286 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z5366 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1952 104),(R Z6230 u119 119),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7122 u88 88),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4755 u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1205 u56 56),(R Z5526 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6506 u88 88),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3428,(R Z7513 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z430 65),(R Z5067 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1478,(R Z5713 u117 117),Z1478,Z1478⟩,⟨Z2435,Z6748,Z2435,Z2435⟩,Z3737⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5257 u100 100),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u65 Z1689 65),Z6029,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2780 62),Z6920,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4332,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1047,(R (R Z5395 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6292 u119 119),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3205 126),(R Z7162 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z292,(R (R Z4792 u26 26) u90 90),Z292,Z292⟩,⟨Z1353,(R Z5592 u100 100),Z1353,Z1353⟩,⟨Z2316,(R (R Z6568 u28 28) u119 119),Z2316,Z2316⟩,⟨Z3517,(R (R Z7596 u28 28) u119 119),Z3517,Z3517⟩⟩,⟨⟨Z496,(R Z5107 u84 84),Z496,Z496⟩,⟨Z1554,Z5761,Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z6809,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5301,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1734,(R Z6062 u28 28),Z1734,Z1734⟩,⟨(R u57 Z2942 57),Z6965,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,(R (R Z5417 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6404,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7249 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z322 71),Z4837,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,Z5637,Z1379,Z1379⟩,⟨Z2347,Z6642,Z2347,Z2347⟩,⟨Z3596,(R Z7795 u119 119),Z3596,Z3596⟩⟩,⟨⟨(R u16 Z557 16),(R Z5151 u84 84),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1588,Z5902,Z1588,Z1588⟩,⟨(R Z2611 u118 118),(R Z6842 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3835⟩,⟨⟨(R u65 Z845 65),(R (R Z5326 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z6118,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2959 121),Z7046,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4588,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z5486,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2187,(R Z6450 u88 88),Z2187,Z2187⟩,⟨Z3355,(R Z7333 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z340 7),Z4884,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1443 u90 90),(R (R Z5668 u100 100) u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 Z2388 126),(R Z6721 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3656⟩,⟨⟨Z625,(R (R Z5202 u26 26) u90 90),Z625,Z625⟩,⟨(R u16 Z1614 16),Z5984,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6894,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3876⟩,⟨⟨(R Z915 u90 90),(R (R Z5346 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,Z6182,Z1897,Z1897⟩,⟨(R u57 Z3029 57),Z7087,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4295 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z971,(R (R Z5371 u26 26) u90 90),Z971,Z971⟩,⟨(R u104 Z1961 104),Z6245,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4768 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z5545,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2280 108),(R Z6522 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3452,(R Z7524 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z447 14),(R Z5072 u84 84),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1485,Z5726,Z1485,Z1485⟩,⟨(R u107 Z2440 107),Z6772,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3754⟩,⟨⟨(R u7 Z719 7),Z5262,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1698 65),Z6034,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2792 62),Z6924,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z3985 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4356 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z6356,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3211,Z7185,Z3211,Z3211⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4797 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1362 u28 28),(R Z5604 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2322,Z6580,Z2322,Z2322⟩,⟨Z3525,(R (R Z7633 u28 28) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R Z518 u43 43),(R Z5119 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1563,Z5788,Z1563,Z1563⟩,⟨(R u121 Z2542 121),(R Z6818 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z5308 u117 117),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1755,Z6074,Z1755,Z1755⟩,⟨(R u57 Z2947 57),(R (R Z6982 u28 28) u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4516,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z5425,Z1107,Z1107⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7257,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),(R Z4842 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1386,(R Z5649 u117 117),Z1386,Z1386⟩,⟨(R u62 Z2356 62),Z6662,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3611⟩,⟨⟨(R u108 Z581 108),(R Z5170 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1592,Z5954,Z1592,Z1592⟩,⟨Z2632,Z6850,Z2632,Z2632⟩,Z3858⟩,⟨⟨(R u65 Z853 65),(R (R Z5332 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R Z6128 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2963 121),Z7054,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4648,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),Z5502,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6460,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3375,(R Z7354 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4889,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1447,(R Z5688 u100 100),Z1447,Z1447⟩,⟨Z2404,(R Z6730 u119 119),Z2404,Z2404⟩,Z3668⟩,⟨⟨(R Z647 u78 78),(R (R Z5207 u26 26) u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5992 u28 28),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2723,Z6901,Z2723,Z2723⟩,Z3880⟩,⟨⟨Z922,(R (R Z5351 u26 26) u90 90),Z922,Z922⟩,⟨(R Z1920 u117 117),(R Z6192 u88 88),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),(R Z7097 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5376 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1977,Z6260,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7145,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4782,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),Z5567,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6536 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3471,(R Z7568 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z481,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z481,Z481⟩,⟨Z1497,(R Z5734 u117 117),Z1497,Z1497⟩,⟨Z2451,(R Z6795 u88 88),Z2451,Z2451⟩,Z3760⟩,⟨⟨(R u7 Z725 7),(R Z5273 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z6046,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2842,Z6947,Z2842,Z2842⟩,(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4390,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1073 u117 117),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z2071 104),(R Z6364 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3232 u64 64),(R Z7216 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4812,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1368,Z5611,Z1368,Z1368⟩,⟨Z2330,Z6606,Z2330,Z2330⟩,⟨Z3547,(R (R Z7690 u28 28) u88 88),Z3547,Z3547⟩⟩,⟨⟨Z531,(R (R Z5128 u84 84) u100 100),Z531,Z531⟩,⟨Z1579,(R Z5833 u117 117),Z1579,Z1579⟩,⟨Z2560,(R (R Z6829 u28 28) u88 88),Z2560,Z2560⟩,Z3806⟩,⟨⟨Z811,(R (R (R Z5315 u26 26) u90 90) u100 100),Z811,Z811⟩,⟨(R Z1759 u100 100),Z6092,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2951 121),(R Z6993 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4136 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5437,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2145,Z6422,Z2145,Z2145⟩,⟨Z3328,(R Z7271 u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z331 71),Z4852,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z5656 u100 100),Z1390,Z1390⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6706 u119 119),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3632⟩,⟨⟨(R u108 Z588 108),(R (R Z5193 u26 26) u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1598,Z5962,Z1598,Z1598⟩,⟨(R u116 Z2647 116),Z6885,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3862⟩,⟨⟨Z864,(R (R (R Z5336 u26 26) u90 90) u117 117),Z864,Z864⟩,⟨Z1871,Z6138,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4212⟩⟩,⟨⟨⟨Z160,Z4668,Z160,Z160⟩,⟨(R u71 Z1167 71),Z5513,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6484,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3385,Z7377,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),(R Z4899 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R Z5696 u100 100),Z1464,Z1464⟩,⟨(R Z2423 u43 43),Z6735,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3707⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z5222,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1659,Z6002,Z1659,Z1659⟩,⟨Z2731,(R Z6907 u28 28),Z2731,Z2731⟩,Z3884⟩,⟨⟨Z940,(R (R (R Z5356 u26 26) u90 90) u100 100),Z940,Z940⟩,⟨Z1924,Z6202,Z1924,Z1924⟩,⟨(R u121 Z3057 121),Z7104,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4263 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5381 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6268,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3191 62),Z7152,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4787 u26 26) u90 90) u100 100),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u121 Z1280 121),Z5580,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,(R Z6548 u28 28),Z2306,Z2306⟩,⟨Z3503,(R Z7589 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u126 Z1535 126),Z5742,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6800,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3776⟩,⟨⟨(R u71 Z748 71),Z5292,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z6054,Z1723,Z1723⟩,⟨(R u57 Z2938 57),(R Z6960 u88 88),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4404,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5410 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2083,Z6380,Z2083,Z2083⟩,⟨(R (R Z3258 u119 119) u128 128),Z7230,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4826 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,Z5625,Z1373,Z1373⟩,⟨Z2342,(R Z6626 u119 119),Z2342,Z2342⟩,⟨Z3575,(R (R Z7747 u28 28) u119 119),Z3575,Z3575⟩⟩,⟨⟨Z546,(R Z5138 u84 84),Z546,Z546⟩,⟨Z1583,(R Z5859 u117 117),Z1583,Z1583⟩,⟨(R Z2586 u52 52),(R Z6833 u88 88),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3824⟩,⟨⟨(R u1 Z828 1),(R (R Z5321 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1763,Z6106,Z1763,Z1763⟩,⟨(R u121 Z2955 121),Z7040,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5446 u100 100),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2162 u44 44),Z6438,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3341,Z7313,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z335 7),Z4857,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1426,(R Z5664 u100 100),Z1426,Z1426⟩,⟨(R u126 Z2377 126),Z6715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩,⟨⟨(R u14 Z605 14),(R (R Z5197 u26 26) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1603,Z5974,Z1603,Z1603⟩,⟨Z2659,(R Z6890 u88 88),Z2659,Z2659⟩,Z3868⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5341 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z6166 u119 119),Z1888,Z1888⟩,⟨Z3018,Z7062,Z3018,Z3018⟩,Z4231⟩⟩,⟨⟨⟨Z164,(R Z4696 u117 117),Z164,Z164⟩,⟨Z1187,Z5520,Z1187,Z1187⟩,⟨(R u107 Z2233 107),(R (R Z6496 u28 28) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3422,(R Z7501 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5061 u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z5709,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2428 107),Z6741,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3713⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z5237,(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u1 Z1674 1),Z6018,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2741,Z6914,Z2741,Z2741⟩,Z3914⟩,⟨⟨Z956,(R (R (R Z5361 u26 26) u90 90) u100 100),Z956,Z956⟩,⟨(R Z1945 u40 40),Z6210,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3071,Z7110,Z3071,Z3071⟩,(R (R Z4274 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4287 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5367 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1954 104),(R Z6232 u119 119),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7127 u88 88) u119 119),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4761 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1206 u56 56),Z5535,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6508 u88 88),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3430,(R Z7514 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z431 65),(R Z5068 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1479,Z5715,Z1479,Z1479⟩,⟨Z2437,(R Z6754 u28 28),Z2437,Z2437⟩,Z3738⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5258,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨(R u65 Z1692 65),Z6030,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2781 62),(R Z6921 u88 88),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4340,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,(R (R Z5396 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6350,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3206 126),(R Z7178 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4793 u26 26) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1358,(R Z5593 u100 100),Z1358,Z1358⟩,⟨Z2318,Z6570,Z2318,Z2318⟩,⟨Z3519,Z7606,Z3519,Z3519⟩⟩,⟨⟨Z499,(R Z5110 u84 84),Z499,Z499⟩,⟨Z1555,Z5768,Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z6810,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5302,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨(R u57 Z2943 57),(R Z6970 u119 119),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4470 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1089,Z5418,Z1089,Z1089⟩,⟨(R u121 Z2119 121),(R Z6406 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7250 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z324 71),(R Z4838 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1381,Z5642,Z1381,Z1381⟩,⟨Z2348,Z6644,Z2348,Z2348⟩,⟨Z3606,(R Z7816 u119 119),Z3606,Z3606⟩⟩,⟨⟨Z575,(R Z5156 u84 84),Z575,Z575⟩,⟨Z1589,Z5918,Z1589,Z1589⟩,⟨Z2613,(R Z6845 u28 28),Z2613,Z2613⟩,Z3837⟩,⟨⟨(R u65 Z847 65),(R (R Z5327 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z6120,Z1788,Z1788⟩,⟨(R u121 Z2960 121),Z7047,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4624,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5487,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6452 u88 88),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3357,Z7336,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4885 u117 117),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5670 u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2391 126),Z6724,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3658⟩,⟨⟨Z641,(R (R Z5203 u26 26) u90 90),Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5986 u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6895,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3877⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5347 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,Z6184,Z1899,Z1899⟩,⟨(R u57 Z3031 57),Z7092,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4297 u26 26) u90 90) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z973,(R (R Z5372 u26 26) u90 90),Z973,Z973⟩,⟨(R u104 Z1963 104),Z6248,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7131 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4773,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1250 57),Z5561,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2281 108),(R Z6524 u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3456,(R Z7525 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1487,(R Z5728 u117 117),Z1487,Z1487⟩,⟨Z2441,Z6773,Z2441,Z2441⟩,Z3756⟩,⟨⟨(R u7 Z720 7),(R Z5264 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1700 65),Z6036,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2836,Z6925,Z2836,Z2836⟩,(R (R Z3986 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4368,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,(R (R Z5401 u26 26) u90 90),Z1060,Z1060⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6358 u88 88),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3228,(R Z7205 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4798 u26 26) u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1363 u28 28),Z5606,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,Z6592,Z2323,Z2323⟩,⟨Z3534,(R Z7644 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z519 u43 43),(R Z5120 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1566,Z5821,Z1566,Z1566⟩,⟨(R u121 Z2547 121),(R Z6819 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R u16 Z775 16),(R Z5309 u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1756,Z6076,Z1756,Z1756⟩,⟨(R u57 Z2948 57),(R Z6984 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5427 u117 117),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6416,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7258,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R Z4843 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1387,Z5652,Z1387,Z1387⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6664,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3613⟩,⟨⟨(R u108 Z582 108),(R Z5171 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1594,Z5956,Z1594,Z1594⟩,⟨(R Z2635 u52 52),Z6857,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨(R u65 Z854 65),(R (R Z5333 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z6130 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2964 121),Z7055,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4192 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5504 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6464,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3378,(R Z7355 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z387,Z4893,Z387,Z387⟩,⟨Z1458,(R (R Z5689 u100 100) u117 117),Z1458,Z1458⟩,⟨Z2411,Z6731,Z2411,Z2411⟩,Z3674⟩,⟨⟨(R Z649 u78 78),Z5215,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5996,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2725,Z6903,Z2725,Z2725⟩,Z3881⟩,⟨⟨Z926,(R (R (R Z5352 u26 26) u90 90) u100 100),Z926,Z926⟩,⟨(R Z1921 u117 117),(R Z6194 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7099,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4259 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4307 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5377 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6262,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7146,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4784 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5568 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6538 u28 28),Z2295,Z2295⟩,⟨Z3472,(R (R Z7578 u28 28) u88 88),Z3472,Z3472⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z5077 u26 26) u84 84) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1498,Z5736,Z1498,Z1498⟩,⟨Z2454,(R Z6796 u28 28),Z2454,Z2454⟩,Z3762⟩,⟨⟨(R u71 Z742 71),Z5285,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z6048,Z1706,Z1706⟩,⟨(R Z2848 u56 56),(R Z6948 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4006⟩⟩,⟨⟨⟨Z35,Z4392,Z35,Z35⟩,⟨(R Z1074 u117 117),(R (R Z5406 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6368,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R Z3233 u64 64),(R Z7217 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4813,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1369,Z5612,Z1369,Z1369⟩,⟨Z2332,Z6608,Z2332,Z2332⟩,⟨Z3550,(R (R Z7691 u28 28) u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5132 u84 84) u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1580,(R Z5834 u117 117),Z1580,Z1580⟩,⟨(R Z2581 u52 52),(R Z6830 u88 88),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3808⟩,⟨⟨(R u1 Z814 1),(R (R Z5316 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),(R Z6100 u119 119),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2952 121),(R Z6994 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4540 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5439 u117 117),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2157 u44 44),Z6424,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3333,Z7308,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z332 71),Z4853,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,(R Z5657 u100 100),Z1391,Z1391⟩,⟨(R u62 Z2365 62),(R Z6708 u119 119),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3633⟩,⟨⟨(R u108 Z592 108),(R (R Z5194 u26 26) u90 90),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1600,Z5964,Z1600,Z1600⟩,⟨(R u116 Z2648 116),Z6887,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3863⟩,⟨⟨Z877,(R (R Z5338 u26 26) u90 90),Z877,Z877⟩,⟨Z1876,Z6142,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7059,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4214⟩⟩,⟨⟨⟨Z161,Z4671,Z161,Z161⟩,⟨(R u71 Z1169 71),Z5515,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6490 u119 119),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3386,Z7489,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R Z4900 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R Z5698 u100 100) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2425,(R Z6737 u88 88),Z2425,Z2425⟩,Z3708⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z5228,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u1 Z1663 1),Z6004,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2732,Z6909,Z2732,Z2732⟩,Z3885⟩,⟨⟨Z942,(R (R (R Z5357 u26 26) u90 90) u100 100),Z942,Z942⟩,⟨Z1930,Z6204,Z1930,Z1930⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7106 u119 119),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4264 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1041,(R (R Z5390 u26 26) u90 90),Z1041,Z1041⟩,⟨(R u7 Z1996 7),Z6270,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7155,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4788 u26 26) u90 90),Z270,Z270⟩,⟨(R Z1282 u90 90),(R Z5583 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2308,(R Z6558 u28 28),Z2308,Z2308⟩,⟨Z3505,(R Z7590 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u126 Z1541 126),Z5746,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6806,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3778⟩,⟨⟨(R u71 Z749 71),Z5293,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z6056,Z1724,Z1724⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4420,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,(R (R Z5411 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6392,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z7240 u88 88),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4827,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,Z5631,Z1375,Z1375⟩,⟨Z2344,(R Z6628 u119 119),Z2344,Z2344⟩,⟨Z3579,(R Z7748 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u16 Z547 16),(R Z5141 u84 84),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1584,Z5862,Z1584,Z1584⟩,⟨(R u116 Z2589 116),(R Z6839 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3825⟩,⟨⟨(R u1 Z830 1),(R (R Z5322 u26 26) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1764 u100 100),Z6108,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2956 121),Z7041,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨Z87,Z4566,Z87,Z87⟩,⟨Z1129,(R Z5447 u100 100),Z1129,Z1129⟩,⟨(R u108 Z2164 108),Z6440,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4858,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1430,(R Z5665 u100 100),Z1430,Z1430⟩,⟨(R u126 Z2380 126),Z6718,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩,⟨⟨(R u14 Z609 14),(R (R Z5198 u26 26) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1604,Z5976,Z1604,Z1604⟩,⟨(R Z2665 u119 119),(R Z6891 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3873⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5342 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z6168 u119 119),Z1893,Z1893⟩,⟨(R u57 Z3019 57),Z7065,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4702,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1193,(R Z5521 u100 100),Z1193,Z1193⟩,⟨(R u107 Z2241 107),(R Z6500 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3424,(R Z7502 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z424 65),(R Z5062 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1474,Z5710,Z1474,Z1474⟩,⟨Z2430,Z6742,Z2430,Z2430⟩,Z3715⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5243 u117 117),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u1 Z1675 1),Z6020,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2744,(R Z6916 u119 119),Z2744,Z2744⟩,Z3918⟩,⟨⟨Z958,(R (R (R Z5362 u26 26) u90 90) u100 100),Z958,Z958⟩,⟨Z1949,Z6212,Z1949,Z1949⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7118 u28 28) u88 88),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R (R Z4275 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4288 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R (R Z5368 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z6240,Z1957,Z1957⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7128 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z194,(R (R Z4764 u84 84) u117 117),Z194,Z194⟩,⟨(R Z1207 u56 56),(R Z5538 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6510 u88 88),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3443,(R Z7522 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z436,(R (R Z5069 u84 84) u117 117),Z436,Z436⟩,⟨Z1481,Z5716,Z1481,Z1481⟩,⟨(R u107 Z2438 107),Z6757,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3739⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5260,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨(R u65 Z1694 65),Z6031,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2789 62),(R Z6922 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3979 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4344,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1050,(R (R Z5397 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u71 Z2016 71),Z6352,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),Z7180,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4794 u26 26) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1359,Z5601,Z1359,Z1359⟩,⟨Z2319,Z6572,Z2319,Z2319⟩,⟨Z3521,(R Z7611 u119 119),Z3521,Z3521⟩⟩,⟨⟨Z514,(R (R Z5111 u84 84) u117 117),Z514,Z514⟩,⟨Z1557,Z5777,Z1557,Z1557⟩,⟨(R u121 Z2535 121),Z6811,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3786⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5305,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1744,Z6070,Z1744,Z1744⟩,⟨(R u57 Z2945 57),(R Z6972 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4490 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),Z5420,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6408 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3319,(R Z7254 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z325 71),(R Z4839 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,Z5646,Z1384,Z1384⟩,⟨(R u62 Z2351 62),(R Z6650 u119 119),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3609⟩,⟨⟨(R u108 Z576 108),(R Z5167 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1590,Z5930,Z1590,Z1590⟩,⟨Z2626,(R (R Z6847 u28 28) u119 119),Z2626,Z2626⟩,Z3839⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z6124,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2961 121),Z7050,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4627,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5495 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6454 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3372,(R Z7345 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),Z4887,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1445 u84 84),(R Z5681 u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2396 u78 78),Z6725,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3663⟩,⟨⟨Z644,(R (R (R Z5204 u26 26) u90 90) u117 117),Z644,Z644⟩,⟨Z1633,(R Z5988 u88 88),Z1633,Z1633⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6898,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3878⟩,⟨⟨Z917,(R (R (R Z5348 u26 26) u90 90) u117 117),Z917,Z917⟩,⟨Z1902,Z6188,Z1902,Z1902⟩,⟨(R u57 Z3033 57),Z7095,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R (R Z5374 u26 26) u90 90),Z976,Z976⟩,⟨(R u104 Z1965 104),(R Z6252 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7136 u28 28) u119 119),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4778,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5562 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2284 108),(R (R Z6530 u88 88) u119 119),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3458,(R (R Z7530 u28 28) u119 119),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z458 14),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1495,Z5730,Z1495,Z1495⟩,⟨(R u107 Z2444 107),Z6793,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3757⟩,⟨⟨(R u7 Z722 7),Z5267,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1701 65),Z6038,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,Z6926,Z2837,Z2837⟩,(R (R Z3988 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4371,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5402 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6360 u88 88),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3229,Z7207,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z304 7),Z4799,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1364 u28 28),Z5609,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,(R Z6600 u119 119),Z2325,Z2325⟩,⟨Z3545,(R (R Z7688 u28 28) u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u107 Z523 107),(R Z5125 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1574,(R Z5828 u117 117),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6822,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R u16 Z777 16),Z5312,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1757,Z6080,Z1757,Z1757⟩,⟨(R u121 Z2949 121),(R Z6985 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z5429,Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6418,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,Z7262,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z329 71),(R Z4848 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R Z5653 u100 100),Z1388,Z1388⟩,⟨(R u62 Z2360 62),(R Z6670 u119 119),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3616⟩,⟨⟨Z586,(R Z5176 u84 84),Z586,Z586⟩,⟨Z1595,Z5958,Z1595,Z1595⟩,⟨(R u116 Z2642 116),(R Z6873 u119 119),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3860⟩,⟨⟨(R u65 Z856 65),(R (R Z5334 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z6132 u28 28),(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7056,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4196⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5505 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6468,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3382,(R Z7356 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R Z4894 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,(R Z5693 u100 100),Z1459,Z1459⟩,⟨Z2415,Z6732,Z2415,Z2415⟩,Z3675⟩,⟨⟨(R Z650 u78 78),Z5216,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5998,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2726,Z6904,Z2726,Z2726⟩,Z3882⟩,⟨⟨Z932,(R (R (R Z5353 u26 26) u90 90) u100 100),Z932,Z932⟩,⟨(R Z1922 u117 117),(R Z6196 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3055 121),Z7100,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4308 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1028,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1028,Z1028⟩,⟨(R u7 Z1992 7),Z6264,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7149,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4785 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z5571,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2299,(R Z6542 u28 28),Z2299,Z2299⟩,⟨Z3498,(R Z7580 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1499,(R Z5739 u117 117),Z1499,Z1499⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6798,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,Z3763⟩,⟨⟨(R u71 Z745 71),Z5287,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6050,Z1712,Z1712⟩,⟨(R Z2849 u56 56),(R Z6949 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4010⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4399,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1075 u117 117),(R (R Z5407 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6370,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z3234 u64 64),Z7219,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4822 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1370,(R Z5613 u117 117),Z1370,Z1370⟩,⟨Z2336,Z6618,Z2336,Z2336⟩,⟨Z3572,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3572,Z3572⟩⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1581,Z5852,Z1581,Z1581⟩,⟨(R Z2582 u52 52),(R Z6831 u88 88),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3822⟩,⟨⟨(R u1 Z817 1),(R (R Z5317 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),Z6102,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2953 121),Z7002,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4552,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5441,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2159 u44 44),Z6426,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3335,(R Z7309 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z333 71),Z4854,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,(R (R Z5659 u100 100) u117 117),Z1392,Z1392⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6713,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3642⟩,⟨⟨(R Z593 u80 80),(R (R Z5195 u26 26) u90 90),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1601,Z5966,Z1601,Z1601⟩,⟨(R u116 Z2649 116),Z6888,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3864⟩,⟨⟨Z897,(R (R Z5339 u26 26) u90 90),Z897,Z897⟩,⟨Z1879,Z6144,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7060,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4224⟩⟩,⟨⟨⟨Z162,(R Z4679 u117 117),Z162,Z162⟩,⟨(R u71 Z1172 71),(R Z5517 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2226 107),(R Z6492 u119 119),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R Z5703 u100 100) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2426 u43 43),(R Z6738 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3710⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5231 u117 117),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨(R u1 Z1666 1),Z6006,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6910,Z2735,Z2735⟩,Z3895⟩,⟨⟨Z943,(R (R (R Z5358 u26 26) u90 90) u100 100),Z943,Z943⟩,⟨Z1931,Z6206,Z1931,Z1931⟩,⟨(R u121 Z3059 121),(R Z7107 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4266 u26 26) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,(R (R Z5391 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z6272,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),(R Z7157 u119 119),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z285,(R (R Z4789 u26 26) u90 90),Z285,Z285⟩,⟨Z1341,Z5586,Z1341,Z1341⟩,⟨Z2310,(R Z6560 u28 28),Z2310,Z2310⟩,⟨Z3506,(R Z7591 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5748 u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2507,(R Z6807 u88 88),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u71 Z751 71),(R Z5294 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z6058 u88 88),Z1726,Z1726⟩,⟨(R u57 Z2940 57),Z6963,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6400 u119 119),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3260 u128 128),(R Z7245 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4834 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R Z5634 u117 117),Z1376,Z1376⟩,⟨Z2345,Z6630,Z2345,Z2345⟩,⟨Z3589,(R Z7751 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z548,(R Z5142 u84 84),Z548,Z548⟩,⟨Z1585,(R Z5871 u117 117),Z1585,Z1585⟩,⟨(R u116 Z2590 116),(R Z6840 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3830⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R u121 Z2957 121),(R Z7043 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨Z88,Z4567,Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5449 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2173 108),(R Z6446 u119 119),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3352,Z7325,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),Z4881,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5666 u100 100),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),Z6719,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨Z615,(R (R Z5200 u26 26) u90 90),Z615,Z615⟩,⟨Z1605,Z5978,Z1605,Z1605⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6892,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3874⟩,⟨⟨(R Z913 u84 84),(R (R Z5344 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1894,Z6172,Z1894,Z1894⟩,⟨(R u57 Z3020 57),(R Z7067 u119 119),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4720 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1194,(R Z5522 u100 100),Z1194,Z1194⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6502 u88 88),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3425,Z7503,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z427 65),(R Z5065 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1475,Z5711,Z1475,Z1475⟩,⟨(R u107 Z2433 107),Z6745,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3733⟩,⟨⟨Z705,Z5246,Z705,Z705⟩,⟨(R u1 Z1677 1),(R Z6026 u119 119),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2745,Z6918,Z2745,Z2745⟩,Z3931⟩,⟨⟨Z961,(R (R Z5363 u26 26) u90 90),Z961,Z961⟩,⟨(R Z1950 u40 40),Z6222,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7120 u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4283 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31626 ok31626)
