import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s18020 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13422510152) (lf 286725) (lf 286725)) (node (lf 11437512784544503480342) (lf 828759098794573850) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1117015867454554312) (lf 3408241)) (node (node (lf 1695903) (lf 972874284790382640) (lf 1695903) (lf 1695903)) (node (lf 1441187618913386528) (lf 12348686404) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 1892553) (lf 12885426187)) (node (node (lf 6862900449933387776138) (lf 999900281473581064) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13758980291) (lf 1693419988264583256) (lf 117658213859356)) (node (node (lf 102266259726474) (lf 7969669061156398088212) (lf 102266259726474) (lf 102266259726474)) (lf 990910679573217428) (lf 3195179) (lf 16643981356))) (node (node (node (lf 73735) (lf 9150593979034708475980) (lf 73735) (lf 73735)) (node (lf 9076653868811560468630) (lf 122058139484192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305037) (lf 3375485)) (node (node (lf 1204243) (lf 7305577260705321746440) (lf 1204243) (lf 1204243)) (node (lf 115462278529219) (lf 108857020432452) (lf 115462278529219) (lf 115462278529219)) (lf 62129856897103) (lf 1117010364392734806)) (node (node (lf 86321998758028) (lf 5682263784414951669772) (lf 86321998758028) (lf 86321998758028)) (lf 14765629580) (lf 14020074998952721350716) (lf 12885426216)) (node (node (lf 4228243495) (lf 8191102047635353419796) (lf 4228243495) (lf 4228243495)) (lf 135804250415255) (lf 3408193) (lf 126456051843126))) (node (node (node (lf 106507) (lf 14362034262) (lf 106507) (lf 106507)) (node (lf 102816283967642) (lf 909828290939273254) (lf 102816283967642) (lf 102816283967642)) (lf 123160269275294) (lf 963856091224653852)) (node (node (lf 10537312403) (lf 693629111553441800) (lf 10537312403) (lf 10537312403)) (lf 127008023060679) (lf 16175194289) (lf 85764860084252)) (node (node (lf 14966579355) (lf 7453160222693544607756) (lf 14966579355) (lf 14966579355)) (lf 16040714439) (lf 3514795) (lf 16107044904)) (node (node (lf 35737416605737) (lf 792716001010778134) (lf 35737416605737) (lf 35737416605737)) (lf 5973401685) (lf 3162443) (lf 136351925076026))) (node (node (node (lf 112159850864778) (lf 136354475212896) (lf 112159850864778) (lf 112159850864778)) (node (lf 106115691405471) (lf 101166881570864) (lf 106115691405471) (lf 106115691405471)) (lf 140752589652184) (lf 131948911886347)) (node (node (lf 2214780937) (lf 747672309497905160) (lf 2214780937) (lf 2214780937)) (lf 48933703852101) (lf 991349) (lf 9150449837458353291292)) (node (node (lf 30239724216359) (lf 792710505600253964) (lf 30239724216359) (lf 30239724216359)) (lf 14430150867) (lf 3244315) (lf 954875276826345516)) (node (node (lf 1532083) (lf 891813891356016662) (lf 1532083) (lf 1532083)) (lf 8120901705) (lf 3359063) (lf 9150593972437638709312)))) (node (node (node (node (lf 548875) (lf 9150666034429723279432) (lf 548875) (lf 548875)) (node (lf 105015777091735) (lf 891803990382395424) (lf 105015777091735) (lf 105015777091735)) (lf 1810525) (lf 3506545)) (node (node (lf 3288473613) (lf 630578716770140168) (lf 3288473613) (lf 3288473613)) (node (lf 106115624272048) (lf 972886383511928902) (lf 106115624272048) (lf 106115624272048)) (lf 2040009) (lf 1117002667811340360)) (node (node (lf 1286173) (lf 891787497708224520) (lf 1286173) (lf 1286173)) (lf 44535388921925) (lf 16712130777) (lf 123155772080156)) (node (node (lf 11068316686594672508940) (lf 792714901499150356) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1761367) (lf 3457325) (lf 105565330604086))) (node (node (node (lf 1122439) (lf 131955086458956) (lf 1122439) (lf 1122439)) (node (lf 16711688377) (lf 5369266208) (lf 16711688377) (lf 16711688377)) (lf 14832738461) (lf 3473789)) (node (node (lf 10134659219) (lf 8191020976244990836744) (lf 10134659219) (lf 10134659219)) (node (lf 46734412128261) (lf 999907975236288582) (lf 46734412128261) (lf 46734412128261)) (lf 1648378493358686254) (lf 136348502523994)) (node (node (lf 120956816359564) (lf 6493920523659648335884) (lf 120956816359564) (lf 120956816359564)) (lf 6376005711) (lf 17249018081) (lf 13422362664)) (node (node (lf 11879702695) (lf 999900282278887444) (lf 11879702695) (lf 11879702695)) (lf 135804653068439) (lf 3522881) (lf 7379562422871689527354))) (node (node (node (lf 1155211) (lf 131955757547606) (lf 1155211) (lf 1155211)) (node (lf 4362575917) (lf 1071957877524906022) (lf 4362575917) (lf 4362575917)) (lf 53332690018385) (lf 10469212171)) (node (node (lf 3691241495) (lf 765686706262507528) (lf 3691241495) (lf 3691241495)) (lf 7896134315035445444742) (lf 1007735) (lf 1008892084880736284)) (node (node (lf 4362346525) (lf 693631312992616460) (lf 4362346525) (lf 4362346525)) (lf 53331750395977) (lf 3195149) (lf 918836583665713196)) (node (node (lf 91882494649641645491191824) (lf 909809593067241494) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 66526426882121) (lf 3391821) (lf 8486403099391829803072))) (node (node (node (lf 1187979) (lf 76973665943564) (lf 1187979) (lf 1187979)) (node (lf 105015911309471) (lf 96762392510512) (lf 105015911309471) (lf 105015911309471)) (lf 61029808136231) (lf 360459)) (node (node (lf 5972959253) (lf 8191102041038283653128) (lf 5972959253) (lf 5972959253)) (lf 12101460473106039095364) (lf 8121147479) (lf 7896107269240841109532)) (node (node (lf 88859811120685952419553286) (lf 972878683977744396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14430134419) (lf 3440925) (lf 1008922871206674476)) (node (node (lf 12550824083) (lf 1071957876451164182) (lf 12550824083) (lf 12550824083)) (lf 123709622509769) (lf 3162463) (lf 136352327729216)))) (node (node (node (node (lf 1597575) (lf 954875277229064268) (lf 1597575) (lf 1597575)) (node (lf 105015642742935) (lf 101166881308704) (lf 105015642742935) (lf 105015642742935)) (lf 6241869853) (lf 3408249)) (node (node (lf 5435957257) (lf 630578719991365640) (lf 5435957257) (lf 5435957257)) (node (lf 1597507) (lf 122058139484240) (lf 1597507) (lf 1597507)) (lf 1949898) (lf 963882479503720524)) (node (node (lf 18143888187405) (lf 999873890375729160) (lf 18143888187405) (lf 18143888187405)) (lf 44535388872717) (lf 17249018041) (lf 102258474057768)) (node (node (lf 11068532865974057410572) (lf 909808493555613716) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 103367511432038939215151126) (lf 3309873) (lf 8486457137089800208438))) (node (node (node (lf 1122313) (lf 9150548947436481200212) (lf 1122313) (lf 1122313)) (node (lf 94905178124558541550665754) (lf 999917870841004064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 105784551419033653416149022) (lf 100064618266635)) (node (node (lf 10403111059) (lf 6493929528659879837704) (lf 10403111059) (lf 10403111059)) (lf 56630687899719) (lf 16040911023) (lf 15033491552)) (node (node (lf 4228128799) (lf 7305577262904345001996) (lf 4228128799) (lf 4228128799)) (lf 7449731147) (lf 17248821441) (lf 963886874261880872)) (node (node (lf 12819226795) (lf 891794095449096212) (lf 12819226795) (lf 12819226795)) (lf 9076798002144061571222) (lf 3342661) (lf 112162668904506))) (node (node (node (lf 1155085) (lf 1117019159478976602) (lf 1155085) (lf 1155085)) (node (lf 35738356244535) (lf 7969885243834116915238) (lf 35738356244535) (lf 35738356244535)) (lf 12986944728738600517664) (lf 327687)) (node (node (lf 819742003734659206) (lf 74771354353672) (lf 819742003734659206) (lf 819742003734659206)) (lf 8486466157489704943750) (lf 811091) (lf 918820090991181852)) (node (node (lf 6510092321) (lf 855760899175350284) (lf 6510092321) (lf 6510092321)) (lf 101553310987325458780586000) (lf 3244303) (lf 918839882200645676)) (node (node (lf 105564995960976) (lf 6494001593950499291158) (lf 105564995960976) (lf 105564995960976)) (lf 66526963769429) (lf 3244369) (lf 112163071557696))) (node (node (node (lf 1695889) (lf 792710508485935116) (lf 1695889) (lf 1695889)) (node (lf 864796144299262110) (lf 972874282441506864) (lf 864796144299262110) (lf 864796144299262110)) (lf 16040911047) (lf 1008906378532012043)) (node (node (lf 1261056276323008520) (lf 792708305771692040) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 14564270217) (lf 16712130791) (lf 9150485866255372320796)) (node (node (lf 1035927981531652230) (lf 675621310113693716) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 102762974726248130400632900) (lf 3391779) (lf 1117010363385823276)) (node (node (lf 12349489300) (lf 891795194960723990) (lf 12349489300) (lf 12349489300)) (lf 136904298930389) (lf 3408225) (lf 112163608428616)))) (node (node (node (node (lf 106662426919046) (lf 116561923440716) (lf 106662426919046) (lf 106662426919046)) (node (lf 9076653869361651925158) (lf 12348588064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820749) (lf 3506553)) (node (node (lf 9731940489) (lf 666607513789169672) (lf 9731940489) (lf 9731940489)) (node (lf 5570617411) (lf 891817185193279550) (lf 5570617411) (lf 5570617411)) (lf 7584194605) (lf 14228185172)) (node (node (lf 86322065875085) (lf 7969903241739952013320) (lf 86322065875085) (lf 86322065875085)) (lf 121509793849485) (lf 1007707) (lf 12214255656)) (node (node (lf 4228259887) (lf 6494001592850987663380) (lf 4228259887) (lf 4228259887)) (lf 135804653084887) (lf 3162431) (lf 12214550582))) (node (node (node (lf 9664798854) (lf 123159530176596) (lf 9664798854) (lf 9664798854)) (node (lf 105015911211163) (lf 7305703377987562766374) (lf 105015911211163) (lf 105015911211163)) (lf 123710025162911) (lf 837755301926486044)) (node (node (lf 7748434236364146507923) (lf 7305586267904576503816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 98531217821735768159698950) (lf 1657386792662171728) (lf 16107233392)) (node (node (lf 6375596055) (lf 8191020978444014092300) (lf 6375596055) (lf 6375596055)) (lf 13893198023) (lf 3260675) (lf 737320)) (node (node (lf 16040583343) (lf 693636808134836246) (lf 16040583343) (lf 16040583343)) (lf 1777753) (lf 3260743) (lf 12482986042))) (node (node (node (lf 81000834017446539126980612) (lf 9150621011627589025888) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96111964126363120197550110) (lf 999900283755282474) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709958095064) (lf 109960223064108)) (node (node (lf 7896026205551422750854) (lf 999873890375434248) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 40136939708425) (lf 2023635) (lf 7379517370382741323804)) (node (node (lf 3422871587) (lf 6494001588452941152268) (lf 3422871587) (lf 3422871587)) (lf 5839167571) (lf 3227927) (lf 918844280247222316)) (node (node (lf 131954281685136) (lf 8191102048734865047574) (lf 131954281685136) (lf 131954281685136)) (lf 8120901717) (lf 3391829) (lf 9150539929242110165056))) (node (node (node (lf 1302663) (lf 792724801734443046) (lf 1302663) (lf 1302663)) (node (lf 35738356162593) (lf 104465953325118) (lf 35738356162593) (lf 35738356162593)) (lf 135805726941383) (lf 900822189384204346)) (node (node (lf 85232590831888008332066826) (lf 101164197117960) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12175202411205714526218) (lf 16577781943) (lf 7896161312436369653788)) (node (node (lf 162730942472200) (lf 675621312529612820) (lf 162730942472200) (lf 162730942472200)) (lf 121510599237843) (lf 3408169) (lf 15033172012)) (node (node (lf 65425170161687) (lf 84666959003674) (lf 65425170161687) (lf 65425170161687)) (lf 1008925627905638600) (lf 3457383) (lf 116561655005256))))) (node (node (node (node (node (lf 548869) (lf 9150593976835685220424) (lf 548869) (lf 548869)) (node (lf 101717107957927) (lf 909828290133966874) (lf 101717107957927) (lf 101717107957927)) (lf 52232909840411) (lf 3441009)) (node (node (lf 1695919) (lf 122058139672670) (lf 1695919) (lf 1695919)) (node (lf 106115691389105) (lf 118759604551748) (lf 106115691389105) (lf 106115691389105)) (lf 16711999689) (lf 963880277192015879)) (node (node (lf 711654513434574986) (lf 1071957875511640072) (lf 711654513434574986) (lf 711654513434574986)) (lf 13893198019) (lf 206716307161204) (lf 1116978477548650524)) (node (node (lf 26941055131661) (lf 8191029990041315360788) (lf 26941055131661) (lf 26941055131661)) (lf 118761551708308) (lf 3260715) (lf 7822257256844736544822))) (node (node (node (lf 188423) (lf 123158993305676) (lf 188423) (lf 188423)) (node (lf 12953526455) (lf 130854232637472) (lf 12953526455) (lf 12953526455)) (lf 15101304989) (lf 3391869)) (node (node (lf 1543675923) (lf 7453151213295266594824) (lf 1543675923) (lf 1543675923)) (node (lf 46734143692867) (lf 972886377069330500) (lf 46734143692867) (lf 46734143692867)) (lf 62129856897071) (lf 14362402902)) (node (node (lf 120956816408724) (lf 666609712812425228) (lf 120956816408724) (lf 120956816408724)) (lf 1695823) (lf 2105565) (lf 918844280247222312)) (node (node (lf 7449468967) (lf 7969786154746709934100) (lf 7449468967) (lf 7449468967)) (lf 122609976631495) (lf 3440961) (lf 9150666024534118629430))) (node (node (node (lf 221195) (lf 9150593984532266614870) (lf 221195) (lf 221195)) (node (lf 4362575931) (lf 101166210482214) (lf 4362575931) (lf 4362575931)) (lf 1008928926440472734) (lf 85770967400476)) (node (node (lf 14295408787) (lf 7453178234893030866952) (lf 14295408787) (lf 14295408787)) (lf 118211393151171) (lf 141303419363505) (lf 837755296490520604)) (node (node (lf 12819095703) (lf 675616915288408076) (lf 12819095703) (lf 12819095703)) (lf 16040845519) (lf 3178761) (lf 16643981352)) (node (node (lf 62125695672361) (lf 101165136347158) (lf 62125695672361) (lf 62125695672361)) (lf 53332287348809) (lf 3195211) (lf 7822320312737077985344))) (node (node (node (lf 112160656171146) (lf 131956831289446) (lf 112160656171146) (lf 112160656171146)) (node (lf 106115691372719) (lf 972878686393663536) (lf 106115691372719) (lf 106115691372719)) (lf 6913024035) (lf 136348502523948)) (node (node (lf 5972959255) (lf 7305658325498614562824) (lf 5972959255) (lf 5972959255)) (lf 44535120437257) (lf 958549) (lf 105563585773596)) (node (node (lf 56628540153895) (lf 101164465553420) (lf 56628540153895) (lf 56628540153895)) (lf 14295916739) (lf 3277083) (lf 1117004865827602476)) (node (node (lf 1466515) (lf 101165136740374) (lf 1466515) (lf 1466515)) (lf 123709622509781) (lf 3359067) (lf 123158187999296)))) (node (node (node (node (lf 548899) (lf 131954818023496) (lf 548899) (lf 548899)) (node (lf 135802505339063) (lf 972868784883023904) (lf 135802505339063) (lf 135802505339063)) (lf 6510321755) (lf 3359091)) (node (node (lf 5435957261) (lf 6124949611188743929864) (lf 5435957261) (lf 5435957261)) (node (lf 140750441922744) (lf 999907981276201030) (lf 140750441922744) (lf 140750441922744)) (lf 16712081609) (lf 13422878792)) (node (node (lf 18143888236565) (lf 909801896486141960) (lf 18143888236565) (lf 18143888236565)) (lf 44535388921869) (lf 16712130745) (lf 126454307012636)) (node (node (lf 11068532865974057410602) (lf 101165002129428) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 52232775721031) (lf 3522861) (lf 7527172402059630149686))) (node (node (node (lf 1237127) (lf 136353133035596) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 118753161936928) (lf 136352328261814) (lf 136352328261814)) (lf 1008927826794610844) (lf 3506557)) (node (node (lf 10403094675) (lf 5682272789415183171592) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 8191327255104513048646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175194343) (lf 1106010)) (node (node (lf 1302559) (lf 828743704692031500) (lf 1302559) (lf 1302559)) (lf 7449747535) (lf 17249018049) (lf 1008918473160097832)) (node (node (lf 12819243183) (lf 891794094777991188) (lf 12819243183) (lf 12819243183)) (lf 135804116066455) (lf 3547567) (lf 7527136375461634375738))) (node (node (node (lf 1269899) (lf 136353804124246) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 855775193229410342) (lf 4362575901) (lf 4362575901)) (lf 53332689952801) (lf 109960223064104)) (node (node (lf 5838921751) (lf 792708304429383688) (lf 5838921751) (lf 5838921751)) (lf 8486430125394151096454) (lf 974931) (lf 1116978477548240924)) (node (node (lf 6509830173) (lf 7969687071156861091852) (lf 6509830173) (lf 6509830173)) (lf 62127843418185) (lf 3326221) (lf 1116994970222805036)) (node (node (lf 91882494649641645491159056) (lf 82468741054486) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 5973401673) (lf 3490125) (lf 9150485886046581620800))) (node (node (node (lf 1187975) (lf 76974068596748) (lf 1187975) (lf 1187975)) (node (lf 7084410014100092207262) (lf 972874282441408560) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 13208400242012121219110) (lf 954863185621057590)) (node (node (lf 5972860937) (lf 6494019600652427411464) (lf 5972860937) (lf 5972860937)) (lf 14564270279) (lf 8121147447) (lf 900805693421453340)) (node (node (lf 100067236438150) (lf 999900281742016524) (lf 100067236438150) (lf 100067236438150)) (lf 963886882651390098) (lf 3490077) (lf 1080980466318344236)) (node (node (lf 1515699) (lf 891795194289618966) (lf 1515699) (lf 1515699)) (lf 136904298930391) (lf 3244383) (lf 918844281186779208)))) (node (node (node (node (lf 1204363) (lf 8265096220299510841420) (lf 1204363) (lf 1204363)) (node (lf 135802505322647) (lf 972874282441244704) (lf 135802505322647) (lf 135802505322647)) (lf 6510321749) (lf 3424633)) (node (node (lf 3288604689) (lf 8190984947447971807240) (lf 3288604689) (lf 3288604689)) (node (lf 4765294659) (lf 999917876880851032) (lf 4765294659) (lf 4765294659)) (lf 1949866) (lf 13691314252)) (node (node (lf 85837127663781805736280084) (lf 891787498379329544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 100344827939109294114947140) (lf 141303956054201) (lf 109955994976296)) (node (node (lf 1433647) (lf 81369229426708) (lf 1433647) (lf 1433647)) (lf 119311441748167) (lf 3359031) (lf 116560447045686))) (node (node (node (lf 2751537157) (lf 1008922871206723668) (lf 2751537157) (lf 2751537157)) (node (lf 94905178115550791936065562) (lf 1071975465952673824) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12913153249393488019486) (lf 85764859985931)) (node (node (lf 12013723795) (lf 828744803935240200) (lf 12013723795) (lf 12013723795)) (lf 98530627489893313900199942) (lf 1080995317645164718) (lf 15033171979)) (node (node (lf 6375612447) (lf 7453151215494289850380) (lf 6375612447) (lf 6375612447)) (lf 6375989319) (lf 1157561459784024256) (lf 14227767336)) (node (node (lf 16040452267) (lf 909808493958610964) (lf 16040452267) (lf 16040452267)) (lf 9076770979996205891734) (lf 3162439) (lf 8486457139288823463994))) (node (node (node (lf 42334217805837) (lf 15435874394) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356211759) (lf 7969903258232626429990) (lf 35738356211759) (lf 35738356211759)) (lf 12986944727638820388896) (lf 1105960)) (node (node (lf 963857191810515078) (lf 891787497707929608) (lf 963857191810515078) (lf 963857191810515078)) (lf 1646665) (lf 811059) (lf 954848888547016732)) (node (node (lf 53330676293649) (lf 76970377609228) (lf 53330676293649) (lf 53330676293649)) (lf 101553901283135817486237712) (lf 3260687) (lf 954868679756480556)) (node (node (lf 131954281685166) (lf 828753600967917590) (lf 131954281685166) (lf 131954281685166)) (lf 6510288981) (lf 3293521) (lf 7896161332227578953792))) (node (node (node (lf 1302667) (lf 792714906532446228) (lf 1302667) (lf 1302667)) (node (lf 864796144030826654) (lf 8191327243009885143088) (lf 864796144030826654) (lf 864796144030826654)) (lf 16040911015) (lf 1116992772206690358)) (node (node (lf 1269787) (lf 792708306576998408) (lf 1269787) (lf 1269787)) (lf 118760746303624) (lf 16712130775) (lf 109961632350236)) (node (node (lf 26940786663433) (lf 6124994653782087483412) (lf 26940786663433) (lf 26940786663433)) (lf 102762974726248130400632852) (lf 3162407) (lf 14362001452)) (node (node (lf 1499191) (lf 909809593470238742) (lf 1499191) (lf 1499191)) (lf 136903762026697) (lf 3440993) (lf 7896161336625625464904)))) (node (node (node (node (lf 4630585349) (lf 9150548943038434689100) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 108863999754272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820701) (lf 3539321)) (node (node (lf 11879456909) (lf 6493920521460625080328) (lf 11879456909) (lf 11879456909)) (node (lf 13624729795) (lf 7969885257028256448574) (lf 13624729795) (lf 13624729795)) (lf 7315497005) (lf 14227767307)) (node (node (lf 121506572230805) (lf 972852292208951304) (lf 121506572230805) (lf 121506572230805)) (lf 14765629642) (lf 1007675) (lf 12482723880)) (node (node (lf 7449485359) (lf 828753600833699860) (lf 7449485359) (lf 7449485359)) (lf 122610110881943) (lf 3277119) (lf 8486511180285328752694))) (node (node (node (lf 109960827576454) (lf 126458065109076) (lf 109960827576454) (lf 109960827576454)) (node (lf 104466155454634) (lf 855785095410728998) (lf 104466155454634) (lf 104466155454634)) (lf 123160269340878) (lf 864776899690758172)) (node (node (lf 1220629) (lf 675614716265152520) (lf 1220629) (lf 1220629)) (lf 113812943986883) (lf 1657386792662171696) (lf 16107044875)) (node (node (lf 6375858207) (lf 8781316788803793485836) (lf 6375858207) (lf 6375858207)) (lf 14966972619) (lf 3318163) (lf 1117015860944044072)) (node (node (lf 1450033) (lf 7453178242589612261398) (lf 1450033) (lf 1450033)) (lf 53332287348821) (lf 3293511) (lf 123157785346106))) (node (node (node (lf 112710479126669) (lf 126458870415456) (lf 112710479126669) (lf 112710479126669)) (node (lf 11732417495893935505438) (lf 855785096081817648) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1153045214564942040) (lf 109960491499564)) (node (node (lf 2214780949) (lf 6272640657369000624136) (lf 2214780949) (lf 2214780949)) (lf 48933703852103) (lf 2023603) (lf 100066027552796)) (node (node (lf 6644097059) (lf 828753600296828940) (lf 6644097059) (lf 6644097059)) (lf 6107603027) (lf 3490073) (lf 1035937872303685676)) (node (node (lf 3959873587) (lf 828759098526138390) (lf 3959873587) (lf 3959873587)) (lf 66526963769417) (lf 3424597) (lf 116561118134336))) (node (node (node (lf 1433735) (lf 101166881873968) (lf 1433735) (lf 1433735)) (node (lf 1441187619047702576) (lf 999903583229689918) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1108016365720617126) (lf 900825487650652224)) (node (node (lf 85232590957989897410068490) (lf 891813890416492552) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12175256455500821782538) (lf 16577650871) (lf 9150539909450900865052)) (node (node (lf 1400875) (lf 7305586274501646270484) (lf 1400875) (lf 1400875)) (lf 119311307530389) (lf 3424553) (lf 15435874348)) (node (node (lf 11437260579116744491030) (lf 909811792090497050) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1117015867454570708) (lf 3178861) (lf 8265105225299742343240))))) (node (node (node (node (node (lf 548871) (lf 123158724870216) (lf 548871) (lf 548871)) (node (lf 101717107957911) (lf 999900282681540634) (lf 101717107957911) (lf 101717107957911)) (lf 104576584825608357357961290) (lf 3457393)) (node (node (lf 7600842271574581133446) (lf 5460866824533992112136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 141300197744825) (lf 130854232637508) (lf 141300197744825) (lf 141300197744825)) (lf 2040049) (lf 1008916274136809479)) (node (node (lf 837755303000948874) (lf 855758701360300040) (lf 837755303000948874) (lf 837755303000948874)) (lf 927853687049044106) (lf 1693419988264583256) (lf 10469720092)) (node (node (lf 59926672416811) (lf 7969687075554907602964) (lf 59926672416811) (lf 59926672416811)) (lf 120960574963860) (lf 3391789) (lf 7379562420672666271798))) (node (node (node (lf 319495) (lf 126457528238156) (lf 319495) (lf 319495)) (node (lf 16711622839) (lf 972881979022753824) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 3416479)) (node (node (lf 1812111379) (lf 666607517010395144) (lf 1812111379) (lf 1812111379)) (node (lf 46734412161093) (lf 118753162035268) (lf 46734412161093) (lf 46734412161093)) (lf 13503521126143398363182) (lf 14362001419)) (node (node (lf 120956816408716) (lf 6124985642184786214924) (lf 120956816408716) (lf 120956816408716)) (lf 5436465227) (lf 2097372) (lf 954873077803057192)) (node (node (lf 7449600047) (lf 101165002522644) (lf 7449600047) (lf 7449600047)) (lf 118211661586583) (lf 3473729) (lf 131953610063926))) (node (node (node (lf 352267) (lf 126458199326806) (lf 352267) (lf 352267)) (node (lf 4094124077) (lf 972878685722574886) (lf 4094124077) (lf 4094124077)) (lf 122609909481630) (lf 1116978478555529244)) (node (node (lf 14295474325) (lf 7969687068957837836296) (lf 14295474325) (lf 14295474325)) (lf 127008023044291) (lf 17248952497) (lf 900805692213231644)) (node (node (lf 14966579351) (lf 693631310576697356) (lf 14966579351) (lf 14966579351)) (lf 1071978770998051014) (lf 3227913) (lf 900819985864507436)) (node (node (lf 62126769446957) (lf 855766396733489174) (lf 62126769446957) (lf 62126769446957)) (lf 66526963769431) (lf 3244363) (lf 7896107289032050409536))) (node (node (node (lf 647215) (lf 136354877866086) (lf 647215) (lf 647215)) (node (lf 106115691372703) (lf 999900284157935664) (lf 106115691372703) (lf 106115691372703)) (lf 1892455) (lf 360455)) (node (node (lf 5972877321) (lf 747672310303211528) (lf 5972877321) (lf 5972877321)) (lf 48933166948361) (lf 2023543) (lf 7527172387765978988572)) (node (node (lf 56628540137507) (lf 909828289194442764) (lf 56628540137507) (lf 56628540137507)) (lf 14295916691) (lf 3326235) (lf 13690830892)) (node (node (lf 12550856883) (lf 972878684648833046) (lf 12550856883) (lf 12550856883)) (lf 119311441764553) (lf 3391835) (lf 126456722931776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136352864600136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107859607) (lf 999890383049900064) (lf 101717107859607) (lf 101717107859607)) (lf 6241869909) (lf 3252619)) (node (node (lf 2214731785) (lf 630578719186059272) (lf 2214731785) (lf 2214731785)) (node (lf 140750441922736) (lf 111063023091786) (lf 140750441922736) (lf 140750441922736)) (lf 136355549855944) (lf 13422911560)) (node (node (lf 18143888236557) (lf 74772159954952) (lf 18143888236557) (lf 18143888236557)) (lf 42336231399437) (lf 136905775325369) (lf 131951865233436)) (node (node (lf 11068532859376786292748) (lf 81368424120340) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 48934106488855) (lf 3178801) (lf 109963377180726))) (node (node (node (lf 1368199) (lf 8265105231896812109908) (lf 1368199) (lf 1368199)) (node (lf 1531963) (lf 972886377069330464) (lf 1531963) (lf 1531963)) (lf 1826911) (lf 3539325)) (node (node (lf 12013707411) (lf 675614713043927048) (lf 12013707411) (lf 12013707411)) (lf 11953832472922519257092) (lf 16175194319) (lf 737291)) (node (node (lf 2214846491) (lf 7010429357724455305228) (lf 2214846491) (lf 2214846491)) (lf 5302214727) (lf 17248952545) (lf 1117004865827602472)) (node (node (lf 16040468655) (lf 81369229721620) (lf 16040468655) (lf 16040468655)) (lf 9076798002144061571270) (lf 3178821) (lf 105565599039546))) (node (node (node (lf 1400971) (lf 1117015860944044122) (lf 1400971) (lf 1400971)) (node (lf 4094009373) (lf 7969849215037097885734) (lf 4094009373) (lf 4094009373)) (lf 53332287299617) (lf 117656804573224)) (node (node (lf 84023517546408279781031942) (lf 101164196823048) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8486466154191170060422) (lf 974899) (lf 10469310492)) (node (node (lf 53330676293661) (lf 747674506507845644) (lf 53330676293661) (lf 53330676293661)) (lf 62128917192781) (lf 3162383) (lf 12482723884)) (node (node (lf 132504104607919) (lf 972859988789952534) (lf 132504104607919) (lf 132504104607919)) (lf 8120901719) (lf 3178833) (lf 109964048269376))) (node (node (node (lf 1302673) (lf 747674512212148236) (lf 1302673) (lf 1302673)) (node (lf 864796144299327662) (lf 891809488611885104) (lf 864796144299327662) (lf 864796144299327662)) (lf 13208400238163494748198) (lf 963870384875814966)) (node (node (lf 5972959241) (lf 828759097586614280) (lf 5972959241) (lf 5972959241)) (lf 119310502125705) (lf 7986798647) (lf 8265042150715703230492)) (node (node (lf 126455515504774) (lf 972854491232206860) (lf 126455515504774) (lf 126455515504774)) (lf 1744981) (lf 3178785) (lf 1117009263874179116)) (node (node (lf 1466517) (lf 909809593067536406) (lf 1466517) (lf 1466517)) (lf 136903762043081) (lf 3277151) (lf 8486421118188385828936)))) (node (node (node (node (lf 1597579) (lf 8855392030659290234956) (lf 1597579) (lf 1597579)) (node (lf 135801968320663) (lf 999895880608120864) (lf 135801968320663) (lf 135801968320663)) (lf 6510321741) (lf 3449251)) (node (node (lf 5436088337) (lf 5534689829625983565832) (lf 5436088337) (lf 5436088337)) (node (lf 5033730115) (lf 1071978769453793374) (lf 5033730115) (lf 5033730115)) (lf 1654954) (lf 963886877550231636)) (node (node (lf 85837127663781805736280076) (lf 7969885227341442498568) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 100344827939109294114947084) (lf 16711884985) (lf 136347495268392)) (node (node (lf 3288719403) (lf 972858889278324756) (lf 3288719403) (lf 3288719403)) (lf 119311441748119) (lf 3359035) (lf 9150548930943806783542))) (node (node (node (lf 4899282953) (lf 14227816532) (lf 4899282953) (lf 4899282953)) (node (lf 105015911276715) (lf 828755801064947750) (lf 105015911276715) (lf 105015911276715)) (lf 12913148743045081579550) (lf 819740903148535836)) (node (node (lf 14161207443) (lf 7010438362724686807048) (lf 14161207443) (lf 14161207443)) (lf 98531217785703672605851654) (lf 1974385) (lf 15436144742)) (node (node (lf 4228112411) (lf 666609716033650700) (lf 4228112411) (lf 4228112411)) (lf 7449731143) (lf 3187075) (lf 14362001448)) (node (node (lf 12819226791) (lf 972858889278717972) (lf 12819226791) (lf 12819226791)) (lf 9076798002144061472918) (lf 3211591) (lf 8855392020763685584954))) (node (node (node (lf 80999653353768227677749252) (lf 16107044954) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35738356211743) (lf 828759099868315690) (lf 35738356211743) (lf 35738356211743)) (lf 123710025212121) (lf 327691)) (node (node (lf 963870385950048390) (lf 74772159660040) (lf 963870385950048390) (lf 963870385950048390)) (lf 44535120453701) (lf 679987) (lf 1116978477548273692)) (node (node (lf 87046201075363972919820304) (lf 909804095509102604) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 101553901350691461298454544) (lf 3293455) (lf 1116998268757737516)) (node (node (lf 131953275027600) (lf 747680006884605974) (lf 131953275027600) (lf 131953275027600)) (lf 66526426865737) (lf 3342673) (lf 8265096213702441074752))) (node (node (node (lf 1433739) (lf 96764875374624) (lf 1433739) (lf 1433739)) (node (lf 860289795624386718) (lf 104465953226814) (lf 860289795624386718) (lf 860289795624386718)) (lf 16577781959) (lf 12214919222)) (node (node (lf 50031738724379) (lf 7969786148149640167432) (lf 50031738724379) (lf 50031738724379)) (lf 1663051) (lf 16712130743) (lf 9150503880653881835548)) (node (node (lf 162730942472230) (lf 6493929535256949604372) (lf 162730942472230) (lf 162730942472230)) (lf 102762974708232082422267924) (lf 3227943) (lf 737324)) (node (node (lf 34638307680279) (lf 8191327228716233981974) (lf 34638307680279) (lf 34638307680279)) (lf 136904298930377) (lf 3490145) (lf 8265096218100487585864)))) (node (node (node (node (lf 4630618117) (lf 1008918473160212556) (lf 4630618117) (lf 4630618117)) (node (lf 9076626847213796245654) (lf 12348686368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 3187075)) (node (node (lf 11879456905) (lf 828743704423596040) (lf 11879456905) (lf 11879456905)) (node (lf 14161600707) (lf 972881979022901310) (lf 14161600707) (lf 14161600707)) (lf 1639371844329504812) (lf 117656804606038)) (node (node (lf 121506572230797) (lf 8191327221019652587528) (lf 121506572230797) (lf 121506572230797)) (lf 13758972044) (lf 1007709) (lf 918839882200645672)) (node (node (lf 3154468903) (lf 747678907372978196) (lf 3154468903) (lf 3154468903)) (lf 135804250415303) (lf 3350935) (lf 9150593966940080570422))) (node (node (node (lf 13422895238) (lf 131955623329876) (lf 13422895238) (lf 13422895238)) (node (lf 104466155454618) (lf 101166210383910) (lf 104466155454618) (lf 104466155454618)) (lf 1008928926440472734) (lf 900805696441352220)) (node (node (lf 46731190509587) (lf 7969669054559328321544) (lf 46731190509587) (lf 46731190509587)) (lf 118210990497987) (lf 1657386792527724592) (lf 16644104312)) (node (node (lf 10671579287) (lf 675616912067182604) (lf 10671579287) (lf 10671579287)) (lf 16040714443) (lf 3449251) (lf 15033172008)) (node (node (lf 26941189365801) (lf 7969687076654419230742) (lf 26941189365801) (lf 26941189365801)) (lf 48934106603593) (lf 3342663) (lf 126456320278586))) (node (node (node (lf 85771571798154) (lf 9150666047623862812768) (lf 85771571798154) (lf 85771571798154)) (node (lf 106115691405495) (lf 891813893100847152) (lf 106115691405495) (lf 106115691405495)) (lf 140752589668572) (lf 112155286667275)) (node (node (lf 1543675913) (lf 6494001586253917896712) (lf 1543675913) (lf 1543675913)) (lf 44535120453641) (lf 1728691) (lf 9150422815860589019164)) (node (node (lf 10699552943005631823907) (lf 747674509326467084) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 5704933443) (lf 3162395) (lf 1117002666804314156)) (node (node (lf 3691405347) (lf 7969786155846221561878) (lf 3691405347) (lf 3691405347)) (lf 6510288969) (lf 3473749) (lf 117660629778496))) (node (node (node (lf 1695879) (lf 101166881923120) (lf 1695879) (lf 1695879)) (node (lf 1441187619047702560) (lf 108863999754308) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1974503) (lf 900825487919087680)) (node (node (lf 102815008792731) (lf 101164197216264) (lf 102815008792731) (lf 102815008792731)) (lf 12175256455500754599946) (lf 1117028512710705334) (lf 116558702215196)) (node (node (lf 10994520702000933650442) (lf 7453160227091591118868) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 121510599237781) (lf 3457321) (lf 1117024657037197356)) (node (node (lf 11437512784544503578662) (lf 972862187813208090) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1117012018962530504) (lf 3285391) (lf 9150548940839411433544))))) (node (node (node (node (node (lf 286731) (lf 126457259802696) (lf 286731) (lf 286731)) (node (lf 105015777091751) (lf 101166210138144) (lf 105015777091751) (lf 105015777091751)) (lf 104576584816600607743361050) (lf 3482023)) (node (node (lf 1187857) (lf 5682227753418909384712) (lf 1187857) (lf 1187857)) (node (lf 141300197695665) (lf 108863999836230) (lf 141300197695665) (lf 141300197695665)) (lf 1974473) (lf 1008916276754251848)) (node (node (lf 837756402512576650) (lf 7969849198544423469064) (lf 837756402512576650) (lf 837756402512576650)) (lf 1679437) (lf 206716307144792) (lf 9150593952646429409308)) (node (node (lf 33538393350157) (lf 747678904554356756) (lf 33538393350157) (lf 33538393350157)) (lf 120960776315028) (lf 3440941) (lf 9150449851752004452406))) (node (node (node (lf 581639) (lf 9150666036628746534988) (lf 581639) (lf 581639)) (node (lf 136902151184567) (lf 108856349327392) (lf 136902151184567) (lf 136902151184567)) (lf 14832803997) (lf 3441021)) (node (node (lf 5570224147) (lf 7969660047360073564168) (lf 5570224147) (lf 5570224147)) (node (lf 46734143692805) (lf 972886377069412422) (lf 46734143692805) (lf 46734143692805)) (lf 13503521126143398363182) (lf 126452897726554)) (node (node (lf 990878240020267148) (lf 6272559594774731063308) (lf 990878240020267148) (lf 990878240020267148)) (lf 5436465223) (lf 17249018097) (lf 1117002666804314152)) (node (node (lf 11879702699) (lf 972878684514615316) (lf 11879702699) (lf 11879702699)) (lf 122609976533143) (lf 3506497) (lf 136351656640566))) (node (node (node (lf 614411) (lf 9150666042126304673878) (lf 614411) (lf 614411)) (node (lf 4094124061) (lf 999900283486847014) (lf 4094124061) (lf 4094124061)) (lf 1843297) (lf 10470088732)) (node (node (lf 116558702747794) (lf 747672307484590088) (lf 116558702747794) (lf 116558702747794)) (lf 127008023109831) (lf 140753663541424) (lf 918820090991149084)) (node (node (lf 14966841503) (lf 6272586616372495335436) (lf 14966841503) (lf 14966841503)) (lf 53331750412361) (lf 3178765) (lf 12214255660)) (node (node (lf 62126769446953) (lf 891795194289324054) (lf 62126769446953) (lf 62126769446953)) (lf 6510288983) (lf 3342667) (lf 8265042170506912530496))) (node (node (node (lf 81605370723245044590002182) (lf 136355548954736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015911309487) (lf 1071957878195994672) (lf 105015911309487) (lf 105015911309487)) (lf 61029808365639) (lf 1105964)) (node (node (lf 2214764553) (lf 7969741112153366380552) (lf 2214764553) (lf 2214764553)) (lf 48933703852041) (lf 8121147495) (lf 7822320292945868685340)) (node (node (lf 88859811084653856798556166) (lf 101164465651724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430134467) (lf 3391773) (lf 963886874261880876)) (node (node (lf 12282388627) (lf 999900282413105174) (lf 12282388627) (lf 12282388627)) (lf 136903762043093) (lf 3440987) (lf 131954281152576)))) (node (node (node (node (lf 1204359) (lf 7896161338824648720460) (lf 1204359) (lf 1204359)) (node (lf 135802102669463) (lf 101166478606368) (lf 135802102669463) (lf 135802102669463)) (lf 6241869901) (lf 3375481)) (node (node (lf 3288473609) (lf 7453115184498247565320) (lf 3288473609) (lf 3288473609)) (node (lf 140750441873584) (lf 118759604551760) (lf 140750441873584) (lf 140750441873584)) (lf 16040681643) (lf 954875280248963148)) (node (node (lf 15944730714125) (lf 972852292208853000) (lf 15944730714125) (lf 15944730714125)) (lf 59928820162629) (lf 17249018073) (lf 136349911810076)) (node (node (lf 90673421238059478307651596) (lf 891794094777696276) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 52232641372183) (lf 3211569) (lf 112162400469046))) (node (node (node (lf 1630343) (lf 8855401042256591503444) (lf 1630343) (lf 1630343)) (node (lf 34638576050203) (lf 118753162035232) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034775) (lf 3383707)) (node (node (lf 14161191059) (lf 6124994647185017716744) (lf 14161191059) (lf 14161191059)) (lf 11953868501719538221060) (lf 16175194287) (lf 1138778)) (node (node (lf 2214846487) (lf 666609715228344332) (lf 2214846487) (lf 2214846487)) (lf 6375989323) (lf 17248952513) (lf 13690830888)) (node (node (lf 11745452199) (lf 972858889278619668) (lf 11745452199) (lf 11745452199)) (lf 8191327264458147414166) (lf 3227973) (lf 109963645616186))) (node (node (node (lf 1663115) (lf 15033172058) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 91264834371622) (lf 1564735) (lf 1564735)) (lf 12986944728738600517712) (lf 123151745089547)) (node (node (lf 118209782145171) (lf 855758700152094728) (lf 118209782145171) (lf 118209782145171)) (lf 8486466157489772093574) (lf 1007699) (lf 900805692213264412)) (node (node (lf 6509830161) (lf 765688905285763084) (lf 6509830161) (lf 6509830161)) (lf 62128917192777) (lf 3211535) (lf 900825483422728236)) (node (node (lf 132504104607889) (lf 999881586956828694) (lf 132504104607889) (lf 132504104607889)) (lf 53332287332425) (lf 3211601) (lf 8855355995265201438784))) (node (node (node (lf 1433745) (lf 792710508083281932) (lf 1433745) (lf 1433745)) (node (lf 864796144299327646) (lf 7969903263730184568880) (lf 864796144299327646) (lf 864796144299327646)) (lf 16577847527) (lf 100064618561590)) (node (node (lf 1261056276323024916) (lf 7010555456314998652936) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 13490512009) (lf 7986667575) (lf 8486403079600620503068)) (node (node (lf 126456052375686) (lf 5682272796012252938260) (lf 126456052375686) (lf 126456052375686)) (lf 48933972254741) (lf 3277089) (lf 14227767340)) (node (node (lf 1515669) (lf 82468741349398) (lf 1515669) (lf 1515669)) (lf 123709622493385) (lf 3318163) (lf 9150503904843137646664)))) (node (node (node (node (lf 1597587) (lf 9150539935839179931724) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 104465953177632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6510321693) (lf 3473785)) (node (node (lf 5436219409) (lf 5682263782215928414216) (lf 5436219409) (lf 5436219409)) (node (lf 5033746499) (lf 104458973904958) (lf 5033746499) (lf 5033746499)) (lf 7584194637) (lf 1117009264881107028)) (node (node (lf 85837127663781805736230924) (lf 909801896888844296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 100344827939109294114897932) (lf 1153058410315055288) (lf 360488)) (node (node (lf 3288719399) (lf 999880487445200916) (lf 3288719399) (lf 3288719399)) (lf 122610110881991) (lf 3391803) (lf 1116992771199811638))) (node (node (node (lf 79791760605864921497911300) (lf 9150593983432754987092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015911276699) (lf 828759099599880230) (lf 105015911276699) (lf 105015911276699)) (lf 123710025162959) (lf 819740903416971292)) (node (node (lf 14161240211) (lf 675614715459846152) (lf 14161240211) (lf 14161240211)) (lf 98531217821735768226848774) (lf 62129856716849) (lf 15435874315)) (node (node (lf 6375596059) (lf 7969660049559096819724) (lf 6375596059) (lf 6375596059)) (lf 7449862223) (lf 3195139) (lf 136347495645224)) (node (node (lf 16040452263) (lf 8191327227616722354196) (lf 16040452263) (lf 16040452263)) (lf 9076798001593970114710) (lf 3227975) (lf 116560715481146))) (node (node (node (lf 81000833945388945089052676) (lf 16643981402) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576148527) (lf 972878685991010346) (lf 34638576148527) (lf 34638576148527)) (lf 1153045214564942040) (lf 1138728)) (node (node (lf 963870386419851398) (lf 972852292208558088) (lf 963870386419851398) (lf 963870386419851398)) (lf 48933166964805) (lf 111830139851395718072385586) (lf 10469343260)) (node (node (lf 2886000675) (lf 972854491231813644) (lf 2886000675) (lf 2886000675)) (lf 1728595) (lf 3326223) (lf 12885426220)) (node (node (lf 1080969475564880016) (lf 7969741119849947774998) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 5973385289) (lf 3375445) (lf 8855392024062220468288))) (node (node (node (lf 1695883) (lf 96765278027808) (lf 1695883) (lf 1695883)) (node (lf 1581121) (lf 891817192172601406) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 12214255627)) (node (node (lf 85231410240267290920763402) (lf 855785093397463048) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 99739700883462732043010058) (lf 16577781975) (lf 112160655638556)) (node (node (lf 162730472685576) (lf 828744804740546580) (lf 162730472685576) (lf 162730472685576)) (lf 102762974726248130400518164) (lf 3309863) (lf 1117015860944044076)) (node (node (lf 34638307581975) (lf 101165404782618) (lf 34638307581975) (lf 34638307581975)) (lf 9150593986187843240136) (lf 3514795) (lf 9150539933640156676168)))) (node (node (node (node (lf 4630683653) (lf 13690945612) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651826838) (lf 118759604551712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305045) (lf 3219847)) (node (node (lf 96766755176584) (lf 666607516205088776) (lf 96766755176584) (lf 96766755176584)) (node (lf 14161633475) (lf 8191327250706466537534) (lf 14161633475) (lf 14161633475)) (lf 1957999) (lf 1035945571099918422)) (node (node (lf 121506572181645) (lf 5534689831825006821388) (lf 121506572181645) (lf 121506572181645)) (lf 120960038027404) (lf 893021) (lf 1116998268757737512)) (node (node (lf 4228243499) (lf 7969741118750436147220) (lf 4228243499) (lf 4228243499)) (lf 119311441649815) (lf 3375425) (lf 123157516910646))) (node (node (node (lf 1138699) (lf 136353669906516) (lf 1138699) (lf 1138699)) (node (lf 104466155389082) (lf 891813892429758502) (lf 104466155389082) (lf 104466155389082)) (lf 123160269340830) (lf 918820094950866972)) (node (node (lf 5704491029) (lf 8191029983444245594120) (lf 5704491029) (lf 5704491029)) (lf 127007083520195) (lf 17248952559) (lf 16643981323)) (node (node (lf 12819095707) (lf 675616914483101708) (lf 12819095707) (lf 12819095707)) (lf 14966972615) (lf 3482023) (lf 15435874344)) (node (node (lf 35737416622121) (lf 747680004065984534) (lf 35737416622121) (lf 35737416622121)) (lf 66526426882133) (lf 3457353) (lf 131953878499386))) (node (node (node (lf 918820095555379338) (lf 131956428636256) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 106115691405487) (lf 909828291610361904) (lf 106115691405487) (lf 106115691405487)) (lf 140752589668568) (lf 123151745122315)) (node (node (lf 5972877333) (lf 828753600028393480) (lf 5972877333) (lf 5972877333)) (lf 48933166964745) (lf 16510501042) (lf 7379562406379015110684)) (node (node (lf 1368103) (lf 828755799320117260) (lf 1368103) (lf 1368103)) (lf 6107619411) (lf 3195163) (lf 13422362668)) (node (node (lf 1499315) (lf 855785094336987158) (lf 1499315) (lf 1499315)) (lf 8120967257) (lf 3490133) (lf 12885639232))) (node (node (node (lf 1433759) (lf 855780694075883568) (lf 1433759) (lf 1433759)) (node (lf 1441187619047604256) (lf 111063023042628) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 2040039) (lf 12886007872)) (node (node (lf 102814874558611) (lf 972878683709308936) (lf 102814874558611) (lf 102814874558611)) (lf 13893214411) (lf 2039929) (lf 9150548916650155622428)) (node (node (lf 12550791339) (lf 675621313334919188) (lf 12550791339) (lf 12550791339)) (lf 120960776315090) (lf 3522857) (lf 16107044908)) (node (node (lf 11437512780695877238806) (lf 828753601236353050) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1117015867454570696) (lf 3309935) (lf 117661166649416))))))
set_option maxRecDepth 524288 in
private def p18020 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d261168274968f0ca42e04b458056050c0424b43828a0342575caeb04f52d060d684c103a92cfe2128524967b07941204b3b84c2021257ec3e506c22bf259cc44d06a12cde14982b2966b10642904b2986862aca593c14708892c261888056960714541154adf80de01b41384acf844609d22a8c5c10aa12ace0dc84b2956315b40aa462f83c20902316c293056918ae0a189ba8c5317341a84627826e170210fc21f01a518961ad82a506e1188e1cf82eb059d187e28a848c843f13ec10c4217842e136c10f461d804a2c0a0b4c02502d118560178ade8007009c0014563833e158a305c091159d14d619485348c0f066459345ff805e2cd22b9c3270ae500de0108036880b146420240f7808603da02cc04100b103e602180f881f7010c07d42b5804e0ad202ac04100a90be602382f88567009c15942b9804e0ae215bc027056d059e012816685ef011c17b42fb808e0bea02bc04100ad17f61a68ab286eb138c1ba437789c60dda1b9c4e306e505f6022817c85fb011c17e450389c2140a203c519080d08ce28d82328463146c118450789c2141a1b8c4e306e117e61248ab08af718542bd45f78c4a182a0aec62502b9172631285c88b0b18942c245678c4a159a2e0c61d165116ae30e85c08b5316ac2d4458b8b56162a2bfc5ab0afd17d62fb85f48bbf17dc2ef45cb8bee172a2b5c5f70ad5175630385f88b7f181c2df44d78c5e135a2cec59d0ba916c62ce85b08bdf17bc2ff45ed8bfa17b22b7c5fd0add14de30f85368a4318b429046218c561482305c6230a4117ee31085208ae318a429045398c4e148226bc60b09ad12762fd849c82bb15c40ae400d8a72003229bc53700192bb62138aec95f713cc57d4ae5809a2b92182c04f0609018e024806280c30124030416b805a05aa0b7c02d02dd05b6016816c82e300b40b84181809a0602165c02f0595034601580d081af00ac06b40d98056036202fc04900bd0176024805c81ab00ac06a40d38056034a081c04b020504060258100820b012c08242cd805e0b32167c02f059d0b2601782c895bb0a6c56e49bb80562c222c4c6070b11230e2988abc8ac7011409a822f0ac603da2c1c8c3137603844fd42d1805e0b422b1c17d0b06158a2e3c59d0b8d151e2a3855d8c3a15722d9c1b70aeb00b42d945538aea05f201dc0290075019e2a980668ab300a42ac4b3585de00ea1a9c4b706a516ce239816c8a8716cc2a14b338b5616a4140416982d2019a2e1c61f0b852cc602681a70109153601080670a9a18742a1803700022c0a597c3e908c12cb601681a901092b3e17183508ae7008416e82b48a8b151403345518b9a0d4a2a2c5510a8a00da2abc55700cd07e62258ace83eb07e40fa85729657070c0e28720965315340334b039606059a593c279039514d6225835482d314d40b4459b8bfa166a586c00d00ce2c3429b4b25815207c2306c02b028a0e6c06945af8c1a16ba2dec59d0b79153e2a78066959f019c1aa8acf0a992c8e58982808bcb00b42f24b2182ea2c7e2be8616963b09240e082808a7b14f42bd45978c4a165a2c1c5fd0b052c6e04d81d09633012404d805c9627184c2d14b058a062b0e29086110c4a188a2bec6070af900e6036807900711416270835b07b2103428245418a82177a2f2c1a902d5167e31285e48b2b1654317859e8c27185430945558aaa019a2ecc0bb03e1160631285d88aef00ac0a18b048aeb019c58685808a8b18342a24559813200e2066c02300ce156406645498c3e15222b9c4d70a422b0c305453b8c3e160229acb130ae9000e2b985770a6a14ec2a185bb00052c5e2a880668007000c01b45b78c1a16da58ac33b088915662ac8b138c1a15422c8c53b0b21000e00182b4962317f42b1455f8c3e157a2d9c61d0b652c3e033855f161b187c2a74b0b80da0742584c0a901a12c1e29d8576960b08240684b038aee019c29d8554820f012c0588106960300b40da816a807b00a401e4605805a06d40b6453f8a7e1812137c04b020d09b6137807f04d92bfe040827095fb10941bf4afb87ce145a282c3730bbe14142a0c5410c312be620b814b08a1167e2cf827c95ef016c1904af589ce1402579c1df03e12bc627a82250a2d089e27a852b044e145a576c36107ce2bb2577c361084e2bb6062838095d7167c2c9c62f0b25178e22785d90c4a17c229ec53d0b4515a62b485db8c2a176a2adc5410ab5175e2eb862f0bc5178631785e095d3073c0e6808489df13bc1e38ae781960e42572c1b103012b8e280844f15c3184c30a85f287470e9c1d180b88b3300a404e80388b1b00a4178803c876b0a6c1da425b80da01c422041c98332072412d858d0c3a166256fc2cb08eb11d426f4add805e0ce41644adb815e0daa56cc029007117a630e85e895af02a40634ad588420c82569c029013a00ea568c3510b662b3e30e85cc887f06b425943b5809e0ce418243af876a13641d7443b887e020421d4acd86ce0da400c4acb8a4209ec31186250b412b2627583df0a092b1e2148524958b14842f18ac38c5e1882560c18b157f14842c486070c512af621085249577138427483cd0a092ae627084eb0a090d961b1836500312ade24c81c509792ad62058519085e0d7c2024ab3892e10541894ab1838a12640c54aaf82c605d2280c4e10a012ab61a5834f1041) (ReplayFast.packedGroup 6 0x19ea610c36700312c8e5918500958b2b142da4c1f827a02c40814b6d8bee1844283411796da045a530ca611422112c5324c1d878a0f6c3f94c1b803207a460cc36909bd175e1ad85b50bae0dc2555c85710ca203442582b1085e2aaa60bc21309bd2e7e5cf88fe962702fc28249a98a5a11724d2cae10a0d262e0a687fd96262ae231ec9a51316112c4d4456982b618f2089c56902250eee1e783d107761ff25e6c995136a112c4db4ba587be2f322a9c1350aa52e861948ba08a6f009429b40fb826e03ea584c3351749022e0458b088a6b025429a46078126181a5dec41f17790bde19282f6980b05046024c158282040a2a3c0b10a8d022604780889703104c5c04b5f81622d7a564c4e115912efe2948bbe982706bc0c0400188d2000255dc34d089d15062a08aba88af0fbc22b4c1187ca0dfa607c4bd099a141a5d5c4dd0439000e0f0823c8003000400149fd8686051c220494b92962eac4fe4c0d89f613e41664c0b8a5e131a17bc29506120bda604c24104e9301e2388bd4980b0cec2204c01860212425ebc14304e52d561e083c7079a20da4d8c46917ad26ae03588d396aa0172450c4290251056e0ad88d3005626c416c82dd13dd056e469802f11420b64600815a9143228406d89aa980710341ad837097ff1844206835b17fd300606d88a097ff16041b8494b8222042c4a54bfd89b213741104bfb81762f824e3c1c504920a02469c8a111a62fec05d89c697f7228407388d28a6f01140ab853697f313ec11048d3805200bc450802b1172036c46940f9803e03e253ec40117ea0ffa4d5c02f0052234646888d505aa234a450c9ab005e00a445088fb11f20b5447e48eb832e23aa4d8c02b005222dc4d6c2d5117522864d581ef0052228445248eb833a23aa4d5c9ab05c626b453e81ef136129f64d582e317f126ae4d6802f14fa07bc4d54bf9805e2fe24d6c2dd05b226b416e82d903de2a025dbc42f0d4528a626e84db076d245e514891711f528a616f82d711f1289e2748500922f0b9c5434891922e0c3444844d7881a2eda0adca2705ba28a20acc15b02b2135a2b1c1570ac526c601789b097f32a1c5fbc2d91501271e017802b138e03744c74bf586c223062128384912f221c44c8885021a225a443c8871112043c46048878222042c4434bf385aa23e25f8cbef11f500de0b189d28003002c0008036914300bc45082dd05c626aa450c02f0052227e45082d5113d2f86015802917c12fbe16e82e314f92fb61ac837097d713d411289e28d3f22c406f889a8c9b1a7c33681630c992fa603e807908812f7e0158bdf17d2039407689c297d32f7c01589e517cf038450f4bdf97be00ac0148be591fe038c4594be192ee2f8444e802b00522f8e06d88b297c300ac4bb8bdf805223324bbcbdf01c2039c4bb4bdf931603744e14a219176036c45248d981c2288245fc02b005222fc46c80db11511a1e34381510cf525fe07080e712fd2f76017802b0052278447d8bdb81c2286a4f1c02d0056077c10e4259805600a44f188fd01c228720b3c13104b1000e00181668a8f04f41cf80d281f3022c09b810f08062c242a380f897b30a4c16b82b297af068c0b345c58b5e17125eac341059503e6052810f01f12f4e02e8ac700c103ee20180fa97a30d9c26f4bcf813200ea5e6c1511626141a5e5c0ab04dd2f261b08bc789f6137a5e2c42308b92f0e0308124976b237c51e82d9147d2ece4ed8a3703ee296a4a1c41b017e2ed21f6c3ed176524fe5e18943061224fa5e1c30b061a27ba5e0c4dd03e12efe1f58bb2977b0fbc1bf4bbb83de0124025812096a301240258b508703107c1f18380960b13845824bb9809e013424a4bb786b60dca4b7c96f123e04344b84bb586b20f041b94bb389e6145a5d8c07500d207525d7c53f0ae1176e2ed85388bbf177c1b84bad8c36140a5d5c10f12ad2ea60d7816c974f06a40b64ba588d20ada5d1c047065e1702044c089012622225d0c44908652e7e54182e3151d2e761a082ce9737069c0c04b99802e2e241b280c6840300ac1004b97971602140258240972b0c2c184892e95872ae41248ac2972709240e28aca972312ec266c53f0c2d080601783ae83f707ec2668200971f100c17b4b8d835607425c5c04d036202125c4c4f909bd2e1e09e80b101b1188619c8620970b08e457241d9813601820e9c1d900de074a5c1c1ab04e92e061ac83bb06e52dfe295852496fb107c2924b7b883e16ea5bcc41f06fd2dde0d882728c430a6c16545278a4e14922efc5df0c412dd6294852496e713ec1db4b7186c20e0a1c0c36107012dae5b5837296df14c41454b6d8ad618825b5c5df0c3214022edc5db06e517ce0d882708be314bc29244cb8be217cc2c0861306e6132c2804b6982a2114a18ac34d092e0c525b0c41716c116d620685b496272c4c13e4b67838a063a5b2cac30a012d8e0f0823a96c3010c020824b029a04522ddc5310a4916d61ad8406800f00942dd85b7160e2c5c00381668a8715242da4037856a150c01b4259833209e412c445f884604a222cc45f0a4611625afc13d01a10166045801d062201625aec2f100752d6e0a3844288f311e426f4b59884e14925abc55902412d56214806096a70a7426f4553808a067c117855296a3109c0924b4f850e14925a6c35b08092d2e0ea852f0515)) (q (ReplayFast.packedGroup 6 0xc0d88b1b08fa2ea41278bcf0a0e184430d85810b521f6441184bf095a2b1c5e985251932047c5fc87e1183a07c4200820918f9208e64980490922208c0308c99098e148c2008123018207bc00c8be7053e305a411c4291802329409147d98cb2192c33d827b849209ea119cc930465165e0368c8a8af30cfc16545638f8209443d343c987720ebc1dd43bd89c22db2119c56308fa012440882f50c42208c2148ac7097e1314249817b030201ec00c80c104660ef463c87df0fb61fa41ad85070c22167c62a8406846703043ea8c7918aa2f3c02882330af21844283878110ae1d0c41f880d0792070463087d88467167c11987b70b6a1ee2119c59f0b2e1614121823309aa101c3ba8c7b0e71208e03080710609204665384908ff3077c5e3421f843e085a2b1c7d50ac51f765188a9f04f229ca2b1c5630bc710a4180831a8ac7005c23e8bcf02120184037806d00e2026c56f818102da09bc2208493092a12fc17a8621053e149408f856307ee269c0f584df09ca0fdc4088a590bc62aac3ee824909c2140c28d8b650c3618f424d85a90e5e208c3f887f91639158e31082f50ac62f4427284fb13ee1f863f08bfe93ef2414280874310ca1f0441587a702c631d41288a4a920b204430886170c32186c2c0857d0bea16a460e863d120a201c3af872918e21e32482c7f9193a1d9458e872e8ff3112c3ec8279152e241416c8a988fb323cc53482d914d918f63088581183a18642fa859f10221f64227840506b620641a487f88ac720440f581df140a158c3bc87e3109e2184411879f0a32138424d8ac28ac718f42b1844b14c21f845404563941e27dc50b8a07014a158a60ec84f107230746014a6194c209e46394aab88762aaa4d3c9a711fe039c50f45df8492126c2ef47ad848a09243d64cb3803232846594c9f89f2327c26f4cb3818207c2658c49b032132be38c871b04a21c82625c3df189531ee0e0818898f331e463d4cad843a32ae05a84de995313ec60c4ca7892a12bc0c04ca581820062650c1e3003129666508a58840b081426f4ca387420e5426f4ca18ef21dd4217877294b31de43af87730eca1dec1a48a58993f079c00c464b82b6192a480c1b702d9236648088d913cd32761a48452976f1ac45db86aa8fab32741ec87d48fbb1f743dd4bf993fa110421d814517f12aae555886098eb2034152883e8fc31f343e882a50fb51f66427881f18ea113a1e7c4dd04310ef61de87cb0fb20f3c3f043bd877a0f541e887c6993b203441f83cf10c12ffe3f487e50fb61f7c5ff8af48bc7178c3f14c9b8fe631f663e8bcc8fe70f4c3f94c4189fa137a554c42316e902b605680af09bd2a4621483208fbb1ebc3d88b3b0f6d178e3ee87cd0fa21f7c3ed842f0bc529ee3d282510f7d299605983b294b30ac45544a0594f62a2c5488a47140a29645328027064e025c2a9c1570aa52cee1a48b3a90b31cec0b18858987b13a4273884496770a941e78aa48fa7097c59d45bb884616ea3e2c3d710011f0e3e183d70f891f0e3e983cb0f852d0e61e8c408f8b0f043e249ef87c20f643fc476787b20f343b349eb93d60f5c1e087fe93d720c41e587f6916f27bc45b82dd13d50eb61d98b43075919660ad8658993301bc0368272992f31442804ae786b22b9a64ac42308c1324e2968c9188461492647c229051532362e185ce991701c42224c3f86b630fa644c52f15d20a3a643c72f18fe1d02642c5850b41320e1b3882099030d9c5c44c7f8a5e2b1a63ec15111ae03744e64c77844a31da63dc84f081a20e263cc413081620d2293c4290a4d31de06281f098eb0d2440049dd81ba2772639c44b14f111ae0b1846a98db0aec15047f387ba0f1c3f947fb87ae0f043fd452183821484565858b049e31b40c54c7183822aba637c24f18db05ec5b14c6b838e1d3a634c367057a0a82633c3df18bd31961a681c3097930de1248151186e1482631c1c309753186171817898bf0d340e18c0e98bb089457945e3854a0d241e785e31805316e1af842f09dd3166103823a96ef09045bb823c98af071425d4c5581e6048a40ec1510501204640e881098a703cc0904833854a300a409c2a507912046409841508162042409c813081e20ca60ec823054a201241bc49918891f5641c83db0ff1175e1ef88388787070c0c543bd877a1f5213dc1c104f50ef61ed87c287770ef41dd8c1d07850f2620685d6877b0f2462983bc879320b441b83c90fe9314e1df83d50ff50ef640183bd10852f9e4f28be711fd0f0e41883c30fed314627584e70f41313e11e823f009a3122626c04b009a08fa625c3cd07c21fea54ec44b14e128965128a9d08962a7a624c1e90031311e041807103a9177e28c85de909b0d7c20247038e06213420887068e07102c20b8702988b13845b2482189ee137a37ac8210dea10543834821883a105c41046c9883a1b22621cc43104610743844c43882a105c37b4c41906a103c40c4c3f86be1d9a57bc42915ed2ad655a8500987b103420c881e8bbf0d6c2ef481d881a1064209881c987713cc26f4c3989f2087261bc5a91639177e27185de986b052458e4c3389ce140a618c29f09bd30be0f2825d047930b60a68b2298570cf42634ab58c22167c55a4c2989ee11ea613c08104e52b862288ae10a0130960ad868a9847056c344467b82b6) (ReplayFast.packedGroup 6 0x1be44d9830d12691be6188830912651ba6193844d05b60d52373c6e70df20f5c37446e787960f0437347b78f261edc12887da8d9f092412586ce97c70d844104bd9869a114a1dfc359077e0dca5bec35b017e0dca4c2c52d16f9252e4a589849727109418f4a1789322e4a18bc053062d277e50b80e113bd2f5e03a807317ad2cf6026804b16792f5e317827097a716dc15a462f809a012c3174bcf8e0a105c4274bcd867a0c125e3c24d082e17da5e2c1b909252e9619e8ab286df007c1b74b8b89f20882235c4ed08d52db628d82431595299653283ac872f0e5c56e4a6b85c629aa31ec1410c7929860b18a6096cb0084011802711712d6622581549677108c0814a97884e2a5a2e2c29505f217141564a2b89d6140a4fcc427070926f61b08c10932b12ac24843cf89b20f3a000c3350001254e09880950aad252627681631455043e271841b0bed042e4a4810f0216254a4a4c949022227e24c2c937130a04344ca44cd899a12f233dcbe501da19ea462c53108c3107c23048ab9156231407089bc915703b407188aa8eb3126424b8758930702d406c423183b608c2458c14501ad226e4c188b111352ce6108820d0511251e0228043128d2c2e06d892a8b6316c42a541af835e05aa570c0a900720342325c0b10c95187619c829b05a1001e00382b50012002c30e4adf95be1f8c0a586e295bf05440a48708959f0b6c59c444f866e0cac2274ac3866e12a255dc0a901a92aae0db8170953f050c06b4377883602fc1bb4a9d818a2bca3bbc76d07a61dda3b4c3df07b21da254cc1df18ed2a5e1b2837e951f088c5794a738056313c058801886a7025c1a941198232040a2a2c0210a8929be1998bd8871b0c9c1c68bd8939f0cb414b82b2932f02c460a436f85260b5c1b782aa9307039c0708974917f00ac45f89cf132e03844c149cf81ba039c4e74a6d89f61a8a053c4151575028e05380a306e529860ed81fc94af104c1e88ae0899b133428148fb91be11a447d4a2b83b609440fe4a2589f2278a504c531178927de207853882b3056450449af838e2b2a4d3c1e303e111460a6841708a115e605d8c52863f0124027831e8763033c1d98579076125de04c80609163039c06d88b08ac7158c3f44969803203fc62744c583be2e22028c4c519261f54028420f841e137a257c4af0792131a44ec977119a2f8c44e49578562212a028cc9300a11ee628c851b0f7101462628050920b12ac24947e189ee3062190c04b009a09020c5ca5714c6060c4b44051831601442008321025207bc4fb47dd8882301431ec1470479049e07f80c1024d189620984528bbf01a403a81d08793069c0d6849283170f240c589af0846109c028847d10221f5417a8429084e102431287e1134e177a312c4230852109c28386110b021f8431e8c1d085a189412784010fb91896213842308521f8420485070c2216043128243174a30721e4c18b135e108c213852300a20f240f08a0f007a046c11e824102fe24141348a05013e30945c5490588022f5c3ea8be68c9704f406943c98a46062c2118a05084e0144482803d03de192c0908b63009603f40bf84410792027c04243c9880200ac01783c9023d24164d7822a8fbb1f74512890514c209e40e08a2f12ae28ac188872e94c32a745094a59838205e20c5c18b1179294e03f8b0a9497090c3a6418b935e0144569818b03560744034806b00da32640f282330c96283c06080d30846109c1dd840117cd19ee07089e48c97079421481ef0416048426f82390cf5062e2118427135e10a40dd8b6302f601340d381d100d6078400180f301fe046c00c81f1045608cc52583bb05ea0a7c23e84df09ca062a2efc781105620fc2ef885683171f840c586110a02192a0c5c5850b3e294c52c82490936062a52cc8190b6a207a529c76f0b6a1dd2525c4c1092126be2978c91135e14bc5ac408b803a022a4d7c52f135e1492507c1e103e128162568c2b092126be3ea842900a200f44d7840113ef00f44b48a8f15062e7c18887f0935f10040f78223024226ae5af811e917b2e6c2608492914f04fc137478f94a624640b98a6e823f22f44ca88a701c22602028c11f00a214bc292852f009210a44d5806100de01b4038809b19122b3c146411f80a214bc5e784b50be231fc6498427023e04742008c2f0006093c1308bd300e2110423e87d50fb21e3c64b89a798ea20aa3c7c6110c1e16042c98c1d179a204c4d3878f03f626bc59d8c8702c620924d7c80702c61ca23c7c78d16761e3a4d3c83b0e661e4c0b181fa920b1dbc3b28b3b0ebd22f640988bd01ce2732409c0db01ba235a3ecca2b121e039c4d746258f6e1ee43d786250f6119ee2498495095a0a7c182405180a2131621380c5070a0e1c1b08c9307fd12fe10e82190286034a028cc930faa0142119c9a70ff101461198c9308fa01243ec80f301fe047408c8525098a12fc249849102f608e417a8c0500a2308c00c8c010c97203441f882b1026215a028c4910c420bd40f081f1179e012402885070c2216142c0864b0032300414f84df0fc2307448284010ff2083c64d464b8cb2192c33d8823849231ea3ecc23319260784120800303622c6c23e8bcf00921f646118823097e12b45e985251932047c0f884010416137c4d382cf1555269e6548c208fb308cc64981e10482))) (q (q (ReplayFast.packedGroup 6 0x4d44968c77124a00940588921008601942aa85570bde171c0d2893b05f60ce44988469000224a425284b50ba6075a17dc0b11242010c032832318ee249401285570b8e12440d2c32306820d0c19e893112720bf4499413598ee249401280b11242010c0328135034a0bc417d832306820d0c19e8557126224e449985c705fb100c14b82fc85f7069405a80b3154a0bec05980b50256137c1d4844485f7069417880b11242010c032813518ee24940128017016602d417d85570b8e24e422489330806137c17e829712620eac6394449924200942478553124d0bee17d893906660e2e4988be518e50bee17d8c1d12610bee1d38c72834b0694178cc551269069649d80b1124204d463b8925004a010c032819d0346019c58b85ed0b6e06941c482f112622ffc49742f1871202c44908135074e0e7c49c8ba1126d069605889210086019409a8c77124a00940d185570b8e15542f781a512720bc423489310c3a24cc49a840305ee24ba178c06515850696495820f1161068e05980b1066e0cd41988939126224cc1d1861c833b04ac61184f709f2035a0c9c12b1042035a032c19d127601942398065032605b20cec065032605ac0d2892d094e0196492819d124e0684496838b0472005c009800f18920bc40328939164e0da460d83a901710196492819d124e068c49d848f12660684496838b04722484116893500ca028420180fb0aca171c5ca82fa872f03b449b438b924a0684496819d15ca249a178c925032e24a40d0892d032604ac178827504e2079c4918283195a084c585891e85e3068c49d833d12660d044988297068624e40ce8927034224b403280a1045a08e4490840301f615942e382fc85db2d2407d42dd8256034a15ac02108920ca462a85c10b9a182c1c582dc83f304cc0fc419f889604cc498832705e229bc49b4145925e24c41498327004e013c1698c5502560cec0cf893b12460514014809d0dd22cb459881ab124a249c496846902622f4c22f4145809e067c49d8923126224bc169888505e60ad42328144856b0a4c1938027056a03842de892b123e0e6c62988b10c9624941048921034624b40218952833f0cec498892f025606b437482f312461304095833b035a1ba4442819f01c2247c015839b0c1a22c400b80b5193d067e00d8293064e009c62a848f1652249c49680450262067c2a780e1123e2e9c3068925014214da107c1e7016a083a16ecc5512661be41928350828b11a45d38924825731f4095893505c624ba095c93502560ca449c8145123e248c644893502560c94499832912720b74498854d126e0bb41cb454d926a04ac1948939028a32ac48f438b860e0ed2095cc7d124604ac0218921027a3242095cc87124a306416e89310c4624ec238893518aa0e2c6438925025615340b98929125631ec26082eb0c3d315604a892287170b74498838b110a0bbc653438b88ca0b744988935190e2494012812b010231541c582cb0c420a44499892f008e2e5400d8b170b5e0ab262acc87124a30660d08c9d12590e2e63d82dd05d624c216ecc87124a31fc48f8143125a0684095813d1242010c49a8923012a00941c5888505ba0c9c58b85b7183211a449d893518fe247c4918095027a2484021812b190e24940128143125a06840a289390716221416e81f9096a020403f846509650e2e1c58ca696130b5459b438b926a0c9c63f891f027a2484021812b190e24940128923012a050c49681a1162e16dc0a28939010201fc16981f9096a0bc449b838b056e2c242328c5498ff248c0708c7f110932ae0718922994f01b401d4c9d8286326e4918c9181c2247a643cc871922247c63fc06d18fe248a648c91f1917248c644c0e11109321e03f8c7798ee24aa63fc0e300760bc449b4c7d80722212537c38b14de10cc2f685b88c47188c63dc93701da248a311c92300fe038448f892b0c46249463bc20d02d5188e0408c1f01c2247c046812b0042050c49681a5027a248402185550bde051449c8ac308ca11a4311893098eb12dc49a4c7386820b42629c2dd01220c9c01381a90c9624840218ba708ca11cc15a893b0b6e05ac108892d034a04d458b4295864a0a5417c4ba1974224d2611c0b3195507e619481f8983f0cac49a46e9805202740424599826206642e04101924208b4080445f808a067c58b412f984602540138325008e1664494857518a6174458b8131026604bc096892d1272247c49080b108be1ba4306893688bf12dc49d8c1f08be27f2630c14501a53156259893a98a716dc4e7838918a604bc096891f0c962482629c575004e011c19280950b8217342c68095064a24dc5ca8ace989f01bc03884b28aeb064c0cb819b124a15d449d4c2385aa24ba2e9c2831255129e103892a800324d40d18469066a025c25b8001110a163449b89230dd2129c2e94001812e068c0b982dd000130761938934932f025c49a48a1825e04b448f89211142265a60cc2b5052624ba253c5ef094d305e0a180d7073624dc16d8934982b2d7c608c921180b04b44914bff88d20a4c19a82b8954b11bc26f490f97fe243c16e8aa497ff0b5416c891a8f7b031c57947a18fca1ef412887a097f30e741c984de97cf1d5c3a382510e9925c650f88cd01ca270a3bbc0e501d603b44b847698ed21dda5f2c3ab09bd26ce214831a8df3) (ReplayFast.packedGroup 6 0x5c60da817089870f7c4d28af8897710545ec44b989da29821c8c35909d20f44209850114ae184430785810bc20efc06d8390895312dc51141a3892e068a253c4e30bb512962988c9488f32e44281447381960f044c0445b8846116a22fc3d51065113612684990a71112612589ae888b15041df4145828a2a9a1e1c499078510ce4ef88f68767288c4f480e1120506461268053083a2afc0c843ab89362f1a1d4c48700a10e8e24a8491036612ca1cbc7f30ff61fd41e5882c872b0ecc05483ac871706bc0b881b5047506ae0d581d500da2e0a1a0ca0713a6038446f433d835e2d8c12081b5027e09ca19cc26d14b50cde2888524866b007415585b100ad0cc61e28a26865b203440283c50ffd0bf60d68b2885f7130c29242f18a56323a176c47315550b7612682470e950b46486830b12150ae649f89ec856b2d4c164427584a21f3211bc32f171d084e0578c20840b02ac08141cb96a60b320dbc1a70e0106b62968524835306040d98c00834f0f142748ab4834b146c1238c4483470d3425c419f8a5a2af20c9c8e9089623920b6c16d0325067628380ef0ab618620c9c4e710a6064c0af8739090220041f080350a0e185c2be81768327139c42984e91082139423d82c50d5e13ac3cc86ab03be0064275879909d232a4420416d89ce214c0b684ab10a905f60ef823282db127c39c84eb0f32077c2748841179220d41ec85070c2e14fc0b684bb03861dd20b6c4990ee905a65aa816907b20f7c416416996aa210c5aa83d31061059e217884882af2404249415580fe05b20a2c90f05c6245208bc86910d6045a09ac67b12e104c624f8492825f0d944fc412d8a460c6a095c3290276170208cc09b00c22c642148b1b0be20752080c0ab023103ee09f8120819f02545a3400b89660cf424a40018002247c0058c8a8167112c21940019246002c442892b072e000409580648163127c248400b8162002c48f40b1926a03ec4918001025602c40998131025a24e44968921074e0ea4498812f12660cec450830504de08dc5e840b181f602c449480cf016624e41d3814515a5033e4918933025e033c49840b3816224a405980b1125224bc04e8923033e00ea07dc00105b9033e0588929016702742ff40b1816224c4177803c816324bc19385751246315400082d5052602cc3068939089602c2059c29305aa248c193857518aa24dc22680b19256009c49180010256034c0688577071207cc49682b304f216e42db856f0b362c5c0aa81670086042408040a1864e0b54316406581a603441ca83a10409001e0998ba28003000448f8007110a002e49180e30b1a24da003cc9b0003005c05980b5000224ec0ce838b000e000449d81b7124a06b44948065004a265c06780b11242010c0058c1d0a9d002e0038001127606e405881b3124224b4493822f036e002a000c0cf000e02c44908043016a02cc0328001125206a4050813501f611d449840fb924a009419a80fa826b001c00089290352249401280cf0162248402180650142068c07dc2f10a9d02860588921000e000449481ab125a069c493822f0352002e492815700ca14ec0be40018002249449580b3016a08340c9816e8003001c037800b02e6000444285ff1261002e4cb8007014224e419b800b110a0004498806f0bfd002e0678025016224840218065162e16dc2aa8b07025603ec4988469136205a400581f305720e2406b40fb819e02c4490804300ca001c04180b50166005c07d82d30c2903ee2a2801b125d028660f8025132e033c00380b11242010c05a80b300ca005c2aa8591160e0284496892318ea181a050c0830362249c0ab89b1014224c2067c0b1182102861d3847505a1001e49181cb1276307c0588921025a001c0e5893b0026003c09581a5010a021c63b8925004a010c03280a0800f033c4988007126606940588921008602cc032801708ca1874165839f07460b4c1778937127224bc49a82b51109033e0e5893b0026003c09581a5010a021c63b8925004a02c4490804300ca11a419a8923025a02862aa85ef0951019e2f68434800f072c49d83310026003c09581a5010a021c09a892d18ee249401280b11242010c05980650142001c4988067019e0e8c13a8939045a04dc58780fa80cf001c49881cb12760cc417e8013001e04ac0d28085010e04d44968c77124a02c449080650142005c168846500ce111449c4007839624ec63b892508d2001a0e5c0b50166137c0d282fb096612d409580b1016602d409a892d05da24cc17e8013001e0214043892100ca0284109827504e608b413b8ae91252072c2c7855f01f624e41d48b2685f704ac05880b3016a04d449682ed1266119423c800712610bb624782fb09bd001e17e8013001e04ac0d28085010e04d44968c77124a02c4490806501420cb40338939180a010c0b4800703e6305a033c025008604dc0b4806703e62c4417642fd8026003c09581a5010a04d44968c77124a02d4059801705fa24c430a82ef110a05cc19c42fd8026003c09581a5010a04d44968c77124a0bf449d8001067324a449582090506326217ecc77124a069405a80b3154a0bf449384b30982123c4948935126605cc442812f12450bf605880b3026a24b40bd812b1812082449542fb842630220d2c2f1026a24b40d2892b041230520d2c32300e2)) (q (ReplayFast.packedGroup 6 0xb4014827d050a05cc45f8299089625fa14cc091169e2622142c9a1130e112c4ce427d913222a422588a484af00bc0158a2883ff10b403381a10d62191c26186bc83270244016802b04460b5c3fc4067834209f417e83fb07120ee435882d3005e00b4015802904ae1af433a8699157213ac20986110c2e183c30c85810baa164c2fa8285093e113c61486b502c607fc2368193137e283422988c701920a6406e85b90a0a019a0c9c02d00520dc4070819286e300b401589d908962752142cab90c1e164c30b85d50afa184420984eb050a058c24086b4850b1604017802b03fe11ac35a84f7076e0d5c142837283ff00b401484d109a60dcc0ff80db01ba231a142c02d005605dc06e80e7137d095e0d08be883b70a14292416183b6058412b81fc853315341ba829906e10bf60158029026a068435882b907be0f4c34b427d834202440158029151e088c4f184fb05fa04d20d0c48701220684111807b00d6075413e41a1834219d213ec0910a620a3a0d0c1a1085a09f41dc83e907de1af42758ab90c1e17843518ae70d3109f613e83bf0cda1af21dfc8c5012109f613e82b9805600a421941a184fa024429882b904020efc0d086a0877f080401580290d460f3421942b987720fa41f783c1157218442c082b90d2a024450486410aa61a7215cc3b9157218442c083ef07d2024429880cb1412117403e806b005600442108305077e017c15c43c187d21a8406583ef0d2e0244298807900d600ac0078a0908ba19140638b3b084202fc02f896e84fb01ec035802d005600a45ef83e908aa09f41e086a088ab024429884550a4909f61dc8ab907de0fa4169807b00d600b4015802904fa0f0606589d3116605cc0ea89da84fb18642ad86110b0200ac34a8bfb078209f45ee43c18192279c09980ee84fb111c015802911b20ccc13e41d787822fb20d0c09108b61914015800f08ae1a5c06380bf08e5024604881a10a2a1af4329867f0122068428a81d70d0e093c1dc85070c3616a413d84810cb10efe3478691077e18fa13fc43d176e22fa0ebc1d70122194c0d085150772056c33f84870d12141c30d85a90cb22c740a4855f192615a20ebc6b50ca602440d0851500f601ac0eb83b90cfe00ac01486b9038e07bc44d848b04fe16842d185a50b0a184c29f8af50cc6132e2fc8555026305ec098448b8cfe194c04881a10a2a1ae40e3802b00f601ac0eb802903de226c11581df00fa00b412782210966124c0bd848b0cc6271c64285f88917194c0d084e50cfe071c1dc8b230492199a0d0c091005600a40d0843383de047a218c9dd134503ae07580e512e90686048802b005207bc2c781a086eb0c9c15942fd818a0fea13ec4d7086217ac2db8b3705660d741ba427380c204820d0c02b00521ddc06fc8ad01be2262066c0c50c51028e28c89f6812309f434c80290056024446c86ed001e09f45f080c7017604d45ee802d0682122c03d8079014610cc13982d7144a1fe435a83fb08d2108c17e83b2814700b4015824f042e19d427580cc81231bb4007827d17c2031c05d802b005204d4245842d01220fec21189a9014619ec066c5050d55028e3768be101762f74015802d00520d0403e821713c628942728ab30a0a0ecc23486a6812310b4048802f005a00ac16b8b72812300a433f8c25005604d41f486b102a2233420983b90dda2f8405d84cb08a602444e1813907122f74199802d068201ec03c8273086606840fb86310a0e0334308858101451bb624586bc8cdb0f6434c427d984a122c33f807d00f200ac014813517c22f741f283ef018a1ac40a889c304fa1a841c7844311b109f601586b102a2270c014813507722f74016834100fa1bb4336821713c6093c272850116b6186c46c85a9071e09f412586408cdb19ec28086190bea19b431a838f15f11bb606581f70c82092c3fe46c9818a2f044fc448b97d6309403d848b00d6075c33f8079005a00ac13986b90cea194c0e38bb28bb3176426b4457883e115a343c02d005608ac0ef8b8a8cf713a4275866c8c5b091412386d48c53109c1c343bf883602fc1df462785622972003c44b000d188e3bf861f83821f9a2cbc59708b1183627f81688c0f0fbc20f83868393025c25b81c8895312a450844c5853e131215cc93f0572250418889f286570cac25b8354896312c41d14415882a1b222a1c51b0f8101662a6854300b117fe0218626800f0c9404a80070c5117be21787fe8bdb20fc1e988608bb709b46248b768ba701fc03681431696294a2e3c14301a116f645381208b6301140ca8b168b370e2462583c710050ad615a847a8b2b09445758948846309442ca8230897b0d3425e4591864a17122c7c77701d215d60718894896312c4248456f86c22de22b2c8670e86071c3f4423184a208c22afc15b0d0d155e36f81510dd9155624c8c568aa710345be435386560d4a14ac3090529116e298845a8a9b0c9c584454587ca2dc209ec041128d041e09e81068a8300545cc453b86761f720f3c1e7195914de24d8c5e89db1264633432f81be204a18ac9ef13d50bde2108b2e85bf105418a42db95ba0e4c30a4141865e0c2422582f7191a182a08dc1410156046c08142d789b22eaa0a2c145121e0b7c16d82d7121905160a284ed05ca0b8448944ed95420b9c4844145828a2a8a0dacbf1150d) (q (ReplayFast.packedGroup 6 0x124a0eac3ed0452075403e831507fa10ca1e2cadd08e2124203ec07d07890fb634481d5141e0fb41d88509026919ee2f78a92836706cc0c043c79682124a0eac1d50d1e0ff424683150cf61a740f781eb078e060403f8698878f2ee424a8493154a0a7c00c80b5078d1a5634a828c8d3b1a24347c2290a560a3a0eacb9b0d1e0ff42468315092619ec1e481d508de01b41d8869981ae047a347c2290a561a3c11381aa8d1f08a41f6852b0a121a3c0d544318d3205cc2184699933e03744eb469794d629c234ac07d023d1a4e1fe813480b3238444588e911ca238c45788db03060162348c1630fd919ee111867a8d1f08a40ef821d043611fc302468b802e031a344c3fd026a0fb62c781df0ccd09960ef84f9043209940ef84f907d917be40085ef100919ae17182d913e106d60da866b17ee23f2343c3dd0796210a0b3c16710bd19fe1df81f08cf72a3c33ac7bd09f202b2331c663150519ce29881aa8cdf21840a5870e8cdb0d24413416782ce2152335cbef17e5199e56b81f08cc723fc16c8a888cb300f409a437b86f6137a329c1e103570a3c0d5828a8c9b1bf4208883485331b4c20e876084fb09f414c80188c8f107c4de45d787b2175a322c03514b1190e16284010759190626d863f880213b231ac09315610a6607f8233053118c60b98a5a8c5302fc20d805f021d185612182490e9117ae3a882450f55176e26d84ed057a081a139c0d7170e2aec03682728657025c19540b3865202ca193c095064d166604a85da825f2d44097409381261662067c133019d02ce09980b2864f0c9c56745db82662d622dccc4d14e5168e5dc81688b1f2aec4d380d48917122c371824d0ead0aae26c82aa88f713dc10382c508f5102e5e7840b08221c222b7c37f070e15a61b183be8abf091438b4247848e1b0c12687108aab0f34407454d86c60062097c0c5025d15060018b630a0b03f40bf808489df0f6441d43b78f360f443c841478ba60a2c0a383b689db137453244d38f3e0f443c944cf840e07c2264c7ad14961d5a254c14702860eba253c4a70dfa106437b44a78836107440c4415882a1cac20b86c68917092c12486d688af014c22b4473882e1bca236c3db1315116e115825888af02fc0004247848e0914360402581523182003c025000d0ec605680c686d30da41d8445580fe01b40ea444f877e0e120abcba902ad10f657b8ad8876313ec1d84413877e2a3a202c361076d0fb61e0821c841b08342e9428582d20a121e3cadb023d099e133826901090f1632580028783077c1048b2501a5040e0f281030479044e12581490225064624d8190877f030c00c4391815208721b8c24b021d0b5e05580c6825b0c0409642d185ae0b44375436587c615ba1afc533158d09d61af878506be09d43d4435f8f5e09443c640918122124208bc053022d0d665a9861486631e2c3f681630e450bf620b8b0485af104420e87ea85a3103c37242b985720b44185830912c50b4653f831112c900a6014889106120c4444742b992ce2a341868a80856b0314507422180560882155c4dd056908ce09f8122801f003c1194299801e176a109c00f042504be007812e850b003c64f427f801e2a5a13ec00f12d109660078cb282fb003c0be4257801e1f4a103c00f19410806007854083ff003c5cb41a1801e2ba20c9c00f1599021600780848033003c00c4169801e0d920adc1c70217092c0a482808207192c10d40f98456283a077c6cf0dbe09343a7409195ba11ea03ec209153d01ee28c880080f3081c0d74059871e016201bc00f194900b605480d28057308c069402985a22232007c091001e08a40ad868b001e2fac01b8091001e14ac1f68483005a00ac014864d068100de6128037001e2fac33a40378196003c24186b50ca600b4015803680d70a4c1554067883e0ff202fc4c9099e2daa017c359094d003e00786528023148c147400f984a05a403d81a10d6200bc19886190bea156c1e2838900ce064c00783fb0cde00ac06582b913c9003e20486b100fa01e4035802b0022003c212842700be0c1408186430cde052c57c80cb01de24f44e489b908a603e40854193866218642fa860f0bc20f14217835f15f213bc1c88635084e19aa0b4c07b071200bc03381a10d6201f403c802b0ce60f1c06586a9087a10bc4fa83fb06fa22fa03dc6bd005e019c0d086b10d4619d42758ac90c2218642c0859f0bea01ec216820107ca1a6435583df0aa6191c2148693090e199c27686b880f70f7c2048ae315f2191c21484270d261a64355835b18060c24202402f8122088c4f18a6d0d7a02441118a25151e019c0d086b1078a02ec35a8af50c2216045c0869906fa00ba033c0910be206840b48067137a1ac403e807b00f201ac015802903aa120422184b304b2236435c844b095100be017802905e505a603389bd034207bc03c807d04fd019e0d0819307f606840c9816900ce00ac014800f018e047a0c9c06703421ac400781ff018e064c12b81f104fa0a1414c82d7005600a406d88ba85af00a446a4299801e031c14c82d70c6a02fc33542d7805a00a4463802b115a02440fb81db119d0a6622588be850b09f4073827d050a019c0ff802b0122003c063825703e209f40b980dd169e2702142c02d005603744df427d80ce07fc015800f018e095c0f881a10d62) (ReplayFast.packedGroup 6 0x5c0cb81d9027d065e0a38bb90156064c279818383da137a0a3cbb90022001c12c80ab03261b24246801709ee190a09fc5bd05e100460c180110a6202ac09f84fb028d060e0088531000e0a3c00881830bca02ac0038bb9032e067c0dd81a1035607c408280c7002e02240da83ed0f1a0d040b188068357001c0558011032e06840f6889c8343199c2e981e301a1060e0c18007141e19cc00841978a6204fa0c1c1ed1772004400380ab020a2efc246413f87c61182008c0070156004429584f315f604fc0a3c3b1151d04fe0088485000e004429580ab1772064c279865309bd027e5dc8104802302ac09f8007013e14bc008828e827b18b416e86dc813f12345dc809f000e02ac162813d099d004604f8011000e2ee40a381f11632078c18e829b0031051e008809f177204f43108b19063904f605584f70355027e00381470a5e0a3c04f80070156065c003809f028e2ee40f680ab0a5e100409e828b0952068419d8182835707b40c984de832f19040f8414797721234055809f000e065c0a381f0832f02ac27b863e828f13dc10984010729027e008809f084a17c4246409f8156065c5fa4011815604fc0088007013e02ac279852b15f6051c1d88a0e828f14ac0d54011813e12340a38007015613dc00881f109ba078c0e740118022027c05581ed176204120a3c09f091a001c00885e5013e07540f880ab06c22ec41c28523028e0a2a0eac0ab032f07b45f14011813e1234003819703e2078c26d84dd0022073e0558401075a0b140e6cbb90031065e04f848d015613dc00883b0828f081c0f185c704c900460a3800701560d840088384828f07b4055809f17c6123204fc0ab013e04fe54784fb0762077c5e4413d8802199c1d7409f827a027c0558bb90a5e001c0a3808105162e0c50789bb027e0b0c331413f827e060c1a283af06fa0bea0c1c343092104fe19d813f075d051e04f800701560d840e78bb9039a14bc0428183141e07c45cd84db028e065c0038a0f173612520cbc9050c41060e04f8007039a073c5dc80850ba604d41be85f0827f0df4292409f8a5e001c147405980b207540b988fd05c223e202cc059013e0b941738a68813f23cc17088f080b31a5c47a4007815608a45dc800700a207ac082848c800f001c1438bb90452088c05581eb03de2c640828059167e230c18e84010faa18840a2811f16be252c3794059800e08a40558bb903d604145a78223163207bc0dd805907722fe404f83811946097c39486f3027e325c3f787f708ae1d7209fc6110c2e16142be8175030607fc12680531961027e5fc83b9037610041b084df09ca0e8412f8729013e05d409f86ef02c61b620c1c75b02c61d1209fc07b077210243f8875f09360934622880c813f15fc30d850110190166003822901562ee40f58105091a016422c8439086e068202cc1ef01562dc4003842b169d001e02c822901562ee40f58105091a14bc292822302de07bc5fa88c30faa29f41468c0b037227f409f800700ba0c743108c2b168a0eba003c9fd060e027c18c87d9000e006c0c187290b221e3a0c1c9b501ce28ba003c8f511ce246448e88d71236065c003413f828a301c00b818280b302ac5dc81eb00c6041411180590a620a340f78229027d07fe348878a827f12345808531140a027c2578257010a2d14408813f0c42097c39485ef112e1bca0c1c577023d016602c81eb177208a40558105091a04f621585f0820b1f846418018811318845ea849080b302ac1b081eb09be018c1118be302de0db40f78229091a14bc5028b7117f20e641d081ff10220c1400b8291020a2d94246852f096a0a34572813d04be1ca42f7875f00b223ac04488c91196060c44440899136288404481f9122222a44498311110e0cd212fc66b04be03741e3840484bf234406d889f114907fe246852f051a097c130809f03fd17be2f780dd01ce26fc0b989c08bdf17bc4c48173130d17be44d80e102e625ca202c98d05b2263a1e3c0e701c225e416c897a84cb136c23d82c513fa1012106c3e107ba1cea055c03d01560994106842316fd08360558265041a0fe42138b7e84cb0834055812f07f9083610682290a562bc433d420d81560f1c2f78a8f0446030424682650cfe034c1068b388cff088c09a45ef8cf602ac06684a5077617bc29181ef1356048a2f7c0ab158e19fc05580cd094a0eec0f78273087617bc48e89f501ba26da33fc3c7091a0f140a244ab90121fbc1a68802878f02ac113c48500a102ae11381ef177208a40558b7b02d20ffc1c14227807a089a176cc2f04ba085e3258216812312ac0484227844e02ac176898507fe0cb423e83c70b1f2b741bdcb9d09210bb624282278156089c2c7837b16f60ffc09a41af835e0bb4249437b844e163c09a80ab044e2dfc2c7837d1139089e055822703be12342d18b88844f077c547822709ea0dea335c8b70cd626b445c467b8b1e04d21e3c43b028a19ea196c3c70659198e103867e878f312c343405980b2237218ac9170cc507560ea88e505ca293a0eac2e705c22382055c03d03aa14bc055822903de0ff418a869503aa02ac114831507fa07bc2608493173601f408f40ab8a5e0a3c26080ab141e02b65cd84928157073c063848508fa0f1c05580ad173630bc27e43ed80f61b1439287130e46138c0c8400b8016))))) (q (q (q (ReplayFast.packedGroup 6 0x8c521832905c200b446f809d146e06640ca8a3b146a01a42e885cf0b6e170c2478a41052e0c2c4e78237071e27fc4e98239020d01a61708a43010e0d44185848f148100b6521832905c2021c01685d10a4d00b601882e1148601b403485b70682039c4cd80a9005a0e241ba82910031008e5248023146e027446f8a07004e0b84521806d012a026c29a85cd0bd202cc1a080e70712146a04dca4306520b8404384a3014228f204ac8df140e04cc0208a4306520b84043806d162e16dc076825d1489008e020802714860b840cd84b7012a281a004c005147e291c0048a410132237c5218a3d01ca173c2e182948013281c099809b146e009c521832905c2021c004832b1492123c51a85b1056616dc01142b3852628f2011c2e11486026c51b832b14920ca40438355096a026446f857308ca313a004ca070132009c521832905c2021c2e885cd0b6e008c06785ff00120d044ff82b30712192a011c09b0735001652380050046290417c88df013a0e6e51b819b032a29242478a3485f3281c17c80e713350be6503803100da0e6a011ca430652008c2e785c305f10e6e0768341148a0e7c01642f994860a5451e402385c2290c0438351061228f2002ca43148e0ca4002895b0132026c51b802311be00845038a430652021c2e685ff01da0d044ff85471489008e1708a43010e0d5419584b5149211c462740059486291c19482e1010e010400289d3004604e428e4005940e01045218a4706520e6c1c485550b56033c002855714820c2c17c45578042237c1778adc8aab0b8452180870a5f1734293c351062228f21cdca4702660104521832905c2021c1cd851d8b82173428e835087370b8401088df05de1a0c342839f08b10b86521839b148a0b8451e451d860e0c2c1da8a40873728f452182e30b1a237a102c20513fd00961a080e7073600944cd425d91be281c1a080e7133600b41c4839f04ba28fa28dc02d1335144629383a889ef120c00343218932285c6378ac085db21fc5b642b78296105c229425d966e0adc54284691479064e0f28321032612fc176419389f20794190825d0446137c0c9810285db088c0be82ec89db126463142b595da2a6402482b489bb089402444db8af6161a230c50309ce201a219c5d70bd90e5e003822a84b7096c1d7432f891200f2192c39f01a90c76428879702c61cda113c487044d09ae24a8461030109462438481074601c415f805d0639047e0bd83c281430c4456880a081d311c45ce40e5864a0c2430540df823e1ddc06f832f01d222b206fc7770aea226203ac075038e070c3a940758ed607043eb4049800e08ac23f80df1776037c039862f000e01d4135801301aa00f4024804b045607bc28a811f01ca1ddc44b86370c72094431d427398620c1206fc0070456145406f812f000e08ac5548511007a0e5c56382730865037e003822b0a2a001c115848503de136c0f5803d000e08ac28584df09ba068403f898301bd137617380de89b705a41c140df823e1f0c3bb86e70292037a06ec99311aa03744e544cf8aae052c0a487c6866728fc1998a4683231bc43ae81c10321055627a81df02aa2bca262c14d0c4912fe5d48605047512c624c8baf18c512a627c84a8895f146c3a6415582aa18141c8c391097d055610d821902aa00b2255c30318d907fe0ff885d0cda2022254cc39015212fa18dcb15063511ee262899486330c64248447986020062219c43302690afe17f89b2840f0afc103441b82d2137a1e0c5190e710a6614c841908361b421b4c01706d107e60a183c080bf147402f4095812a07e21e0c3c1153d118604184b0888718f4221443988721d9222bc08315fd10e624d84970efd02c630b853f0c221724058443782c620ea215c51b0e35101639780a30e7102c62fe81a305ea02c21f6c3e909490f8e5d48c58878f1b2c39680530e2906360e1818c873312641cc42438486205424d876a8487126424b87608463090c11842fb877a0bec58243c582f60bd424a43b789020f121d6c77100a6206a1d0c05312b10e660e18478872b0d143b184970ef90e164ab880c87031db440b80530df50d9e4bf8a20868b126c24c8826868711ec04f433b9136262446580dd1381085e10b823c866b01fc10f431986860e8a16ec64d08360b7217dc4e709d60eda096c62f025a0efa178c15102921c1a10ec51910ad045e37a811683c7078c3aa81e304390b9e5af8b77028608f2172c8770bed046e31e811b16ed039607280ed01c622d2072c8cf01ca2712160c4db058213b216ec40d0e090b1631088108577020c613428f86ce30ea0d4c4d90541051e0d48146850f18542f54265907a12643b7421d84961b52103c29b05760e8a0ffcaad0955078e12682490dc1076628d87be83ab05a45de41ab83c2081c0d481aa825b04b459f41cf96be18ac11e41ab828e081a0d0c1810015065e1ec855483172ee400741478602125208bc7810e1e19bc415824d022d04fe07e8261000502ae4308857085e212a008cc510a05001e01e80110b7600441138011027e02ac0038a9d02fa2ec43478bb109f6077c3ea8401091a1fe40a3814508ee0e9410e4147809201340c5865a827f00442dd8011044e2ee4008800704b202ac0c9813f03c2320c26f84f3091904fe00381470a560a3c00881470a562b1c0038bb904b2) (ReplayFast.packedGroup 6 0x11c2da86ac818f092412d8188809f00e402785030072013c27484e70d6e035428383b90d0200e427f80070446077c3528be3018e129421940d5807203365158676809f1a04027808b0d75013e33486110b0a126432a8041008a063201cc2370d0219a432a80390496010c020804503820334027818f0a3e04542b585a7163903360a48038809f16242d28b1c8073192435f823715520974020804503c200e427a8c5d044a0354134804f048204044af404f89ea089406a8043008e08e413a8a02807309740f0804f03e2142c01c40c18332033201cc25d009e00e406081e103e20b9c07080db023a0cda06dc0470082250406d895481c3078407f803f04c1030612e804f007203fc0f082e7007e098402080010ab2011c4be899101c2228a027c25d007203f40f082e7067a1a040808041008a1acc0a8894f129a24f411c895103ee19da01cc25d03c20b9c19e8681007e010c023804100062ddc64c80fb018200dc01c8233046227ec4a2804f00c108c627886b700860544455850d046108ce02180471862160a07dc23311a603ea13ac4f5007e317406081df04c330c400c425d8082011426486810cd209742d0858501d2089c35d425d8d6619540e0881c84b7070432a423782661afa118c67100d2193a10dc21b10ca317427a8225167a077c0be84bf0721086e10d8231046e186c2d486110b0a077c39f877b04f6093c11d817b0ef6089c2fc8862846f140c2838c3d07722bbc2774231967a08c4281817d187908c630d85a904361cfc3858c350ef5086e0c987e4842f0ea41af421583c20cf2108c04f136508161ec83cd0e61080e13182888027004c00b866281bb0d9c06e4201857a0bcc56c8ae104b5013e027847881cf124c5e68494818f039c3f080c703e107e612b823c811b115404640eb81d61a7c47a40eb81d610c20e8c87b1595066e394880b038631aa0ccc3e707e613720cac53d155d03d607a82308323235c50981731415054e20f856e8283163c147808882671224003412d86c612aa077c41d01dd03a612480e8823710345a6405987720162088c3d90c5104360ef85da820f125c6324103892e12f2077c49b062d03b610183e281d312645b340e783be0b02072c62f0a8103560ef8219043603542dc40cf90b21e72059c5030c22185c2c2853f099502be2128169089d020e04183048153188c3a0406780ce078431781f1072e003c2468b8902d20ff403e803d01bd019e0f7803d03c2001c05980cf05ce019c06380af091a0784410869280cf02cc01e81e10c5e198c2b4848d1906137c096806309ca02a400383b7036a01ec405806701de0b443ac8b04819f02cc0f0862f019e199c0728662819f039c05981e10c5e12fc10083bf0ce902ce31780c504b202cc07280ce81cf078461c848c81cb078406a80e319021232071c1e103f2085a06ac1e1097e084410a8c810205033e01e81e10c5e003c34940b38c5e0964062803d000e078417381e1091a320c34940a9800e074a050c16f00d1027628a88ec81370eb437f4095908e316c3d14093883e26a201dc52d157a00ea033c0670e4d00ee243803d090e00ec3948093090a11f4243803b1926001c077806300ce1d7c37984610c26138403d87f1083a126c29c406780f61fbc3ae86f10f96014c0e0886f032100ee24284870076025403381ac812b024c243852d08fa00ec50282cf0289024e296803b090e001c24283c90a4a074420f83fd0b2d0236130828c8077121c01d847d02ae2ee40be8485000e0b1445e809504da00f41158005062a023413a8092812b09b401e8b03000a023404981b504e9024e31888f6811b09b465788f714ea29dc16c8728807700ec045c487000d00ee0f08bb9020a12fc0be8c9300c6121c046808b000600ec120408b890e02345dc817d0a5a149420f8c930116116201dc48719320aec5c6803b08b2121c2968027098e2c0c24781b5000a0ae4198408d977207840be80070a5a1494242811b01f1022e16b8b03141d021e17887e880d7054c3128097050101a60b1800480af10845ba402d920605cc533402591f6240a00ec16f0009006e0e2824904ee074c43d832080131ccc21b8792800b281c002800915b2237a004c03101ce03b41a0899b148a02a40048a47003a006c1cf83250c9612a44ff861d147a290420181411485006e00e803101da291400480e713360d0451f8333004a00b402b866706da28f45da8143147627fc2e982930036010c0108a37012616b41574057828601fc1998a47026602a40468021018a015c65180d507f613d410c4057821228ec4ff8043088e108c5b78125163628dc13c8634805b00c40768a45003a039c4cd83410152328c069402580620d043258b5f009605f200ec0e703da266a002ca07000a237c01280ed14890016036809912b6281c002810902220434102899a800b02644ad8a43147a0c4400e8a3f004a2914503809d146e0014170808b0a9616741a98a4901c60bbc07483a713a500760128a45147a281c04c895b05c2290c0438311003a0c9c2e885cf0b6e16bc2a4838d00d60dbc02b89d306da266c0848ad6804b16340028009940e009446f400580120012013c2eb073a0e4c1ac402385d60a6c16d40099486291c2258a06800b291c0028a3f0012256c5038041004e290c19482e1010e008c067852e8047)) (q (ReplayFast.packedGroup 6 0x158c13688f68037006c23f80448037201c06a8045090a202c032875f038a12641248277003a119403d872903a600540f0801b0f1a05bc0a084dd02c621e406384f305ce12c450b84df13a2119c1ab81f481ab0114242880b00ca1d7c0e282490f5e1ca42ca80150f19007623280150e521e340b180150812011400e84dd0a4a2dd42898c79100a2bbc2394045808a001c3e682490ebd034e2768131078501164068007002a1ca4069874f0f0a13ac022880b073228ac24f86110926161408f4045802a001c06987850e5211f40d787c902c60112069c80d0e520054069880b0076014423e80b50ebd034e00a875f0f1a13ac05940cd8236213441740c38a3210442fb40b7824a2f2c09440b598a2070405b8c33016a186c36d80c30f3d02de403885b0e160f6c61640b598e22c7c619401180f20042054c3630541024621c849b015101f603c861109c217dc28c80aa80f301f428184e709d201e4422407d81220d9403e40a9893220a203ec0790a0e140c273807c812301e428184e709de141a03ec3df10b501e62408014807300e4095407780722c32039c0390aa1003601c800c809b00e42a7404b81522cac3ab81c70e2d0056039804b044a0134033862f03be005427c890508f6024426f8079000602dc00c4015809a012c03e80150ffe089403381df000e03b403b858f043601442cd83ff099e282c51689cd08d20e3c5198a31095a110a026c015009608943948007009a00f403987ff016a123403b8051117a166c1ff84cf032102d6039804b03de00f40268015044a1ca40ef800709f2137c04885a303a6066c13583fd01d630c4107836a80e7077c0c5404d8b66304c249404b81a600540af80730e52001c025880d08c2185c2be8175019a1d7a025c0d3002a012c3ff815f00e61ca4003847d033605d4406857f09d22eb2025c01502fa1ca4003804b009a18bc5eb86790cfa196c2ef81c10169034e00381df01a613ec10c8bd702f9034e0ef807301a601dc61c80e303be01cc0698077187213e410c8143000e115c13881b905562e22069caf301a601cc0ef84a900a21232069c0150ffe01cc003859b07fe133c50f40cd83821f3205aca0114aa08bc52d4073802a1a340be847f02a9019600387cc802b03340f7803d01aa0334112801503be034c5c4825f194602d403283fd00e60d8c14240d3819a034c112807681a7034c06ac015007a0512069c0cd044a077c1ff8bc90801033600a8093807a06d203bc03b0919005603b829d053600540ef800f17120dea03bc0d303be01dc03880d480ef034c0668077000e2f5c11281df01ae099c19f806717f20ff404983fe81af034c003807708ae077c06ac0270591034e066807701a600f410480de81a707bc066408183de037a03bcc0d03be01dc16482cd010211dc110407781aa034c03b82c706d20062069c0d3059503560ef8bf881a7077c23a8477074a2e2a066c0cd059a0b2c03b817c819b30340ef847508ee079c1e78c3902860e9406940cb86020942063c163038e28e2061c14d166503060b180ce8157030442b80ab09122002060c0ab1002030427380c6818302ac40080d50eea030442787390156200435785030932070c1cc8617099a127c2be834d02ea207c240885302c611a43cc81df0166124c2488c0103161f7c17a82ff082618340c982231736008a060c0c10fbe00ec42a816d01661dd2060c0c101861e62060c0ab10021abc0ea8835151e02ec461817d1686111442040ab8e7202ac42b80c10a0e185c2be82d3000e1f7c322877481570b4c00384850155027604e88f481830b4c3e283dd079620d44278365108102ae3ba87df03a62154055884f09321ce40e0815114220304205887510ee30da060c2490e720704055884f103a169c2fa85a102a21264060883518f2138c1e985f70976220440f8513158d02ae39c81c101561ce40e082250f3211fc429816302de2aa402b870500c60e8440f40ab8a521ce45df80ab10a613c42418517100200d401e809c8157210423280ab03be13d424481cb0c4e2002055c8410e721e6406580690156276a061c73903e6033442b84f70186058c42940cd800e1ce43ba80cd019e03562438854819f070c5908a2a819b001c39c8163018f120442940c3845213dc00e40ab81ae01fc0b54095969e074a011ca6314ba008c52f404f90fa0742023c2f30919010e5dc8047018615340214047890e1514240812f02d2181c055843b008e07ac02782231881013e043856503a62852023c12f141e04f43038545087602ac4418703043a05a457988c1072a018c24085710bf625ac00e831d0a7e17841e38781019e0254083882a80872ef409780bb090e010c0558afd00c60e5408b404381862ef402183e5021a2f2410080188087121c00c8481177a10ec0f781ed09be219427e812d02ae081c1d18005151611a454a84b3174a0cd2020c4e3166900fe12284b0807300e402086110086140c274803f02fa1a92022c22b0009010e01c80410c220332020c04301c216142b3804f0082011406a80c7009e197c5b086328087010c2c280da8087038402185c90b0a013c13b803909fe011c0208045096a03a4299865f167e0b7c32e40e1808616140278041008a107c0d680db01d219a206dc04f0082011433088230e81035601c84ff0751010e34d859f0086) (ReplayFast.packedGroup 6 0x484030806d00e20784507800307462ddc1058272801b008407180110c1e02ec0c98b570b6e007c1ad80e318a209dc01080bb0a3200cc02c815709fe0ea4169810909c2048c090852308520184146808d01ae01c411a83a3060a30c41da8017052213f4068838916ca0374006859906ea0562019c4ff00422ee41d480e3188e11541e483a30dd2046417a8a91076a02ac02383b9002218442c0859f0066135c2bc85b48067016401084ff0752074c62383c902322a4407183a300d606ec00886170afa05d41828193076a005c0198008807300e424640219772017402c807303aa02cc14c80a900d20394071802102fa01f40e98c3d00c601e430885810916012c3b287730ece1dbc5828c0f17da0c4443840b38152038c01080e500e601f403c86170a7e18442c280bd00d502a60728021177205f4039805903aa01e4308858101d1023e03f85f3178901f60c982230a620684131828a80e7038c01080e500e6064c11181a10792080a039c05d004201a424580ea80d30394048805d81ca0174461848b1772016401c802100f2185c29f86110b021614071806b02fa02ac16e807d187a099407080d301d101765dc80590072008403c86110b3e184c2708c7901561464128817d05ea0174034844d02ce0332034c779034e1dca02ec1b70e1100ce5dc801903c22dec0b4841b015203c427e853b141e073c06f402181c6314402c802100ba1e243a380b30065017601080e318a201ac02e803b0096017c3f2877b0166218a02fc163164230ca02ec02101c605bc24580e318a201ac27f822b15be00140b187e50ef6216c0e083df164500865dc80e318a2016403584e1004200ec02e81d50122129c055851900d20044582861300be058c073824d019e1c32034c6db16261e4a02fc0ed10c50086071805900d6008438586d70db6058c06784870e19008602c80e300d600843a38011049a184430b85850a7e034c019c4870f49008613b80e318a2016403584ff00d210cc28086110066058c0108779019e121c42f402180d6038c62885010c2e15f40b1817502ee023c01086190bea183c2c985d50c2216040b7805905a6138426182b7065203bc06781bd00be01cc064813b03f5017e183806300bd03be02c82d301de1dba02fc3ab00a621b2019c05905a6038c03584e110761dec42d80bf00be0eac019406981c605bc02c806b09fe168c24380390022185c29f80f100d2218c3bd885b020e2092078c1ef03d6151462040ef82960f7c20b8163006602fc1bb8373033a0c3c26884d5019206940ba846b039207f2076c77b089a1c2a075cc4300f9017602e805881d31c3442489431079039e3b780e196261b5a02ec53108422b5402e845d00da0bdc18d40278072009a06fc3e5075d00ce1e885070c3217d42ad86110b02105c261814b0aa602fc1bb8943056e03c40ce8373065200cc09c835d055a10d42f485ac80d70164073806b01d21c64275871701c2037c27084990a06184430b86130b9214fc07680390e66078407540ed8e2e126439781030346127c24882f505be061c20240eb8b3e2ee412882f505fe02ac1e085b5178e03cc3668af703f101ae074871909d61c84243806a81d31c5c07080790326184430b87210b0a14fc26580e7890e1d02070c0e101be111c02c812f085600e412384150e2e1cbc24d83df0779038638d80e10d9a157c21580df088e31e4399871707a20ef424c849b0e82144439740e18212091c21580e10e820396243805881c30384071c48100b1038639f80df09ce0bf424c871681bf037c39e803b0e42038402c84810e7d0386273806a81bf037c01d873c81bf1cf406f80590e82191c38b873309320f64283861107da1b34126811081bf016406f83ef0cae054a06fc2050a0e18442c087350e66250c2dd86cc81b70b3456e8994801f0a6c03b800f07f5030e03c8c96815f030c05540a187d20bca049c2a5003502260f980a110c901de0a282f30035016600a80268073109418f80cb015d009e27f8039035e01dc23e8027000e006c1158092804f00ec00d858f01120b1431082c303c2124401384c116e207bc01e8b9f00b2083205ec48b01a500e601c807780ee2ee427f801b035e123404983b708e20d0a01cc0db017a11f400886110b0200ec27f8051096a006c055845f0071036e05e847d007613fc02880e0817b01dc003801b01b61f6c1ea85010c22160405e8bb90356006c1ea85d9015502f600380db00361f6c1ea85010c2e14fc30885810b92161427f80bd00a200ec06f40bd800e13fc00d80bd0e3a1d443e780d300ce0a1a05ec45f015502d640a80b30ec101de27f839680d71d040598716807331e400d83e1000e122c28c83bd18a2140c30d85a90c3217d4308858101c2300c26b82a7054600e405a86cd0e7a1cfc3288719017a11b4262806b029a094c12a8347164601dc0c281dd08c605940ae403998a2140c30d85a90c3217d430b857d0e8e19943bd87170dae1de424e8aaf08da13140358451037e00e2070c00709161ccc05a876e81bf1f443ed87570dc61f8c152834901dd036e27587888107039c1138181010609aa026c5490099012600a804881af12542498481174a2d8a06ac1e504ce08ec282823c818f095c07240978696006a03dcb9b0511019604b814f08a501160218014803b006c00a803d006a))) (q (q (ReplayFast.packedGroup 6 0x8ac0418a1c808f010c003401d808e00bc021801d000e07b4173401d808600c400e404780860df40f78658803b07bc003801d006d00c61f38b7109e60d840c1402f808a008e24480148023126c0064005875200442dd80230852001407f802f01960732017c0070021008e0088007006e0ea4016802b075200bc01186030af600340e181750902017c03f4023801a070c00885bb0206008a008c3a9005e03e40068031049200441d4802f008e07bc0338481001100c6019800d075200b40e280ab025e008420684e30a320c82017c1e5006208f41278c2f015604bc010840d09c61464017800c806302ac0978021081a138c28c800d00620054243819300b200cc12483210e8214840658072802f10342718519002e0f14560403181fe0732017c02d142e00ca012c2490065005e2068ac4800b001403882bf1785001661780ab17720494017803100da016c04c8441060a005c14d807703c208f412081db091e001405c80d911b1001604f8ca300fe05c41d98005004a11a45ed89e0806301840fc81e9042100be017813f088100be5dc8123024a30bc055802f00da026400181db0062084c4c180b911b100c624a823509be0e8c2378490805f2ee4017813f010900be0bf8bc5047d000646183a305ea16ec03f80bb0a62018c292841f015614641828017040e0a7c017808d0326078406884df0d1613f400083e9075e028403e808f085a00c408d85e70af605dc02fc163001d00be10385bb00c6019405d805f034201bc3458ad9000201dc1dc83e90146023c0178086811b14c404640bd801a126401640bb96f604cc01081330b7602fc00f40b9804610bc01340b7890a00da00dc2e9003502d616a801a81670b8c00d4035806a006a058c3d7003502a61a7801a814f0ac400d40438912010a052c01500a9028e0558411003d026e0038082812b00cc085801e8113006c1cb81b4801300240444091801219ba022c00900890076004801c80870024021408f80120e02043c0090135020e004808680ff0024432407d80120f1a03cc009070901d600481e280e700241a2406b801207fa034c00904390196004839480bf002409e405d8012150a02cc0090ac901560048562809b00243ca404780121e1a01bc0090e8500ce00487e8805b0024433402b801220aa014c0090f81009e004884a804700244304021801220fa00fc0090e1d0046004871e801f00243d3400d8f020026007800d0042038c03584ff17720ea413582f5003e10a40138147002202ac308859f006e048c07985b500121dbc41e80cf0f25007e010812f003e008c27f80210752003c3b7800d01c601ac12287830f6a03043d9401f8046008400f85bb01c6004430b853f001a01ac01482450f7600ac08387b080570084006824509fe0ea43df402989fe00841d4877f0042007c2dd8c7909fe0ea407180110c3217d430785930c2e14fc30885c9001a09ac17a800f18a2042403587650ef21dec3a687470cca1da40588103014e0b7c0d184b902c20aa4032813b00aa128402640238042007c2dd8c7909fe0ea407180110c2e14fc3088585001e0034035802301a612bc04882fa804713fc01083a901c6003c6288091001a0764582401f8046008400f842301c6089c00681a100de01fc03080b680472ee40078021001a13fc0a3845a803f008427f8217001e008411380e318a200340978c790f7202442648b04801f008411380e3001a003c0558147004210a413582f502ae2ee400f80790c22167c03581df04b2006401b81a1012a083c1118af7011e2b645fe80b901e616d403a833a801f0034071826b02ae2ee400f802109fe020c00b81a103be01bc03f8ad904de008c2dd800e804701bc030807f03be023c10f81ef0241007e0978020801b008402c8bb9001a108c2dd801f01960afc57b803701aa09f200fc02100b213fc1d4800d025e07842dd80e300d6138400886110c2e184c2cf857d003e01c41d182f5004603cc0558273076a16d4272824300ea1f6c0bc80b50062103c05180a1080e092461f402381c613fc0108bb90752007c03883a305ea003402c8c4f00da07842dd84230066055c0358123024a2ddc0f7803712ee086c002802d040e011c0128469077205cc011401f804200342118061024a13fc0108bb907520164006842300c2049c00c80d702fe02ac10385bb01c600443088581025e055c07e8b85010a0c0c63482a1035200ac5fe822b000a283c15c80bb032e135c004400d89fe00845dc83a9001a2b1c15f8af7018e14ca006c4ff00422ee41d480ab001a0ee413f801f07a22ee4071806b09fe1da442d860d10be070c0be805f09a5007e27f802117720ea407180ab001a0ee413f80110c2e14fc03588390ed220f40838818801b038c27f80210752030c308858100d6146400684d7025e31e441d876f107a070c02f84e7106e09243c981930fb5003605d805d01c613fc01083a9018618442c0803300b2055c169806b001a300c17a801f04a212441d18c4f064601842e2830d061225844ae896d02e61634014405d804201a407f84ff00422ee41d4805900d604bc00c883901960172034c4ff00420ea403581230852109c41c805d8ede206429b883c801b02ec27f8021075208b408480e318060044308859f0b6a046c0798137014a03dc2b08b110aba15b40068533158e) (ReplayFast.packedGroup 5 0x148c009851709b213d401e8383157604d2000c009007600340008043008a000c009822b065a0012004c00100860114001805903a6019c11580090671003609780008017004c024400980060292002c0030002004c1ff802e8007011c000c02109c600dc006805100220004001802709da18042c08943003e001400c4003800200842718037001a014400883890012013400b40018006001c240849f0016003c01b800d002201fc0b1849302f600040148245038605d426d83c28003004425a8003000a0002005c00b093e000c1118007002212d42408193092606840d8807a8017000c0038011096a002c6238481032610fc056401980ba005a005c003044600dc008800d0386002c5334017807e00a2005c0030446004400384b50902064c0d9820300150046016808b000700e40168021002e007c01984e3002e028c01c8011049602fc00c803103a6016400180370892013c0f788728007093c00180f3002e028c00e80268033004402e83710b42056c01b401780aa00640198011004200ac00681c5004a1064271800500ba00a450b80410b1617e411780170155006602980391772178c12c801900b2074c21e81ef041e0cea02ac0390059014e02980050051014e019822d04da015401c801100a201640e982ec80a30144010404d80ba002401340398072067c019804d0042138c00680110752014c00f80af0b41014e1d48487006e026c58e4051881a02aa026c3a900e900e61d48075006e00440158033001a008400f805300c600ec0418b1d0b4221ac0874011802200ac05e803b009a00e42438007002a00240558033003e020c00780f50051013611380bc807300e4016803b090e0fdc1dd804d090e0054003821508fa02dc03f858f00a2017c5284051890e01e2026c03b090e0fdc1dd814701b60054003847d00aa06bc05b826d00fe293454d8163014e013201cc4b50179006e053801a805f020c50f401d8226250a004c005002600740178031005a00060f081930716001c03f80370042007c006800f038600240b180bf0072311c1418001047a024416b8986807307840c9838b03de2662018c01d0072138c03480bd006100e600980208063016405180750bee168404a402f803a1204033401d83c218bc082808b001a00ec317817d00fe00dc0198083001e07040ca8b1c802700bc0188043003a004c1cb803d1139004e00e8b71008600c4017839f002601b45ae808880270e5c00980d0803b010c018803900a207b401d801d005e0d841bf8bf9000e018201cc1ed00b62e4c01881050071016e0628031008600bc1b2806b000e016a030c22b0106286450d80b500b7)) (q (ReplayFast.packedGroup 4 0xe1a00fc03501620024483400b806a002a004c01f0011001e0088006800312140004025813a0002006c00d0f41008e00687b6804300343ed401f8a2a000200ec00d0f11006e00687e6803300340e94015801a000439080150e7a054424287410e2e271c2d385f5003204bc3998c7907a62da424480a8803300040068721002a1cf40a884850e821c5c4e385a1093209240e9804b0d9a105c43a82e4802f07bc00440158002122400080150e66107c5ba40158002003400a872f0126106400b84850e82025c24b872100320bd418985cb0c122adc38b4019800211fc242831908b1005e00080150e5e0ee41f583f507e21cd439984190126075c2ee85bf090a1d0404b801b08fe1cfa00ac0570001002e05889068013000401180090026001c01e800b11ed004e2448000800f001c002826c8013000412780090a560a2a004c0090023008c000400980020cbc004400f88fe0002004c001001e32bc0048489006900260008485001e32bc0e98be7001223b2007c00109120012006c1330001002e53a80b314f100260e1861e800b00040028515141e143c3178009056a002c292842304260fe2005c001000a078428484de8013001400081e10a2a283c284850f0a4a137c1bc83b0800b0784003801505ce196401e808080070004244800b0002) (q (ReplayFast.packedGroup 2 0x5a004c015002200140038035000602c4004803d001e00340d7801d11cd001e003803d000212d40048015006a002c01081c7003223ba000c01b0002009200dc007000a00f40088001002a006c00f40038006008a010c00300410096001883c803b058c00e401b94f6006a00bc0350049000e0048003002e) (ReplayFast.packedGroup 0 0x26004401e8005000212d400a8007000602c400481c70032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18020 : (runProg 6 (evenMask 217) (s18020,get4 s18020 0) p18020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h109 h114 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u90 (R u82 Z899 82) 90) 114)
  have u86 := (R u114 (R u90 (R u82 Z908 82) 90) 114)
  have u66 := (R u114 (R u90 (R u82 Z910 82) 90) 114)
  have u50 := (R u114 Z2560 114)
  have u113 := (R u116 (R u114 (R u82 Z2590 82) 114) 116)
  have u118 := (R u116 (R u114 (R u82 Z2599 82) 114) 116)
  have u98 := (R u116 (R u114 (R u82 Z2602 82) 114) 116)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18020 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1366 u28 28),(R Z7343 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2294 u76 76),Z3827⟩,⟨⟨(R u71 Z331 71),Z6519,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z7743 u28 28) u98 98) u104 104),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u116 (R u114 Z2695 114) 116),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z646,(R Z6845 u28 28),Z646,Z646⟩,(R u117 Z1903 117),(R (R Z3092 u52 52) u64 64),(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z7049,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R Z2185 u122 122),Z3519,(R (R (R Z5312 u63 63) u86 86) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5736,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1393,(R (R Z7450 u28 28) u80 80),Z1393,Z1393⟩,(R u126 Z2388 126),Z3873⟩,⟨⟨Z387,Z6741,Z387,Z387⟩,⟨(R (R Z1706 u98 98) u113 113),(R (R Z7798 u98 98) u104 104),(R (R Z1706 u98 98) u113 113),(R (R Z1706 u98 98) u113 113)⟩,Z2831,Z4614⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6885,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R u62 Z3194 62) u64 64),(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z7104,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2225,Z3615,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7591 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R Z2451 u109 109) u127 127),Z4086⟩,⟨⟨(R u90 Z472 90),(R Z6764 u80 80),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1799,(R u116 Z2911 116),(R (R Z4904 u84 84) u86 86)⟩,⟨⟨(R u71 Z746 71),Z6911,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2022 71),Z3337,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨Z1193,(R Z7191 u80 80),Z1193,Z1193⟩,(R u12 Z2246 12),Z3661,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z5852 u63 63) u127 127),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z1582,(R (R Z7692 u28 28) u104 104),Z1582,Z1582⟩,(R (R Z2506 u80 80) u104 104),(R Z4243 u86 86)⟩,⟨⟨(R u12 Z551 12),(R Z6810 u98 98),(R u12 Z551 12),(R u12 Z551 12)⟩,Z1829,(R u62 (R u57 Z2966 57) 62),Z4989⟩,⟨⟨Z922,(R Z6987 u104 104),Z922,Z922⟩,(R u121 Z2112 121),Z3445,(R Z5258 u86 86)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z7250 u28 28),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u12 Z2262 12),Z3716,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5705,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1373,(R Z7416 u80 80),Z1373,Z1373⟩,Z2348,Z3831⟩,⟨⟨(R u7 Z337 7),(R Z6716 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z7750 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u116 (R u114 Z2706 114) 116),Z4506⟩,⟨⟨Z652,(R Z6856 u98 98),Z652,Z652⟩,Z1925,(R u116 Z3105 116),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z1097 u18 18),(R Z7071 u80 80),(R Z1097 u18 18),(R Z1097 u18 18)⟩,Z2189,Z3531,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5751 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1433 90),(R (R (R Z7463 u80 80) u98 98) u104 104),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u126 Z2394 126),Z3877⟩,⟨⟨(R u65 Z415 65),Z6745,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1730,(R Z7824 u104 104),Z1730,Z1730⟩,(R (R Z2851 u53 53) u63 63),(R Z4642 u109 109)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6890,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u7 Z1986 7),(R u126 Z3302 126),(R (R (R Z5137 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1161 71),(R Z7134 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2234,Z3619,Z5509⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5815 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 Z1515 62),(R Z7596 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2459,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u12 Z499 12),(R Z6781 u80 80),(R u12 Z499 12),(R u12 Z499 12)⟩,Z1813,(R u57 Z2938 57),(R Z4914 u84 84)⟩,⟨⟨(R u12 Z770 12),(R Z6924 u98 98),(R u12 Z770 12),(R u12 Z770 12)⟩,Z2041,Z3373,(R Z5224 u86 86)⟩,⟨⟨Z1206,(R Z7196 u80 80),Z1206,Z1206⟩,Z2250,Z3672,Z5593⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z6041 u80 80),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1591,(R (R Z7707 u98 98) u104 104),Z1591,Z1591⟩,Z2632,(R (R (R Z4251 u63 63) u86 86) u127 127)⟩,⟨⟨(R u12 Z559 12),Z6815,(R u12 Z559 12),(R u12 Z559 12)⟩,(R Z1839 u52 52),(R u57 Z3021 57),Z4993⟩,⟨⟨Z942,(R Z6997 u28 28),Z942,Z942⟩,(R u121 Z2125 121),Z3454,(R Z5270 u86 86)⟩,⟨⟨(R u121 Z1280 121),(R Z7256 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2273,Z3750,(R (R Z5652 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5709 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1384,(R (R Z7434 u28 28) u80 80),Z1384,Z1384⟩,(R u62 Z2358 62),Z3859⟩,⟨⟨(R u7 Z341 7),(R Z6726 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1659,(R (R Z7760 u28 28) u104 104),Z1659,Z1659⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4518⟩,⟨⟨Z663,(R Z6860 u98 98),Z663,Z663⟩,Z1937,(R u116 Z3115 116),(R (R Z5059 u84 84) u86 86)⟩,⟨⟨(R Z1102 u18 18),(R Z7076 u80 80),(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z2212,Z3550,Z5468⟩⟩,⟨⟨⟨Z141,Z5759,Z141,Z141⟩,⟨Z1470,(R Z7483 u80 80),Z1470,Z1470⟩,Z2423,Z3915⟩,⟨⟨(R u65 Z424 65),Z6753,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1773,(R u117 Z2864 117),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),Z6894,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1993 7),(R u126 Z3306 126),(R Z5148 u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z7153 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2238,Z3641,(R (R Z5541 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5830 u109 109),Z247,Z247⟩,⟨Z1554,Z7614,Z1554,Z1554⟩,(R Z2477 u64 64),(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z540 u76 76),(R (R Z6785 u80 80) u98 98),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1817,(R u57 Z2945 57),(R Z4926 u86 86)⟩,⟨⟨(R u12 Z777 12),(R Z6937 u80 80),(R u12 Z777 12),(R u12 Z777 12)⟩,Z2052,Z3385,(R Z5236 u86 86)⟩,⟨⟨(R (R Z1229 u84 84) u86 86),Z7216,(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,Z2254,Z3691,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6059,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1603 u127 127),(R Z7723 u104 104),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u116 Z2645 116),Z4343⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z6831 u98 98),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,(R u116 Z1864 116),(R u121 Z3046 121),Z5000⟩,⟨⟨(R Z968 u84 84),(R Z7038 u80 80),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2157,Z3479,(R Z5283 u86 86)⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7273 u104 104),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,Z2280,Z3759,(R (R Z5662 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z5716 u63 63) u127 127),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1389,(R (R (R Z7445 u28 28) u80 80) u98 98),Z1389,Z1389⟩,(R u62 Z2365 62),Z3863⟩,⟨⟨(R u71 Z361 71),(R Z6733 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1674 1),(R Z7777 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z2787 62),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z683,Z6870,Z683,Z683⟩,Z1959,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1137 7),Z7096,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2221,Z3606,(R (R (R Z5487 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z5773 u63 63) u127 127),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1487,Z7581,Z1487,Z1487⟩,Z2434,Z4068⟩,⟨⟨Z436,Z6757,Z436,Z436⟩,Z1791,(R (R Z2899 u52 52) u64 64),(R (R Z4726 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6898,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2016 71),Z3323,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127)⟩,⟨⟨(R u71 Z1175 71),(R Z7173 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2242,Z3647,(R (R (R Z5565 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z270,Z5845,Z270,Z270⟩,⟨Z1574,(R Z7649 u28 28),Z1574,Z1574⟩,(R (R Z2502 u80 80) u104 104),(R Z4206 u86 86)⟩,⟨⟨Z545,(R Z6790 u80 80),Z545,Z545⟩,Z1822,(R u121 Z2956 121),Z4954⟩,⟨⟨(R u1 Z825 1),Z6960,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u57 Z2086 57),Z3425,(R Z5247 u86 86)⟩,⟨⟨(R (R Z1234 u84 84) u86 86),Z7224,(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,(R u12 Z2258 12),Z3708,Z5615⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6405,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1614,(R (R Z7736 u28 28) u104 104),Z1614,Z1614⟩,Z2656,Z4376⟩,⟨⟨Z621,(R (R Z6840 u28 28) u98 98),Z621,Z621⟩,(R Z1894 u53 53),(R u121 Z3059 121),Z5012⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z7045 u98 98),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,Z2163,Z3509,(R (R (R Z5297 u63 63) u86 86) u127 127)⟩,⟨⟨Z1360,(R (R Z7299 u80 80) u98 98),Z1360,Z1360⟩,(R Z2290 u76 76),Z3789,(R (R Z5671 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1369,(R Z7356 u28 28),Z1369,Z1369⟩,Z2310,Z3828⟩,⟨⟨(R u71 Z332 71),(R Z6557 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1637,(R (R Z7744 u28 28) u98 98),Z1637,Z1637⟩,(R u116 Z2700 116),Z4477⟩,⟨⟨(R Z647 u109 109),(R Z6847 u28 28),(R Z647 u109 109),(R Z647 u109 109)⟩,(R u117 Z1909 117),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5034 u109 109)⟩,⟨⟨Z1079,Z7050,Z1079,Z1079⟩,(R (R Z2186 u98 98) u122 122),Z3522,Z5421⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5737 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1421 90),(R (R Z7452 u28 28) u80 80),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u126 Z2390 126),Z3874⟩,⟨⟨(R u1 Z389 1),Z6742,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1714,(R Z7799 u98 98),Z1714,Z1714⟩,Z2832,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z6886 u80 80),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1977,(R u126 Z3202 126),(R Z5127 u84 84)⟩,⟨⟨(R u7 Z1148 7),Z7124,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2226,Z3616,Z5506⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5800,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 Z1504 62),(R (R Z7592 u28 28) u104 104),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2452 u127 127),(R Z4090 u109 109)⟩,⟨⟨(R u90 Z476 90),Z6773,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1802,Z2913,(R Z4907 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z6912 u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2023 71),Z3351,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨Z1195,(R (R Z7192 u28 28) u80 80),Z1195,Z1195⟩,Z2247,Z3663,Z5588⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z5867 u63 63) u127 127),(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1584,(R Z7693 u28 28),Z1584,Z1584⟩,(R u57 Z2522 57),(R Z4246 u86 86)⟩,⟨⟨(R u12 Z553 12),Z6811,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1831,(R u62 (R u57 Z2971 57) 62),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z926,(R (R Z6993 u28 28) u98 98),Z926,Z926⟩,(R u121 Z2117 121),Z3446,(R Z5266 u86 86)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R (R Z7252 u28 28) u104 104),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2269,Z3733,(R (R Z5637 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5706 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1374,(R Z7419 u80 80),Z1374,Z1374⟩,(R u62 Z2351 62),Z3833⟩,⟨⟨(R u7 Z338 7),Z6718,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7751 u28 28),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u116 Z2709 116),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z653,(R Z6857 u98 98),Z653,Z653⟩,Z1928,(R u116 Z3106 116),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R Z1098 u18 18),(R (R Z7072 u28 28) u80 80),(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2194,Z3534,Z5443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5752 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z7464 u80 80) u98 98),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2396 u109 109),Z3878⟩,⟨⟨(R u65 Z418 65),Z6748,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1734,Z7827,Z1734,Z1734⟩,(R u117 Z2852 117),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨Z705,(R Z6891 u28 28),Z705,Z705⟩,(R u7 Z1987 7),(R u126 Z3303 126),(R Z5141 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z7145 u98 98),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2235,Z3620,Z5510⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5816 u63 63) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 Z1516 62),(R Z7597 u98 98),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2463,(R Z4142 u84 84)⟩,⟨⟨(R u12 Z503 12),(R Z6782 u80 80),(R u12 Z503 12),(R u12 Z503 12)⟩,Z1814,(R u57 Z2940 57),(R Z4919 u84 84)⟩,⟨⟨(R u12 Z771 12),Z6928,(R u12 Z771 12),(R u12 Z771 12)⟩,Z2042,Z3380,(R Z5233 u86 86)⟩,⟨⟨Z1207,(R (R Z7197 u80 80) u104 104),Z1207,Z1207⟩,(R u12 Z2251 12),Z3677,Z5596⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z6043 u80 80),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1600,(R Z7708 u98 98),Z1600,Z1600⟩,(R Z2635 u52 52),Z4330⟩,⟨⟨(R u12 Z561 12),Z6818,(R u12 Z561 12),(R u12 Z561 12)⟩,(R u116 Z1852 116),(R u57 Z3022 57),(R Z4994 u109 109)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6998 u28 28),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R Z2131 u109 109),Z3456,(R Z5274 u86 86)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R Z7265 u98 98),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,Z2274,Z3753,(R Z5655 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1386,(R Z7440 u80 80),Z1386,Z1386⟩,(R u62 Z2360 62),Z3860⟩,⟨⟨(R u7 Z342 7),Z6728,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1663 1),(R Z7763 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨Z675,(R Z6864 u104 104),Z675,Z675⟩,Z1945,Z3116,(R (R Z5061 u84 84) u86 86)⟩,⟨⟨Z1129,(R (R Z7077 u80 80) u104 104),Z1129,Z1129⟩,Z2217,Z3572,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5761 u109 109),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1472,(R Z7485 u80 80),Z1472,Z1472⟩,(R Z2426 u63 63),(R Z4055 u86 86)⟩,⟨⟨(R u65 Z427 65),(R Z6754 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1787,(R Z2876 u127 127),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u7 Z714 7),Z6895,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1995 7),(R Z3315 u127 127),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1171 71),(R Z7158 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2239,Z3642,Z5546⟩⟩,⟨⟨⟨Z267,(R (R (R Z5831 u63 63) u109 109) u127 127),Z267,Z267⟩,⟨Z1558,Z7619,Z1558,Z1558⟩,(R Z2480 u64 64),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z541 u76 76),(R Z6786 u80 80),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1818,(R u57 Z2946 57),(R Z4927 u86 86)⟩,⟨⟨Z778,(R (R Z6938 u80 80) u98 98),Z778,Z778⟩,Z2053,Z3386,(R Z5237 u86 86)⟩,⟨⟨(R (R Z1230 u84 84) u86 86),(R Z7217 u28 28),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,(R u12 Z2255 12),Z3694,Z5608⟩⟩,⟨⟨⟨(R u71 Z324 71),Z6127,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1604 u127 127),Z7727,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 Z2646 116),Z4362⟩,⟨⟨Z599,(R Z6834 u104 104),Z599,Z599⟩,(R (R Z1866 u98 98) u104 104),(R u121 Z3047 121),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z976,Z7040,Z976,Z976⟩,Z2159,Z3498,(R (R (R Z5284 u63 63) u86 86) u127 127)⟩,⟨⟨Z1341,(R Z7278 u104 104),Z1341,Z1341⟩,Z2282,Z3760,Z5663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5723,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,(R (R Z7446 u28 28) u80 80),Z1390,Z1390⟩,(R u62 Z2367 62),Z3864⟩,⟨⟨(R u71 Z363 71),Z6737,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1698 65),Z7778,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2792 62),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z685,(R Z6874 u104 104),Z685,Z685⟩,(R (R (R Z1971 u98 98) u104 104) u118 118),(R u62 (R u57 Z3131 57) 62),(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z7097 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2222,Z3610,Z5489⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z5782 u63 63) u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7588 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2448 u109 109) u127 127),Z4072⟩,⟨⟨Z440,(R Z6759 u104 104),Z440,Z440⟩,Z1792,(R (R Z2900 u52 52) u64 64),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),Z6900,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2018 71),Z3326,(R Z5176 u84 84)⟩,⟨⟨Z1182,Z7182,Z1182,Z1182⟩,Z2243,Z3649,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z5846 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1577 u63 63),(R Z7688 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R Z2503 u80 80),(R Z4208 u86 86)⟩,⟨⟨(R u12 Z547 12),Z6806,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1823,(R u121 Z2957 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u1 Z827 1),(R Z6961 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u57 Z2089 57),Z3437,(R Z5253 u86 86)⟩,⟨⟨(R u57 Z1248 57),(R Z7238 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2259,Z3710,(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z6493 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7738 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2665 u113 113),Z4422⟩,⟨⟨Z625,(R Z6841 u28 28),Z625,Z625⟩,(R Z1895 u53 53),(R u121 Z3060 121),Z5019⟩,⟨⟨Z1023,Z7046,Z1023,Z1023⟩,Z2166,Z3510,(R (R (R Z5306 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z1362 u28 28),(R Z7301 u80 80),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2291 u76 76),Z3810,Z5673⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5692 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1370,(R Z7359 u28 28),Z1370,Z1370⟩,Z2316,Z3829⟩,⟨⟨(R u71 Z333 71),Z6713,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1639,(R (R Z7747 u28 28) u98 98),Z1639,Z1639⟩,(R u116 (R u114 Z2703 114) 116),Z4485⟩,⟨⟨(R Z650 u109 109),(R Z6851 u104 104),(R Z650 u109 109),(R Z650 u109 109)⟩,(R Z1919 u109 109),(R (R Z3094 u28 28) u64 64),(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨Z1080,Z7064,Z1080,Z1080⟩,(R (R Z2187 u98 98) u122 122),Z3528,Z5431⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5746 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 Z1424 90),(R Z7457 u80 80),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u126 Z2391 126),Z3875⟩,⟨⟨(R u1 Z392 1),(R Z6743 u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1723,(R (R Z7808 u98 98) u104 104),Z1723,Z1723⟩,(R Z2848 u53 53),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z6888,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u7 Z1981 7),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z5128 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7132 u28 28) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2230,Z3617,(R (R Z5507 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5810 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 Z1509 62),(R Z7593 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2453 u109 109) u127 127),Z4114⟩,⟨⟨(R u90 Z485 90),Z6775,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1805,(R u116 Z2922 116),(R Z4909 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z6917 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z2024 u104 104),Z3353,(R Z5210 u86 86)⟩,⟨⟨Z1197,(R Z7193 u80 80),Z1197,Z1197⟩,Z2248,Z3665,Z5589⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5868 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1585,(R Z7694 u28 28),Z1585,Z1585⟩,Z2613,(R (R (R Z4249 u63 63) u86 86) u127 127)⟩,⟨⟨(R u12 Z555 12),(R Z6813 u104 104),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1833,Z3018,Z4991⟩,⟨⟨Z932,(R Z6995 u28 28),Z932,Z932⟩,(R u121 Z2119 121),Z3449,(R (R (R Z5267 u63 63) u86 86) u127 127)⟩,⟨⟨(R u121 Z1274 121),(R Z7253 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2270,Z3735,(R (R Z5646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5707 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1375,(R Z7420 u80 80),Z1375,Z1375⟩,(R u62 Z2354 62),Z3854⟩,⟨⟨(R u7 Z339 7),(R Z6723 u98 98),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z7754 u28 28) u104 104),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u116 (R Z2717 u84 84) 116),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨Z654,(R (R Z6858 u98 98) u104 104),Z654,Z654⟩,Z1931,Z3107,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R Z1099 u18 18),(R (R Z7074 u80 80) u98 98),(R Z1099 u18 18),(R Z1099 u18 18)⟩,Z2198,Z3545,(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1447,(R Z7470 u80 80),Z1447,Z1447⟩,Z2401,Z3879⟩,⟨⟨(R u65 Z421 65),(R Z6749 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1735 u50 50),(R u117 Z2854 117),(R (R (R Z4647 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6892,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1990 7),(R u126 Z3304 126),(R Z5146 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7147 u98 98) u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2236,Z3632,(R (R Z5520 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5821 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 Z1520 62),Z7601,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2472,(R Z4154 u84 84)⟩,⟨⟨Z519,(R (R Z6783 u28 28) u80 80),Z519,Z519⟩,Z1815,(R u57 Z2941 57),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨Z774,(R Z6933 u80 80),Z774,Z774⟩,Z2044,Z3382,(R (R (R Z5234 u63 63) u86 86) u127 127)⟩,⟨⟨Z1217,(R Z7198 u80 80),Z1217,Z1217⟩,(R u12 Z2252 12),Z3689,(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6051,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1601 u127 127),(R Z7713 u104 104),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2637 u52 52),Z4334⟩,⟨⟨(R u12 Z564 12),(R Z6829 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1853,(R u57 Z3033 57),Z4995⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z7027 u104 104),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z2136,Z3469,(R Z5275 u86 86)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R Z7266 u98 98),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2276,Z3754,Z5658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5714,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1387,(R Z7441 u80 80),Z1387,Z1387⟩,(R u62 Z2362 62),Z3861⟩,⟨⟨(R u7 Z343 7),Z6731,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1666 1),(R Z7767 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4554⟩,⟨⟨Z676,Z6865,Z676,Z676⟩,Z1948,(R u116 Z3117 116),(R (R Z5071 u84 84) u86 86)⟩,⟨⟨(R u7 Z1132 7),(R Z7078 u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2219,Z3589,Z5479⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1484,(R Z7568 u28 28),Z1484,Z1484⟩,(R Z2427 u63 63),Z4062⟩,⟨⟨(R u65 Z428 65),Z6755,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1788,Z2878,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6896 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1996 7),Z3318,(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z7163 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2240,Z3644,Z5548⟩⟩,⟨⟨⟨Z268,(R (R (R Z5836 u63 63) u109 109) u127 127),Z268,Z268⟩,⟨Z1559,(R Z7633 u28 28),Z1559,Z1559⟩,Z2481,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z543 u76 76),(R (R Z6788 u80 80) u104 104),(R Z543 u76 76),(R Z543 u76 76)⟩,Z1819,(R u57 Z2947 57),(R Z4935 u86 86)⟩,⟨⟨Z782,(R Z6940 u80 80),Z782,Z782⟩,Z2055,Z3388,(R Z5245 u86 86)⟩,⟨⟨(R (R Z1231 u84 84) u86 86),(R Z7222 u104 104),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2256,Z3696,Z5610⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z6305 u80 80),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1605 u127 127),(R (R Z7733 u28 28) u98 98),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 Z2647 116),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z609,Z6835,Z609,Z609⟩,Z1871,(R u121 Z3048 121),Z5010⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z7042,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,Z2160,Z3501,(R (R (R (R Z5291 u63 63) u86 86) u109 109) u127 127)⟩,⟨⟨Z1353,Z7287,Z1353,Z1353⟩,Z2285,Z3762,Z5665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5725 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1391,(R (R (R Z7448 u28 28) u80 80) u104 104),Z1391,Z1391⟩,(R u62 Z2368 62),Z3866⟩,⟨⟨(R u71 Z366 71),(R Z6738 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1700 65),(R Z7787 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2795 u50 50) u53 53),(R Z4590 u109 109)⟩,⟨⟨Z687,Z6878,Z687,Z687⟩,(R (R (R Z1973 u98 98) u104 104) u118 118),(R u62 Z3182 62),(R Z5116 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z7102 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2223,Z3613,Z5492⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R Z5787 u63 63) u127 127),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z7589 u28 28) u98 98),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R Z2449 u109 109),Z4074⟩,⟨⟨Z447,Z6760,Z447,Z447⟩,Z1793,(R (R Z2904 u52 52) u64 64),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z6902 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2019 71),Z3333,(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z1183,Z7184,Z1183,Z1183⟩,Z2244,Z3651,(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z5850,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1580,(R Z7690 u28 28),Z1580,Z1580⟩,(R (R Z2504 u80 80) u104 104),(R Z4211 u86 86)⟩,⟨⟨(R u12 Z548 12),Z6807,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1825,(R u121 Z2963 121),Z4977⟩,⟨⟨(R Z833 u18 18),(R Z6966 u104 104),(R Z833 u18 18),(R Z833 u18 18)⟩,(R u57 Z2091 57),Z3441,(R Z5256 u86 86)⟩,⟨⟨(R u57 Z1250 57),Z7244,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u12 Z2260 12),Z3712,(R (R Z5624 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z6495 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7741 u28 28) u98 98),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u116 (R u114 Z2693 114) 116),Z4424⟩,⟨⟨Z628,(R (R Z6843 u28 28) u104 104),Z628,Z628⟩,(R Z1897 u53 53),(R Z3069 u127 127),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z1049 u53 53),Z7047,(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2175,Z3512,(R Z5310 u86 86)⟩,⟨⟨(R Z1363 u28 28),(R Z7303 u80 80),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2292 u76 76),Z3823,Z5678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5701 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1372,(R (R Z7413 u28 28) u80 80),Z1372,Z1372⟩,Z2320,Z3830⟩,⟨⟨Z334,Z6715,Z334,Z334⟩,⟨Z1650,(R (R Z7749 u28 28) u104 104),Z1650,Z1650⟩,(R u116 (R u114 Z2704 114) 116),Z4486⟩,⟨⟨(R Z651 u109 109),Z6852,(R Z651 u109 109),(R Z651 u109 109)⟩,Z1924,(R (R (R Z3097 u28 28) u52 52) u64 64),Z5040⟩,⟨⟨Z1090,(R Z7069 u80 80),Z1090,Z1090⟩,(R (R Z2188 u98 98) u122 122),Z3530,Z5441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1427,(R (R Z7461 u80 80) u98 98),Z1427,Z1427⟩,(R u126 Z2393 126),Z3876⟩,⟨⟨(R u1 Z402 1),Z6744,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1727,(R Z7823 u104 104),Z1727,Z1727⟩,(R Z2850 u63 63),(R Z4630 u109 109)⟩,⟨⟨(R Z703 u94 94),Z6889,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u7 Z1984 7),(R u126 Z3301 126),(R Z5136 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z7133 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2233,Z3618,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5814,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 Z1510 62),(R Z7594 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2454,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z6780 u80 80),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,Z1808,(R (R Z2928 u104 104) u118 118),(R Z4910 u84 84)⟩,⟨⟨(R u71 Z751 71),Z6920,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2035,Z3372,(R (R (R Z5221 u63 63) u86 86) u127 127)⟩,⟨⟨Z1200,(R Z7195 u80 80),Z1200,Z1200⟩,(R u12 Z2249 12),Z3670,Z5591⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5872 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1590,(R Z7696 u28 28),Z1590,Z1590⟩,Z2625,(R (R (R Z4250 u63 63) u86 86) u127 127)⟩,⟨⟨(R u12 Z557 12),Z6814,(R u12 Z557 12),(R u12 Z557 12)⟩,Z1836,(R u57 Z3020 57),Z4992⟩,⟨⟨Z940,(R (R Z6996 u28 28) u104 104),Z940,Z940⟩,(R u121 Z2123 121),Z3452,(R Z5268 u86 86)⟩,⟨⟨(R u121 Z1277 121),(R Z7254 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2271,Z3737,(R (R Z5651 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1377,(R (R Z7424 u28 28) u80 80),Z1377,Z1377⟩,(R u62 Z2356 62),Z3858⟩,⟨⟨(R u7 Z340 7),Z6725,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z7759 u28 28) u104 104),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u117 Z2761 117),Z4514⟩,⟨⟨Z657,(R Z6859 u98 98),Z657,Z657⟩,Z1936,(R u116 Z3114 116),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z1100,(R Z7075 u80 80),Z1100,Z1100⟩,Z2207,Z3546,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1461,(R (R Z7479 u80 80) u104 104),Z1461,Z1461⟩,Z2402,Z3881⟩,⟨⟨(R u65 Z422 65),Z6751,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1736 u50 50),(R u117 Z2855 117),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z6893 u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1992 7),(R u126 Z3305 126),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R Z7148 u98 98),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2237,Z3635,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,(R (R Z7607 u98 98) u104 104),Z1553,Z1553⟩,(R Z2475 u64 64),(R Z4163 u84 84)⟩,⟨⟨Z535,(R Z6784 u80 80),Z535,Z535⟩,Z1816,(R u57 Z2943 57),(R Z4925 u86 86)⟩,⟨⟨(R u12 Z776 12),(R Z6934 u80 80),(R u12 Z776 12),(R u12 Z776 12)⟩,Z2047,Z3384,(R Z5235 u86 86)⟩,⟨⟨Z1228,(R Z7199 u80 80),Z1228,Z1228⟩,Z2253,Z3690,Z5605⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6057,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1602 u127 127),Z7719,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u116 Z2644 116),(R Z4338 u109 109)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6830,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R u116 Z1854 116),(R u57 Z3034 57),Z4997⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z7037,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,Z2151,Z3472,(R (R (R Z5276 u63 63) u86 86) u127 127)⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),(R (R Z7267 u98 98) u104 104),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,Z2279,Z3756,Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1388,(R (R Z7444 u28 28) u80 80),Z1388,Z1388⟩,(R u62 Z2364 62),Z3862⟩,⟨⟨(R u7 Z344 7),Z6732,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1672 1),(R (R Z7771 u98 98) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2786 62),Z4582⟩,⟨⟨Z678,(R Z6869 u104 104),Z678,Z678⟩,Z1950,(R Z3120 u122 122),(R (R (R (R Z5072 u63 63) u84 84) u86 86) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7079 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2220,Z3591,(R Z5486 u109 109)⟩⟩,⟨⟨⟨Z164,Z5772,Z164,Z164⟩,⟨Z1485,(R Z7578 u28 28),Z1485,Z1485⟩,Z2432,Z4064⟩,⟨⟨(R u65 Z431 65),(R Z6756 u98 98),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1790,Z2888,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),Z6897,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1997 7),Z3319,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R u71 Z1174 71),Z7167,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2241,Z3645,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5837 u63 63) u109 109) u127 127),Z269,Z269⟩,⟨Z1564,(R Z7648 u28 28),Z1564,Z1564⟩,(R Z2501 u104 104),(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z544 u76 76),(R Z6789 u80 80),(R Z544 u76 76),(R Z544 u76 76)⟩,Z1820,(R u57 Z2948 57),(R (R (R Z4936 u63 63) u86 86) u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z6942 u80 80),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2083,Z3390,(R (R (R Z5246 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z1233 u84 84),Z7223,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u12 Z2257 12),Z3707,Z5614⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z6307 u80 80),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1606,(R Z7734 u28 28),Z1606,Z1606⟩,(R u116 Z2649 116),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z620,(R Z6839 u28 28),Z620,Z620⟩,Z1893,(R u121 Z3058 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z7043 u28 28),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,Z2162,Z3505,(R Z5296 u86 86)⟩,⟨⟨Z1358,(R (R Z7297 u28 28) u80 80),Z1358,Z1358⟩,Z2289,Z3763,Z5670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1392,(R (R Z7449 u28 28) u80 80),Z1392,Z1392⟩,(R u126 Z2386 126),Z3868⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z6740 u98 98),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u65 Z1703 65),Z7791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2825,Z4602⟩,⟨⟨Z696,Z6884,Z696,Z696⟩,(R (R Z1975 u98 98) u118 118),(R u62 Z3191 62),(R Z5125 u84 84)⟩,⟨⟨(R u7 Z1143 7),Z7103,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2224,Z3614,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R (R Z5788 u63 63) u127 127),Z194,Z194⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7590 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2450 u109 109) u127 127),Z4078⟩,⟨⟨(R u12 Z453 12),Z6761,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1794,(R u116 Z2909 116),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z6909 u98 98),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2021 71),Z3335,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z1187,(R Z7189 u80 80),Z1187,Z1187⟩,Z2245,Z3656,(R (R Z5585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z5851 u63 63) u127 127),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1581,(R Z7691 u28 28),Z1581,Z1581⟩,(R (R Z2505 u80 80) u104 104),(R Z4227 u86 86)⟩,⟨⟨(R u12 Z550 12),(R Z6808 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1827,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z4979⟩,⟨⟨Z917,(R Z6972 u28 28),Z917,Z917⟩,(R u57 Z2095 57),Z3443,(R (R (R Z5257 u63 63) u86 86) u127 127)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z7248 u28 28),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u12 Z2261 12),Z3713,(R (R (R Z5631 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6497,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7742 u28 28) u98 98),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u116 (R u114 Z2694 114) 116),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z631,(R Z6844 u28 28),Z631,Z631⟩,(R u117 Z1900 117),Z3071,Z5027⟩,⟨⟨(R u117 Z1064 117),(R Z7048 u104 104),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2183 u98 98) u122 122),Z3515,(R (R (R Z5311 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z1365 u28 28),(R Z7322 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2293 u76 76),Z3824,(R (R Z5679 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18020 ok18020)
