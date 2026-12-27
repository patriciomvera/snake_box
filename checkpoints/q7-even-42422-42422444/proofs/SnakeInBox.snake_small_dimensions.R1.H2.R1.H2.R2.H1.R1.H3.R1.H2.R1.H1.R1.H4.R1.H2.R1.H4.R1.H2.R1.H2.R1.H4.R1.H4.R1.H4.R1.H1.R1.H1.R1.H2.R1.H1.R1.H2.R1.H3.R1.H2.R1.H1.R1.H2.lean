import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s13096 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 909818391173873702) (lf 90117) (lf 90117)) (lf 106115691389089) (lf 3211583) (lf 963870381587251254)) (node (lf 385055) (lf 44535388921925) (lf 1138728) (lf 101165136265224)) (node (lf 6375612447) (lf 1826977) (lf 109956263641112) (lf 7231979437793722482700)) (node (lf 4228243499) (lf 1693419988264583272) (lf 737364) (lf 7010510430214329516058))) (node (node (node (lf 1335443) (lf 107764488208452) (lf 1335443) (lf 1335443)) (lf 1613893) (lf 3211601) (lf 1116992771199762486)) (node (lf 1319057) (lf 5839167571) (lf 136348502523944) (lf 101166210138120)) (node (lf 1318945) (lf 15369781412) (lf 622632) (lf 828753600833699860)) (node (lf 12349489300) (lf 3514795) (lf 1116992771199516712) (lf 7453232291282698944544))) (node (node (node (lf 13221666949) (lf 891817186803892286) (lf 13221666949) (lf 13221666949)) (lf 963880284776317062) (lf 3506533) (lf 900825483691229248)) (node (lf 1237015) (lf 119311441748119) (lf 117656804606038) (lf 972881979022753800)) (node (lf 55528357437477) (lf 1663147) (lf 109963377180726) (lf 7010483406417541988374)) (node (lf 9076653869361651925158) (lf 3260687) (lf 136347495596072) (lf 7453250307880231714852))) (node (node (node (lf 1138699) (lf 972886377069412422) (lf 1138699) (lf 1138699)) (lf 57729796874309) (lf 3375485) (lf 9150611991234194735176)) (node (lf 48929945346057) (lf 66526426865689) (lf 109955994943512) (lf 118754235842568)) (node (lf 57727112241161) (lf 958565) (lf 12885639232) (lf 7453340372176197894166)) (node (lf 35738356244535) (lf 3277089) (lf 7896107278036934131756) (lf 882806693175001126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7231979454286396899370) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1597507) (lf 3375425) (lf 864791189114060854)) (node (lf 1302673) (lf 44535388872717) (lf 1106004) (lf 82470351585288)) (node (lf 4228112407) (lf 6913040483) (lf 1117002666804314136) (lf 7453376395475658784780)) (node (lf 1581201) (lf 16712122584) (lf 15301640282) (lf 7453250302382673575962))) (node (node (node (lf 872488965) (lf 108864000032838) (lf 872488965) (lf 872488965)) (lf 125357748953282) (lf 3391829) (lf 105558217064506)) (node (lf 1812127763) (lf 14430134467) (lf 1026920779927552054) (lf 999890383049900040)) (node (lf 12953329823) (lf 66527500755045) (lf 16643981352) (lf 7231979442191768993812)) (node (lf 1499191) (lf 3211529) (lf 136347495383080) (lf 972878685319921696))) (node (node (node (lf 319495) (lf 909831585313407038) (lf 319495) (lf 319495)) (lf 1646665) (lf 3391859) (lf 105558754033728)) (node (lf 84023517546408279781031942) (lf 122609976533143) (lf 1117018061242564708) (lf 972885277557686280)) (node (lf 15369347237) (lf 7315497005) (lf 136351656640566) (lf 7453223278585886048278)) (node (lf 12953526455) (lf 3162391) (lf 1117018059967332392) (lf 7231979450987862016036))) (node (node (node (lf 614411) (lf 999910174259544138) (lf 614411) (lf 614411)) (lf 57729259970569) (lf 3473789) (lf 125351037190220)) (node (lf 1269787) (lf 136903762043081) (lf 94563100622872) (lf 7453160222693544607756)) (node (lf 10994466657705893576714) (lf 8121147495) (lf 13422395464) (lf 909809593470238742)) (node (lf 4228341815) (lf 3260711) (lf 963864884029259820) (lf 972878685722574886)))) (node (node (node (node (lf 1335429) (lf 7969903260431649685546) (lf 1335429) (lf 1335429)) (lf 97322144410151951708749891) (lf 3547567) (lf 864791190858891318)) (node (lf 1140957193) (lf 5302214727) (lf 100064886702120) (lf 855771894291628040)) (node (lf 12819112095) (lf 1859779) (lf 125351037141016) (lf 828744804740546580)) (node (lf 1466531) (lf 892989) (lf 136354743648356) (lf 909811792493494298))) (node (node (node (lf 1409392645) (lf 111063023288394) (lf 1409392645) (lf 1409392645)) (lf 125357547602052) (lf 3391835) (lf 105559961894970)) (node (lf 14161191059) (lf 12544308436063486623764) (lf 125353654517818) (lf 108863999754248)) (node (lf 2886000675) (lf 66527500754985) (lf 109962706092076) (lf 8191264177221939052564)) (node (lf 11437512784544503578646) (lf 3326217) (lf 1116998268757737512) (lf 909815091028377632))) (node (node (node (lf 1630343) (lf 7969885260326791331908) (lf 1630343) (lf 1630343)) (lf 40136939708425) (lf 3375481) (lf 105559962058816)) (node (lf 963857191810515078) (lf 48934106603593) (lf 12885426200) (lf 972886377069330440)) (node (lf 88858040197222780681601030) (lf 13651122103079349665842) (lf 688186) (lf 7010510428015306260502)) (node (lf 136352328261814) (lf 3293463) (lf 8412535047308448284716) (lf 7453376408669798318116))) (node (node (node (lf 1663115) (lf 118754235842640) (lf 1663115) (lf 1663115)) (lf 57730333745161) (lf 3539327) (lf 125351171489882)) (node (lf 85232590957989897410068490) (lf 52232909840411) (lf 100061195714584) (lf 7453205258689818394636)) (node (lf 1417261) (lf 974935) (lf 13422608456) (lf 972859989864153110)) (node (lf 12886466742) (lf 3244331) (lf 1116987273641558060) (lf 7453340380972290916390)))) (node (node (node (node (lf 1597575) (lf 909831590682116158) (lf 1597575) (lf 1597575)) (lf 15235326147) (lf 3342663) (lf 1026920777310109750)) (node (lf 5435957257) (lf 12396576851988690042896) (lf 9060384808) (lf 909817289648668680)) (node (lf 12819095703) (lf 107598678076773038304280612) (lf 6845841432) (lf 828750302298767380)) (node (lf 12416606373) (lf 3162371) (lf 1026915279751708712) (lf 972862188887408666))) (node (node (node (lf 10000375941) (lf 7969876249829001691198) (lf 10000375941) (lf 10000375941)) (lf 56630687899719) (lf 3375461) (lf 125351037075514)) (node (lf 1220629) (lf 52232775721031) (lf 105562445234240) (lf 12348882952)) (node (lf 15235063971) (lf 57731139051561) (lf 11543560236) (lf 7010456384819777716246)) (node (lf 105015777091735) (lf 3293453) (lf 1117002666804314152) (lf 828753601907441700))) (node (node (node (lf 79791760533807327459983364) (lf 972885278631592004) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 57730333745223) (lf 3506553) (lf 963880277192114248)) (node (lf 13745439023113) (lf 48934106505241) (lf 15301640216) (lf 999910174259494920)) (node (lf 100066766635142) (lf 1859763) (lf 16643981370) (lf 7453250300183650320406)) (node (lf 4362575931) (lf 3277083) (lf 7379562415175108132908) (lf 7010528451209908797478))) (node (node (lf 79174300680324) (lf 14497161412) (lf 9328607256) (lf 909804095508938760)) (node (lf 1302559) (lf 12913148743045081579550) (lf 109955995090968) (lf 7453250294686092181516)) (node (lf 95119232770189) (lf 16712130743) (lf 15301640268) (lf 7453223280784909303834)) (node (lf 1581121) (lf 3408183) (lf 9150611975841031946284) (lf 882796793409601574))))) (node (node (node (node (node (lf 155653) (lf 972868785957175334) (lf 155653) (lf 155653)) (lf 12953575585) (lf 3244351) (lf 1026920777309962294)) (node (lf 81605370723245044590002182) (lf 44535388921869) (lf 11543863340) (lf 855766396733407240)) (node (lf 2080595991) (lf 14967054497) (lf 109956800512024) (lf 7453340366678639755276)) (node (lf 4228243495) (lf 1693419988264583256) (lf 15301640276) (lf 7305658335394219212826))) (node (node (node (lf 1597587) (lf 107764488405060) (lf 1597587) (lf 1597587)) (lf 46734412128323) (lf 3244369) (lf 9150548930943806783542)) (node (lf 1204243) (lf 6107603027) (lf 136348770959400) (lf 855775192826560520)) (node (lf 10625612834976808763408) (lf 15369535652) (lf 737320) (lf 7453232284685629177876)) (node (lf 101167016476820) (lf 3547567) (lf 105557411708968) (lf 7969741125347505913888))) (node (node (node (lf 13221798021) (lf 909831583702794302) (lf 13221798021) (lf 13221798021)) (lf 109964519030918) (lf 3285391) (lf 900825484228100160)) (node (lf 47832447000599) (lf 122610110881991) (lf 117657073041494) (lf 104460584468488)) (node (lf 11611185315) (lf 15168258218) (lf 12214435894) (lf 7453205264187376533526)) (node (lf 9076626847213796245654) (lf 3293455) (lf 1117010363385823272) (lf 765702103586127908))) (node (node (node (lf 106507) (lf 108858631127110) (lf 106507) (lf 106507)) (lf 44535120437257) (lf 3391869) (lf 1117002666804559944)) (node (lf 18143619751945) (lf 66526426767385) (lf 6845431832) (lf 7453151215494289850380)) (node (lf 57727112224777) (lf 958549) (lf 125357211287616) (lf 8191210135125922136086)) (node (lf 4362592315) (lf 3162407) (lf 8412616112101741101100) (lf 891813892429758502)))) (node (node (node (node (lf 1106053) (lf 7453340383171314171946) (lf 1106053) (lf 1106053)) (lf 4765294659) (lf 3408193) (lf 864791189650931766)) (node (lf 1302667) (lf 5436465227) (lf 15301959780) (lf 747682203089190920)) (node (lf 6375596055) (lf 6913024067) (lf 6040420376) (lf 909804095912099852)) (node (lf 12886311056) (lf 16712122552) (lf 835674) (lf 909828290133966874))) (node (node (node (lf 1409359877) (lf 111063023091786) (lf 1409359877) (lf 1409359877)) (lf 109964384813188) (lf 3473749) (lf 105558753935418)) (node (lf 10134659219) (lf 14430134419) (lf 100064887095350) (lf 909820588183601160)) (node (lf 105563922088080) (lf 57731273498697) (lf 100067101294636) (lf 7453340371076686266388)) (node (lf 34638307581975) (lf 3227913) (lf 105558753935400) (lf 7231979448788838760480))) (node (node (node (lf 581639) (lf 972881980096708670) (lf 581639) (lf 581639)) (lf 44535120453701) (lf 3473779) (lf 963875879145603136)) (node (lf 118209782145171) (lf 9076798002144061571222) (lf 136348770959462) (lf 107759119400968)) (node (lf 15369281669) (lf 974947) (lf 12885426234) (lf 7969732112650693017622)) (node (lf 16711622839) (lf 3211543) (lf 136347495743528) (lf 7453340379872779288612))) (node (node (node (lf 1155211) (lf 8191327257303536304202) (lf 1155211) (lf 1155211)) (lf 57730333810761) (lf 3506557) (lf 1117018059967332428)) (node (lf 32437673615379) (lf 16711885001) (lf 100059450884120) (lf 6125012663782550487052)) (node (lf 10994520702001000833034) (lf 8121147479) (lf 13422461000) (lf 7969903249436533407766)) (node (lf 4228341791) (lf 3309863) (lf 94564040409132) (lf 999900283486847014)))) (node (node (node (node (lf 1597573) (lf 8191264189316566958122) (lf 1597573) (lf 1597573)) (lf 13356277955) (lf 3457347) (lf 900819986133090358)) (node (lf 2214731789) (lf 6375989323) (lf 109960223064104) (lf 909815090625380360)) (node (lf 14966595743) (lf 1876069) (lf 136347495596056) (lf 7453160227091591118868)) (node (lf 1466515) (lf 208914994790460) (lf 16643981414) (lf 7969903251635556663322))) (node (node (node (lf 2483134469) (lf 12348883024) (lf 2483134469) (lf 2483134469)) (lf 125357748953220) (lf 3277151) (lf 963880277192015930)) (node (lf 10403111059) (lf 12544308434414017740820) (lf 9328967738) (lf 111063023042568)) (node (lf 11208532131) (lf 57731273269289) (lf 11543412780) (lf 972858890352525332)) (node (lf 11437512784544503480342) (lf 3178765) (lf 963880277192015912) (lf 7969903254934091546656))) (node (node (node (lf 22541666230281) (lf 891820485338775620) (lf 22541666230281) (lf 22541666230281)) (lf 48933703852103) (lf 3408249) (lf 1116998268757901376)) (node (lf 963870385950048390) (lf 66526426882133) (lf 13422362648) (lf 108858631045128)) (node (lf 88859811084653856798556166) (lf 2023651) (lf 737338) (lf 7453232285785140805654)) (node (lf 34638576050203) (lf 3162395) (lf 9150404810258172526636) (lf 909817291662245924))) (node (node (lf 9887652990688889487364) (lf 119310502125765) (lf 1138712) (lf 1117018059967348836)) (node (lf 10604470410) (lf 1558295504352788506) (lf 963870381587218456) (lf 7453223273088327909388)) (node (lf 33538124898341) (lf 974903) (lf 136352864600136) (lf 7453205266386399789082)) (node (lf 12886466718) (lf 3260715) (lf 1116987273641623596) (lf 7969849215037097885734)))) (node (node (node (node (lf 1204363) (lf 104465953325118) (lf 1204363) (lf 1204363)) (lf 13624729795) (lf 3162443) (lf 1116992771199696950)) (node (lf 5436088337) (lf 12396576851988690042896) (lf 117656804573224) (lf 972867685371379720)) (node (lf 14966579351) (lf 107598678076773038304034852) (lf 11543085096) (lf 7453205263087864905748)) (node (lf 12416606357) (lf 3293443) (lf 100059450884136) (lf 7453223284083444187168))) (node (node (node (lf 11074117765) (lf 882809987549134910) (lf 11074117765) (lf 11074117765)) (lf 47834057990211) (lf 3391845) (lf 136347495596090)) (node (lf 1243006692703223812) (lf 52232775720983) (lf 109960491647048) (lf 882809985133166600)) (node (lf 12013854883) (lf 66527500509225) (lf 136350985551916) (lf 7453178242589612261398)) (node (lf 101717107859607) (lf 3162383) (lf 125351037075496) (lf 7453232293481722200100))) (node (node (node (lf 79791760605864921497911300) (lf 909835981749305414) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 48933166964745) (lf 3539321) (lf 1117002666804412488)) (node (lf 48929945346069) (lf 66526426882073) (lf 16643981336) (lf 111057654333448)) (node (lf 12215181446) (lf 1728691) (lf 109964048269376) (lf 909828289865531414)) (node (lf 4094124077) (lf 3293467) (lf 864785691555921964) (lf 7453250308979743342630))) (node (node (lf 94567664820362) (lf 99739700883462732043010058) (lf 125353654517784) (lf 101165002031112)) (node (lf 2214846491) (lf 14967038111) (lf 900825483422728216) (lf 882806691430170636)) (node (lf 11611185293) (lf 16577650871) (lf 835660) (lf 738675008263716890)) (node (lf 175926223028284) (lf 3424567) (lf 900819985864540214) (lf 909818389563260966))))) (node (node (node (node (node (lf 286725) (lf 999890383721447462) (lf 286725) (lf 286725)) (lf 12953526433) (lf 3277119) (lf 100062403706934)) (node (lf 1187979) (lf 59928551710789) (lf 1138746) (lf 891795194289242120)) (node (lf 4228112411) (lf 1777825) (lf 963880277192015896) (lf 855760901994168332)) (node (lf 1581229) (lf 1693419988130267224) (lf 835668) (lf 7453232287984164061210))) (node (node (node (lf 1597603) (lf 909835988728627270) (lf 1597603) (lf 1597603)) (lf 55531042054213) (lf 3342673) (lf 1026920777310224438)) (node (lf 1543675923) (lf 5704933443) (lf 100064886734902) (lf 891803990382395400)) (node (lf 1297054836638023696) (lf 57731273252903) (lf 15301640232) (lf 7453250299084138692628)) (node (lf 11946721428) (lf 3383707) (lf 125351036928040) (lf 7453250305681208459296))) (node (node (node (lf 73735) (lf 7969903271426765963326) (lf 73735) (lf 73735)) (lf 117661167575174) (lf 3482023) (lf 7896107289032050409536)) (node (lf 84022336846697872777953286) (lf 122610110881943) (lf 117657073139798) (lf 891820483057057800)) (node (lf 15369281699) (lf 7315693645) (lf 12214550582) (lf 720658410730946582)) (node (lf 9076653869361651826838) (lf 3326223) (lf 125351037190184) (lf 909828290805055524))) (node (node (node (lf 221195) (lf 972886378143219782) (lf 221195) (lf 221195)) (lf 57730333745221) (lf 3416479) (lf 125351037141068)) (node (lf 48929945329673) (lf 14564384969) (lf 94561892663320) (lf 5682272791614206427148)) (node (lf 1400875) (lf 2023543) (lf 12885737536) (lf 7453367393773962166294)) (node (lf 4362592311) (lf 3211559) (lf 900814490319781932) (lf 909828290939273254)))) (node (node (node (node (lf 1138821) (lf 7453376411968333201450) (lf 1138821) (lf 1138821)) (lf 5033730115) (lf 3440961) (lf 7896071254737473241142)) (node (lf 86871083401350) (lf 5436465223) (lf 16644104312) (lf 909811792090447880)) (node (lf 6375858207) (lf 1876195) (lf 117653516222488) (lf 909804097522712588)) (node (lf 3959873587) (lf 136905708208312) (lf 16643981402) (lf 7453340374375221149722))) (node (node (node (lf 2483101701) (lf 972888582535184458) (lf 2483101701) (lf 2483101701)) (lf 1026930679425286276) (lf 3490133) (lf 963875879145439290)) (node (lf 10403094675) (lf 117661905731730) (lf 105562444922938) (lf 104465953177608)) (node (lf 2617548835) (lf 57731273498665) (lf 11543199788) (lf 909808493958610964)) (node (lf 11437260579116744491030) (lf 3260681) (lf 1026926274868150312) (lf 7453340377673756033056))) (node (node (node (lf 1237127) (lf 999903577860980798) (lf 1237127) (lf 1237127)) (lf 48933166964805) (lf 3539315) (lf 105559156752448)) (node (lf 118209782210711) (lf 9076798001593970114710) (lf 327704) (lf 909835981346619400)) (node (lf 1026915284114751620) (lf 974899) (lf 13422362682) (lf 6272640665065582018582)) (node (lf 136902151184567) (lf 3227927) (lf 7379517379178834346028) (lf 7969849213937586257956))) (node (node (node (lf 1269899) (lf 972888577166475338) (lf 1269899) (lf 1269899)) (lf 48933703852041) (lf 3359103) (lf 1026938369496236116)) (node (lf 10404224882845061103626) (lf 136354006221000) (lf 864791188308672536) (lf 7010456379322219577356)) (node (lf 10994520702000933650442) (lf 8121147447) (lf 117661166649416) (lf 8191264178321450680342)) (node (lf 96111964126363120197550110) (lf 3162411) (lf 1026915279751970860) (lf 101166210678822)))) (node (node (node (node (lf 1138823) (lf 909820590197129258) (lf 1138823) (lf 1138823)) (lf 13624713411) (lf 3211591) (lf 7896107283534492270646)) (node (lf 5435957261) (lf 6375989319) (lf 109955994943499) (lf 87967909806088)) (node (lf 10671579287) (lf 57731139018789) (lf 1026938369496236056) (lf 675621314945531924)) (node (lf 12282388643) (lf 25636552766) (lf 900814488306286632) (lf 8191264180520473935898))) (node (node (node (lf 4630618117) (lf 118759604682840) (lf 4630618117) (lf 4630618117)) (lf 47834058006599) (lf 3318163) (lf 1026930672914726970)) (node (lf 12013756563) (lf 12544308436063486509076) (lf 105562445135936) (lf 12348686344)) (node (lf 11476967587) (lf 66527500738633) (lf 11543461932) (lf 6051225692985136201750)) (node (lf 101717107957927) (lf 3195149) (lf 1026930672914726952) (lf 8191264183819008819232))) (node (node (node (lf 40134926082057) (lf 972885277557784644) (lf 40134926082057) (lf 40134926082057)) (lf 57729796874311) (lf 3424633) (lf 1026926275002662976)) (node (lf 963870386419851398) (lf 48934106603545) (lf 622616) (lf 111056043720712)) (node (lf 100066766635142) (lf 2023603) (lf 15301640250) (lf 7969741119849947774998)) (node (lf 32439015923739) (lf 3195163) (lf 94563100737580) (lf 972867686445547556))) (node (node (lf 9887797105876965343236) (lf 13490503876) (lf 9060024344) (lf 909820591069544490)) (node (lf 10403070090) (lf 6376087639) (lf 1116992771199516696) (lf 828753600296828940)) (node (lf 24741897609229) (lf 7986798647) (lf 688204) (lf 6125057707475405668378)) (node (lf 105565935550622) (lf 3309867) (lf 9150548925446248644652) (lf 8191210143922015158310)))) (node (node (node (node (lf 1335435) (lf 104465953521726) (lf 1335435) (lf 1335435)) (lf 14161600707) (lf 3195211) (lf 963870381587464246)) (node (lf 10805715085) (lf 1513254010252492816) (lf 125353654517800) (lf 999889283538255880)) (node (lf 14966841503) (lf 125909316706469) (lf 475176) (lf 720657311219318804)) (node (lf 12416491669) (lf 3318163) (lf 864791188308672552) (lf 7969732118148251156512))) (node (node (node (lf 13221601413) (lf 7453376422963449479230) (lf 13221601413) (lf 13221601413)) (lf 56630687948871) (lf 3424613) (lf 125351037190202)) (node (lf 10182981044251920580612) (lf 52232641372183) (lf 109960491745352) (lf 891817184522125320)) (node (lf 15235080355) (lf 1859787) (lf 12214288438) (lf 8191048005539336503318)) (node (lf 135802102669463) (lf 3211535) (lf 6845726760) (lf 8191102056431446442020))) (node (node (node (lf 79791760605869319544422404) (lf 7969903275824812474438) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 57729259986953) (lf 3187075) (lf 9150548940839411433544)) (node (lf 18143619768329) (lf 66526426865737) (lf 3892641816) (lf 118753162035208)) (node (lf 22542605918217) (lf 135255098540210) (lf 12885524544) (lf 972878684648833046)) (node (lf 4362575917) (lf 3211553) (lf 900814488574951468) (lf 8191120071929467584550))) (node (node (lf 253969) (lf 12175256455500754599946) (lf 9060532248) (lf 909808493555515400)) (node (lf 2214846487) (lf 14967029918) (lf 105558753935384) (lf 909828289194442764)) (node (lf 95119165653132) (lf 2039929) (lf 16643981388) (lf 6272640667264605274138)) (node (lf 1441187619047702560) (lf 3522871) (lf 100060658876470) (lf 7969903258232626429990))))) (node (node (node (node (node (lf 286739) (lf 909828291207708714) (lf 286739) (lf 286739)) (lf 106115624272032) (lf 3350935) (lf 7379562420672666271798)) (node (lf 1187975) (lf 42336231399437) (lf 13422878792) (lf 909809593067159560)) (node (lf 6375596059) (lf 14899937440) (lf 109958008471576) (lf 7453367388276404027404)) (node (lf 1417361) (lf 136905775325369) (lf 16643981396) (lf 8191102050933888303130))) (node (node (node (lf 7158066364012550996100) (lf 108863999836230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 55531042086981) (lf 3375445) (lf 900825483422728250)) (node (lf 1812111379) (lf 6107619411) (lf 100064886997046) (lf 909818389160312840)) (node (lf 1297071879269629976) (lf 56631493189671) (lf 835624) (lf 909828289731313684)) (node (lf 12349374612) (lf 3178761) (lf 6845579304) (lf 909828290536620064))) (node (node (node (lf 188423) (lf 8191264200311683235902) (lf 188423) (lf 188423)) (lf 117661100425350) (lf 3359091) (lf 8412616123096857378880)) (node (lf 84023517438318590189256710) (lf 119311441649815) (lf 125353654534244) (lf 107757508788232)) (node (lf 11611185285) (lf 7315693613) (lf 125356540198966) (lf 6125057705276382412822)) (node (lf 9076653868811560468630) (lf 3195157) (lf 125351171489832) (lf 101166076461092))) (node (node (node (lf 352267) (lf 972888576092667978) (lf 352267) (lf 352267)) (lf 48933166948361) (lf 3441021) (lf 1117010363385823308)) (node (lf 48930482233353) (lf 16711885015) (lf 900814488306286616) (lf 6124994649384040972300)) (node (lf 90067113590792198824411146) (lf 991351) (lf 136352327729216) (lf 7453376400973216923670)) (node (lf 34638576148511) (lf 3227943) (lf 94563637755948) (lf 101166210482214)))) (node (node (node (node (lf 1204357) (lf 909820588586516522) (lf 1204357) (lf 1204357)) (lf 5033746499) (lf 3522881) (lf 8412580088802280210486)) (node (lf 1187857) (lf 6376005711) (lf 16644137080) (lf 101165807435784)) (node (lf 10805829783) (lf 15369789635) (lf 6040485912) (lf 972854492306014220)) (node (lf 1499315) (lf 16711876792) (lf 15301656676) (lf 8191210137324945391642))) (node (node (node (lf 4630585349) (lf 999910180299456586) (lf 4630585349) (lf 4630585349)) (lf 1026930679425286276) (lf 3359063) (lf 1026926274868150330)) (node (lf 12013707411) (lf 12544308436063486623812) (lf 9328869434) (lf 107764488110088)) (node (lf 2885984291) (lf 66527500755017) (lf 105564659515436) (lf 7969903248337021779988)) (node (lf 11437512784544503578662) (lf 3293449) (lf 105559961894952) (lf 7453376406470775062560))) (node (node (node (lf 1368199) (lf 891820483728162884) (lf 1368199) (lf 1368199)) (lf 57729259987013) (lf 3252619) (lf 1026926274868314176)) (node (lf 819742003734659206) (lf 1777753) (lf 475160) (lf 108857020432392)) (node (lf 56628540153895) (lf 811091) (lf 622650) (lf 828753600967917590)) (node (lf 16711688377) (lf 3277079) (lf 819749695282135084) (lf 855774096133701668))) (node (node (node (lf 1400971) (lf 999910174930747466) (lf 1400971) (lf 1400971)) (lf 57729796874249) (lf 3383707) (lf 1117010363385823316)) (node (lf 10404369013426501148682) (lf 52232909905947) (lf 900819985864507416) (lf 7453178237092054122508)) (node (lf 94569476931722) (lf 974951) (lf 125357748158536) (lf 909809595080851478)) (node (lf 105565935550622) (lf 3195179) (lf 94564845715500) (lf 7305766428382346068006)))) (node (node (node (node (lf 1204359) (lf 972870984980430890) (lf 1204359) (lf 1204359)) (lf 14161584323) (lf 3227975) (lf 8412616117599299239990)) (node (lf 2214731785) (lf 44535523156041) (lf 109960491499560) (lf 101166075904008)) (node (lf 14966579355) (lf 107598678076773038304280644) (lf 1117010363385823256) (lf 7453178241490100633620)) (node (lf 12282388627) (lf 210014640521278) (lf 94563100622888) (lf 909811794104107034))) (node (node (node (lf 2483200005) (lf 7305793463174249873470) (lf 2483200005) (lf 2483200005)) (lf 56630151028807) (lf 3514795) (lf 5637767226)) (node (lf 7748434236364146507923) (lf 1761367) (lf 1026926277485690944) (lf 118759604551688)) (node (lf 12013838499) (lf 66527500738601) (lf 125355869110316) (lf 6125012669280108625942)) (node (lf 105015777091751) (lf 3244301) (lf 109958008471592) (lf 909815092638990368))) (node (node (node (lf 79790579942186610048679940) (lf 107759119499332) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 44535120453641) (lf 3449251) (lf 1026930672914759752)) (node (lf 18143619768341) (lf 66526426882121) (lf 688152) (lf 972888576092618760)) (node (lf 11208507526) (lf 1859795) (lf 835642) (lf 747680008495218710)) (node (lf 11584834534455804051498) (lf 3244315) (lf 1026915279751823404) (lf 828755801064947750))) (node (node (lf 774698310208405636) (lf 14497161414) (lf 100064618266648) (lf 909831586185822270)) (node (lf 86871821664394) (lf 6376087631) (lf 105557411708952) (lf 7453232280287582666764)) (node (lf 11611234469) (lf 16712130775) (lf 737356) (lf 7010501423015074758682)) (node (lf 12819284126) (lf 3359031) (lf 1026915279752085548) (lf 855775195645329446)))) (node (node (node (node (lf 1597579) (lf 909834889216999492) (lf 1597579) (lf 1597579)) (lf 15235342531) (lf 3178833) (lf 100062403919926)) (node (lf 1187981) (lf 1513254010118275088) (lf 9328967720) (lf 765703198936973320)) (node (lf 8191210140627843104918) (lf 15369781444) (lf 13422362664) (lf 7453223277486374420500)) (node (lf 12349489316) (lf 3350935) (lf 100062403674152) (lf 828753601639006240))) (node (node (node (lf 11074183301) (lf 7969885257028256448574) (lf 11074183301) (lf 11074183301)) (lf 98530627489893313900199942) (lf 3457381) (lf 125351171489850)) (node (lf 10000416900) (lf 103367511432038939215151126) (lf 125353654517844) (lf 909831583300042760)) (node (lf 1351717) (lf 1859755) (lf 105565330604086) (lf 828750302432985110)) (node (lf 7010591510958326464662) (lf 3244303) (lf 6845792296) (lf 7010528450110397169700))) (node (node (node (lf 79791760605869320014209030) (lf 8191264204709729747014) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 48933703852101) (lf 3219847) (lf 1026930673049174088)) (node (lf 48930482233367) (lf 48933972287513) (lf 105557411561496) (lf 6979977224)) (node (lf 57727112241189) (lf 991349) (lf 12885590080) (lf 7305766419586253045782)) (node (lf 1564735) (lf 3244321) (lf 900814489111822380) (lf 855785095410728998))) (node (node (lf 385041) (lf 13624688778) (lf 9328967704) (lf 81370839941128)) (node (lf 4228128799) (lf 1827033) (lf 963875879145439256) (lf 101164465651724)) (node (lf 3154468903) (lf 13872496543863466164312) (lf 14362001492) (lf 828753601236353050)) (node (lf 12953575609) (lf 3359035) (lf 100061195747382) (lf 8191264187117543702566))))))
set_option maxRecDepth 524288 in
private def p13096 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfcc1f088b4917306a40dc83cf0d0d22d645c81229157084c123489b822207ca406c05700521bf2385c13111521bce0a881a903dd11ae379819d0df911a6137870a88cf040c07083bd0e5e0a3c181873088cb084c1214463833a1a6222ec28d0f5d10de21b83f088af06e40f8444d8232117a222c11102550f3e44f83cf1139110e07d802b0b3910fe1378800887b04bc016816911ae015a019c033025e0ee603983b902d108661e5846f0175085e10c821706b90fa608383ba878f015c44d889c846b0f1c02b4009809205441f4839d087a0ebc1e180c9056e016c0048249046a0824120880c886f22dc44f4401825a0f721edc16d083210020e2c0a704f506fe0df835503890f6608683d884f706041ed42538132237207ec28f0539031607e80c482a705fc0a9423f84da094a02dc04500b5015e022805680bb011402e4059808a016202fc04500bd03b603280ec82a301240a8416980ce05a2039c06300e5012e025823e81df019407740c9808e0322063c047018d01a6034827a80eb018c03a42b586c60ad2159c36305650ac61b182b082db019c0b6427d80d209f21c0c35f07010e161af8384855f0d8c157431b86c20c6a18bc361062d0c661b0831887f7115c1fd441b88ca11321ddc45d07750e6622e83988823117420d440f8822103a216c437085908462228210884b111421f4407880e1092219c44308650f8622183e0872711ac1c9444d88c60e4a225c4690725104e233839286a311341a8439b88960d42108c413042100261cd800887330e64004459d812e01142ce41ed83a604140c081ec913f0124470489d8152011c4554159809e05620abc04f02ad056e027815a82df01bc0b740cf809a033a06ac04d01a901e6035807880ef01ac03b407b80d601ea069c04d01a5034602680d081eb01b407a424580a2091243ac21b0481167645a805688db043c22fc04d113d113e026810f0146033a1eec19d0f810ba617483770711028e05183db80ce04140e983da87ab019c1f083dd0886117c1f983d511b10fd6032810503a602a40c1813107b705b41ed83f487bf041402481ab11910eae1d5844f07be0492201c19d0f9503c603280f082d706743dd403b80ce01ac0b6816b025e05c401d87ba87b30bd417b846c848f014412340f181e205b446283d887cf060c0248105113a21d41f3844f080510d63f281ab0eb50f4e22e83d2818b029406b80c487df043c04643c187de05b2041c3c101050f5e02483d687b710d41ed80ec8b37166c2ce48e58a7a07942a548e386be0e8a470c17f10e9107622f841c91bf081409548dd84c60a6246dc1ab07d523660b6800701d9235e45783f0877f0efc0414897912e020a1dfc3bf115e016a46ac1e10245234e457842287770eec04148d184ae0a72224c46508920d422cdc1e30b3518060f28600916301140ae802d00ad22760e981ec87d70114458843507d605440038005113922c602283af07a222c2202c4430809233e0b8818a87af02a4081806703a606ac07688c9079a0f5a466c43507e922f60dc88bc9197013408d82c501a121e60558878877b0ef404148a783a6020c45380ec878f0f1c05d48b5916a048a1dbc8af076d232605480c482cf019c0b348bb86be22ea463c1d903c607ea462c44307e50ee61fa84350771230e04f817b03152306035809f02f600ea45fc3810726114c232846287070d7c15182e1070522f60ff81f091770d9c1c0443188ca10c222ac3cd07e110a622b845487870f0c04143ff88ca10a21d2c1fb074a0ffa43dc32910f5229604e8154878f0f1c22f83a890f3013408c887887df020c45283ee87db11741f648b983f207c245bc44f07cd22d61ef88af889e0eaa236c047010622bc06443b588be0ed2230c39308c211b2223c31906a2111c21c403b807601da0a9c067009204c40a9816907ca106622f83ee878b01240a9439f8832020c1cf83c491670efc0414417889e105a0a9c13102a522c602b800301890f3622783cc915f0f3422783be82ab01ac0aa43c988ba0f22456c44307b122660d481f087c722641f148ab82060312454c45d07c5229e1ea88a588be0ef2451c111040607ca44bc897078503ce03680f2914302240c5489f8156033a1e7c3cf08860fa244ec0c500ae226e1e4889988ba0e9a237c45f078d111e2378446912f05441cec39d07d521e60dc80ce840306e410081f090eb04c40a84155807201da099c04f0266055222cc1cb07150ff6027813302ad0dfe1b3839510ea0dfa07bc06d01ed0e8e1b3887887430e8c1fe413d827604f41ae4383856210b41c183a108b110260c781a0826f04dc01343a5874a102244ac373072d224e20483f788de0fda448c35f0705109e213842f88de10ba447c1890119223606182be91170dcc0f281ae9113003c011822a910f086c13f425984b21b7412a86d084b3094c36f82590d9d094e13582530da5090e0288242887b110c1e74139872610f422b8466826f04dc09c835c84830144120488580a20e241bb8246816302c41564883815602fa440c2eb071d09fe038827e90ff0aa4155835b10fa067a205c39303f6118c232840a90fb052c0a2802688c311bc230487b86be0e0418c84530877119421d4879870221de1ca887588a221ce237846c86d70d7c1b582db0705075e0c681e103b2075a1bfc35f06fd) (ReplayFast.packedGroup 6 0x163558003807602940028003017a1bbc111802900ae0e9c3c5813102fe0fb40b4817103fe228438540bd800602f40ae87790f1607fc46140bd80061e2c0bf81ff11861de445880bd074e03e438540bd82fe019c02488b1074e0eec3858905023a1e52001c12302c220c400180f903fe02f444e8800817b07fc00180fb0206048c0ae80bd0142062c0b88457026205fc1dc86e8817b02f445187a68247000c07d80f903ce048c378802900ae0e9c45488d7113d048e0f38153000603e40bf82030245079e00188a3013e01ac0f3880082a7000c08180fb01f205fc0ff870b074e22c402b8029005602f447386e8817b07fc461874904021e6a001c17f0262000c05e81611062054c04481eb83fe07ca0a9c1ff031605c41dc870c817b000c0a980bc82ab0a3c1dd40bd817a20341d683e10549054e00180bd02fe080c08881238e160e9c40640bd826205fc0aa816902e207fc45e818b01121c2c0f783a70352015c1e780290dd1000e4518003075a0f840a9815d017a07e40ff81230f4d054e00183a7075a0f84454889f0352054c45a87a683cf013408c808c82a7000c1d3817f02620fb40b48171013e07fc0c540039162000c05e81ff03cd000e458805700be000c015815303cf23043e241538492027c0bf813100ce01240ff88c303161c7c0b8887902d2054c3a483f108320f341de80c7046e0adc12287d0817b058405e4005814a00ec0bf8131000a1e340f3821107360e9c1f681eb02d90e6e37780290446015a108c0a5000a00ec0f3878d04461bbc014817f0262055402b816d074e22a444f81e10f1608442ce87728423081426f41e78f1a084411181e7074e22c41db41e782fe04c445483ed113e079c0b642118f1a08443b9839b02ba0ede460877887371e2c0bf813107360e9c1d688a907da0f8444f88d502d90e6e45880570ef200ac0ce871684231e2c108822382c21e5a108c09f0f1a05fc46d81730e750016052803b000a027c05082110e06088c0b08848873300a4131828900b20c2e1db8074844720640bf803311da1f2a108c43f02fe04c40e9816d07e6055445683e102ba23ec0538223061604943cd4005814a00ec002816104220414424435180b208ee1d8840705390846052803b000a0584424803b014a00140ae816102fe04c40e9816d07e622b41f0821104761f4c185c19d054b04943d3423b91f6029c111c1250e35084601d817f0262074c0b683f1079a0f7c05280050422088c026810f08f20232111c15d0e9206743ad421181d623ac0b9c10f11bd03ae0e28712817b230c3e94005814a00ec0bf813100ce012411d80c1000a041421f867702e61c0c0148057074e0ea445483ed076a11bc44f83c502da06a41ba81d501d611b403a83990e560c2c05e82a504460e6c1088325109105ce0828677087e05fc098806700922314452872b014e00ac02b83a7075222a41f6839908de227c1e2816d06160dd40ea80bd054a0d441d081b082ab05fc033804907e2106445788b7077a015c02f83c5005e00a412482370e0e119438440058076029411d8005103200140aa80c1046a1cac26f840302fe04c421e88b102e60e9c45483ed113e0f140b6837503aa06c41f3c89303f508d6053802b046905560fc83e702aa001438188f30f5905560fc817f000a1eb422181550e550f9e0fc8205103204c41f381a908da23aa11dc23b000a1d8211dc17f119e0fac0d58819015208ec3e588c10e0623b6476819d0e5508ee0bf83eb035604c40338049005a22c41d383c907760e640638209056e08ec123883c82ab0554462c17102f610f43e540a580760294462868c920b0a3c3c848c5918a02240f981ff0d65231646289038d0e22f435948c58d6607fc0bf813107ae1a4c46280c4843308641de40c5818a062a22ec45d0f612406186831e913b06e40f7480181f6040c3a146f382fe04c40338049116622dc37943d78222080c0bf813103de06a444e83cb0433062c20c80c582e205a2052c03b02fe029405088010d1902961eb868c806f01240628037014a086247fc2050f150f5e01d817f07ae200621f86bf0d26074c1ea812487af00ec0bf81310d7e074c13d83d702da029c34383f30cfa043c202880091fb206409888eb84f6029c39343ef809a0fba467c10502061d8221fc10501f61eb201dc7850d4e00ec37b88cf0f4203ec04880290ff610fc1d58058919f00ec37b88eb0d4e02841018091005223f41d483b5119e01ca47ec0590ff60c1413687fc91d71a9c3ed87f100761bdc04880290f0a23f41d38059087e1fea400c12b086b07e410281ed035211b421a403b8d4e00ec47f8163100100ee353878500761e84475802d11ff23043dd48eb812e03ec475400591fa0e9c02b8003000a09ea47ec1d303020f4c1f688fb000e05b247dc1d3020a03b201dc09f0f0a1f6c01d87f111f3080c222403b8d4e23043dd802d013e06040e9803b07e222bc02b88f781321fea057c0bf015e067a105c20b009523d610b822e91e700a42ce48f1861a0d0a477c093075a0f842058122806705d401943b9805202441dc48ed814e00a4048823491d70eac02b40bb814e02ea474c28900e9239e43c86e291c30eec1d3805b11bb09bc40a48c587e223141e681a911392366109822a91af06a40fb48c9851e0a3436c86cd023a014404648c581f6)) (q (ReplayFast.packedGroup 6 0x21e43c680ff01ce1e4c05588cb0f2a05fc098804900ce0a3c1e183bb073a233420f816d014e07a444f400580ba00cc003800302fe04c40248067000a01fc04480f90232047405180dd0eb6015c04140a380ce03ac3d38083878607fc062407f800a01fc0bf804900ce028c04180ab10f2034441787a710560394080828f058e0eec412841f04ae03f2041c17f0092019c400808301ba1da43ad80570eda07fc1dd86f3083e015407e40a3800a01fc05180ab10f2232c072c7a701ce20b2051c005010603740f5875a810707ac3d3400580fe05fc098804900ce10fc07280a3018202ac08d800510861eb433b884701ce0a3c42283c30776020c1ce88cd083e10cc0b681d5014e227c1e281a906ea06c406983f9056e0b1c17c883d05de0c9c22440a780aa0a72002c1310092001407780eb0352039c06980a7058e0444147829510b50446434828d10bd029e433828f10d5028e03f80e5087e05fc09880490146047c0e9800502da0fc445780a701ce03743b58769051a1d9c1618127022200bc12382130ec9049e0b0876e8223016c124824481db008c12340a78262029c3a140e5887e05fc098804900ce039405580cf01a206a407680ef10861eb442380e7051e21141dd82c7083e234441e40ef82fe04c402481d3000a05b41f883f3116e22b444f816101de0bdc43740ed887e232c16480ed000a1eb4073884481db11740738867051a2172072c43f02fe04c402480670146074c00280e500ae02a406e81ab01e20f643da40e58262028c21f8049000a03b407380dd0ed61da414680e50ecd03b63d88743051a03843d787b301cb0b0c17e40a38f5a03743b0407f809204c40bf80ed00fe22f421f80e501460012075c7b1051e1ed2051c1c500fe1c6c07580e70e5e028c46540ed8e4e038c3d340eb81d61cb2072c72b01c61eb203fc07f0e86038c389407f81b2037438d405d800e017447f80ed0142044408781130f1a1cec3ca890502fe04c402480670212086202ec003000e00cc02e88a301ca02840bf81310092019c07680f9021e044c093884300fe211a062c8cd0189049e0bf81310092074c002816d07e20f3445b8057015206ac06480f1113e0bd40b0886e81db028409540e582fe04c410280e51031017645188fd040a226c02e40eb851e1cc202ec0a102fe04c4024805d0142074c0b6841901da05cc07540ed80ce0364233872c80bb1cac06c81730ec1015e3b4828f0ed900ce003813100060174346869300ae1a3435986d501da1afc0bf8127013e00ca093c17f01f6049c019c6790066118a093c1ff02fe04c4024806700d6232410c40ed81f604c40248005051e0a3436c86cd07ea1a1c055811b05920342053c0a904f5015e349867d01ae240c02b405d8142001c0bf81310092029c34686d500ba04ac10186bf01cb074c1ed8434814f001c00186b30d1a081436a80a102fe04c402480670cfa015c45e86870206036c36b83030db201fe147821880bb03e408881130d7e01fc36c400780061e14353804500ba1e8404b80e301ce03743f287230ffa1d4c055887911961fc43ff8007051e1fea01dc21f043a0d72003c7a101f60014003803a80bb1a9c47b87e50d4e000c3c2804500ba1c8c102889b014e1bdc3f8816b030200ca053c20501422294222817b060204ac3f887bb0ffe03e43fd812f00ff0a3c002405d808a1e1405380d901ca1f943a987fd040a0c0c3fd87ff020e0a3c01d84570fe100ee0338181114d0016033818103a60f02001c003000a1aac01bc099101d0016001800501321e4400180050122025c03f808f007600dc378805d01da1c0c37e887907ae1ba2076c13103a605b41f883cd116e0f7c374846d0352227c0ae846a80bb01740b0870c80bb1b8c05380ed0e060444101802b0e160e9c02e84690e1903b6098827a806f000c0028097011e00ec01b812701da23e43d381ff10f21d0c44c83ce824f05740b087b7114a05ec3e940ed806e000c0028099012e00ec03f80ed0f5a074c26e40ed826222940b8816907e20f3445b889f035211b442183df0ed100de0018005006e026404b88a30f6102f610b822a806f000c002803b013200da05dc13103a6113c0b681a9086d00de0988843038a1cb2002c68d0006023c01d8005006e02f433c80930d261acc43c80ba817b1acc0ff88c30d3202f40af86da817b07fc45c81f0806f023c01b8679012602f434940378cfa1acc04780bd0d2607fc45e88c30d0e1a6444c8036817b1acc10080bb87ae1a1a002c003000a02ec33c80930d2502ee002803b000601f403f869302621afc0e9816d07e610141ea84dd017607b40fc86db02be230c34c40bb83ca049a002c03b000601fc047800480e7026c36a4005800a1aca02bc6bf038a19f2002c17302621afc34381d307be11540b640038076000c00280bd100e054c0ff81df0f1219d405d872510f21d6408180a903ce1be40148057078e0e9c1d481a907a60ed4039807501da076c1a488ef03de04443d241e78e4a21e43ac810303fe230c3e0802d11620f1c1d681a907c207bc08881250f4902ee0158057075211bc05d8788817b000c40380030076001405e815382c22052091c0a102e502f640581830f12041405e82350e4a137c26e81e107ba04b445883e302a102f60fc82050f4a1674221802d07ba1c92052c18f033d) (q (ReplayFast.packedGroup 6 0x78c275432f86f60cba1dec7d50dc2057440141b580e20ef209ac135056100d601a81b4826b0c3402b8134877b085401343b98386070408c80d08553086415441fd83b2078c0fe4135861a0d0c09a83a0876f093c36843b383c617ea1d7c21307350e661cc859a8747095413786b084330dec10c43a182de0d0a1cdc1910326009a0cac195032e009a1ccc1e503d2168a108c21109250cee1b3833a872f205c42581d30f310e4e0d381a5031e07421c2c1e30c010dfe020837f04550e0e31581e90c150dfe0c7821685c70634168c14f11150afe17182bf05be0b4427f42e38c96190c16c84fc857f13ec16a8644854f0afc15382df05aa197216ec2dd05c6143215fc66f0a260b6432d42a78a120b4428b40c186e203020f5c2f5054e22320b9c173072903062178873054e0bd415f8397018207aa116c043045a00940a6436988220eca1a6c37908b10cee43b889085530aa443e432f85520d72193c4e10a0e1424198837e862b0d1c20d42f9808608ba01ec22700790ad615a844085ef0c241b4887a80930d8c02442f385d60e2215ac42d05690bbe09c831885cf0cec19785c685930dcc0f2839484330aac1ae41ef83de0862111c41b08a622ea10ec211090d05b6194816c82d70cc40b541b184ba06c2100c21d040106d604a88e8827702541cc4117827606d207bc11701ed04560188222816702cc08a400581660012019c2c3006501f61968141068e01f20dac1b502b10ac61868320855f15440ec855e854b135c26982dd09b509660508306847f095c11441ef83de096210cc1ef0dbe08fc37041ef843207ba14bc345062d05b61b4830902da0e0213dc2a3055d08de1288856846b0ffc15742298452098c13488628447024c03a42118446084402882350d8a1b3c13086d2846b08d40d886ca846b093c12586de8467098436741b184aa06c2111c23304d2098c111805110c508ce111821100a208a6427826f10a5088e12e825704a2215c108c24904210806100885104e2214a100c26704010876128825d04b6216210cc25b04ae097443842118032002c115420184d221920f7c1ef04da09bc43241ef90c209c443141b1849e1b1a0a8c34702a1013602681b0839b0de40e6838a835b0ddc0d641ed85420aba0f5c1df038d079e3a5869b01ba1e720eac75501ba1e8a0d9c6b701be1a020d8c1b1036619ec02680d70d0106ce026868f036306c406e80e30e2106c638c80d90e7d06b60e7838a8357079444a817b83f605ce2078470822b045416380d082e3085413f40c9820602a4064416d88a610ec18b405786420c7c021805682d7053c3f64169830a04b20b3c07100de0d4c1a1415386420d640cf415182820c6a097c01d02b103f617380fc825b041c038800d00de0074478834306b205340cf412788a60e12083c107030a120a083c485020e0446038806f11e1041e08381cf091e04442408171003a00340a681270282122a093c06f0f85048e1af81e9074504460b8801d001a05340ac808b03ee0444091833703d21242091c1e90951044603787bf0fb2057c240410781e2073c247801d02e201c4035800d00de07fc478814d020e074c088811382261274194849e82270cc419b84c682231c140ba87ce820f05c400e800d029a0564035806d020e1244254833702821dea083c11102ea041c3bb41118dca1bac0d586ec821b0a8c158410985420b5415841078eea06ac39a410588c20e5207fc3a108b503f61bb838c81e3006c04580ce8093012415740ef84d2058c18a85b481d70284102818a81cb0284089808c81b705dc062c13502dd02ee02188f4814f0ddc1738388814706b41a681b281070a0c03a406985e201a203fc12f02ea059a03ec309063101de184844680e70d9c1c1405d8436090a02dc229002608ca02bc2150455014e1c48353064101262168392807b0ffc21d8317069e0aba01bc2a305e500ce10982730481002601e8078800f002408180068013002439c810b0f1d00260848105021a1cf2003c107020a1d8a002c115019d000e00180050fb61aac00387a501c6039c06e88070e4a20443ac800910f2202c0c180970f1203ec032804900661be4014880f0156232c409828f11c100ce43c880b03061e2407d80650092203c01c809f0156232c4098097051e0eec1d388dd00b600b43e0817b00ed001e40386ab006600dc003800982ba0f72003c0330d561e2402986f9005200243ac887908da202c0d48183033a1f040968151000e0f941ce83b5075e01d402d8297101d002635587890066014c37c8029040a02840328103015210040048445101500260c1800880a708140508065114a11140bd817310161f043ac88cf030604b401680a9001306ac00440338d561c9406c81230eb1001e03280490306041444b40058006001c002803300a6025c04c87b11056015c3b480e1060a219a02bc79102fe080405d8842806700cc00280730d2500ce3598005011e1a340b9800500e61a4c0198005000e1acc03e808f040a1a1c0548445060605fc09886bf0db2074c0d5816d01e20fc41e682f5019100ce0028007000600cc34986b300fa023c0bf8131040a1a1c36a86d70152025433c88a5088a05c435f8169060206ac1f886d9079a0aec06440338cfa1a1c06d86d6800b001c001803300ba00143b987910f16038c38b80dd0e76) (ReplayFast.packedGroup 6 0x40e005810283db002c1cf41b5801606d20b5c00b045d05a6005839a81cb002c07241678016223a0a9c00b10fd0236005808c804f002c013412782ce156a068c2270ad1021e0ec855a80a30d1c0b4404d85c20132027c337065216da026c03d024d006605580d08017021c00581cf043a002c175800b071a0d5411f81a0802f05240a9400b8016014400b801904ee09d416782e50442126423a849b05420dac11a84528033002c25040178422002e10e808700a2013c00c801700160b8c05f82cf05ca0c14156832f04ea0884158831d077e12340f6804d08fa05ac23b41ed83320d741b2889108a60ffc244827b03da1302197c0510032002c1ec4293839e0e3a043c0870316014400c8017001602fc10e82e305d609d4149823085cf0a3402542e380a209da06cc3450612036211fc017001602fa11bc237047e19cc19c8662847f0ccc1968660846f16e42e4832b0b95044608886df046e218a088c23f02221b4a0cac32f0329020e018808285bb0d7c45f406580ca0fa215cc2b90a520aee194852685730cb419b8592856b0ad415c84f505a613ca15cc2d505c2188a15ac4f10c3a0b6c310410f8232043c10388a0852f089c15a829685530ae415d875e84ab095433583490bf109561a383450be1028e1a38345014507860f083e705c5033626a834509b1032e17d80cc816f032c05b413d91ca078c0f4853e81f71c7406b874481eb0d6409e40b5816a03d2049c0fb012500f61a2803c8223095408842a781220f3a117c18f055107ae1b881ea826f08bc1534125866a0b9a081c03f026d024e04981248153040c054413986ea04e216bc279115609da111c35f04450a4e0a48392845f08bc16b82dc845f08bc16d82e10cb108be28182d30a09083e020822e83eb0f340fa413d827a070a0fac5df0b2a0a4c273815b03ea0d4c1bb8387064217842f285e305aa0cb41de41f58526073c2e6859502b622842ec820f06ae0c842f181f50bca07940a7832d0fed083e149819b041e0d74191830f0455083e2f182930b9a16540ad819b0bbe083c2f2814f065a1fe411385dc87b71e7c3a780dd0d410f360e580a4875f073c149c19f06aa0e2a0eec1dd0a5e076429641dd83ba076c2a5402180a20eba008c011004202fa107c04111e9060e0c1815d041d01a61498068807300e403c403b807609021e0c3850c190ece1a483450bed003e010800f029905863de81610d390e7e1cd81a4852f089c14b424b879a0a420e9c1d90aa5031e063824a83830d641a981c082ab074c0f281e909ed026e04d8154827b04f40ab4325812e039c02c42e9880e0a620d9c1d90365083e04c820e85b302841f7406780ce0604459411b82360342165c42305390af60cf8409053700fc05f41d783ae183c0f4862e83af07940f186028227075c0f2811284971ea434780e10e7d0336066837b0595091e021823084530a0414d41fd83fa1f1c3f6815d0d7107f60fe816102be1a5a0fec7b902c61a820e9c3c109d905ce1b78172839b07342bf82df0ad9073616c82d50ad506be0f283b2835707642a64169868a17720b3c1dd0a6104be27d81ab09dd044e0f186048223095c12586ca81e30ac406dc0db11e101861af840a800f04440898006803b11ec17084be800f001c00f801d014e091a00ec1670945005612e8228800f0074247834d090207f40b48015011602140978161039a07d4038806f00da001c3be87db0fb20bc425784b503c2129a003c169002a022c042812f02c20734078806d03ea001c022807100d601840e987850f061bac39b87810526097404882bd03020e7c0d741d381e205a404581f502c20054042812f00e2074c3f887510fde0bc415e825d09760ba426141cd811607d4037806d0fba1fd40e9878682d307340b442c9811607ca0b3c11109920cb4265401d82220b2400e834d099500761648167064a0074196834d09450076045801d099212c40e681f3096e078c0ab86a28593059c1ed8325095605a425c84b303ca0b240ec817a87b700740ac808b00de01b434f868b03ee1a8c0b481d383a612b40f284a485fb01c4037834283fb022c05382fc82cf07f41ee8167065a0cac1ed849682cf059c00e849d02ae1a940a781cb09510f76264832d09450f6e00f800d07b308c413a416782ce0e2a0fec4cb03fa131c24f833904ee12f20fec49f098e022c00d8339097a0ba406884c508fe1ac434280c3070e1164255417383c605cc0fe402f813200ba1ebc2e10a290f560ec81e103f50f4e1618874874b06440cf4195832a009a07fc1e906da0cc409c80ff117504e60a7813883af18c40f486108367075c0f083a4825f04bc04640c78366039c06e875c815302a406343cf8052016206ac11b01a9086e10d8246879b063c0e4803f03410f1605580d285370a2c14d40a38b2e0f342e785ef06620ccc196814f0be217742f682f305d217a444084e90186073c2ed8353063e08840f285e701460b541e283f8879b0f341a685f0879b165c19885ee878f0d6c1aa82ca877f07242044291839202920dac0430369083e02283be835f0a44107804a827306340d740d982720a5a06bc0d901ae1a521e2c3ff03d900be131802f00b10c561b083148787010444480be876f10ec18d422b808208aa10cc1930341080610086c9076e1b820cac19504310ace15182b28783)))) (q (q (ReplayFast.packedGroup 6 0x1760f8813d00b9013e2a084d30ae215b4027853082471f8c14a87ea821f051447140d986f2003a051c353014501ce0cb8072819b109c086400f831e003c20480cd02860292007c18f01b2068c00783fd0771036600880cd82ae08fc1dc40b786c2036203bc36100ed01ce15580b680c301840398329066e16f2039c07300c2043c4714073807a01cc030813f05ee15ea039c18502c101860308329066e149a030c06106da0d1401e813f0702114c21d831b044e0bdc2c24061807a04fc1b3834505ee0e0430f8453044e0eda01ec15d00e6048c1588061028a00f40b64061807a0ac4091829b03ae0182039c37d024600f41588583019a0e4c039858882db0a6c111415d807a0ac42b18123807a0574171815d0246051401e82ff009a0aba0aec15d0246063c2ba81a50aee01cc26a415d824605140ae4163828a088a091c03d02460b8c091803d02c607641578391044e05b42ab4163807a048c1578391044e05b42b24123824605ec0b18543066e22ec22d840f07aa153a091c03d02f618240b18337024618a20bdc163068a0cdc11141638a420aec0aec345044500f60c2803c82a3057416e403d852200f207ac2270635028e1ab80f4807b0ac4051803d066e0a9201ec0a302c605ec0c188bb08a610ec19781510baa00f417084e482a30544113854e82f7058c1b382dd068a0d1c2ea85cf01fe17ba0b1c367059e0b740b181230ba20d2430c40a382f606240518525065208cc2cf835f06ce07a408241638c720d242eb40a38146058a0c4c36711760b742298163062a0d142cb4183831203fc0d841638b320d242dd4161868a028c1a385cf024617520afc16102c6057c35440278306009a0cfc2d3048e06920c4c53d03b614aa099c15902660e9206cc22701b1013e061814f009d05fe2b381d90ab105d60c0817f0fe505761a580ae81c30ecc33440df81c2039c06f868281c31a44070874081bb1ca435d80e30f55035e06e80d70cfd054e1a48578829b053416d40d18ad603442b7414d829a1aec12e8836829b09a412786bc823b0864107405d829a047402e414d906e1aec12d8838823b099c12686bc821f043c0f481e50c51043e2fe81e30c1103f640487c902ea1c0206dc3c103d20e14316405180a2195c1a485e2818f0e0c0f181e50bfd02be1b082ee80bb1b04128883e80af0bf4005402d88ca07ba010c02100ae00b41bd818f052200fc1fe81c28043061409680210252059a010c0c7015e008402b81a1029600b40c2812d017e008c1e1815300ba0d4c18f402180ae0614016812d02a6081c1aa835903ee0474010831e818f0614057822d005a015c07e80c6815f00b402b8185025a069c0cf835b06aa02bc009805d830a059c121805c8043010c010405d821e047407282cc80af053402e815d063a015c06d415d829a01741908359061e08ac0d2414d9202017602d818500ba05340ae8243002901760c2815d002a01740c8824306220e820aec1cf062d04de17d816681f7079c0ae81d481bb03ec07180dd0e2904460f788d9020f0444083827104ca09ac3634111820e0444133825f0dbd0446365826d10ad041e199810704c2098c37041078dba09a443840d781ae1a2207cc2570d41031e11b822e818b1fa4070874e809f1d1c3a681750dcd00b606280c7020e0ebc09b82ed03220ac4148818902b207fc122808d009e07bc07c86e1046a1f5443288711006212c2d984950b6e08f401640c7875e04dc176829103da069c11780af0402004c12040c5818e081406381850222080c06282ed07fa09140df81de818f031c0e481cf05da09140efc1ef045d031e0c28111040e077c12280c505da04dc06381ef064d03161c580c506aa0d4c1a180570329095e3f182570fcd0cce42c885504de1b2218bc1c9045d08660118013017d044610c818f007d005600a81108087010402181a6820f07240834237846e0c5c13782610d5d0c5e35c826310450ab615686b91066095c414403f833e068401f8882846f20cc35a8269104107b619981a680930d8c2258425044a0c5c1a780488307050c0f6409587560a9a027c04f046d020e04a8082805b00b40c142bd831e0af20b5c35702d5026e080809a86670104057432f8aa2076c2994219878a086406942ff89a2076426742e38aba07642a742db90821b0c128883a85a70104118417b82f61472167c55503b614da14dc55503b2158a119c2330b4a0ca42d34233866e0cc431f41b18a72076c2ab411d821e081c08e82cc832b067c0d0800f053506460c88194802b00540d882330d890ab61d186b504ba209a140c2ed03dd05ee0ed851a823702ac08d414582f60514125c149056105160bd830d056224040a281710741047e17f8305023d06ae14083d70cd901ce05c807282f706ac125817b054b0cc42c7417b86ce16942d681e303b205ec1ca424b86520cdc2d384e30b5e078c19d82e10b7d05360128013029906ae0c2812584960efa027c125009e04940d585b484970044148824b02990a86157841285030b6c1698510847f02ac0e1423582b20ef2117c573045e15042a681e9067508be2b582e1054908860ec84f8843b06bc30381af03d2189a0d5c3310cbd021e0d580870c4d0846108821d05060a0437d421d903e0a2437e42118dfe20ac1438820832b00440d2407b813e01ea005c00b0329) (ReplayFast.packedGroup 6 0x63c00f8013043e002c1224007839e001a021c07d0b25010619680b6805f00bc149403f84fe0d0a016c1cb05e600b201dc835056e01b40378799102e00ec3b881bb0372200c4258131007e0714399403f906a0adc01d877100de205c0dd81b902ea01b41cb806b0e1e06a40ce88030faa0ef421b807e807701ac387806f102e01b43cc8835035203241e5841900761ccc01f81b710960e5c0c0807f033a1f5201fc06d0f3203241e8839d00de205c401889f033a0ef201dc1a900da1e6406483cb076a01c4436806b0e1e020c438403985d600ca01ac2a300ed00ae01580350a0e0884266832d061200e405783450a0100e609f80390a1213341e684ef09f2141c0ec81e0807300e445d845b081e231c27c4039866e133201ac02109f500ce05382d68063072c06c402f85d60082016c0a7001900ae004801a8053051445d401b8c6a0084323801b0cc20014117401b8042191c2da88c7081a0fec00d834d0c2d006e0c682d10cbd0006099800080330fdc21c400981e20c340b8831e8003053c000400782660002002c1e3021d00063f387ed000e1c84350802b00021f94002828b01320022000c001002609fa000c0190dea000403c40198fce001c3908031000a1a8409d87e100d200e2004c26f06a1001e00c87e100121d3c055800680131f9c3508009015a1dfc00d87e300321f84002802f074e0f2407682b70151002600c87e1000f00043f380330d420024003401b8fce00643f0828d007e1a82004c00500121fa413682a70762101c1d683e101220a64147828b0fd61f9407b80710efe024c00d879e8033000401d80068013002400c80290fc2084c11540298fce006400486a1007e0a3c14587eb07a61f9200cc6a100321bd4014809100120014124827300b21f9c3f083b1006600b2004c6a10fc600d43f380f9051a00fc3f08099000a0004004822b0dea085415387e507620a0c17440358fc61f9c12486a1051a026401a82ca807f0014019802f11a6094a01dc6a10fce1fb4014800504de00e602d82a701220c2a01ac6a1000a22bc153805f0dea23040fe403380020a24003c0390de900160038005018a1a82002c005060a1e7a003c0050f3e1fb4003800107dd006e14780e50fd500163508005024200fc1ed4005831e00d437a812101ce1fa401987eb0202038c39083db0156025c00d844d000a0f1401d808b056e1f8c09180f90efe1fac02187e1008205a4104821500961f9420a82f1083a09f2021c77f0fbe00a43f5804500ba082c3f2841700ce0d043eb403581c61c8400cc0390003011c0428001003203943cf40198d4200a400c87e900d21f9c19283a9076a00d43f0805b008500d635080190fd200a4034832507520ed401a87e6805b101c14f40198002027c01687e300320c0c3cf40198dea1a843f3828d0031016e14181710fc9010e047807480671e7c02186a0805b011c00080330fc20b0c03487e7011e0a2405086a1005a086c11487e4805b1e7c2118421115e0ed402d802c80031fac00087e3013e1bd403180a10f3d018e35087e7051e0066034808f0032108c14c828305121f940b887e0803300a409080690fce02240428417115e0a9c19283db01c6006c3f487210156006415b837b05820b9c10481030149000602387eb00021a840408069011e02843cf80630e42038c04a40638fce0a3c034808f0476016e3cf802900d20224153832507b61fa41638018808f027c37a40018fce1fac14780470dea027402d86a1008a1e7c3f3828f00d2023c20f800100ca039c1ed877f01661fa2000c0450846107c457809b0002016202dc0690fce023c14e40478fce1fac1478069011e018c03d874f008e042c02d407b810a01ec16c879e80f71fac08080630fce0a3c034808f00f6016e1dd841f05320a0c02d407b808a1a82034c7e70fda09bc350405b910e1f92021c3db01c60b1408d8720805b0454390401b8f3e1a841ed80e308be1c82007c1cb06f206b40074017805a005c010855b060e04842b881730a99005e183801701d6006c13b8279042622140e8818f0496067a00bc259003609dc13c818b0426010c00b8230805b016c1248069005a0c8a034c2490296044202dc24900b6041a00dc30702520614102816700360af4096405d841a0a1c034836900e9014e0f48138809f16c40f185a880770b1c0694011828a0542006c02100220214045812b0036034c003800d017e035c2394011802206740cc8053004207440278387017600ec010805d004208740f8830509a6034406e404f80a6016c0108053009e08740f8807b039a134a03dc0d1107101760f8814d0226031c06d81d704720894195885280230044029805b048a0052027c24500b90046008804f034a00840c980d306aa07441c480b503e2047c0c3808c809f147c10c8011016200840e8819b030e00e40be807b043a013a03dc387067e0d72027c011032205640c3803902fa05940298219048204741e2802103e2021c05e804f057e0aa430a81b30c65013e0778301025e037c07d86c080230044029805a8023147c00881a50322045c03d819301a605bc02740118042074402981f500f60044010821d03e205bc06880fc81df057c42640bd8042041c0f8821d109620e43e680ef0d81014e01081d11202014c1c382b10296066405e40538042074402981490269)) (q (ReplayFast.packedGroup 5 0x32c0798073004e007401d4003801e005412580050536058c003803d07fa063c014845308620ffc22881ab004a008c1a9802b000615e2015c0c10cd9000e13d8285006e03a419e80028047005401e800b004a050c01f83430046221c0da8274804b05dc01e401b802a001c01e83fd0286003c0c78013049600a422983ff000a102400d80b900ae08640d58231007e04340bc866504fe084200ac00f000a0024167816302a6005200dc1c1014604640f9400f8012003c00d80050a8e03fc2aa401b800a163a00ac0050a6d004e0a3803c801f00140048524800b0184009800f000a0d14014842906be0a82002c013001e00540028636801f004c01e81450052114c21d813f001e15740a2802908a610ec09f800f000a153a009c18500260184189812480270184014845303ba004c18a80050a59004e18a852e801f0d1407a4001835200042c9400b8016002400980210036151a006c00b0019001e0078039000d003e007858c800f00242c48523004a001c015850f0a1602dc28c402b8a460094008858105be001c0188048804b004400483390b11003e007800702c6088c291806106620024338400f801e0024012400f8056003c018c3450aed003e007800702c500ae1258588801f092c03086250c7a171407f8670800f074c01583910ac21624003858d00c20a4409f82f70b15001e291802b001e001c2a2814f0b1500ae125853503b6154a012c0e107660d1c2f5401b8352018400d862f0b5a03fc32a401b803606a4030858e803706a40f2806106da006c1c0845b081e0a6c0fd401b835201841988524802315c428f80110042002c01286070c4e04e41fc86410042002400d8361068a021c20d40118012006c0fc800b03e2009428f832d0022053c0ad87f68023002c00840258016087200fc2eb0525005600a8653003e04fc01e401f802a194c00f860b0052114c21d80090c9e1944194830906320d14324401f802a194c004864f0352018200ac4fd0012193c32885ab065a029c32580310c9a182c0ad82f5029e030c40280d50ead004e00580608023008430381af0bf60764010860706c2102c1a286128017002c1a685730022004c00a800b0292006c015856b009a15a200ac00b069a05142b94011869a002c2b9800b0042049c009813f0012006c028801080270f34005803d0ae5002e009800b0029004e1e180090026063c20481bd042e0be40d24013804a007c009818f034a072c176837b06fd009600581ee803f004c0e5800b003e0dec140401f831e007c18e835d003e008401282c90026072c005816b050100960c783fd038d007e0c780ba80270ab4005c243004a) (q (ReplayFast.packedGroup 4 0x6540c9818f003a0c1c1e38129019d000600b8005001e002c009804b000e000400f80148027005c0058009009a001400781850032008c009803d00960424215842500850066002818500120492005c0050012061400581250051002e000800a802f00140e48017001600240268029000a06140138025009201f400c8052802f005c004804d000a003c0e480490612006c00982b5065a0a5c01d401b830a0124004804d001e00ac00a801b00fa110421680070566089c01c402b801e012c003801f85aa03340f54017800a061401081c905ca007400b4005801201340248361008a00c41a280050082011c1b78104803b04b409b400f8042007c00281850042007c05c83bf006e003c0158373003a0634004804d007e050402482b9006a001a008c26f0021013e02a801080070ce4008400180060002026c0030b21010e00180428097000c26d40498006164a023c003009d0116001817e807f000c12a403d8006188a01dc0030c3500e60018666806f000c2944031800615f2015c0030a7500a60018620804f000c2f94025800618ea011c0030ba5007600185588037000c2fa40158006170a009c0030b41003e00185488017000c2e040058b0e000e00a8185002a002c01e8143001e063c009824b028a001400d819d00060b9402b83570622) (ReplayFast.packedGroup 2 0x40048005000300040038002800300040014007800e0032000c02d000100261758000800f0ddc000400580660002001c0011102001c005800507320554027800903ae000c35c4007800e002e0178000800f00140f886ad000e206c008881c800f22040004005869a000600b8005030a000401082e50012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13096 : (runProg 6 (evenMask 217) (s13096,get4 s13096 0) p13096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have good : Claims4 f s13096 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7621 u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1638,Z3608,(R Z5422 u93 93)⟩,⟨(R u7 Z314 7),Z1925,(R (R (R Z4052 u14 14) u78 78) u84 84),(R (R Z6754 u28 28) u68 68)⟩,⟨(R u7 Z714 7),(R u112 (R u110 Z2484 110) 112),(R (R Z4838 u76 76) u102 102),Z7001⟩,⟨(R u7 Z1143 7),(R (R Z3093 u28 28) u64 64),(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109),Z7323⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7743 u28 28) u104 104),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1712,Z3690,(R Z5471 u106 106)⟩,⟨(R u88 (R u71 Z368 71) 88),(R u57 Z2086 57),(R Z4182 u84 84),(R (R Z6808 u28 28) u68 68)⟩,⟨Z758,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R (R Z4910 u14 14) u78 78) u84 84) u102 102),(R Z7097 u28 28)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z3337,(R Z5100 u84 84),Z7417⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7780 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1813 u103 103),Z3782,(R Z5587 u102 102)⟩,⟨Z493,Z2219,(R Z4590 u109 109),(R Z6852 u68 68)⟩,⟨Z877,(R u119 (R u117 Z2761 117) 119),(R (R Z4954 u14 14) u78 78),Z7193⟩,⟨Z1389,Z3386,(R (R Z5155 u84 84) u106 106),Z7506⟩⟩,⟨⟨⟨Z194,(R Z7823 u104 104),Z194,Z194⟩,Z1830,Z3873,Z5696⟩,⟨Z555,Z2258,(R (R Z4756 u76 76) u84 84),(R (R Z6879 u68 68) u116 116)⟩,⟨Z980,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4983 u14 14) u78 78) u109 109),Z7259⟩,⟨Z1554,Z3472,Z5249,(R Z7589 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7652,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1659,Z3614,(R Z5432 u102 102)⟩,⟨(R u71 Z320 71),Z1937,(R (R (R Z4082 u14 14) u78 78) u106 106),(R (R Z6762 u68 68) u116 116)⟩,⟨(R u7 Z722 7),(R u57 Z2509 57),(R Z4847 u76 76),Z7016⟩,⟨(R u120 (R u88 Z1228 88) 120),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5030 u14 14) u78 78) u109 109),Z7337⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7752 u28 28) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1759 u102 102) u106 106),Z3708,(R (R Z5510 u93 93) u102 102)⟩,⟨(R u1 Z398 1),(R u121 Z2123 121),Z4348,(R Z6815 u68 68)⟩,⟨(R u112 Z794 112),Z2668,(R (R (R Z4919 u14 14) u78 78) u84 84),Z7137⟩,⟨Z1341,Z3352,(R (R Z5113 u84 84) u93 93),(R Z7449 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7785 u116 116),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1818,Z3835,(R (R Z5598 u102 102) u106 106)⟩,⟨Z519,Z2233,Z4688,(R Z6859 u68 68)⟩,⟨(R u90 Z908 90),(R u62 Z2792 62),(R (R Z4964 u14 14) u78 78),Z7209⟩,⟨(R u90 Z1421 90),Z3422,(R Z5181 u84 84),Z7531⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7834 u104 104),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1834,Z3877,(R (R Z5726 u102 102) u109 109)⟩,⟨Z599,Z2276,(R (R Z4773 u76 76) u102 102),Z6911⟩,⟨(R Z1046 u53 53),(R u57 Z3020 57),(R (R (R Z4991 u14 14) u78 78) u102 102),(R Z7278 u104 104)⟩,⟨(R u63 Z1566 63),Z3503,(R Z5259 u102 102),(R Z7593 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7674,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1680,Z3620,(R Z5438 u115 115)⟩,⟨(R u7 Z335 7),(R u7 Z1990 7),(R Z4132 u84 84),(R Z6784 u68 68)⟩,⟨(R u71 Z739 71),(R u121 (R u117 Z2550 117) 121),(R (R Z4862 u76 76) u106 106),(R Z7043 u28 28)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u62 Z3192 62),(R (R Z5045 u14 14) u78 78),(R Z7383 u104 104)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7757 u28 28) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1763 u102 102) u106 106),Z3735,(R (R Z5516 u93 93) u115 115)⟩,⟨(R u65 Z422 65),(R Z2159 u46 46),(R Z4400 u93 93),(R (R Z6841 u28 28) u68 68)⟩,⟨(R u1 Z823 1),Z2675,(R (R Z4925 u14 14) u78 78),Z7160⟩,⟨(R Z1364 u28 28),Z3359,(R Z5125 u84 84),(R Z7474 u104 104)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7799,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1822,Z3858,(R (R Z5612 u106 106) u115 115)⟩,⟨(R Z541 u76 76),Z2244,(R (R (R Z4738 u14 14) u76 76) u78 78),(R Z6865 u68 68)⟩,⟨Z938,(R (R u57 Z2948 57) u61 61),(R (R (R (R Z4969 u14 14) u78 78) u93 93) u106 106),Z7218⟩,⟨(R (R Z1445 u76 76) u84 84),Z3428,Z5216,Z7546⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7844 u104 104) u116 116),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1838,Z3886,(R (R Z5823 u109 109) u115 115)⟩,⟨Z625,Z2310,(R (R Z4803 u76 76) u106 106),Z6940⟩,⟨Z1076,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4997 u14 14) u78 78) u115 115),(R Z7288 u116 116)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z3521,(R Z5266 u102 102),Z7599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7735 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u65 Z1695 65),Z3651,(R Z5458 u102 102)⟩,⟨(R u7 Z341 7),(R Z2052 u48 48),(R (R Z4150 u84 84) u106 106),(R Z6800 u68 68)⟩,⟨(R u71 Z748 71),Z2582,(R (R (R Z4878 u76 76) u109 109) u115 115),(R Z7072 u28 28)⟩,⟨(R u90 Z1316 90),Z3317,(R Z5067 u84 84),(R Z7393 u116 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7772,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1773,Z3775,(R (R Z5536 u93 93) u102 102)⟩,⟨Z440,Z2194,(R Z4452 u115 115),(R (R (R Z6846 u28 28) u68 68) u116 116)⟩,⟨(R u65 Z847 65),Z2682,(R (R (R Z4932 u14 14) u78 78) u115 115),Z7179⟩,⟨Z1373,Z3378,(R Z5136 u84 84),(R Z7491 u28 28)⟩⟩,⟨⟨⟨Z163,(R Z7813 u116 116),Z163,Z163⟩,Z1826,Z3863,(R Z5663 u106 106)⟩,⟨Z548,Z2251,(R (R (R Z4745 u14 14) u76 76) u78 78),(R Z6871 u68 68)⟩,⟨(R (R Z967 u84 84) u115 115),(R u121 Z2962 121),(R (R (R Z4977 u14 14) u78 78) u93 93),Z7232⟩,⟨(R u62 Z1504 62),Z3446,Z5235,Z7569⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z3996 u76 76) u93 93),(R Z6725 u68 68)⟩,⟨Z705,(R Z2423 u48 48),(R (R Z4814 u76 76) u93 93),Z6976⟩,⟨Z1108,(R u121 Z3048 121),(R (R (R Z5006 u14 14) u78 78) u102 102),Z7314⟩,⟨Z1606,Z3574,Z5301,(R Z7610 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7628 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u88 Z1640 88),Z3609,(R Z5425 u93 93)⟩,⟨(R u7 Z317 7),Z1928,(R (R Z4056 u14 14) u78 78),(R Z6755 u68 68)⟩,⟨(R u7 Z716 7),(R u112 Z2487 112),(R (R Z4839 u76 76) u106 106),Z7003⟩,⟨(R u7 Z1146 7),(R (R Z3094 u28 28) u64 64),(R (R (R Z5015 u14 14) u78 78) u106 106),Z7325⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z7746 u28 28) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1717,Z3691,Z5479⟩,⟨Z387,(R u57 Z2089 57),(R Z4184 u84 84),(R Z6809 u68 68)⟩,⟨(R Z779 u14 14),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109),Z7101⟩,⟨(R (R u90 Z1338 90) u122 122),Z3339,(R (R Z5102 u84 84) u93 93),Z7419⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7782 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1814 u103 103) u115 115),Z3823,(R Z5588 u106 106)⟩,⟨Z503,Z2220,(R Z4592 u109 109),(R (R Z6854 u68 68) u116 116)⟩,⟨(R u90 Z895 90),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z4955 u14 14) u78 78) u102 102),Z7196⟩,⟨Z1391,Z3388,(R Z5163 u84 84),(R Z7510 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7825 u104 104) u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1831,Z3874,(R Z5700 u115 115)⟩,⟨Z557,Z2262,(R (R (R Z4763 u76 76) u84 84) u115 115),Z6895⟩,⟨Z986,(R u62 (R u57 Z2971 57) 62),(R (R Z4985 u14 14) u78 78),Z7262⟩,⟨(R u63 Z1557 63),Z3498,Z5252,(R Z7590 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7654,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z1663 1),Z3615,(R Z5433 u106 106)⟩,⟨(R u71 Z324 71),(R u7 Z1981 7),(R (R Z4100 u14 14) u78 78),(R Z6766 u68 68)⟩,⟨(R u7 Z723 7),(R u57 Z2521 57),(R (R (R Z4851 u76 76) u102 102) u109 109),(R Z7022 u104 104)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R (R Z5031 u14 14) u78 78) u109 109) u115 115),(R Z7356 u28 28)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7754 u28 28) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1760 u102 102) u106 106),Z3712,(R (R Z5511 u93 93) u106 106)⟩,⟨(R u65 Z415 65),(R u121 Z2125 121),(R Z4352 u115 115),(R Z6823 u68 68)⟩,⟨(R (R Z805 u76 76) u78 78),Z2669,(R (R Z4922 u14 14) u78 78),Z7139⟩,⟨Z1358,Z3353,(R (R Z5117 u84 84) u106 106),Z7453⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7792 u116 116),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1819,Z3839,(R Z5608 u106 106)⟩,⟨Z535,Z2238,(R Z4704 u115 115),(R (R Z6861 u68 68) u116 116)⟩,⟨(R u90 Z910 90),(R u57 Z2939 57),(R (R (R Z4966 u14 14) u78 78) u93 93),Z7211⟩,⟨(R u90 Z1424 90),Z3424,(R (R Z5185 u84 84) u115 115),Z7533⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7837,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1835,Z3878,(R Z5741 u102 102)⟩,⟨Z611,(R u112 Z2285 112),(R (R Z4799 u76 76) u93 93),Z6919⟩,⟨(R Z1047 u53 53),(R u57 Z3021 57),(R (R (R Z4992 u14 14) u78 78) u106 106),Z7279⟩,⟨(R u63 Z1569 63),Z3505,(R (R Z5260 u102 102) u109 109),(R Z7594 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7675,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z1689 65),Z3627,(R Z5443 u102 102)⟩,⟨(R u7 Z336 7),(R u7 Z1992 7),(R Z4142 u84 84),(R Z6787 u68 68)⟩,⟨(R u71 Z740 71),Z2560,(R (R Z4866 u76 76) u106 106),Z7047⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R (R Z5049 u14 14) u78 78) u115 115),Z7384⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1764 u102 102) u106 106),Z3754,(R Z5523 u93 93)⟩,⟨(R u65 Z424 65),(R Z2161 u46 46),(R (R Z4404 u93 93) u115 115),(R (R Z6842 u28 28) u68 68)⟩,⟨(R u65 Z840 65),Z2676,(R (R (R Z4927 u14 14) u78 78) u106 106),(R Z7168 u116 116)⟩,⟨(R Z1366 u28 28),Z3372,(R Z5129 u84 84),Z7475⟩⟩,⟨⟨⟨Z158,(R Z7801 u116 116),Z158,Z158⟩,Z1823,Z3859,(R Z5615 u106 106)⟩,⟨(R Z543 u76 76),Z2245,(R (R (R Z4739 u14 14) u76 76) u78 78),(R (R Z6867 u68 68) u116 116)⟩,⟨Z940,(R u121 Z2955 121),(R (R (R (R Z4971 u14 14) u78 78) u93 93) u109 109),Z7221⟩,⟨Z1461,Z3441,Z5220,(R Z7555 u116 116)⟩⟩,⟨⟨(R Z268 u14 14),Z1846,(R (R (R Z3976 u14 14) u76 76) u78 78),(R Z5855 u115 115)⟩,⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R (R Z2320 u46 46) u61 61),(R Z4804 u76 76),Z6953⟩,⟨Z1081,(R u63 (R u57 Z3031 57) 63),(R (R Z5000 u14 14) u78 78),Z7301⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z3522,(R Z5275 u106 106),Z7601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7736 u28 28) u104 104),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u65 Z1698 65),Z3661,(R Z5462 u102 102)⟩,⟨(R u7 Z343 7),(R Z2053 u56 56),(R Z4154 u84 84),(R Z6802 u68 68)⟩,⟨(R u71 Z749 71),Z2586,(R (R (R Z4904 u14 14) u78 78) u84 84),Z7076⟩,⟨(R u90 Z1317 90),Z3325,(R (R Z5088 u84 84) u93 93),Z7405⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7774 u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1776,Z3776,(R (R Z5549 u93 93) u106 106)⟩,⟨(R (R Z461 u14 14) u26 26),Z2196,(R Z4484 u109 109),(R Z6848 u68 68)⟩,⟨(R u65 Z851 65),Z2686,(R (R Z4935 u14 14) u78 78),Z7182⟩,⟨Z1375,Z3382,(R (R Z5142 u84 84) u102 102),Z7495⟩⟩,⟨⟨⟨Z164,(R Z7818 u104 104),Z164,Z164⟩,Z1827,Z3864,(R Z5670 u106 106)⟩,⟨Z550,Z2252,(R (R (R Z4749 u14 14) u76 76) u78 78),(R (R Z6872 u68 68) u116 116)⟩,⟨(R (R (R Z968 u84 84) u87 87) u115 115),(R u121 Z2963 121),(R (R Z4979 u14 14) u78 78),(R Z7251 u28 28)⟩,⟨(R u62 Z1509 62),Z3447,(R Z5236 u102 102),Z7572⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z1893,(R Z4028 u76 76),(R (R Z6738 u28 28) u68 68)⟩,⟨(R u7 Z707 7),(R u112 Z2434 112),(R Z4826 u76 76),(R Z6993 u28 28)⟩,⟨(R u88 Z1114 88),(R u121 Z3060 121),(R (R (R (R Z5007 u14 14) u78 78) u102 102) u115 115),(R Z7318 u116 116)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z3575,(R Z5419 u93 93),(R Z7618 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7630 u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u88 Z1649 88),Z3610,(R (R Z5426 u93 93) u115 115)⟩,⟨(R u71 Z318 71),Z1930,(R (R (R Z4068 u14 14) u78 78) u93 93),(R Z6757 u68 68)⟩,⟨(R u7 Z719 7),(R u112 (R u110 Z2493 110) 112),(R Z4840 u76 76),(R Z7007 u116 116)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z3097 u28 28) u64 64),(R (R (R (R Z5016 u14 14) u78 78) u106 106) u115 115),Z7326⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z7748 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1726,Z3696,(R Z5482 u109 109)⟩,⟨(R u1 Z389 1),(R u57 Z2091 57),(R Z4316 u93 93),(R Z6811 u68 68)⟩,⟨(R (R Z780 u14 14) u48 48),Z2623,(R (R (R Z4915 u14 14) u78 78) u84 84),Z7112⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z3341,(R (R Z5109 u84 84) u93 93),Z7428⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1816 u103 103) u115 115),Z3830,Z5589⟩,⟨Z514,Z2222,(R Z4604 u115 115),(R Z6856 u68 68)⟩,⟨(R u90 Z899 90),(R u62 Z2789 62),(R (R (R Z4958 u14 14) u78 78) u109 109),(R Z7200 u116 116)⟩,⟨Z1392,Z3390,(R (R Z5166 u84 84) u109 109),(R Z7525 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7828 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1832,Z3875,(R (R Z5711 u102 102) u106 106)⟩,⟨Z561,(R u112 Z2273 112),(R (R Z4770 u76 76) u93 93),Z6901⟩,⟨Z1023,Z3018,(R (R (R Z4986 u14 14) u78 78) u115 115),Z7266⟩,⟨(R u63 Z1560 63),Z3500,(R Z5253 u115 115),(R Z7591 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7667,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u1 Z1666 1),Z3616,Z5434⟩,⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R u7 Z1984 7),(R (R Z4114 u14 14) u78 78),(R Z6773 u68 68)⟩,⟨(R u7 Z725 7),(R u121 (R u117 Z2538 117) 121),(R (R Z4859 u76 76) u106 106),(R Z7025 u116 116)⟩,⟨(R u57 Z1248 57),(R (R Z3120 u122 122) u128 128),(R (R (R Z5034 u14 14) u78 78) u109 109),Z7364⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7755 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1761 u102 102),Z3713,(R Z5512 u93 93)⟩,⟨(R u65 Z418 65),(R (R Z2131 u106 106) u109 109),(R Z4372 u93 93),(R (R Z6839 u28 28) u68 68)⟩,⟨(R u1 Z814 1),Z2670,(R (R (R Z4923 u14 14) u78 78) u93 93),(R Z7158 u104 104)⟩,⟨(R Z1362 u28 28),Z3355,(R Z5121 u84 84),Z7455⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7794 u116 116),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1820,Z3841,(R (R Z5609 u106 106) u109 109)⟩,⟨Z538,Z2241,(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R Z6863 u68 68)⟩,⟨(R Z913 u84 84),(R u57 Z2941 57),(R (R (R Z4967 u14 14) u78 78) u93 93),Z7215⟩,⟨Z1427,Z3425,Z5210,Z7535⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7838 u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1836,Z3880,(R Z5755 u106 106)⟩,⟨(R Z620 u14 14),(R (R Z2292 u76 76) u106 106),(R Z4800 u76 76),Z6923⟩,⟨(R Z1049 u53 53),(R u57 Z3022 57),(R (R Z4993 u14 14) u78 78),Z7280⟩,⟨Z1574,Z3517,(R Z5262 u102 102),(R (R Z7595 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7676 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u65 Z1692 65),Z3644,Z5445⟩,⟨(R u7 Z338 7),(R u7 Z1995 7),(R Z4143 u84 84),(R (R Z6791 u68 68) u116 116)⟩,⟨(R u71 Z742 71),Z2576,(R Z4870 u76 76),(R Z7051 u116 116)⟩,⟨(R u121 Z1276 121),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z5061 u84 84),Z7385⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7764 u28 28) u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1770,Z3756,(R Z5526 u93 93)⟩,⟨(R u65 Z430 65),(R Z2162 u46 46),(R Z4440 u109 109),(R (R (R Z6843 u28 28) u68 68) u104 104)⟩,⟨(R u65 Z843 65),Z2680,(R (R (R Z4929 u14 14) u78 78) u109 109),Z7174⟩,⟨Z1369,Z3373,(R Z5132 u84 84),Z7476⟩⟩,⟨⟨⟨Z161,(R Z7808 u104 104),Z161,Z161⟩,Z1824,Z3860,(R Z5638 u115 115)⟩,⟨(R Z544 u76 76),Z2246,(R (R (R (R Z4740 u14 14) u76 76) u78 78) u102 102),(R (R Z6869 u68 68) u104 104)⟩,⟨(R (R Z964 u84 84) u87 87),(R u121 Z2957 121),(R (R (R Z4973 u14 14) u78 78) u93 93),Z7223⟩,⟨Z1464,Z3443,(R (R Z5224 u93 93) u102 102),(R Z7562 u116 116)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z3978 u76 76) u84 84),Z6469⟩,⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R u63 Z2413 63),(R Z4811 u76 76),(R Z6961 u28 28)⟩,⟨Z1082,(R u57 Z3033 57),(R (R (R (R Z5002 u14 14) u78 78) u102 102) u106 106),Z7307⟩,⟨(R (R Z1604 u87 87) u127 127),Z3524,Z5283,Z7602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7739 u28 28) u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u65 Z1700 65),Z3663,(R Z5464 u106 106)⟩,⟨(R u71 Z362 71),(R (R Z2055 u48 48) u56 56),(R Z4168 u84 84),(R Z6803 u68 68)⟩,⟨(R u71 Z751 71),Z2596,(R (R (R (R Z4907 u14 14) u78 78) u84 84) u93 93),(R Z7080 u116 116)⟩,⟨(R u90 Z1328 90),Z3326,(R Z5089 u84 84),Z7407⟩⟩,⟨⟨⟨(R u65 Z68 65),Z7776,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1782,Z3778,(R (R Z5560 u93 93) u109 109)⟩,⟨(R Z462 u14 14),Z2207,(R Z4496 u115 115),(R Z6849 u68 68)⟩,⟨(R u65 Z853 65),(R u119 (R u117 Z2757 117) 119),(R (R (R Z4952 u14 14) u78 78) u93 93),Z7185⟩,⟨Z1377,Z3384,(R (R (R Z5143 u84 84) u102 102) u115 115),Z7498⟩⟩,⟨⟨⟨Z165,Z7819,Z165,Z165⟩,Z1828,Z3866,Z5678⟩,⟨Z551,Z2256,(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z6874 u68 68) u104 104)⟩,⟨Z973,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4980 u14 14) u78 78) u102 102),(R Z7253 u28 28)⟩,⟨(R u62 Z1515 62),Z3470,(R Z5247 u102 102),Z7575⟩⟩,⟨⟨(R u7 Z304 7),(R Z1897 u53 53),(R (R Z4030 u76 76) u115 115),(R Z6742 u68 68)⟩,⟨(R u7 Z710 7),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R Z4828 u76 76) u106 106),(R Z6995 u28 28)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3071,(R (R (R Z5010 u14 14) u78 78) u102 102),Z7320⟩,⟨(R (R Z1629 u28 28) u64 64),Z3579,(R (R Z5420 u93 93) u102 102),Z7619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7646 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1655 u94 94) u128 128),Z3613,Z5431⟩,⟨(R u71 Z319 71),Z1931,(R (R Z4074 u14 14) u78 78),(R Z6758 u68 68)⟩,⟨(R u7 Z720 7),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R Z4844 u76 76) u115 115),Z7010⟩,⟨(R u120 (R u88 Z1224 88) 120),Z3107,(R (R (R Z5019 u14 14) u78 78) u106 106),Z7329⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7749 u28 28) u104 104),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1729,Z3707,(R Z5509 u93 93)⟩,⟨(R u1 Z392 1),(R u57 Z2095 57),(R Z4340 u109 109),(R Z6812 u68 68)⟩,⟨(R (R Z781 u14 14) u48 48),Z2629,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),(R Z7131 u28 28)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z3351,(R (R (R Z5110 u84 84) u93 93) u115 115),(R Z7447 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1817 u103 103) u115 115),Z3833,Z5592⟩,⟨Z515,Z2224,(R Z4676 u115 115),(R (R Z6858 u68 68) u104 104)⟩,⟨(R u90 Z907 90),(R u62 Z2790 62),(R (R Z4960 u14 14) u78 78),Z7202⟩,⟨Z1393,Z3413,(R (R Z5178 u84 84) u115 115),(R (R Z7529 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7833 u104 104),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1833,Z3876,(R Z5723 u102 102)⟩,⟨Z564,(R u112 Z2274 112),(R Z4772 u76 76),Z6904⟩,⟨Z1044,(R u63 (R u57 Z3019 57) 63),(R (R Z4989 u14 14) u78 78),Z7272⟩,⟨Z1565,Z3501,(R (R Z5258 u102 102) u106 106),(R (R Z7592 u28 28) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7673 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z1672 1),Z3619,Z5437⟩,⟨Z334,(R u7 Z1986 7),(R (R Z4116 u14 14) u78 78),(R (R Z6783 u28 28) u68 68)⟩,⟨(R u71 Z736 71),(R u121 Z2541 121),(R (R (R Z4860 u76 76) u106 106) u109 109),(R Z7032 u116 116)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z5042 u14 14) u78 78) u115 115),Z7367⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7756 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1762 u106 106),Z3716,(R Z5515 u93 93)⟩,⟨(R u65 Z421 65),(R Z2157 u46 46),(R (R Z4392 u93 93) u109 109),(R (R Z6840 u28 28) u68 68)⟩,⟨(R u1 Z817 1),Z2674,(R (R Z4924 u14 14) u78 78),Z7159⟩,⟨(R Z1363 u28 28),Z3357,(R (R Z5122 u84 84) u115 115),Z7468⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7798 u104 104),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1821,Z3854,(R Z5611 u106 106)⟩,⟨(R Z540 u76 76),Z2242,(R (R (R (R Z4737 u14 14) u76 76) u78 78) u93 93),(R (R Z6864 u68 68) u104 104)⟩,⟨Z926,(R u57 Z2945 57),(R (R (R (R Z4968 u14 14) u78 78) u93 93) u102 102),(R Z7217 u28 28)⟩,⟨(R u90 Z1433 90),Z3427,(R Z5211 u102 102),(R Z7537 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7840 u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1837,Z3881,(R Z5759 u106 106)⟩,⟨(R Z623 u14 14),Z2308,(R Z4801 u76 76),Z6926⟩,⟨(R (R Z1070 u87 87) u93 93),(R u63 (R u57 Z3029 57) 63),(R (R Z4996 u14 14) u78 78),(R Z7281 u116 116)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3519,(R (R Z5263 u102 102) u115 115),Z7598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7683 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z1694 65),Z3645,Z5448⟩,⟨(R u7 Z339 7),Z2031,(R Z4144 u84 84),(R (R Z6796 u28 28) u68 68)⟩,⟨(R u71 Z746 71),Z2581,(R Z4874 u76 76),Z7062⟩,⟨(R u121 Z1277 121),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5062 u84 84) u102 102),(R Z7386 u116 116)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7769,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1771,Z3763,(R (R (R Z5532 u93 93) u102 102) u106 106)⟩,⟨Z436,Z2189,Z4448,(R (R Z6844 u28 28) u68 68)⟩,⟨(R u65 Z845 65),Z2681,(R (R Z4931 u14 14) u78 78),Z7175⟩,⟨Z1372,Z3375,(R (R Z5133 u84 84) u115 115),(R Z7477 u116 116)⟩⟩,⟨⟨⟨Z162,(R (R Z7810 u104 104) u116 116),Z162,Z162⟩,Z1825,Z3861,(R Z5657 u102 102)⟩,⟨Z547,Z2250,(R (R (R (R Z4741 u14 14) u76 76) u78 78) u106 106),(R Z6870 u68 68)⟩,⟨(R (R (R Z966 u84 84) u87 87) u115 115),(R u121 Z2961 121),(R (R (R (R Z4974 u14 14) u78 78) u93 93) u115 115),(R Z7225 u116 116)⟩,⟨(R Z1469 u61 61),Z3445,(R Z5229 u93 93),(R Z7568 u28 28)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z3990 u76 76),Z6577⟩,⟨(R (R Z651 u93 93) u109 109),(R u63 Z2415 63),(R (R Z4813 u76 76) u93 93),Z6965⟩,⟨(R u88 Z1103 88),(R u121 Z3047 121),(R (R (R (R Z5004 u14 14) u78 78) u102 102) u109 109),Z7311⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z3572,(R Z5286 u109 109),(R Z7603 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7742 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u65 Z1701 65),Z3689,(R (R Z5468 u106 106) u115 115)⟩,⟨(R u88 (R u71 Z363 71) 88),(R (R Z2056 u48 48) u56 56),(R (R Z4172 u84 84) u115 115),(R Z6806 u68 68)⟩,⟨Z754,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4909 u14 14) u78 78) u84 84),Z7089⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z3328,(R (R Z5097 u84 84) u115 115),(R Z7413 u28 28)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7778,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1787,Z3780,(R (R Z5572 u93 93) u115 115)⟩,⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z2212,(R Z4568 u106 106),(R Z6850 u68 68)⟩,⟨Z864,(R u119 (R u117 Z2758 117) 119),(R (R Z4953 u14 14) u78 78),(R Z7192 u28 28)⟩,⟨Z1388,Z3385,(R (R (R Z5152 u84 84) u106 106) u115 115),Z7503⟩⟩,⟨⟨⟨Z166,Z7820,Z166,Z166⟩,Z1829,Z3868,(R Z5693 u115 115)⟩,⟨Z553,Z2257,(R (R Z4755 u76 76) u84 84),(R (R (R Z6876 u68 68) u104 104) u116 116)⟩,⟨Z974,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4981 u14 14) u78 78) u106 106),Z7258⟩,⟨Z1553,Z3471,(R Z5248 u106 106),(R Z7588 u28 28)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z4032 u76 76) u115 115),(R (R Z6746 u68 68) u116 116)⟩,⟨(R u7 Z713 7),(R u112 (R u110 Z2481 110) 112),(R Z4829 u76 76),(R (R Z6996 u28 28) u104 104)⟩,⟨(R u7 Z1141 7),(R Z3092 u64 64),(R (R (R Z5012 u14 14) u78 78) u106 106),(R Z7322 u28 28)⟩,⟨(R u88 Z1637 88),Z3589,(R (R Z5421 u93 93) u106 106),Z7620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13096 ok13096)
