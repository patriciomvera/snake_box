import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s44340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 7674755370644922777670) (lf 57349)) (node (lf 12819112095) (lf 136347495432203) (lf 12819112095) (lf 12819112095)) (node (lf 14564253833) (lf 8855419034664868462636) (lf 14564253833) (lf 14564253833)) (node (lf 6913040483) (lf 1044931879968833548) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 3424599) (lf 614411) (lf 614411)) (node (lf 162730942472230) (lf 1117018060974129252) (lf 162730942472230) (lf 162730942472230)) (node (lf 6510223439) (lf 1080980466318344256) (lf 6510223439) (lf 6510223439)) (node (lf 16712016101) (lf 909828289865531414) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 8855392004271011168284) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804116066455) (lf 8634085150467459645526) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192074449) (lf 936849888300892192) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14564139145) (lf 136348770959400) (lf 14564139145) (lf 14564139145)) (node (lf 35738356211743) (lf 1117009263874179112) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305051) (lf 6493929528659879837704) (lf 15101305051) (lf 15101305051)) (node (lf 2105581) (lf 999900284157935664) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597573) (lf 3440941) (lf 8781650092559614853200) (lf 1597573)) (node (lf 10625612834976808796176) (lf 1080980466318344203) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1044953874766004360) (lf 954863182198341686) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 8634112179769926238370) (lf 1071984264059142156) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 3408225) (lf 253969) (lf 253969)) (node (lf 15771984035) (lf 774704900767809564) (lf 15771984035) (lf 15771984035)) (node (lf 6107603027) (lf 1053965465221333056) (lf 6107603027) (lf 6107603027)) (node (lf 131407411765419) (lf 7969876227838769135638) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10537312403) (lf 774704907143184412) (lf 10537312403) (lf 10537312403)) (node (lf 131953275027628) (lf 8486511165991677591580) (lf 131953275027628) (lf 131953275027628)) (node (lf 136903762043093) (lf 8855446081551400173658) (lf 136903762043093) (lf 136903762043093)) (node (lf 974965) (lf 828755801064947750) (lf 974965) (lf 974965))) (node (node (lf 14698127515) (lf 1053936877918584843) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1080987063388209192) (lf 1597507) (lf 1597507)) (node (lf 6376087631) (lf 1071957875511640072) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 1044953872617635888) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 1117010363385823243) (lf 1400995) (lf 1400995)) (node (lf 5436432397) (lf 9150539923744552026166) (lf 5436432397) (lf 5436432397)) (node (lf 13208400238163494748198) (lf 1044949472692011028) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433735) (lf 3391851) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 8043555121041219354652) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 8486466160781729382484) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211051) (lf 8781623039076013375510) (lf 7584211051) (lf 7584211051))) (node (node (lf 47832446984211) (lf 1026906486276390940) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512784544503578646) (lf 954857684640038952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950553) (lf 8855473106447699329120) (lf 16711950553) (lf 16711950553)) (node (lf 958549) (lf 127555698212902) (lf 958549) (lf 958549))) (node (node (lf 51129505521677) (lf 1053942375476805643) (lf 51129505521677) (lf 51129505521677)) (node (lf 6778691653) (lf 8264961094718503436332) (lf 6778691653) (lf 6778691653)) (node (lf 1008928926440472734) (lf 7305577262904345001996) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260687) (lf 972886383511928902) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1122439) (lf 3391821) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 1026943869671735392) (lf 56628003282983) (lf 56628003282983)) (node (lf 7449731147) (lf 8855446061760190873654) (lf 7449731147) (lf 7449731147)) (node (lf 131407143297191) (lf 7010528442413815775254) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 9150404801462079504412) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 8634103163766457532500) (lf 52232641372183) (lf 52232641372183)) (node (lf 131407411994799) (lf 127555698114586) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659209) (lf 116557292929064) (lf 10134659209) (lf 10134659209)) (node (lf 1107989974220062870) (lf 1116992771199516712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999920078253867210) (lf 792710508083281932) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 16577650871) (lf 127555698245674) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084556) (lf 123154362794048) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13893165251) (lf 8265096202707324796972) (lf 13893165251) (lf 13893165251)) (node (lf 123710025179297) (lf 8781343810401557757964) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244315) (lf 1071978769453793374) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 8781587036667273412678) (lf 548869)) (node (lf 14966579355) (lf 981901273039798283) (lf 14966579355) (lf 14966579355)) (node (lf 14027366537) (lf 8634085127377715462188) (lf 14027366537) (lf 14027366537)) (node (lf 7181492323) (lf 972878683977744396) (lf 7181492323) (lf 7181492323))) (node (node (lf 1663115) (lf 3342681) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 1080990363466727526) (lf 1400875) (lf 1400875)) (node (lf 7583965201) (lf 1035945568885194816) (lf 7583965201) (lf 7583965201)) (node (lf 61030076604459) (lf 127555698081814) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446957) (lf 8412679153700431380508) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 8634103164865969160278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507057856721) (lf 1071957877122252832) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 972878684649324680) (lf 94562295316491) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11732417495893667069982) (lf 1053959967663112232) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101304989) (lf 1044923083607244808) (lf 15101304989) (lf 15101304989)) (node (lf 7449862207) (lf 7969849220534656024624) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 10625756967207516209168) (lf 981902375571374166) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 58829979639883) (lf 1026920777310011446) (lf 58829979639883) (lf 58829979639883)) (node (lf 195720855199812) (lf 6494001592850987663380) (lf 195720855199812) (lf 195720855199812))) (node (node (lf 647199) (lf 3539297) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 963856087935942684) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 1053967664244621376) (lf 14698586323) (lf 14698586323)) (node (lf 1071986469458493610) (lf 1044943975268007958) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1286293) (lf 85766202163211) (lf 1286293) (lf 1286293)) (node (lf 131953275011216) (lf 8486529180390187106332) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101272279) (lf 8855464095949909688410) (lf 15101272279) (lf 15101272279)) (node (lf 974931) (lf 7674638259462424887334) (lf 974931) (lf 974931))) (node (node (lf 14698111123) (lf 1116987273641295883) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1080989262411497512) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 7674755336560062316552) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 909831590682116158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 15235113123) (lf 1026940570868416602) (lf 15235113123) (lf 15235113123)) (node (lf 6241787917) (lf 8486466144289054965814) (lf 6241787917) (lf 6241787917)) (node (lf 128108608643239) (lf 7010456384819777716246) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695919) (lf 3539307) (lf 1695919) (lf 1695919)) (node (lf 1062946280693907596) (lf 8633850931400998748188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 8265123246295321624660) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584210991) (lf 828753601236353050) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238822162438) (lf 1053928084040663068) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 1026915279751708712) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955625001034) (lf 8634112179761805312100) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 8121147479) (lf 8191237165519779430438) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280084) (lf 1116992771199516683) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369543875) (lf 9150404810258172526636) (lf 15369543875) (lf 15369543875)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195157) (lf 936859785516154954) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1053965465221333003) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027448523) (lf 8855464076158700388406) (lf 14027448523) (lf 14027448523)) (node (lf 8781695141208057757862) (lf 828759098526138390) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 1008892084880932892) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038389123694614) (lf 8855473099850629562452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1080995317913600174) (lf 6494001599448057430048) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12416458903) (lf 123154362794024) (lf 12416458903) (lf 12416458903)) (node (lf 2039993) (lf 123151745286184) (lf 2039993) (lf 2039993)) (node (lf 999919527894007962) (lf 101166210785318) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 206716307161204) (lf 1044943976610185258) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214846491) (lf 125353386082368) (lf 2214846491) (lf 2214846491)) (node (lf 15503843527) (lf 8855392013067104190508) (lf 15503843527) (lf 15503843527)) (node (lf 123709890961569) (lf 7674566187574735667212) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 1044943977952362558) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3522857) (lf 8191291228506517274698) (lf 286739)) (node (lf 8191210140627843104918) (lf 1026937269984591883) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638143185) (lf 8634103141776224976940) (lf 15638143185) (lf 15638143185)) (node (lf 15772459235) (lf 8781541968785162420236) (lf 15772459235) (lf 15772459235))) (node (node (lf 80999653353768227677749252) (lf 3473755) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736874783047434250) (lf 1117019160754192486) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353743) (lf 1008926169741606976) (lf 132506252353743) (lf 132506252353743)) (node (lf 1630361895557480490) (lf 7453340372176197894166) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446929) (lf 9150548916650155622428) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348821) (lf 8855473100950141190230) (lf 53332287348821) (lf 53332287348821)) (node (lf 132506789224625) (lf 7969876233336327274528) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10404098780955983101962) (lf 963864884028997643) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356260897) (lf 1026940568519524392) (lf 35738356260897) (lf 35738356260897)) (node (lf 53332690034775) (lf 7305703361494888349704) (lf 53332690034775) (lf 53332690034775)) (node (lf 210014103650366) (lf 8191246178216592326704) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 1008923973604081750) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 1116992771199598646) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906709733) (lf 1044928581970771988) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 1351112876781576234) (lf 1035913683047612444) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 14430134467) (lf 1080990361923141696) (lf 14430134467) (lf 14430134467)) (node (lf 15906726117) (lf 8191264178321450680342) (lf 15906726117) (lf 15906726117))) (node (node (lf 1745045) (lf 963856091224653852) (lf 1745045) (lf 1745045)) (node (lf 1507476) (lf 8634112140179386712092) (lf 1507476) (lf 1507476)) (node (lf 15101272277) (lf 8855491117547673960538) (lf 15101272277) (lf 15101272277)) (node (lf 679987) (lf 8781442903887011250214) (lf 679987) (lf 679987))) (node (node (lf 18143888236557) (lf 954863185621057590) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1117019159478976552) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 5682263784414951669772) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260681) (lf 127556101013566) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 1417349) (lf 1053962166686400523) (lf 1417349) (lf 1417349)) (node (lf 1495245658788495372) (lf 8412697182392592056374) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 135805324288199) (lf 7010483406417541988374) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731789) (lf 3309935) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 7822239228152575868956) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 8855419056655101018196) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7449927759) (lf 7969759136447480545306) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429642899) (lf 1116978477548142603) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669463) (lf 954863182198259752) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287405265141786) (lf 9150639028225121796196) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 974903) (lf 1044949473899970598) (lf 974903) (lf 974903))) (node (node (lf 88521223397517) (lf 116557561364544) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543813) (lf 1008900880973955116) (lf 15369543813) (lf 15369543813)) (node (lf 53332287299617) (lf 7231799293808627335180) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162391) (lf 972891881070067792) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188972292462395396) (lf 3342673) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 127005875298467) (lf 1117015860944044043) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 9150639002936354357302) (lf 13893198023) (lf 13893198023)) (node (lf 132506789404901) (lf 7674638250666331865110) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879587985) (lf 3473785) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 1080949679992602652) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 9150666041026793046100) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856716849) (lf 1044926383752790048) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139159) (lf 125351036780555) (lf 14564139159) (lf 14564139159)) (node (lf 12752076954) (lf 136347495432232) (lf 12752076954) (lf 12752076954)) (node (lf 761947) (lf 5460866824533992112136) (lf 761947) (lf 761947)) (node (lf 136904835801273) (lf 1044949474168406058) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2080595991) (lf 126450682822667) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 8412679162496524402732) (lf 14027382981) (lf 14027382981)) (node (lf 141302345375905) (lf 7674593209172499939340) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 7674737355146901635140) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1071984268219891786) (lf 1106053)) (node (lf 53330676293663) (lf 1053958870097805396) (lf 53330676293663) (lf 53330676293663)) (node (lf 972891882010476680) (lf 8855473077860397006892) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15504007363) (lf 8191291194421656813580) (lf 15504007363) (lf 15504007363))) (node (node (lf 702640716170477700) (lf 3244383) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 129204227498147) (lf 1117021359777448042) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353681) (lf 1080983764853276736) (lf 132506252353681) (lf 132506252353681)) (node (lf 130307900334251) (lf 1044939577221431318) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1243039678521843716) (lf 9060220939) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 91882494649641645491159056) (lf 8634058096983858167836) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1549291054346977364) (lf 9150666042126304673878) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 8892402629997261095088) (lf 7674755349754201849888) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 87421711769747) (lf 1008900883591462956) (lf 87421711769747) (lf 87421711769747)) (node (lf 1441187619047702560) (lf 1117012562409111592) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 53332690001951) (lf 891813890416492552) (lf 53332690001951) (lf 53332690001951)) (node (lf 141303889133792) (lf 8781560002974881234992) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 872488965) (lf 3277119) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505680) (lf 1035945568885194763) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1053962173398212746) (lf 8412670160794827784246) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1892455) (lf 1044939577087213588) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 3408231) (lf 1302667) (lf 1302667)) (node (lf 1351112876781576204) (lf 6715389547731715719196) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8043744303020015894674) (lf 1117024657037197376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 15906676909) (lf 1044949472826228758) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295408773) (lf 981870490002604060) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 9150638988642703196188) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777877) (lf 8634103170363527299168) (lf 1777877) (lf 1777877)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 1008906381149601846) (lf 33537051025421) (lf 33537051025421)) (node (lf 15235375299) (lf 819749694476828716) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708973774) (lf 6493920523659648335884) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244301) (lf 972885284000301124) (lf 3244301) (lf 3244301)))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 125355869618308) (lf 1117012563684425818) (lf 125355869618308) (lf 125355869618308)) (node (lf 6376005711) (lf 9150566945342316298294) (lf 6376005711) (lf 6376005711)) (node (lf 131407143526567) (lf 1044923084546768918) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 3441009) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 8412535038512355262492) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 8634085149367948017748) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192090799) (lf 7969786158045244817434) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118208171532435) (lf 100059182333963) (lf 118208171532435) (lf 118208171532435)) (node (lf 855785096552431766) (lf 1026920777309929512) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245066955) (lf 9150666050922397696102) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712130775) (lf 828759099868315690) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 117657073008704) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 1080958476085624876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 12986944727638820388896) (lf 6272586616372495335436) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293463) (lf 999917876880851032) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138699) (lf 3473749) (lf 1138699) (lf 1138699)) (node (lf 1035927981061849222) (lf 1053967666459263076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1008922871206674496) (lf 16040714439) (lf 16040714439)) (node (lf 16175145191) (lf 8781442895090918227990) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 8265096193911231774748) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 8634058128869695373398) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792661942320) (lf 1044931881311010848) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12416360585) (lf 131950455947304) (lf 12416360585) (lf 12416360585)) (node (lf 4094009373) (lf 1026937269984591912) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 8190984947447971807240) (lf 6510321693) (lf 6510321693)) (node (lf 1121531562716496056) (lf 891813893100847152) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6375596055) (lf 128652189450304) (lf 6375596055) (lf 6375596055)) (node (lf 14564335815) (lf 8265123224305089069100) (lf 14564335815) (lf 14564335815)) (node (lf 9445746397716005126304) (lf 828759097855049740) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244321) (lf 8191291225207982391364) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 1044946177512521798) (lf 90117)) (node (lf 14966595743) (lf 963886877550231636) (lf 14966595743) (lf 14966595743)) (node (lf 15637995657) (lf 9150566939844758159404) (lf 15637995657) (lf 15637995657)) (node (lf 7181475939) (lf 882806691430170636) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155211) (lf 3490135) (lf 1155211) (lf 1155211)) (node (lf 162730472685576) (lf 1117018059967332363) (lf 162730472685576) (lf 162730472685576)) (node (lf 7583965263) (lf 1117009263874179136) (lf 7583965263) (lf 7583965263)) (node (lf 16712081641) (lf 936849887629803542) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 26941055115281) (lf 9150539909450900865052) (lf 26941055115281) (lf 26941055115281)) (node (lf 9076798002144061571270) (lf 8855446079352376918102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192074417) (lf 972878685319921696) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828750302433935496) (lf 819749693805658123) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362592311) (lf 1008923970718318632) (lf 4362592311) (lf 4362592311)) (node (lf 14832853205) (lf 828744803935240200) (lf 14832853205) (lf 14832853205)) (node (lf 2105565) (lf 127555698294832) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1204359) (lf 3457325) (lf 1071984268622544976) (lf 1204359)) (node (lf 10625756950164884652048) (lf 1117009263874179079) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1663051) (lf 963870381587300406) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 6493929535256949604372) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3440993) (lf 647185) (lf 647185)) (node (lf 8633859947400709554314) (lf 819740897712603164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 1080987063388209216) (lf 6107619411) (lf 6107619411)) (node (lf 129207851638955) (lf 7453376400973216923670) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108525670547) (lf 819740903148535836) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 8634085118581622439964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 9150593986731289870426) (lf 14564384981) (lf 14564384981)) (node (lf 958563) (lf 828759099599880230) (lf 958563) (lf 958563))) (node (node (lf 10671579283) (lf 1080958477629521964) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 1117015860944044072) (lf 4765294659) (lf 4765294659)) (node (lf 6376087583) (lf 8191210127429340741640) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 1071984266475061296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 1859747) (lf 1008926172358901850) (lf 1859747) (lf 1859747)) (node (lf 5033730061) (lf 8043744286519220420662) (lf 5033730061) (lf 5033730061)) (node (lf 13208400242012120989734) (lf 1044953870738587668) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695879) (lf 3441003) (lf 1695879) (lf 1695879)) (node (lf 11879686285) (lf 8264916049926136627228) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726248130400632852) (lf 8634040113371674230868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211047) (lf 8781650060673777647638) (lf 7584211047) (lf 7584211047))) (node (node (lf 47832447049751) (lf 1035913685262712860) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 963864884028997672) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040025) (lf 9150621011627589025888) (lf 2040025) (lf 2040025)) (node (lf 2023543) (lf 1071957877524906022) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 1080963975187660854) (lf 33537050976269) (lf 33537050976269)) (node (lf 5704818693) (lf 8412535047308448284716) (lf 5704818693) (lf 5704818693)) (node (lf 1004422578034032798) (lf 7453151215494289850380) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293455) (lf 999907981276201030) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1237127) (lf 3440973) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 1035951068658057312) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 9150593966940080570422) (lf 6375989319) (lf 6375989319)) (node (lf 135805189808295) (lf 7674611229068567592982) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 954848888547180572) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 8855464092651374805076) (lf 65426780905495) (lf 65426780905495)) (node (lf 1080995317913796814) (lf 8781532969282489057306) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12416376981) (lf 116553870016523) (lf 12416376981) (lf 12416376981)) (node (lf 1515703) (lf 116553870213160) (lf 1515703) (lf 1515703)) (node (lf 999920078253867162) (lf 909811794976522266) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1117028512710705334) (lf 7305793452179133595690) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 990878240020267148) (lf 123151745286155) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430036163) (lf 8412670155297269645356) (lf 14430036163) (lf 14430036163)) (node (lf 141302345490641) (lf 828750301761896460) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277083) (lf 130857454469230) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3408169) (lf 1044953874094030918) (lf 155659)) (node (lf 12819095703) (lf 1008922873824018516) (lf 12819095703) (lf 12819095703)) (node (lf 15638143173) (lf 8855446056262632734764) (lf 15638143173) (lf 15638143173)) (node (lf 6913024035) (lf 999900281742016524) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 1080990361923141643) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396716473473078771728) (lf 1053959967663112256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1630363545429098570) (lf 1071957876451164182) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672337) (lf 8486466129995403804700) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061472918) (lf 8855464093750886432854) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507057856689) (lf 1044939577892519968) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972878685320429704) (lf 954857688062918700) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12819292335) (lf 1080981565829988392) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 6494001586253917896712) (lf 14832803997) (lf 14832803997)) (node (lf 210014640652382) (lf 1044942877501194288) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 10805829789) (lf 1008923970718318599) (lf 10805829789) (lf 10805829789)) (node (lf 99740291233317385788735498) (lf 1035927976698970166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241507) (lf 828753600833699860) (lf 15638241507) (lf 15638241507))) (node (node (lf 647215) (lf 3375461) (lf 647215) (lf 647215)) (node (lf 33538124898317) (lf 981870486713860124) (lf 33538124898317) (lf 33538124898317)) (node (lf 14295916739) (lf 1080989262411497536) (lf 14295916739) (lf 14295916739)) (node (lf 1062978719843958954) (lf 8781541974282720559126) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14295474325) (lf 954848891969896476) (lf 14295474325) (lf 14295474325)) (node (lf 3691405347) (lf 8634103132980131954716) (lf 3691405347) (lf 3691405347)) (node (lf 16711885015) (lf 9150612001129799385178) (lf 16711885015) (lf 16711885015)) (node (lf 974899) (lf 7969786164642314584102) (lf 974899) (lf 974899))) (node (node (lf 8043492070650799079562) (lf 1116987274916986924) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 1117018059967332392) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 7969903241739952013320) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 936853188446388286) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 1417379) (lf 1026940568519524363) (lf 1417379) (lf 1417379)) (node (lf 6241689613) (lf 8634040096878999814198) (lf 6241689613) (lf 6241689613)) (node (lf 135805726957799) (lf 6125039690877872898070) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7600842271574581133446) (lf 3162479) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8855211860285916020764) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 8412697198885266473044) (lf 121510330671253) (lf 121510330671253)) (node (lf 7449960551) (lf 7231871359099246788634) (lf 7449960551) (lf 7449960551))) (node (node (lf 10256777044239291965446) (lf 1080949681536499740) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505339063) (lf 1035922479140667432) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287955625000986) (lf 8855473108646722584676) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 8121147447) (lf 1044946175365038118) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736280076) (lf 116553870213127) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125908377182403) (lf 954857684640202796) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690018337) (lf 1044916486805815308) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227925) (lf 999910180299456586) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 1080987064931844192) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027448519) (lf 9150611981338590085174) (lf 14027448519) (lf 14027448519)) (node (lf 9076843046387410583718) (lf 7010555464011580047382) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10805715081) (lf 3408249) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 1026906483658850332) (lf 12819226795) (lf 12819226795)) (node (lf 122610110882003) (lf 9150621005030519259220) (lf 122610110882003) (lf 122610110882003)) (node (lf 1080995317645164718) (lf 828753601639006240) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14563942551) (lf 123151745089547) (lf 14563942551) (lf 14563942551)) (node (lf 12819194011) (lf 125351036977192) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 101166881873968) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583256) (lf 1044946175633473578) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846487) (lf 125351036977163) (lf 2214846487) (lf 2214846487)) (node (lf 15503909063) (lf 9150539918246993887276) (lf 15503909063) (lf 15503909063)) (node (lf 123709890896033) (lf 8781370831999322030092) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 1044949475510583358) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3162411) (lf 8781587038866296668234) (lf 548883)) (node (lf 1318945) (lf 1026937272601968724) (lf 1318945) (lf 1318945)) (node (lf 15638077577) (lf 8855464070661142249516) (lf 15638077577) (lf 15638077577)) (node (lf 15369789635) (lf 7969903243938975268876) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745468587) (lf 1080992560946429963) (lf 11745468587) (lf 11745468587)) (node (lf 16175079633) (lf 1026940568519524416) (lf 16175079633) (lf 16175079633)) (node (lf 131407546245347) (lf 7674701301061115166742) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1243008891726479364) (lf 3506559) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 91880723694654925561987088) (lf 8265123215508996046876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882133) (lf 9150621006130030886998) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419117745) (lf 8191237162221244547104) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85232590831888008332066826) (lf 981879282806915079) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1035947767908483112) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338139) (lf 8781442887394336833544) (lf 6510338139) (lf 6510338139)) (node (lf 17249018097) (lf 1044943977012838448) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 15100813469) (lf 1026938371845161046) (lf 15100813469) (lf 15100813469)) (node (lf 129207314768067) (lf 7896161326730020814902) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638241477) (lf 7305703368091958116372) (lf 15638241477) (lf 15638241477))) (node (node (lf 1302673) (lf 3506533) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458380) (lf 1053928081825529884) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14430134419) (lf 1117019159478976576) (lf 14430134419) (lf 14430134419)) (node (lf 15906726061) (lf 1044946174291296278) (lf 15906726061) (lf 15906726061))) (node (node (lf 10537312389) (lf 963856087935844363) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 8855473069064303984668) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 9150639022727563657306) (lf 136904298930389) (lf 136904298930389)) (node (lf 13651122103079349665842) (lf 855785095410728998) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 33537319477275) (lf 963870384875814966) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161600707) (lf 1080992560946429992) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 5903624713299868942348) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293449) (lf 1071961177267748926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 1876141) (lf 1080983764853276683) (lf 1876141) (lf 1876141)) (node (lf 1695823) (lf 8486484158687564480566) (lf 1695823) (lf 1695823)) (node (lf 135805324288167) (lf 7674566193072293806102) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473613) (lf 3342703) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 7896026204447548293148) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 9150566961834990714964) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 110620845065368920025317422) (lf 828759098794573850) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12282224791) (lf 94567060045864) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 963870381587218472) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610379350219) (lf 9150666049822886068324) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986798647) (lf 8191327237512327004198) (lf 7986798647) (lf 7986798647))) (node (node (lf 121506840682651) (lf 117653516058631) (lf 121506840682651) (lf 121506840682651)) (node (lf 1026937276495052932) (lf 1026915279751872556) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944728738600517712) (lf 7453160222693544607756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211543) (lf 999913478834339920) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188972292932182022) (lf 3375445) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 127005875364007) (lf 1117015862219309152) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 9150666024534118629430) (lf 14966972619) (lf 14966972619)) (node (lf 136904835916005) (lf 7969786155846221561878) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027071633) (lf 3506553) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 1116978477548437532) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 8265123247394833252438) (lf 119311441649815) (lf 119311441649815)) (node (lf 202317723713616) (lf 828759099197227040) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10805747849) (lf 125353654517800) (lf 10805747849) (lf 10805747849)) (node (lf 1392794) (lf 963886874261880872) (lf 1392794) (lf 1392794)) (node (lf 6241869853) (lf 7231754255613330292744) (lf 6241869853) (lf 6241869853)) (node (lf 1153058410315186392) (lf 1044953872214982698) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4228112411) (lf 128649974513671) (lf 4228112411) (lf 4228112411)) (node (lf 14564253893) (lf 8486466138791496826924) (lf 14564253893) (lf 14564253893)) (node (lf 9445746397716005191888) (lf 8191102043237306908684) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 8781541999571487998020) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 8191327260602071187536) (lf 1138821)) (node (lf 53328528777233) (lf 1053958868151468043) (lf 53328528777233) (lf 53328528777233)) (node (lf 1044949476048404616) (lf 9150620983040286703660) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15504007331) (lf 8781587004781436207116) (lf 15504007331) (lf 15504007331))) (node (node (lf 774698310208405636) (lf 3277151) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15772000427) (lf 1117024658043895920) (lf 15772000427) (lf 15772000427)) (node (lf 1080987069898670224) (lf 1117012562409111616) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 130307900137643) (lf 8781505945485701529622) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10537312403) (lf 85770966990876) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 8855419025868775440412) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248956297302) (lf 8412724223781565628506) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445818464107209818288) (lf 8191291205416773091360) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671595675) (lf 1008900880973791243) (lf 10671595675) (lf 10671595675)) (node (lf 11806208975238779502624) (lf 1026943867054456872) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510338127) (lf 972878683709308936) (lf 6510338127) (lf 6510338127)) (node (lf 3187075) (lf 7969930285327948841008) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3309887) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 1053959967663112203) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 8486457137089800208438) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 61029808136231) (lf 7674755343157132083220) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 3424615) (lf 1433739) (lf 1433739)) (node (lf 11879686315) (lf 774704902110019612) (lf 11879686315) (lf 11879686315)) (node (lf 1744981) (lf 8043744303011894837332) (lf 1744981) (lf 1744981)) (node (lf 1080994218402152620) (lf 8781587010278994346006) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 1008892084880637963) (lf 1237015) (lf 1237015)) (node (lf 65425170161703) (lf 9150666010240467468316) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 8855464099248444571744) (lf 16711885013) (lf 16711885013)) (node (lf 16510632146) (lf 936849888703545382) (lf 16510632146) (lf 16510632146))) (node (node (lf 18143888187405) (lf 1008906378532012043) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 7822239236948668891180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8265145767599913156766) (lf 828743704692031500) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162383) (lf 999906881764573252) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1026943867054456839) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 8412724203990356328502) (lf 7449747535) (lf 7449747535)) (node (lf 127008828350631) (lf 6494001593950499291158) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 3457393) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8486322014807327686684) (lf 4228243495) (lf 4228243495)) (node (lf 52232775720983) (lf 8855446078252865290324) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192058063) (lf 855785094605422618) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118209782145171) (lf 4295294983) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974287311014) (lf 1035927976698888232) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245066907) (lf 9150666053121420951658) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130743) (lf 1044931881982099498) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506840682637) (lf 119855827861568) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736550504384708614) (lf 1116987273641459756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 123710025212113) (lf 7305604284502109274124) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 127557845844056) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106507) (lf 3490133) (lf 106507) (lf 106507)) (node (lf 1035927981531652230) (lf 1080989262411497479) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 1026937269984591936) (lf 16040845519) (lf 16040845519)) (node (lf 16712016103) (lf 855785094336987158) (lf 16712016103) (lf 16712016103))) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622121) (lf 8412670146501176623132) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804653068487) (lf 9150566962934502342742) (lf 135804653068487) (lf 135804653068487)) (node (lf 202317723467824) (lf 855785095008075808) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14563844233) (lf 131950724382760) (lf 14563844233) (lf 14563844233)) (node (lf 1423172670715166748) (lf 1035944469373550632) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 761941) (lf 1044912088490803208) (lf 761941) (lf 761941)) (node (lf 1153058409375531192) (lf 909828291610361904) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6375858207) (lf 131950455947328) (lf 6375858207) (lf 6375858207)) (node (lf 15638077639) (lf 8412697176895033917484) (lf 15638077639) (lf 15638077639)) (node (lf 9445746397715736690848) (lf 7305703363693911605260) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3277089) (lf 8781587035567761784900) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 8191291226307494019142) (lf 155653)) (node (lf 10671579287) (lf 963886877818667092) (lf 10671579287) (lf 10671579287)) (node (lf 14564335813) (lf 8412724198492798189612) (lf 14564335813) (lf 14564335813)) (node (lf 6778806339) (lf 909828289194442764) (lf 6778806339) (lf 6778806339))) (node (node (lf 1269899) (lf 3178841) (lf 1269899) (lf 1269899)) (node (lf 1333091880732508168) (lf 1117018061242564708) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7584096337) (lf 1008923970718318656) (lf 7584096337) (lf 7584096337)) (node (lf 1117024664621465828) (lf 972878684648833046) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 62125695672361) (lf 8043744272225569259548) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191327264458147414166) (lf 9150593984532266614870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303419363537) (lf 999900283084193824) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972865490509791368) (lf 94562295316487) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4228309039) (lf 1026938369496236072) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 828747002958528520) (lf 14832853149) (lf 14832853149)) (node (lf 1941725) (lf 1071957878195994672) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335431) (lf 3506477) (lf 1071984269159415896) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 1117009264881107028) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7181295691) (lf 981884780365217846) (lf 7181295691) (lf 7181295691)) (node (lf 1603345245797105732) (lf 7674566191972782178324) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 385035) (lf 3490145) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 85766202261532) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1117015860944044096) (lf 5839151123) (lf 5839151123)) (node (lf 1071986469458690250) (lf 7969885235038023893014) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14295408787) (lf 819740897712504843) (lf 14295408787) (lf 14295408787)) (node (lf 1080961229026328720) (lf 8855446047466539712540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272279) (lf 8486529214475047567450) (lf 15101272279) (lf 15101272279)) (node (lf 958547) (lf 7231916401692590342182) (lf 958547) (lf 958547))) (node (node (lf 120407194820755) (lf 1080958476085461003) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033746499) (lf 1035953265466703912) (lf 5033746499) (lf 5033746499)) (node (lf 6376054863) (lf 7453367386077380771848) (lf 6376054863) (lf 6376054863)) (node (lf 3350935) (lf 882809992917844030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 1008926169741606923) (lf 11476983971) (lf 11476983971)) (node (lf 6241787973) (lf 8265105215404137693238) (lf 6241787973) (lf 6241787973)) (node (lf 131407277777123) (lf 5903651740395191353366) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3457387) (lf 1433759) (lf 1433759)) (node (lf 15906250925) (lf 8412490002516081475612) (lf 15906250925) (lf 15906250925)) (node (lf 102762974726246480931749908) (lf 8855401042256591503444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856897071) (lf 1071984264730230806) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256632915856606773254) (lf 1035913683047514123) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503480342) (lf 981879282806915112) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 9150639026026098540640) (lf 1794139) (lf 1794139)) (node (lf 991351) (lf 7231979452087373643814) (lf 991351) (lf 991351))) (node (node (lf 85835946946058649289785356) (lf 1080963973643681803) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 8486322023603420708908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 127556637884486) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1368199) (lf 3457357) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 1035951066443415563) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731143) (lf 8486529194683838267446) (lf 7449731143) (lf 7449731143)) (node (lf 9076870068535266394310) (lf 1044928582104989718) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 963856087936139292) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 9150611997831264501844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 7453376403172240179226) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14563860629) (lf 117656804573224) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 117653516058664) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253801626) (lf 936833392740794394) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2039929) (lf 7674737340853250474026) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489035404) (lf 123154631229504) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503777987) (lf 8486457131592242069548) (lf 15503777987) (lf 15503777987)) (node (lf 123710025113761) (lf 7231844329804901122060) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 7969885257028256448574) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3424553) (lf 8781623065464292442182) (lf 286731)) (node (lf 14966579351) (lf 1008922874092453972) (lf 14966579351) (lf 14966579351)) (node (lf 14564237449) (lf 9150593961442522431532) (lf 14564237449) (lf 14564237449)) (node (lf 7181459491) (lf 127555697999884) (lf 7181459491) (lf 7181459491))) (node (node (lf 3020038157) (lf 3391835) (lf 3020038157) (lf 3020038157)) (node (lf 90068884478223274941366282) (lf 1117019160485757030) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206735) (lf 1080981565829988416) (lf 15101206735) (lf 15101206735)) (node (lf 1630363545429098538) (lf 7231979443291280621590) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 945840594210685075) (lf 3408255) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 62126769446953) (lf 8634040082585348653084) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 9150611998930776129622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419314385) (lf 7453367399271520305184) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 972878685320413320) (lf 954857684640038923) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12819292319) (lf 1117010363385823272) (lf 12819292319) (lf 12819292319)) (node (lf 1008927827197329564) (lf 828753600028393480) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 210014640652350) (lf 7674737344151785357360) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 123705863954589) (lf 1008923973335646294) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416439491) (lf 1053942375476887606) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676963) (lf 7231871355800711905300) (lf 15906676963) (lf 15906676963))) (node (node (lf 81605370723245044590002182) (lf 3391845) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538393350157) (lf 1008892084880736284) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 1117018059967332416) (lf 14295916691) (lf 14295916691)) (node (lf 1071985919098699946) (lf 7674755344256643710998) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1220741) (lf 954848888546885643) (lf 1220741) (lf 1220741)) (node (lf 3691405331) (lf 8855464061865049227292) (lf 3691405331) (lf 3691405331)) (node (lf 1777879) (lf 8855473103149164445786) (lf 1777879) (lf 1777879)) (node (lf 811091) (lf 8191147093527231856678) (lf 811091) (lf 811091))) (node (node (lf 1286173) (lf 100064618348598) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1053968763756265512) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 8781623031379431981064) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 972881985465417790) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3260741) (lf 1155205) (lf 1155205)) (node (lf 15369347235) (lf 1026940571136852058) (lf 15369347235) (lf 15369347235)) (node (lf 1495245659191197764) (lf 9150548930943806783542) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 131407277777095) (lf 6493974572352735019030) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 9150359765465805717532) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 8486484175180238897236) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7449960527) (lf 7305676349792728727578) (lf 7449960527) (lf 7449960527))) (node (node (lf 84023517546408279781031942) (lf 1080949679992307723) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1080958476085461032) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955624935450) (lf 9150621013826612281444) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 974951) (lf 8781559997477323096102) (lf 974951) (lf 974951))) (node (node (lf 85837127663780156267462668) (lf 116557292929088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369674949) (lf 963864884029161516) (lf 15369674949) (lf 15369674949)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277077) (lf 127556906319946) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3260753) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 88859811120685952352403462) (lf 1080987063388209163) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 8855473083357955145782) (lf 14966989007) (lf 14966989007)) (node (lf 9076870068535266164902) (lf 7231916392896497319958) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11879456905) (lf 3424633) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 1035913683047809052) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 8855491114249139077204) (lf 122610110881991) (lf 122610110881991)) (node (lf 1076488969238724782) (lf 7305658338692754096160) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416376969) (lf 125351036780551) (lf 12416376969) (lf 12416376969)) (node (lf 1556650) (lf 126450682822696) (lf 1556650) (lf 1556650)) (node (lf 6510321755) (lf 1071953476190060592) (lf 6510321755) (lf 6510321755)) (node (lf 206716307144792) (lf 8781559999676346351658) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 4228128799) (lf 125353654517824) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 8043744281021662281772) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 828753600296828940) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440925) (lf 8191327250706466537534) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 8191327257303536304202) (lf 548899)) (node (lf 35736342749213) (lf 1035944471588290644) (lf 35736342749213) (lf 35736342749213)) (node (lf 15638143113) (lf 9150611975841031946284) (lf 15638143113) (lf 15638143113)) (node (lf 15369789603) (lf 1044946173620207628) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 3539291) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 1117021359509012586) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206673) (lf 1035947767908483136) (lf 15101206673) (lf 15101206673)) (node (lf 131407546245323) (lf 7969849206241004863510) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10182981046450943836164) (lf 3539327) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 91882494582086001678942224) (lf 8412697168098940895260) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526963769431) (lf 8855491115348650704982) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445818464107210014928) (lf 8781532972581023940640) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10404368998033204142090) (lf 981879285827190828) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 35738221944865) (lf 1053962166686400552) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332690001999) (lf 855785093397463048) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249018081) (lf 8781541988576371720240) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7158066364012550996100) (lf 3309885) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863938193) (lf 1026938369496236043) (lf 123705863938193) (lf 123705863938193)) (node (lf 981897982089117834) (lf 8043735279319965663286) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676933) (lf 7969786154746709934100) (lf 15906676933) (lf 15906676933))) (node (node (lf 1433745) (lf 3539301) (lf 1433745) (lf 1433745)) (node (lf 11068316686594672508940) (lf 1080949679992406044) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14698569923) (lf 1080992560946430016) (lf 14698569923) (lf 14698569923)) (node (lf 16175177957) (lf 7969930271034297679894) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670533) (lf 963856091493089308) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 9150620974244193681436) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 9150666044325327929434) (lf 15101272277) (lf 15101272277)) (node (lf 2023651) (lf 882806693175001126) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 981884783385329718) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 1117021358502264872) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099727) (lf 6124985642184786214924) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1613957) (lf 3260743) (lf 1613957) (lf 1613957)) (node (lf 15369347205) (lf 1117012563415990362) (lf 15369347205) (lf 15369347205)) (node (lf 5436465227) (lf 8634058111277509328950) (lf 5436465227) (lf 5436465227)) (node (lf 128108608413863) (lf 7969714098252183502870) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957261) (lf 3375473) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8043600157037493141532) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 8412724220483030745172) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192090855) (lf 7305703371390492999706) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14429708439) (lf 94560953106443) (lf 14429708439) (lf 14429708439)) (node (lf 135802505322663) (lf 981884780365135912) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610379350171) (lf 8855491124144743727206) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986667575) (lf 1044953871946547238) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 117656804573248) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1035922479140831276) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517664) (lf 7674521151578461880332) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227927) (lf 127557308973136) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122437) (lf 3391829) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 1035953265466703883) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 963886874261880896) (lf 16040714443) (lf 16040714443)) (node (lf 15638257893) (lf 8191147084731138834454) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027202705) (lf 3539321) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 7896161312436369653788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 8412697199984778100822) (lf 122609976631495) (lf 122609976631495)) (node (lf 202317723713584) (lf 7305703374689027883040) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 12416458901) (lf 128649974317067) (lf 12416458901) (lf 12416458901)) (node (lf 4362575917) (lf 981901273039798312) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 7453115184498247565320) (lf 6510321749) (lf 6510321749)) (node (lf 1153058410315186360) (lf 855785096081817648) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6375596059) (lf 128651921014848) (lf 6375596059) (lf 6375596059)) (node (lf 15637995717) (lf 8855401020266358947884) (lf 15637995717) (lf 15637995717)) (node (lf 8302034753247350751392) (lf 1044926382410612748) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178785) (lf 7969903274725300846660) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1044953874765119568) (lf 1204357)) (node (lf 53330676293661) (lf 1053958870366240852) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044953874094915720) (lf 9150638997438796218412) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15772442819) (lf 1044953870201716748) (lf 15772442819) (lf 15772442819))) (node (node (lf 774704907479523466) (lf 3318163) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745452195) (lf 1117024657037197323) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1026943867054456896) (lf 1728595) (lf 1728595)) (node (lf 131407411962059) (lf 7453367393773962166294) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220755) (lf 85764591550475) (lf 1220755) (lf 1220755)) (node (lf 132503030833297) (lf 9150566931048665137180) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509781) (lf 8486511200076538052698) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445818464106941382832) (lf 8781587015776552484896) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10537361555) (lf 1026915279751708683) (lf 10537361555) (lf 10537361555)) (node (lf 1441187619047604256) (lf 1035951066443415592) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338079) (lf 999900281473581064) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 8191291214212866113584) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 1080981567373705302) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478159274122) (lf 8634031089679745056822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13208400242012121219142) (lf 7969903248337021779988) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1695883) (lf 3457383) (lf 1695883) (lf 1695883)) (node (lf 11611234445) (lf 7822194192156302082076) (lf 11611234445) (lf 11611234445)) (node (lf 48933972369477) (lf 8265105231896812109908) (lf 48933972369477) (lf 48933972369477)) (node (lf 1957999) (lf 8191327228716233981974) (lf 1957999) (lf 1957999))) (node (node (lf 30238650327059) (lf 1008892087766876188) (lf 30238650327059) (lf 30238650327059)) (node (lf 11437260579116744491030) (lf 819749693805658152) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711950553) (lf 9150612004428334268512) (lf 16711950553) (lf 16711950553)) (node (lf 991349) (lf 972878685722574886) (lf 991349) (lf 991349))) (node (node (lf 33537319477269) (lf 1026920777309929483) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 7896026213243641315372) (lf 1613893) (lf 1613893)) (node (lf 1008928926708973726) (lf 7010429357724455305228) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211535) (lf 127556503666756) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 1026943869403299936) (lf 30239321546787) (lf 30239321546787)) (node (lf 5302214727) (lf 8486511180285328752694) (lf 5302214727) (lf 5302214727)) (node (lf 135805726941383) (lf 828753600967917590) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8633895967397272535068) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 9150593983432754987092) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192058031) (lf 882806692369694746) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551422750854) (lf 9060220968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974287310998) (lf 1053942375476805672) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122610245001371) (lf 666609718516678668) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577781975) (lf 855785095679164458) (lf 16577781975) (lf 16577781975))) (node (node (lf 720662262378037388) (lf 119852807749643) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027736550504854511622) (lf 7896161321232462676012) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025212065) (lf 7453178237092054122508) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162395) (lf 1071975470918910040) (lf 3162395) (lf 3162395)))) (node (node (node (lf 221195) (lf 3359063) (lf 221195) (lf 221195)) (node (lf 8486322024707295297670) (lf 1080989263955099748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297862) (lf 1035944469373550656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905372803301) (lf 882806692101259286) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1812111379) (lf 3391869) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 8486457122796149047324) (lf 62125695688745) (lf 62125695688745)) (node (lf 122609976533143) (lf 8412724221582542372950) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107241) (lf 882806692772347936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416458889) (lf 136348502523944) (lf 12416458889) (lf 12416458889)) (node (lf 1564735) (lf 1053958868151468072) (lf 1564735) (lf 1564735)) (node (lf 6241820701) (lf 1044916486537379848) (lf 6241820701) (lf 6241820701)) (node (lf 761917) (lf 936849889374634032) (lf 761917) (lf 761917))) (node (node (lf 10805829787) (lf 131948912050187) (lf 10805829787) (lf 10805829787)) (node (lf 14027382921) (lf 8486484153190006341676) (lf 14027382921) (lf 14027382921)) (node (lf 9445746396616225063072) (lf 7674638245168773726220) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326241) (lf 8191327254005001420868) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 1044949476047454278) (lf 286725)) (node (lf 12819095707) (lf 981901276059746388) (lf 12819095707) (lf 12819095707)) (node (lf 15638077637) (lf 8486511174787770613804) (lf 15638077637) (lf 15638077637)) (node (lf 6778806307) (lf 936849886958714892) (lf 6778806307) (lf 6778806307))) (node (node (lf 1400971) (lf 3277145) (lf 1400971) (lf 1400971)) (node (lf 162730942472200) (lf 1053968763756265483) (lf 162730942472200) (lf 162730942472200)) (node (lf 6510223377) (lf 1026938369496236096) (lf 6510223377) (lf 6510223377)) (node (lf 1925227) (lf 999900282413105174) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 8265105201110486532124) (lf 35737416605713) (lf 35737416605713)) (node (lf 9076798002144061571222) (lf 8486529212276024311894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507191877809) (lf 127555698163744) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 972878685320429716) (lf 94567060209708) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4228309023) (lf 1035945568885194792) (lf 4228309023) (lf 4228309023)) (node (lf 15101305045) (lf 828750301493461000) (lf 15101305045) (lf 15101305045)) (node (lf 17181802716) (lf 7305766433879904206896) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 1597575) (lf 3522861) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516225552) (lf 1117009263874179083) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7181393995) (lf 1008906378532094006) (lf 7181393995) (lf 7181393995)) (node (lf 195720855199842) (lf 8191075026037589147668) (lf 195720855199842) (lf 195720855199842))) (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (node (lf 33538393350187) (lf 954848888546983964) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430150867) (lf 1035953265466703936) (lf 14430150867) (lf 14430150867)) (node (lf 1071986469458690218) (lf 8191246163922941165590) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10537312389) (lf 85770967187484) (lf 10537312389) (lf 10537312389)) (node (lf 131953275027600) (lf 9150593952646429409308) (lf 131953275027600) (lf 131953275027600)) (node (lf 136904298930391) (lf 8634103167064992415834) (lf 136904298930391) (lf 136904298930391)) (node (lf 974947) (lf 7305703377987562766374) (lf 974947) (lf 974947))) (node (node (lf 14698143899) (lf 1116987274648551468) (lf 14698143899) (lf 14698143899)) (node (lf 6644359235) (lf 1053967664244621352) (lf 6644359235) (lf 6644359235)) (node (lf 6376054815) (lf 7674728314962298044424) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 891817192172601406) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 1008926172627337306) (lf 15235080355) (lf 15235080355)) (node (lf 5436383245) (lf 8412679167994082541622) (lf 5436383245) (lf 5436383245)) (node (lf 128108608643271) (lf 828747003898052630) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695903) (lf 3506539) (lf 1695903) (lf 1695903)) (node (lf 15906218125) (lf 8486276978811053899804) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726248130400518164) (lf 9150548947436481200212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584211023) (lf 7010483408616565243930) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256777031044682629126) (lf 1053928081825431563) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091751) (lf 1008900880973791272) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 9150666047623862812768) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147495) (lf 8191210143922015158310) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127537679366701088780) (lf 1116992772206690358) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14295802051) (lf 8855256905078282829868) (lf 14295802051) (lf 14295802051)) (node (lf 53332690051105) (lf 7969660049559096819724) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178773) (lf 1071965575314260038) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3490125) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1053965467167572064) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 8634103147273783115830) (lf 7449862223) (lf 7449862223)) (node (lf 9076870068535266394278) (lf 8781415873493153955862) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 981870486714056732) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 8634112170965712289876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8855513644349823500462) (lf 8781587012478017601562) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805764233) (lf 119852807553035) (lf 10805764233) (lf 10805764233)) (node (lf 16711622839) (lf 119852807749672) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 792721503199559712) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1693419988264583256) (lf 7969885246033140170794) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 125351036977159) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 8634031084182186917932) (lf 14430101703) (lf 14430101703)) (node (lf 141302345490593) (lf 7453205258689818394636) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326235) (lf 8191246185913173721150) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548875) (lf 3457321) (lf 1071984267951456326) (lf 548875)) (node (lf 14966841503) (lf 1026937272333533268) (lf 14966841503) (lf 14966841503)) (node (lf 15637979273) (lf 8486529189186280128556) (lf 15637979273) (lf 15637979273)) (node (lf 15504023779) (lf 7674737324360576057356) (lf 15504023779) (lf 15504023779))) (node (node (lf 3020136461) (lf 3440987) (lf 3020136461) (lf 3020136461)) (node (lf 10994736874783114616842) (lf 1117019159478976523) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16174948559) (lf 1117010363385823296) (lf 16174948559) (lf 16174948559)) (node (lf 1630363545428901930) (lf 7305766419586253045782) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1220629) (lf 3441023) (lf 1220629) (lf 1220629)) (node (lf 62125695639569) (lf 8855401011470265925660) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777753) (lf 8634112172065223917654) (lf 1777753) (lf 1777753)) (node (lf 141303419314353) (lf 7674728328156437577760) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269787) (lf 963864887317676076) (lf 1269787) (lf 1269787)) (node (lf 105015575691422) (lf 1008926169741606952) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826911) (lf 8191102041038283653128) (lf 1826911) (lf 1826911)) (node (lf 210014640521278) (lf 7969885249331675054128) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 15100813471) (lf 1008923970718318603) (lf 15100813471) (lf 15100813471)) (node (lf 129206509461699) (lf 1080963973643763766) (lf 129206509461699) (lf 129206509461699)) (node (lf 15369789637) (lf 1044926382947483668) (lf 15369789637) (lf 15369789637))) (node (node (lf 1187979) (lf 3424613) (lf 1187979) (lf 1187979)) (node (lf 11068316686594672508940) (lf 1026906483658653724) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14698602707) (lf 1053968763756265536) (lf 14698602707) (lf 14698602707)) (node (lf 16175177963) (lf 7969903249436533407766) (lf 16175177963) (lf 16175177963))) (node (node (lf 14295408773) (lf 954848892238331932) (lf 14295408773) (lf 14295408773)) (node (lf 1515669) (lf 9150611967044938924060) (lf 1515669) (lf 1515669)) (node (lf 16711885015) (lf 9150621008329054142554) (lf 16711885015) (lf 16711885015)) (node (lf 811059) (lf 1044931881713664038) (lf 811059) (lf 811059))) (node (node (lf 18143888236565) (lf 100059853537291) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1080990361923141672) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195679) (lf 5534689831825006821388) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227913) (lf 999903583229689918) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 1876131) (lf 1035947767908483083) (lf 1876131) (lf 1876131)) (node (lf 1495245659191197708) (lf 8265123229802647207990) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 131407277777063) (lf 828750302432985110) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 819740898383806492) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 8634058127770183745620) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7449960495) (lf 7674611231267590848538) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671546515) (lf 1116978478555529244) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 1116987273641295912) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765561280206010400794) (lf 8855491123045232099428) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 974935) (lf 8191291208715307974694) (lf 974935) (lf 974935))) (node (node (lf 88521223397525) (lf 116553870213131) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295801989) (lf 981879282807078956) (lf 14295801989) (lf 14295801989)) (node (lf 53332555800609) (lf 828744804203675660) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293461) (lf 1071967774337515594) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3293521) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059360931) (lf 1117015861950873696) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040730831) (lf 9150620988537844842550) (lf 16040730831) (lf 16040730831)) (node (lf 9076870067985174806694) (lf 7305703369191469744150) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940553) (lf 3449251) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 1053928081825726492) (lf 12819226791) (lf 12819226791)) (node (lf 135804653084887) (lf 9150639019429028773972) (lf 135804653084887) (lf 135804653084887)) (node (lf 1974385) (lf 7674593220167616217120) (lf 1974385) (lf 1974385))) (node (node (lf 14563860617) (lf 125353386082344) (lf 14563860617) (lf 14563860617)) (node (lf 1556634) (lf 131948912050216) (lf 1556634) (lf 1556634)) (node (lf 6241869909) (lf 104465953628222) (lf 6241869909) (lf 6241869909)) (node (lf 141303956300009) (lf 7969930282029413957674) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6375612447) (lf 126452897726528) (lf 6375612447) (lf 6375612447)) (node (lf 8486466157489704943750) (lf 8265105209906579554348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345441441) (lf 7231871351402665394188) (lf 141302345441441) (lf 141302345441441)) (node (lf 3473693) (lf 1044953873557159998) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 1044953874362466378) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 1035944469373550603) (lf 53328528793629) (lf 53328528793629)) (node (lf 1044953874766020804) (lf 8634112148975479734316) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15772475619) (lf 7969930265536739541004) (lf 15772475619) (lf 15772475619))) (node (node (lf 6346382602072256233604) (lf 3162463) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11611234467) (lf 1117021358502264843) (lf 11611234467) (lf 11611234467)) (node (lf 16174948497) (lf 1053962166686400576) (lf 16174948497) (lf 16174948497)) (node (lf 131407546245291) (lf 8191210135125922136086) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1243039678052057092) (lf 9060024331) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 91882494649641645491191824) (lf 8486484144393913319452) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526963769429) (lf 9150639020528540401750) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445818464107210014896) (lf 1044943975939096608) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404368998033136959498) (lf 981879282806915083) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1441187619047702576) (lf 1080983764853276712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338135) (lf 882806691161735176) (lf 6510338135) (lf 6510338135)) (node (lf 17248952545) (lf 1044946176036126768) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 1035945571099918422) (lf 15100813457) (lf 15100813457)) (node (lf 1053955576127045770) (lf 8265096208204882935862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1062977070778040516) (lf 1044931880505704468) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695889) (lf 3359079) (lf 1695889) (lf 1695889)) (node (lf 1351112876580225036) (lf 1116978477548240924) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 14698569875) (lf 1117021358502264896) (lf 14698569875) (lf 14698569875)) (node (lf 16175177901) (lf 8191291199919214952470) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295474325) (lf 981870486713761803) (lf 14295474325) (lf 14295474325)) (node (lf 34638307680279) (lf 8855491083462813499420) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885013) (lf 8486529217773582450784) (lf 16711885013) (lf 16711885013)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635))) (node (node (lf 33537051025429) (lf 981884780365135883) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161633475) (lf 1117024657037197352) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099679) (lf 6272559594774731063308) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 936856486981271620) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 1876101) (lf 1117012562409111563) (lf 1876101) (lf 1876101)) (node (lf 5436465223) (lf 8855419040162426601526) (lf 5436465223) (lf 5436465223)) (node (lf 131407143526599) (lf 8191075027137100775446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 3408241) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8264961085922410414108) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 8486511196778003169364) (lf 1761367) (lf 1761367)) (node (lf 132507192090831) (lf 7674638252865355120666) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14429905047) (lf 100064618266664) (lf 14429905047) (lf 14429905047)) (node (lf 135802505322647) (lf 1008906378532012072) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510733373595) (lf 9150639029324633423974) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130791) (lf 8781623047872106397734) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 117653516058635) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664488512300269574) (lf 1053936877918748716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 12986944728738600452128) (lf 8191029985643268849676) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277079) (lf 1071971072872398928) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (node (lf 1035923583015338118) (lf 1053967664244621323) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 981901273039798336) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803303) (lf 1044931880639922198) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 8043735265026314502172) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 8486484176279750525014) (lf 122609976631447) (lf 122609976631447)) (node (lf 1657386792661942320) (lf 8191147090228696973344) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14563942549) (lf 128652189450280) (lf 14563942549) (lf 14563942549)) (node (lf 4362575901) (lf 1008922871206674472) (lf 4362575901) (lf 4362575901)) (node (lf 794717) (lf 7674476113383164837896) (lf 794717) (lf 794717)) (node (lf 1153058410315055288) (lf 882806693846089776) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 4228112407) (lf 128649974513675) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 9150548925446248644652) (lf 13356277897) (lf 13356277897)) (node (lf 9445746397716005191840) (lf 7305676342096147333132) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 7969930296323065118788) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335429) (lf 3391789) (lf 8781623070961850581072) (lf 1335429)) (node (lf 53330676293649) (lf 1080980467862077524) (lf 53330676293649) (lf 53330676293649)) (node (lf 1044953874766020744) (lf 9150666019036560490540) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15772442787) (lf 8781623033578455236620) (lf 15772442787) (lf 15772442787))) (node (node (lf 774704907278172292) (lf 3342687) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15772016811) (lf 1117024658312331376) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 1035951066443415616) (lf 5839167571) (lf 5839167571)) (node (lf 131407411962027) (lf 7674728322658879438870) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14295408787) (lf 774704900767711243) (lf 14295408787) (lf 14295408787)) (node (lf 97318457409680) (lf 8412724189696705167388) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564384981) (lf 8634085152666482901082) (lf 14564384981) (lf 14564384981)) (node (lf 9445818463007429755056) (lf 1044953871543894048) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120407060603027) (lf 1035922479140667403) (lf 120407060603027) (lf 120407060603027)) (node (lf 1441187618913386528) (lf 1053965465221333032) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6376087639) (lf 127555697967112) (lf 6376087639) (lf 6376087639)) (node (lf 3252619) (lf 1044949474571059248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 1117010364392734806) (lf 1368227) (lf 1368227)) (node (lf 5436432453) (lf 8855392018564662329398) (lf 5436432453) (lf 5436432453)) (node (lf 13208400242012121219110) (lf 8191291198819703324692) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302663) (lf 3359083) (lf 1302663) (lf 1302663)) (node (lf 15906218155) (lf 7895981168451274506268) (lf 15906218155) (lf 15906218155)) (node (lf 48933972254741) (lf 8412679184486756958292) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856929895) (lf 1044953870872805398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47830836371475) (lf 1026906483658555403) (lf 47830836371475) (lf 47830836371475)) (node (lf 11437512784544503578662) (lf 94562295316520) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843417) (lf 8634112177562782056544) (lf 1843417) (lf 1843417)) (node (lf 958565) (lf 999900283486847014) (lf 958565) (lf 958565))) (node (node (lf 33537319477261) (lf 1035927978913873974) (lf 33537319477261) (lf 33537319477261)) (node (lf 5704818755) (lf 8043600165833586163756) (lf 5704818755) (lf 5704818755)) (node (lf 1008928926708908190) (lf 7231790286609372577804) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244303) (lf 1071964475802632260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3375437) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 1026943867054456843) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 8634085132875273601078) (lf 6375989323) (lf 6375989323)) (node (lf 135805726941351) (lf 1044926383081701398) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 8855256896282189807644) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 8486529211176512684116) (lf 47834326425623) (lf 47834326425623)) (node (lf 131407411994831) (lf 999900282681540634) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805764245) (lf 4295294987) (lf 10805764245) (lf 10805764245)) (node (lf 1107986675685179542) (lf 1080963973643681832) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 720652914045222924) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577781943) (lf 999900283755282474) (lf 16577781943) (lf 16577781943))) (node (node (lf 990879889489084564) (lf 119856096297024) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 8043735273822407524396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179345) (lf 7674539165976971395084) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195163) (lf 127558248497246) (lf 3195163) (lf 3195163)))) (node (node (node (lf 352267) (lf 3408215) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 1080989262411497483) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 1053958868151468096) (lf 1712209) (lf 1712209)) (node (lf 16175145189) (lf 891813891356016662) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 8634031075386093895708) (lf 62126769446959) (lf 62126769446959)) (node (lf 135804653068439) (lf 8486511197877514797142) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419363561) (lf 891813892027105312) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14564139169) (lf 136347495235595) (lf 14564139169) (lf 14564139169)) (node (lf 35738356211759) (lf 1080980466318344232) (lf 35738356211759) (lf 35738356211759)) (node (lf 761885) (lf 5903633718300100444168) (lf 761885) (lf 761885)) (node (lf 208914994659388) (lf 972878686393663536) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10805829783) (lf 136348502523968) (lf 10805829783) (lf 10805829783)) (node (lf 15638143175) (lf 8634058105779951190060) (lf 15638143175) (lf 15638143175)) (node (lf 1859683) (lf 8191147079233580695564) (lf 1859683) (lf 1859683)) (node (lf 3162407) (lf 8781623064364780814404) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p44340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230447f91bf921a1e2a403c339100d46f607f91bb867245528dcc0b7064d10e62348438a36746cc21e51b788aa01641d283d8a36b01641ec51b3804e032a8d8c00900d91f163e280aca35f01640a351ad8d1210aa8d5c5cd20dd46a63d7886aa34f1eec0565101a20209a28d2c13709a5238647f88e10e65468e388832690571ebc41551a1a1f201ca8cfc0d704fe0b3c403519d86c60d7289ac3930631443e2e6848a900f016489a889d100e099c0088007221d44d602c87b30fb244d2896d12d04d520e64678838a3371c441915115815a44541135199854a0c7a8cbc7d50fc1447e00b80ad223e1e7240cc89d1031465617386eca3271c0c8394859907a21623dec7bd015941be056848b20de1eea8c8c2e70e29463e8bc839ea31b0f2483147e3847e1f8a8c5c059019e024403687af0f71462607f8144a30f15b425185910a9543d603290f4851701fc1455185a2de460e1409181901e23c28b7c73d22dd45fe1ba8301073d45f61b18330a187430c406517b8faa1fe204bc08301ce0b0c04b517991da210a8bbc2e304e945d63b491738efe23ac47f88fc901f237440750f585c643d28b8d0a50ba945be3a28768a2db2434446c8ff111945ae1868396a2d31f5440b48ed91de23b23e1c7c30159459e44188a7122521d647f8874a2cb04a419851638e9e165c3c749099216242487347c98f9223e43d6516188de032a8afc47b0b7d457602e87c1100a02b4368826c902b0a34056911f1029204e47b8812a2b7177c2845159847a18ec136480391ce200a8abc7f90f5f239c3d7515580b602b4897814ca2a7022421c47b791f21eda82ec7330efe417446f5151a29a1e3a8a7c73d21ce45363bf905d1211452e82288aa812f013404b513b80fe017411e913b051a20048a4c8f9102944b68968802a253017489d47ff808a011c0f147a58d8230623d1c859015a1e943e2479b8ffe201c3cd87a30f56215c89451478f7e02b2894d12900dd45161d19143815a0f643df914191ce214a89fc807113a215a89ec4730b8544ee11e8268a2730e9427083dea26f03fc3d0513580d600140a2512ba25602b2899c089226311a406547a18f4202b23eac8e70fa944be3ea912d91ce1efa3d0c7a10f8144ae3e18317105b1e8c416512980120f623e8c8f70fa1449e03590f9815a43e43d547e385de01941a382748faf233c3f147a18f421f5c0a2510ba2161ffa892c1f10289448e47b87fe8fbf23e43ef484f91ee213a890c0ad0fbe447e47c87bca23b1fd4111511b81ba44661109117815a445687c87f4a22702cc18f51118fae233c402510f828a01ac886c7d1221723dc3d5510991f21f22883c7a3100d4416486910391fe2302880c807015a1e8c3e150ff8f721e7e3cf87cb022543f611e8266a1f70c4c056882921f323dc3dd50f780ca0bbc87ac23f04e943ce03282ef047e09da878c91111b71bd43d4c7a911b5411e3a2878d208e1d9a877c4770b8541263a29048848f091c39d50ed8cf61dca875c15706bd43a60948184a1cf1d143c747a791da1e9c4218396a19b1dfc2eb90cd11f943963ad83650eed438e3be8398a1c3055c28450dfa10e00d2609c30d18254376120804d04b1436e3a8878ea1b304a486750d7894e431a417c90b105d435606485c0a1a7083c1c750d1821e433e1b48330a19b23fc45050cb8256077a864c4a70a46431e2c590c58256133a861c7a71085430625785230b0604c426750bf82620cc2471c8e30e6521de4778876a17b014412c487390e6222e485888aa177222c48588e8a17303c418f50b78d061dca43ec90b10f942d637e87868c4300bc0188620a167092417682a2a1630ba415150af8a661e543b950ad8f161bcc855c90912162352854c767214f174c852c8ed11de228a851c6370f0a1332850c75107060cfa84fc24106e542761b78373010e090417582a2a13713f427a810c8a170ec42855099811211c41d8843ca12f1e543bd5095816602dc2df509388ee083427e85ba80030024002800108ae13741eb814721232154328c8cf0fad191e32386510e75423e10185bea11b02f40618034a1171cfc31490898efe22bc4778900a10f090c39d50858e2a1c7c173908388f6032a840c105097141fe39a87390a0d41f610185baa0f71d5c3bc43af875a0ebc39d50798b26175a44bc8f7112d41de05880bf047141d60628238a0e703c41935071909e41be47b8868a0db04741258034a0d70b9c375450b811211c421a45058a161cdc28245f18be217ac3c345e38bc6176c3c3506787e214122dec0890756419a2dcc5bd018e16e2834c2030bca11b42df506788d210d2832c77f072e23f447f8840a0c7095c1278034a0c315c4213854920bf1dfc445905d921623ea82dc4270d1d416639e87690c4e415e47588ad91fe22b282ac57120a70ac4828c77f10462374481504f8e6e0814103835ca09b15c4213854ea09715b42a5448d891a125406550498ed21e34823c8e9208b242c48450438f2a0d9c820c5410eed40fe08581aaa07b1ce439b866b0cca0bc413a503ba076336c2898d02a077145428b8cc48ed71cf43a5876aa07332041ba8be8a06f0ddc1bc8bd8a06b2bc41ba8acaa06712ac2568034a0630c2437d502f848a0ba413e502d8ada1644815c4a30a9111362bb844ca0530c24158502784c60a023b3c73d0ecd) (q (ReplayFast.packedGroup 6 0x1ec945528f810201fc93d528d91da230a945c485089d4a2603e807b250f0ddc942c21d03954a0e8c3888f250323b43b3527f88da1264065527d810201fc35a86af14ea2a1c93dc6030d2149e6250854ea4ef21943f7527580ba215c8a09107228e003413452738106039406547338c7e22f43995271809e0262919c0f3246549be1ec91d300d549b623b81fd09ea49642ad82350b7549ae10180f323ad49a602d84e111f642440a6526783760242932c2d107260e22931c6170d49498616883930f8620ec1c4525f8b12079292ec03d07b23c368e9806c9bcf379c2238f0ca4b70b948d152598ab640fa92bc6170dd117ee29f85f58bf61e0c2fa5221812248841115255a12e08e2929c1f706720512928c63307a6102c2c184cea49f12bc2c085ab0ac149360ae84f10319486e358921aa2030b5411e8339220147ee10785c08cbb187c8fd46578cae197439d524b8106078a924c58b0f0d0ed61da83b30e75474602591d0a3d747ac7d448cb9196223c2a45169a2d20a42923c2e5217149162508548a45b039c91651a381ea468a921c47707dd49060d88220a47f1164453523d80c6082c06551bd85aa46f291dc04b0135479e0b691e6a473184431b523785ce0c7a8f0c06323c148d60228098a467179411c522d809a48b2918c04b01311e7e199838e832306443cf87e0a45f0b9410791d8a45b0b0c04d5083841e420a915c6eb0dd248a630b86aaa44f0e8c1eb52258dae032a911c10102b948863db87f6a43f15ec3bf521d88f64822841c2f32105486e30886aaa4331abc35551578ba201cc8ab82228f8f05143e38112a42f03fc0c8521581fa044a909c5d1044548460a3911104d9483e38687090f0d48368438258a2f7172c26d822322f6051a3e3c7d10f8d482e270814ca23b229c88e520985e61baa903c147232e064a902c3a907dd46f611e91bca3b7135c31c83eea3a307640728098a37b204c14851b587460f628d7c46b07dd46b6424877ea34f124c38f519fa11218928c5c0e5013543fe87f8090a2bb1ebc039515981d2026a89dc77f10920e6289cc2f3071d44d63c9877aa25b15c4462510f91fa22942e95101a1fa20048a48290a0db0174880503780ba44b281ac2dd22b940a622e91d08f37017c3cd490b825a41b2483c459221d24161689134920702048d6490185b646f247fc05f22b123ee22f913891f301ec8c548f780ce476a477c1eb235d239e0f5919e91c7115c8da48dd85aa44ea035c05900d501c602c807080db0164036407380b201ca0c8c07d0321099e02e8266851b01fc146419380fa064a0cbc07d032d0f6e02f83da87b3017c1ec409180f602421ebc05f07ad0f7e02f83de87bb017c1ee419580fa0652136c05d04d909a602e826884d70174135414d80b605320a3c05b028d052602d81488297016c0a5414580b60512226c4850899131e3a084c6898b1d0426244c38e82130a148c07f052110ae040842a8ed31cf43b4476d8e7a1db2260c74109810a3e03f828e91a740dc81a48d186ea40a2314c73f0c51189639f86248c4f1cfc31348cb91de238a45dc8ef117522064778880906723bc419480d91de2032457c8ef115d231647f88fa90c323fc430481f91fe207a3f5c8ff0fd51f2e47387ca914f23dc8d3484b91ee232a424c84b1091209e42588269023212c40847f390961fca452c8a71149224e45388929107229c441487b914e21ea433c8a710cd1fc645387f0917f237446248bd91ba22f2432c8dd10c922c646e88b08f3b242c3ce48b7921622fa44fc90b116d20f641e88d2913b20f444f4889907a2222438c83d10e10dee44e837a919f2274468489b919e226a443c8cf110d1fee46787fa802f23e400b477f920e1dfa47ec9050efd23ee47e877e91cb23ec3bf48df92061dfa41ac9010efd1cce47287328f3b237c399437b906a0dea00bc79d002d480e0f982d7071143f602e90fca40303fc892c05b224947f60f491fca2ef01948bb50b3810e42ca858c087216142de3c990b6886b022421a409f8106027a04dc083013509d60328274886f022421b443b811210ea13ec06504f909e6032827884ef019413b427b80ca09ea151c08705450576031815c8133020c04c409d8106027281fc085207d06ae04281aaa05f019481751ff8ff208828fec07d01fa06bc0c851fb8c3a00d28fcc7990f0d208e46e8822a3ef14ac3ac8772a3eb0b4406e8393062547ce05a86eaa31307cc02e833923110fbe03383eea3e316fc2e091ef895e159a8f6c6b3059120ee44e883aa3d73ce419c8e80a3d3165c5f651e782c20cc242ec83d10b91f7647b87dca3cb00c41e951e3810a08248ec51e183fe032a8efc23f04b147761f585088f830bb437640ad8f8202b28edc0f508d6032a8ecc0f523af11b406547cd919e1f328eac07f22a9474e42787aaa3a3016404087a3236d473e3ef88508873022421c51cd89ae170a8e5d17b044d46b61d291aca0931cf4824512da25a02b287ec2d521f94726428885b91f2216a3ddc08705c2032a037c059015a1eec47b87ab00de001c88051c7863a032a897c059238d214e056912f028d1efe05687bb0f7e23dc47387ab10a6471e036800907ad10f6044843ca0e341c42454bb3975e1b2c5d951c580ca0b8c06551c3a2ae089a8dec1f300fa46f28d8c059236147062e2848a9183) (ReplayFast.packedGroup 6 0x3eb2973d0450f15425e2a09096a5c7098c799529f8c02189a93ec49f0a22130a868c63f151f227c4554a75893e29d2545c8ad0c4d2a1e452891294eb14448b184c310ee243a532c5410b1217da50bc5870f0d267e2c384cc928b1d6c33e87930ee9154625785628a771b043c641c78aa2267c3f88a170a7625140e38a8f00fa01ec51c4a4f912a1fcc51cd0d10399267e50b855111fa20944cf4a178a764b8a4cfc55100f601fc39f8a7504a60adc4cf4551a53e14ee51c8a17118e14ec93e8a8a8a77285c4638a390aa229d439f853b149e020403f92d5150e15c4359932111f9285e9818a650b124b9c29d8a4f00fa020403d8867112649e450b9305099a0ef42b88450a5fb16249834a39a60629942c481c7260e2a3a2a8d30314ca16240e38a8f0f2a14ec527807d01021a048fb8a390946167c2a88891117e4bf2981d2e70a76293c0e38a8f00fa020403f856d258e223c448887710ca22fc9818a1709424c9c9848a750d024ca43c98a8b25aa2a1c30893110c6d4ca60e38a8f0d0247dc3b98a390e6a144431b83bd09814c2629d8a4f0ada020403e92c7112221949818a1700f64c22993d27d25222a2a981c08100fa14ec527856d258e224443292e70b1604dc9815325899a1ce431b5303810201ec26a83bd08a14b9e0e38543151d14ee094853aa5af0bac1c74d638952133229dc1c7151e358c96b8a650aea285c29d9298a5af358c0e38a8f261e4b9a6b1c585038e2a3c6b18a8b0f261e1c35b86b524fa267c53a88bf26061cfc46f4d638b0a4b5c3c38d6326014b5e96b932525222992992d2d7038e2a3c040807b00fe4c9454392d5117e4c3c50b874111be4c0c228899f07821ae453a5325838e2a3c040807b0d6229d422883c1142e4c3e29e9298a5af020403f885f10ca22dc96a92d7150e29d4359873f261e267a6b1c585038e2a3c040807f0f2a2994948885f116e4b5454381a1038e2a3c6b1879326471abc3c34d6588f61baa6b1ca8b0b8a01f4040807b090a113c433932311fa35946b1846901d2126a991d2e126434c0c4cf531f8d721e1a98ec7410af6237a98dc8af11854c663c98786a62f237c98ac7a90df54c4e43d88fca61f4c0c46f53078f2a1e1a956c593255315b42ea52998b0612a426741c7838e27c6475916e838f4a6453a9103038e4a3c54341c7838e27c45328797111a4aa488192ac93e315dc44687eb0e7a01f404088c5258e293c981899f13e24a244a292cb85364a860d08372838f223439e807d0102071c2b592a9118a299495092ca838f2a2c4468861038e02049838a65261e285c98284d326230ef4226530f90c215d4948530d90ea22b4312872d09814c1e94c8a7510c2071c040807b260e285c985c57b26130f042285307911a4c1429884cea60b01f4040849d0952129c5278a3925ff167c2a852fda5ae1e1a962c4a909a54a668b788eb22064b5c446929914ca4aa40e392c50ae215fc2bd8a4f128a285c25484cf03421e1c2f781dea5af020403f86b50d624b5c54552c5a2de23b439e883513e20dd497e5299a2de23ac881888d10c2071c94c8a17258a4bfa97ac67f0c6d4b161de857525ea020403d844f25222a2c33f86370bfe4b12981c37513e14c060d081e2a5ff071c8b788eb10c2223494c8a170aea020403d8450a5fb094c4cf529980fa02042bb9299258e293c2c183cd09a51a3e47288b70d1d4bee17886eca5f31d8428652f78ec20d7297ac08100fe1ad43588a8b150e4a44967d2cf25a94bce1e692f1894e1342977c5970a2a1752976c3cd09a94bae3cb84930bf90d061c18340a5d3237c45f8690a5cb129c26741c7838e4b94973c57b142d4b960e3813725c715fc4a252dd8ec2055c1ae41c7a5c6071c527810f0e7a01f4040807b11ca23f444587f124f2073496e52db906a453e476916e838f4b6c0e38a65021e453c971c9f106ee04a44a252e185360dca8a7c73d11fa1fc42c0807d00f607344a292d10342453c2c78562a5bf23b43b452dd928a04dc50b52db821e1d1424e84a9095e285c51c851325b34b3426152d7950e4b56360868ea5a7184435252d186fa4afe0d0836e838f071c040807b257e23ac430844ea57f04c495f8a16a59f22dc42f50a3879a428a0e3c1c70262285a965ca4f258f164c2a6529980fa020424e84a90a9e293a0e3c7450a2e071c451d2811145071e08785172596293c3a2807d010201ec03f81c70b9a4b1c4a292cf09861cb43b388eb11d21fac8819045039a1e3c1be869125322a1a967c745259b21ec4798766a59701f404092790942223c964c87709854b1e2e6851725871d140d092c30ecd4b161de808100fe12141e08a8b0d2229d435a9239150d4b0e3a288e9208a1e3c960c37d06dd071e28b81c70ba94afe28b876c838f165c51c8593149e145c3a281c7257b23ac3b341c7895e163c087807d00f61fac0e389452577161495cc1a10ac54ade45088a310ea23b426187290ecd4ad630a861300694a262bc9288a56722dc47252b1895215828e3c31b238d49e62b79278a2f345e41cc52af846a08b406552ada4fa1e1a955c30905694aa603e80810ad616042c38a4f24f2285a953c37d07314a9614d86a6a54715ac3c352a18b0a4a7e4a2837713e14a763f9877ea53745cc3b3529986f2267c94bc29b06d94a5629b90b6a527090415152918102))) (q (ReplayFast.packedGroup 6 0x1b0c3c6890f106622ec19f872f0c7d4346300929f0d864342a57c2e304ed465e8cb81968f4701f402f84d903ea1e8c91353ff8e8e18049ff8768a95b52b45058515140552b628b85131459507631d941ca95715bc25084c0a95322842ec54a78706519a99ed33d0bb152962ef85450b75528e36a8668a94315740d5549f8bbe1702a4ec7d910764992a4dc28b10324de2a4cd09107bd525e03180670a0a030c05f92990b7d52561c189b2a927453c421549186d228faa47c39f0bb252364528846a9170df4a33548980c60622a43c1f9290b13840a3548386120dd41cf54818bbe0612a3fc07f047a005aa3ec063030951ee03380650eba19aaa3cd34d0de551de19c88e68a1b1d7428654758d8618f2a39c06700c61ce439a850ca8e31b0c1c19366a8df1d243b3546d81b209fc16788a710a61eac002806a92cb138413f8964a87b50f44b2546b847a41b2894c2d5225151a64e68309143d519e484916ea8cb1adc3c3546383d6089a6d4c0c101620c9a6bbcda9088635da9d2c56f27494b9e3b392e711d151863b08360a8bf21548a08651228e002c0a3545d8e721cd4284545b929e08744ff50b58dfe42d2a2cc85b1001515e30086248cdb0b6c40346698cda1cd433454558072449a7bbc27f1eed514e3a2878aa8a315742df51a58b1646929b5c1f126d5513e2c18786a89b21d4450944b8aea1752937c015000e49baa24c2130305511e35a8636a887150ca215439a8722582a22c49f0981510e031806106d2062c0c4812920ed51063ad8365285150fe186839ea4bb0e8c92e543d93aa0c3451e543b935a0c344e1482b90560c52a1cca1504c626c2a1bcfc30c763f82a1ac38321b650ce1cb943190922452a17c5850342077aa16c2bb063d50ae2c28786a8530194031835ea84f183c335512f8f62215489754258d421a8c332526583da4992a11d10d02955086167906c8f371e6c134541f9612145458f541d85ba09a2016c021004e00b4019903309a13be632a93769de33be413f8ef0a83702dc05a86eca8330eac21a541785a6034c8a35415848e09d2a09c547032d50460f880ff0299503e258940d87721cea46ec55d0a151c7616a826c8e331c643c0871c9037042427c815c861707dc0a6430381021a2411e830320da09a446e8809061620f4369430386060a3440d9149107a1ef418786d286070c1418193aba7561b4aa05c8771085502639d940788ea1a741dc8436a80b237c45f868aa80722fc448540180ca09dc01580caa7ff23ac4568624a7fb129c9fdc7610e7546be20e91af08414fe62c485f8a7ef080499d53f58b264fd439687291183230434553f58b260ca49f64a758aea29d29f9c7852477078491d81dea79b183c9e653f190ce22ca9f7c7610a054fb62b685930a914fae36093570c0622ac45b868aa7d31afc304868aa7cf0f241e88034a3cb00748f253e586ea0c0415c53e387064d629f0c53525314f7e027809ea45302240439228a7bb1b0c7d953db916a204414053d98d9618fa9ebc8af11b14f561318f40a7a70f3420e53d19ec238341548f82a79f21f427353cd8cea18da74fc52b2711375604480850b0a15926e8ce9f1baa10fc6e84e9f8882110c74f53cb8eae1dd29e4d33d0ba94f1e2939388a78b21ec26053c38d6a1e1a9e0c42720594efe35e878ca77b1b5438b53bb918a23ac3b653b9a56e17529dbc53109994ed63c282c8a767020c042858b026e078a9d8c10f03c54ebe3ae91dca75b161c28e92e4a757233c3e1538d817a02e40448085271a17042b251758e7a45d29d4c6030c4d4e9e2138548a74b128426153a1811202142c193a0a747109c34853a18952159a322c6450e754e7e46f87a90de54e7635b82c891b7236c46f539b917e1a329ccc2c9017602bc1935397a4561aa29cad14d0f194e4e46f87a90ded4e4643d88f30ed54e3e2c9854aa71b022404291eea717020c0428589046607820b1c083010a05a40b181dca7131d643bb53878f52237a964d2c910694c4e98984c0a70b1cf494d538385d2091413b538185c64dda9bfc04f01354df636588c5121a4d9a124c2490e754dee39d824906e54de603f82cd0f854dde11f8276a6eb1704059849aa39311741d283df239210aa9b9c3ad094e19d41e953718bc217029b7c461074a18ec1ef536d8c760f729b5c0ff10a54da6040845f114d3c4e16d81fb228d3c4678885c90ba23c4a788cffd0b9a3c429b3c74d0f194d96078820101954d8e3888320a6c303c410180ca92132424474535f8c0641629aec62926b7415c3b4535986ea0e62395c0630e554ae625792b8a18b162428e84a721894d5e3018624a6ab4cec065808506e54d4e220843f1b7d45ce3b5837522e54d461ba830920c94d3e37a934d8f5223c29a5cf0d07ad4d268b6854aa68f10d4356534582261f24036472b80ce14121a2c0f301ca371219ec33d0e560d129a1c83d10354d06330827ca42f07c490b533f85ca0e3a99ec8a511f94cee04382eb01954ce62c281e2822b12fc08a806ca66f03ec07f8db0822b1f2408a485380b6214a99ac2a9047a0a2a999c05500694cc630c932f8ebe1cea996c6f106314cae102810702b94ca6346932786fa4c86144836c8653224c4898891117e1b0434587270f150c8619480b506414c462d086cd0f154c2629f85f6a60b1b0c37a53038a22) (q (ReplayFast.packedGroup 6 0x58ce24f8cfaac5715f4b1555adab5a1d9ab18c2750cdd57ee3c595fb0ba558be2b785751a3d58b61e09312ac5715bc2ba8b12ac371b2c3a6961b121a57fc3c6561b911a440c93c961b2a2158a6365874d0f15589e1e0930cac4b1d141ba929aac470dd447e540f8ec2503ab10c7930d061deab0dc2892c35587e28b8c5aac3b0dccadd81aaac37063c1b95619915e4a7ab0bc28924f5585624985faac271a0cb08c5430ef5583e2cb878aa54f084c953560d8c021d1c82c560b843a0e7a8c8d1910e3d5826a19958ca32b465438f56078ebe0d7aaa0c5972a814fbe25793eeac0b157c39d53138e824c4ab01c6770ee95806993878cabff0df41b655fd8eba0fac28153f188a24fc431255fb88fe1af438a55f98a7a42daafbc7470ed1027e026809eabeb1af4ac6540d876e5032af9c8df117e57b2af8c7930cfa1c52af7c5130a2e33f2af6c6090d961a2aaf5c0f5063d57a62498714abcf22bca6d55e5a0a20adaaf1c08f11fa219c22855e18af615fc2bb8af8abbf013404c55dd8afe2c0aaedc57f15c5576610e913aabaf0e0c1cc55d58fe6212410e837706e60db40c7837d250a0e6c04582f70591574e0748098aba3415c3b655cf8cf219a2ae6c37d072d572e25b81a90ac557262348436a89b165ca26927cab8f34f42888d0cab8b1d7433253c98b2e4f22ae1c3b108e210daae0c383186956fe250849f19e956f62898b06ab770e341b655b98a263402adbc36d040e06aaadac7eb108156ce30195b1a112189aa02c603280956be0af8504ab5b23ac446902cab571d7433755a99a3e145467c55a78b3e1522ad2c74f0b3e4542ad1c0c7071d228e45185d4ab43165c67a559f8e8a4a02acec8c3115e4d5aacdc21d2b330e0ca9d55238e92548aacbc18f03c1565639c8664ab2712c401a518fa31e1d9aac8c15729e9563e0c79278ab1b1d441c1878cab171d2c3b4422b8456032aac4c19b03c1561e3ae8502ab0b1314ac1c87b11655436a8687230e4a1a44a01854eaa1b2394974888b2a1956061dc83ab0c6d55feab7957da29e243aabdc4b3006955e639c87350a0555de1028107035521ce816887324f955d64758768aae7063c1b755678ce6183cab3557191ae1bcaab7c74d0d861e2aab1d56319d955b63ac852b0a0555ae07a8326aad30e341ae55678eae1992ab2ccb50d8632baab1c6c319cd3df67be8ef30b9a3e02ab0c6c10d963502aafc6c10d9633a2aaec5930b2e32ea85dc4a127da1d1485d555b806a5566259873aaaab1284aaa9278aaaf41148b1555590e61302aa9c849072d55462cf8cfea5f312cc0ad92f8aa9f164ca33554d9a8a164c699554b8f061c7aaa4d0452a2d42ee85d8768aa8f538c0c555458bb24296852876caa67180ca99490992121d9aaa1c6c125cd55068b18a87289554fe33d8666a817502c93e553d917e24443c6553ba2f21daaa9cc6c326cd54de10e933caa6b180ca9755338d224c6e98d8626aa631d148ba52b3a5664b52a97c74520b154b643a910309821cb4348552b85da1c62a94d28d25a938fe39f8e3eaa4f08740e4552588220fe43344ff984c64612788c1fd047138fe30192e89c4f0bb43744e258a1e38942e485d11e2212fc7134e259c4a3fe42e58f0e9c4b12fc71f85cb1c49548e28a929aa4a30154928522181a24882926c20d249945ee0f7917aa2af036c8ab552181b6531aa5cc47529711e8e23187a2a8eb1d34a3a512f81b644baa0bc07b282d4cb6070932c9e270174789551f81ae088a9bac46d26e949a60fc9268a053036c814551d81e208e2a3fc05d28fd4fd636093f4a82707d4a094a65846629929b6c46526d94d961729364a6e3080c9b8519b81ea466a933c03f24cd4bfe25192fea58f15b496351a78f2e469aa8dc2d70515241e06f8906920b0374482490388ba240a47fc2d911fd23ee02f88fa91f300e447c50798ada41e29dbc587276d530e02a94c2a8a30824a28551984125282a4bd3ad292d464e1739192a6830bc49a055178706436aa8ac20f227149f62ba927ca573161495c5233840648ca969c6b125a54f1e3ca93c6aa2704a48be525984124962859c69f2165542e34d82c12a16026c00f80210546032421b55118c121a42a87c63b0f355436396854eaa1702d405b82a3006610daa84c4850ba5541ea83899d0d622682a83c6b90d6629daa82c07d01021274254854f1489540e29885f2aa0308fc13a54ffa0a20ad2a7ec51f099953ee29884a9133d53e688194f791ae1bd2a7ac52d0a0953ce171827aa9e30a0c94f88ad10151efe3df8003001e4d2aa77c23f04f153b637d934d0ed953ae06c879aa9d31eac03654e7a21a01b2a72c3a307b5538e911818ca9c303a404e526f88ea0bb435086e68f3749bc3cd54df88f6083c2df471d847a1c72a6ecfcd1fc61a247b054db87824d5aa6cc587099d535e07a80f10be953564478893115e244c31387270f1d534e3af860f0cc953460768326a99f0dcc15d909ca99b1d8427e835ea9970f0467550ef89ea43baa64d3d70de9531e2e8848aa46b038c91a54c5958a0f0455e54c3857618cca60c24104b152fe2548562a97b1cec1d794bb8c3600d2973c74525cd52e63508436a1630914858545188e65142a5bc79306d21dd23e4c3d3097601b43e48118a96b1624a59c79728c91b96105838e8dc71b8c06486e4a963) (ReplayFast.packedGroup 6 0x5b4c3a284272de6586c4478a632502183ca3d94aca8f3265454a94791a3e2fe469086c12dd62e3aa3cc99524965bbc54a874528f230248ba8375194151e64ca924b28f22f8466d84272d422ddaa3cc99524962a54b129478ad5f0e0c82456258e8a4b7c44788c3121e5abaa3cc7452dde1cf46058ca306ea239441a888b116e4a04b7997132076063cb71518d8d865baa503c4b107c60eea4caca9524965bbc4ca8a07199e2ffc28b8c970e7a45ccba24a078e7a5d0c5f38c7f06ea23144869716932b492cb778a9504ae5b648c68615213a0094013818f2da60db41be9479140e145c4ca873d2c4a276aa3cc59321ce2434213888d258d463692596ef152a4634b61873d0d8251e45ef8485272631daa3cc517090a51e29a6d34d0df55b0e6688c010a2e326439e9624a31b492c54a97430e7a5ad4b934a95a31a2a5486c8d44952b463486c8a950c2a463486c924b19de5a4c65b8d5b090a1d0460e96c306ea4c5a8c6d18d2ea243646915751a31a492cb7790d91806334c52a97510c2a34d2ba8c7410d82121464d939386120dd49c955fb91422434afd573986120c145b3572d8dea235cb9c88d4a31b463486c8a6f0c2a492c66e8741181a351c95983751949463692590d9231a289421393f50c2a33c28c6d0d90b261d0425096b5231a18544ff972d134d4636250874119725cb460f4615adb2095c30a909d25ea06748c6574f860a1bd2ba6c4b10e755d2e242830529d95d2636096acad431b0418296a10de95d1e213964cae2f544cb8b5745aa263152ac7c4232b1d5d0e2c985750e8a145c940888f121e592c9c7574191da5932b9fd10910a15cf69c7973b831e4272b9cd1032e6f411499457358962418ab99c30911b55c9e81c9726ae630d94198572f9116152ab96c37520c15caeb6c80352da60304b1c55fb8e9e165cafd57298b2e55bab93d66919a15c961868b44ae47013c0f15721861a2d2ab8fc4850ded5c769f38636ae371b04ac6571986ce1de2b8bcccf18fe5a0461e52d786e64b5c1b7571586121bd2b89cd211a82109caf6570d86125c32b88c30128695c3e11f866aae1b0c145b4570b8dc63e12b50c8d711aa440c82292d5264e5a82b84c6c10ea21e2a8dfc8c5237d5c1e2398436ae0b163c95c570391e222f431f57018c1e5be2b4fc18f2d3d4bd635a92f4adef1d74b7b56ff85e209d2b7ec3eb083d5bee12096c0adf30facae256e3adc619d41f5875d0cd642c41b956f787d619aab77c57b2ddd5bd63a592cda59a52aa8c5c1df2316078aa30c15728c15bce250904cade31b0437956ef8aee15c466456ed8c1e4cbab66c58f2c514e3e250938e8c2b185430996ccadd70c14b5656e9860a0ac2b73c75d0b7e13d423d866ea9631d44a5856e582be419ab71c6152ce95b862ba856f1a455b7e1808396adbb348c2508cdcadb711cc2e05313893e4c4aaaac56f2aa95b4eb6996ccadb302140159674a4970f3492556d788e65aeab67c6090d7e1a32925c58b026e0cc426a84d3249612ac25682572d9d5b563c08636acd3109cb3456d180c2019c05880c32da15b4e06082a2ada3126c20d56cfa0c605fc058809b03c90dc6042808706e15b3601a96cb833a59d2b64c0b70b75492e042924aad8f08c40f280e303095b163a5874918455b0e6ad830918395b0617082a2ad7f0db4859873aad7b2394445904cad770eac21b56b98d82514ab5bc6150e755ad621393f4a197063c10990caa26f016c89b5479a8f21db2994c6090d964ca49b356b38b1604ac29c84d4ad633f2c7dd84431c1550cea19878cad5f1b04213905b2d421a2c144837d0e5a0dc40c7904ca567109c2b892b311be239414488bf208a0db41be96a0ad5b4d3c8b756ab8d861bcab54c20f06dd59a62b688e51116237c45f8593258e4fb40c7872d0e521a448a882892cd15a9e2cb851525cd5a962cf878aad4715c462755a78946569a15ac82110860e5c1cf837d04260db40f2828901160ad2b50c6c10d161c9c3c653b181164ec2b4fc21303bd5a762a1907aad371e2437b5699918a5a5e420839ea89b1444a26569586fa41921dcc3b90c6d5a4e2ba856d199d5a461d5843aad1f164c8a8568d8af215b458c4b9f86022e7aa93c5792a4d56862c995a0ad170d9c1ad56898706458ab43c6091a995a162b885771a455a0e62c838319355a062c99516acff1d7c30d873aacfb34ac2b68d3cacf7167c2c98d04acf359e46918573164d59e62b68579163959de858836cacd71ce439b966aac3b58740818372aceb0dcc1b782eb054559ce62d856d18a159c62b88d1aacdf15b4555566d95ce15b4574566b84e219bab34c37d06e1599e2cf8cfcaccb0ef42695663877a4d6ab30d0570ecd4a160479284acbf1ad430786710c6d59763ae873aacb70e2c1b656598afe15dc59356578a72133aaccc3992862436a2e3c3830ed6566447485c7208a436ab28c5772ca159562bb857f15d1594e2bf8aacaca315fc58f564f8b0612a402a805109a559362c9888f121e4b1cb25d0e72c93063c960564787064192b22c30120c9590e2b88cccac834a7c66a563f8d9657b48829366abe31ad4af8563d89462f72b1dd63b0ada15cc57c563b999215e457b47a78f4e1da2b1cc38f06d9429e853876cab2b5654281535ba6b64d5ab1bd5ed220a58a29e2d35711674f1445956358942)))) (q (q (ReplayFast.packedGroup 6 0x54e2b3ec90d0f1959ce2b8857b19a558f66778cb706ea58b29bdd71719f51856250963c8b6b12842518cc68493185412485c726f616d49bd82490c2a171ca91c57b19a916d62da9670a977162c26743078b3e0c1a9bdc2490c2a171c60290d91a7a1cf4a898c9d18b62e6c1ba83012c8d4a6ea01904c8b8f171c94d90c904921854b0d975ca5374a6c86485c6a53759f412486152c36544ca5d97572f061d2c39e929b0a2e0e0c9bd45c7aa26171aa5dd7572ea60dd4ba18be28b8f59f412486152c3652ec3be96730ada324c2e38cf4a977586cb3e82490c2a42740c797112a4633d464394bb188d5e2628a8cbeaf0730e4ba18c50aeaf31ecba18c92aa471cf4a915711aea64a0c643837517e159f612490d90c2a42740d0967d1a56063c60a8cad06ea52ecb5ed51318d552ee2c987512a2e0e0c4869151111a1c9482545c78a2a171a604c5712d792e7e3ae873b17131864a5d4307894623f4ad28893056b0df4ab9854a84932e24183874504925c44604909d0342347c65081370b160dd415a850f09aa0ef42b8908a856b0dd409b858b0ece23b45cf82b48b6b16d462152dbacfe00d2124cb892e22302466c83070e7e32841ba97570a2634048b282492c5e4b6ababcc0919420dd466c93bb2c3658bab88c6032a5e0c1a124c1a1095e529c1b7967506e60d2c12456e18b3e2fbab25c56f094257462cf95a8a97b1d2c9af4307971243646a28307213a52f40d08d23031e5a14ae85167a2ce139aa5ec1370b16180c53784a709a60ef402a86251156411445b93291a861d74a5e55d1860e162c09b90d91a8a3034b3d9757194956ce25095a991d623a444690452c96152a484c7451211567eae88626aaab458cacf890ea9db145428b8bdca79f4f3c47454a78342529c95c45b5834216d4b3a54a78b6e4b5a621c4a92db52e265c4830729da55525c4d5b3213a063c62192830b26544c8648b89177a529c5e64b898e8a4d7c5c48c8b189645ce1ba9710988756cc84e81a10e7e544c8648c4317fe325c62a95a906ea171c8b952838a2a4a0a621d0c926be1d243a58c42ad274d5c21388ab11161532ad9d6e10b264364ad98cb7183a2ed41ba8301286a544c63855b38ada436484e818f0e7e180c31395b31156222cb4957578e7e0dd4b118835112622bc2a59357093a5992972c51f25c95b8609b909d03424364b478d331806326c2c58b9906020ad4b6ec8af27515a4e8c390c9191e0dd45fb568f99360dd460154ed8a2e586cba1968f17fe325c1ba94ecad1f145cb34c74520ad5556b0d83070e8a1cf4aaa8ccf18fe2f9cb49859306ea45441c1951318795556a9a8306a6f71d1439e968f0e7a31dcae09782a6230e3c17982ef0cd10c1e18390d90c2a34f46568ce50e82354460a857506ea2314472890d116e4ca46a693112cd234aa988c1a106de0df48b18d0d095e1d749bd45b5834200cc2c292b9095e16d421b8566a0bb0fac20b4307a1b255546a28603181a5e2439f8ca506ea5d5cb708d232dba2314472890d116e4ca4183951318c50c1e1ba88c5121a20c453887510706545cac6905d26224194ad285a30d9e0cac1968301060e5084429833caeaf4364aaa8c0d194a0dd40d0836f06e60df41448ba306025d5c1cb5787903e2102b9ec4b10c32597298dc6c126355556a899554ae7712c49985555af124364b0d955518062f6c5e483832e765e2aaaad0d92f12586c2ba873f2aaa30c462c962311265cf2aaac5750e7e555465b83832f0d5556b0d85750e7e5e3c1b7836d031e0a24bc883752aa95e462ba8c9b271e224445f842724f55e3eb0d85750e7e0df484e818f2f16326cbc6c3752b655e2e2ba8593271e45b486d5789a1b233745f58c8306ea1cfcb0d8cd30ada164c462890d2a2e544c62047a786121e9a98dc73f263656cabc3ccb706ea41941808bb4a6374c6cbbf88d6ab3b5674bb25785847a526e166949aaf072f7c63b837520ca0c045ba57818e7e555282bc76720ae4ea2bbfc8ad27514d661ba91ad26b15c4eb899356ab07560ca6d577d916a2044813560987061b04b04577b86fa5dd244dc0ad113616a2bbcc3650cf641eabbbc30d29924ea2bbac74f0946167c9a4878eaee7109cad356cb805e5b2abb8c383189d46ce04491b2a3ef19ec8fb576fa2964ea2bb6d765220a1e42b01c7930eb60d94b0150b78eb214ac85b576b80a2477a99ec48526795da618686f4aecf14ac3bc531b8c061bd4153931b2ec952f60ce8085026e52f426951e98b2647a2a9ed53d2ecb180c34647a58d961e929bdd37b2ce95b6e2c281a12576159cb5496daa11342249ab5763856e5d8641388b4aebf0c24a7f575d8aea15b466553d7a7ae1beaa78c26329e14e6e46f860327355d6e30487530d7e5d66131863eaeaf210440f82b0aeab11cc2dd575399260dd45fd575186ea4192ba2d2792e4f500c3455617806612e2af3c18f230d5556af3883490f3109c1e094ab2aaa21e40c788bf2c2e0dcab8bc3c126255c4e44588aaada70ed41f756c38e7e56cab50c5070a1211dc2df5625816e170230ac6152c37068484e54ed8e8215d49dd52838e924a0aa3cc30125031dfc832882724970df499082b0952b0c048134a43861a53b24cac0c70935223e184830516c518564ca8a9504ae5b6492594790cfe185484e8025004e282c5218a67031e) (q (ReplayFast.packedGroup 6 0x27824ccd85d2f5629bc6c986bd14d65bac1298998af57183c03380652f5561766c980c301821baabd8c90d1f2b22b494f463f8d861d1c9f486090d1a5aacb56845f0c7e08f47ca52a58d664a927cac0e129353e1e2ff90589b2729ac06080b113c20c9c1868d9300ca019c334867b14de45bc47496ad208a1b045338f870c2e26e43af866e9e63030c058806700c60184287945d145a1d2424d935b077a10626c9ca6b13c20c3405880c1064e298c7988261288629bc3a3876911e223a43d490451b2539e61e68d629b27019c03180612ade1b0ca9c8f951cf2364c37c81f709c2118cbd84f3194c629ac4f0830d0162030419380650d863cc27c3c33313c2030405f806700ca018c30b95ab145a0e3c1c195171f0e1384735585b8eda0c349a75859879a4f32c2bc4d7295a28942888a6eb0971984be0552786ee549a868c74d21a144be22b912ea65b0b4c99658178eb2612abc7c6af302d58ee2c2978eac5758acb1d4a658f2a2992933c0d124cd4a462bb92908aa316042a857a58b0a5e926b1c5831ac5410e3ad90428f9300ec3e447a180b61e82930c1ed24c1517e02d945eb0ab00f40365853900a1ec4035800704d14d2e897865111de004c002934aa6d701f49b558518ba62a1c3c7584f8e7e2312c26c5711069612e2938772b09322b4314534da69a1da2c23c30d20c961160989842a2c303cc8b058438a6a53628bcd1790ed161061739360b07f08742bc85d4a32b465438a583d8b26436ac1dc04f00a60772c1cc7370219609e01a811b033a12ccc13583781c6026ac1ac5710af631dac19c73506b95b2e3a296cab063197c39d582f8ebe19aabecc58b20665f6401a555dacf65574691582d84020772c15c035033a0dbac14c4b10775609e0a8810cae9b1d84ba658258b2656a2c11c597221d60861b7820125ad607e11f90eab03b05a419845518b561542c0dc12b27c160661e584ab09a5605e36a86a6aab31d74aac57e985125fa2c0ac085010e0dcac09c57b0aee3372c08c12903c95fe604497f8b01f067409081e2a3df47bc2b2980d88da1702c05c12903c5602605780bb063d601e05880c1063d5e960cf97a4b00b12bc9fd57fb81925feac01c2e105ce1a9ac00c37d20915ffe02a8636a77b1ad433893bca227031488957fda83648dabfdc0b7063d5fe61d58034afef2ddc1318cd6afeb03ec0a357f38d120a32bf8c3b70869564e031820b0212564c0ae5735ae6a4feabf7c3752fa95cd6bdc9734afdb0dd4b6f57eb9b363dfc13f8f3cae2302ccb8857e98d7a1a9ab65c74f2d955f9e0948188a5ef055c87592f72fcb0bbc13b57e385e61bb2bf0c4e126d55ea62c297a8afbf12cc08657a9896e067cbd497ddae0e159abd4c5852f52158c21b819f211958ce2da963319a55f6e31d925cafb35edc091819d021a05ac0ef57d783d6214abeac301055d5f4e1af81090e755f460908034af9f1cf49dd57cd809e4562be5c20d03155f26606859318055f1e3768718af8b3c9c2708e5aaf8736442708d80af830bc413b430385ba0c0aa36c05d28d95efe7d585d11df555762cb8cfa9993557466457bd9b3e3e0cbddc27f1e8106660cc81dcaf731d84aac57b78b1640cc01a8123099d43ae3b090eaaf6b08cc2fa57b39f5a3dfc1c98f02999332f42cf8cc8af63036c3dfc05f0f7d076e0ed8786af5f326c2c98ca4af5b12147ce4105820a1cea626c74518995eae33987570cd508c610185c0845708c411557a98b0a1582850c26321415e9e04981e0af4b12dc2b157a385ce0c9abd0d57d28a55e7e1c19046af3b0064013806100ce0f4c20c579b8032009c030806707a61072bccc477083d452e8a5878aacc7598c26a57978d825ababcac4a10ade5e0abc9d32b03095e3e0d08566ae5705cc20c5713ae264132b65c74d1a2558e605a80b3071d586e248849926a9554e301868aa80b15c4bba52cd84664baa183c3072a2604dc84e81a103365b2c12490c50b124b34a6c84d52aa612ac02a9404aaa704dc84e8249218a4cac2c484d50466061420485f4a80b170cb9580c9048258e2966c53504910c1e183978f280a554c3a283c12c364b345ff5553aaa61cfc1ba857b2775554e3a283c12c364b3464b54058e7e31fc5f383752aa60684a0293baaaa731fc5f383750e8a0dbc1be876716fa23d41809552a0bb124c33c905caf1f59a418356d9871a4d5282ec52520b958f63af8666a80b15c466752e987060e5a959c6c1269e1db243cc53f25d50c1e12483072f1e5e449598879183a34cc25092e8a623149497552e9af2259ccb1e4879a5660c1cbc782492f2259cc124979110f25a3cbc052b3860e5e3c12496d917d633bc974979119a61cfc64183752566124c67852e999de5e44b398c8306ea5e4466984270c06289439f85890a4a4acca0292e919e21af436582890f2e4bac675836d0be608d4116867907d619a42d880cb04e64c42bc8c5ab25715e3e12485890f2a149c98386bb0eb21dcc9079777846617f2ab8c8ad2ae14dee3609776860f4364183961b2ce64dec2da88792c7a30729bdd68f26f50c1e39f8cc717d6320c1ba961b2ce60c1c66955f98eb657e2bc1d72f11c95d86bb082b8aebb0924babc7972ead31363a7875118995d5e2c48786ae2f1d5c3ca853d21d94d263a7859f09464d243c55711816e170a8a6c383229a) (ReplayFast.packedGroup 6 0x24d42a8893cb2c3127c28984c2839323f43f881c8b2bf1e5c50b497792ee64f44b94a478ae215dc5235727884e5c9c2a4595d86d25d9acadc5810f0d656604180872739655e251854ab2ab0874b4c55378af254daca9c5c132a316042b3594f8362088ac75d14107b1473e42c98ea91f723ec8e79412b29b1b04b75594b8d6e4c62ca4c57f1189651e63c857915c527864f08579124d5986b309356b28b2c0c2ba8b26acdb59b42bc85731921650eca1829706d9650e01a81a906dd6506308803105364a9490d837308ea06a421a593f8aee15c468f593d810e022490d568dad1a2c8c2b98d1eb277172c1ce48db8e7a236ac9cc33100a26462c9bc3790af22312c9ac5f30f0a1c52c99c475241164c629285ab0be564be06d925ca0fb157483e592da38a199a442c84f110964ae8e99872b2530f5428159278f5601aabfac1f72fe96496300919eb247036cc2a59218e9645e2c8fc3eb2b555dbebb7853ab23b1accc8dc6170d4d646614d82a104b15d663a99758b22f560421b494586ca2512c8acf411d120ce47d8591382065462c88c2ef2829643e1db855908794c360828034a57b4c3495e590d852e0dcac85c375072d6426bdc8034b08311ecc2053d7a7ae18a2b54c2092d51641e5a0830d17d164165ea953917b1640e02c80d9059a02b2870c76121c164062c99452b1ff1d242c890a8a2cf127c3a791630b2e14448b358fd8a6a1352c4dc5810b1206aac1bc58b313501160229836b1f701348ac56f58a2e5bd2c7cd3ad0b0e147402984ccb1ef128c9d358f58d821a32b02d60506e563ce23d98e6af1f185cbc753598e0649ba18ac00901b601ac3da88710f6620b4007845b0de24cb4c3d83152a420e042229358b1e3162c26954fd894e53f2c77c6d524c5458604382ed22c1543e232950eb1db033c03558eb83da037c3e250198be603cc2fb50038e8215f44624f4b9e96400c31d9018b1d309fc6fa58e785e61ba2c72c03901215a4e2b89692b1c703fc0a358e181fe064ac6fc4730aba5062c6ec4732831636e122864f04ed63662a281aaa22b0b4488a58d78c921cea724c1ed1c9163563fd8226b1a7137428c58d1874a11741ec58cf807201b2c66c10902b9632e23496bab193161c29a85fcb18f116c2328e0ea20336f46d78db5220236da8e5c1eb23960512c62cf3706723e9ac61c6b90c6d63063ca85fca427037c90958bf848a0ba413a58bd85c60c9a66fcd3719be145c6a658bb88e20ec41f758b980a20cc2836c00f002a41b2c5bc449057162d6361953931670c3487858b185ce46e483558af88ce116c2e9586d8d6261b2c56c6c70b361e2ac55c2f104f520ae06c882b00d54aa62c892a8b1530df41ad58178f2a605abb3c7592ecd555628a9554b14f629c01a55038b0e124c3cb9502ac230da43c99610b03f0d8cc0f9888b14f047419858a5826214e426858a38b0a4c62c50c4730869575e1bb95d6b13f04dc94c589d8d8255c49d4589ba0661332c4cc37d04b60d6ac4bc8bd122162562198560b12712cc2845891af6254e2c47c53f2f6928d61298a348c7f1b043a2860922de4124bd096eb11d623c40fd9103117a1ea431e805f0c7d43ee070845921f5623630188b10c4d4eee39e857f06ee4eeac45c0552ff162261b192f6b10f1e5429e8772a7371cfc9cd57ab8a265eac3b6588580c60dbc0838034b107117c22c84672025620631d8fc4a9d70b3ca75587f853e0a4c124513183fa02140799130b0fb07540d5587b80b2449ac3cc463244d61de22b84dd244d475e0778061041e475ac3ac08705d2032ac39c45d074a0f5ac38c0fd03d2064aa8fc5cb03de547ac37c1072a31045601d8114a41707e49054e278d42389a77bcef71dea1384726586d8c221a9aa5fc583297d61ae79e83391f5961a606c806ab0cf1ec403658658c2e4a92c31d10704d96186a2189feb0bf15d4a228eab0bb16176033806329ea26cac2dc2130309129607d84a509cd5256a4a89d4ad9b3ecc31d8fa6acaf108c352562980ca018c7a983391d7954262bb9508a79f162c0959656a4af14e494c51af81b61762798c90906724f3ca374eab877a11fc20c4a6f92d2165c2c98a2894cf0f3497a48a38aea145c4514a638b2656ca52ec5391cf128b603280630e6a0d7a505cd8d0c7636624ccc6c31d5525a64b48999288629ba4dcc37d252d26664cc89b90cfe2974798960d14c526e67988a630e8e55d44568f3114c626e494f8a5c9373282c7988a630e8e1da44749045145a299c06180bf0b1e16fca3384af24ae4fec4dc4a6780ce018ca7a4a2d8c2251ccb668a6694173cc453187470ed223a482288751332030c060806700c628b45058a5d30b6184453386ed0d9658a476284e1201d282e4568f3114c661747988a630c02018401391af0c4a0f0429c8a0ab0bb180445683bd0c49616e51692f5077a0f3450594ad0af65112798cf3113315eae475887528893cc603380650cf219a435e904906fa3cc44dc925787062782798c06500c6364e3af836094d71d7ca144999b0be61746c980c30182019c032899914de1d5c92b866a933326644dc97ab14d52666c2f8a6b13322974c2e8d930d7a019c0329441305e29bc30b8a6713c23cc4c2d585fb0ba364c325985f13720d8ca14585f94d6617433d8a6f2f57364c35e874b0ed223c43d486f5061a))) (q (ReplayFast.packedGroup 6 0x466c3889073057636cc6db80d700fe08f438e90350c7241ac6e65a23b40a36d419c8dcb03ce031433690fd01b236dc6dc9a218576466ad0fd10d00e5686ed028db500ba079c893807d1b6208141039a1ab43b028c0559a051b6a079c2338dc9041a083cd0dc8071b79686619c8dbcb42f02acd028db5018e117c6e183b1086e52e43438db7047a0a42d0ac7850e3d684e06e80d9342336cccd88d70a90b079c1058207041e36bc99b94851b91649e1058207324e36bad07c65504ed68363c48dccb4171f6c42c83dcb41311946e654e5a9ca36fad03c07d0f4168160629a03a2fa5402d00c2bb064567fe1998274b3fb669c6b859fb88f20fbacfcc20b02b967de16882df1b72373407a846f238967d626e81451b8e07ac0bf8db2b3e707dcce5598bb3163732a4cd499029567c61d283d8b3db18e4cf68dc505d236dc03f82e31b720bc46e6805b0596229c3fa80c9018a1e246e485c10b8a17946d999ef8726089acf6c2e91b6e01fc1718db905e2373402d82cb01920314070845b0de21f143de883d0fbe1b4c34487891b8637242e185450aba36c499b8196b3d707dc02d83392422451c8aa8803002209b2908c00b001a4842cf4c2ef10de36d2cf3c2cb05c60b946da8dbd047a0ce4cf2c26d22225042181c4610605678e30b873aa38347042e059e189ae1384cdd59df8c9e372a8d5c45923556776ce68dc4b2a7083c35099530b85676e3f18dbab3b318e437587031b95675e03080ed019567566d9816f00b201a4066818d069a0d246da8dbd05b607b4453807f000636dc8d482bb0dde0c82ce9cdc933a613640b88dc6b3a73724427816f019a0f5c00780091b7601b41a683490f5e36d47898dbcb3a307b416888a6b39701fc16b914682df05bc0b899d1338f05a46dd417182e236ea0b7c16f338d527e237949eb38f059cce38dc5339636f41fe8dc108ca475c1798dccb38f05b40ab806308ae115422d8dc11b863734c5d99c70ebe19841ad59d182ae114c0c68351069236f4ce58dc51b96115c22d8dc11b9a1934b6959cb9b66055c0a980631b8e672c05780b501ea03bc6dc8d71031a0e4c1a683671b6a09fc5b88b650a2a12345b459cb82a6018c19999891ae206341a68db53396673e6e099cd87f6372ace5c0a30156114c22e84651b86373404480cb05da0b9c6db8db9047a09fcce4c2672217442c03959c78112116422d8dc91b9a01dc84159c59b760d346da5333875e4ccace1c6eb1b9967062079352b37f02d405b86eab1b70b2c16682cf05a636dc6da98db1b9966f60b58dc6b37705746d759b988b63732cdbc4031b95666632a8dcaa3af118c8eb8dc8a6f3036c03548cd85da11d435086ec874f21bc6da823f01c2212c43488cd2282233c232805f09160e9c31c938326ee36dc17793791b7a07dc6d782790b330d346dd43a788ca238c8db83dd074e370c2cc99991b914d0e16c828d26861b4acdac2e12859643e239990eb3670d1c6dd5927a40236c2a35c07f28d540de13590372246000cc9359b182fa36eacd7c4131b9566b613f8dcb1ae221bccc9c4131b8921be16e863b08ca038437899a51ae236ec0c0817d1b8e36cca63886b10de450446783d907ba1b4c1d083a509b2664acd5c63b08ca450440183d9002a5072cd4cdc7334f06046dd59a581c20b7413f950ea3af117422b8dc31b8a02248eb59a38aba4262cd0c07f00fa667e6db836b1b6166766d980f703da420c6de599b8c9a372a403c8071b5d666622b999b119a45041ec83a1074666646df599b85a61bc407084570da61a1cccd83d9228221ac24585c528a236c40f981f11b7a36bc17783530dc9666e1d09706b33366646e5549b9e1a36ea1d3c3a51b860e8c6df800f0742372c16986f101c2115c02f87c510e220f424583a70da618e431d8db529363724cccd8dd0ab24942ccbd3831b6d526e3c490f31b790e9e2bb83a507460e9c00a80e108ae017c6ae845110be219445b88df0d220a9ca4d5995872636f2cc9c6871b865c1c6e45969b2d25f8ac88c465280e3732786d98f03d207bc0f68db11b9236f499584f709fe3c34c888db49e1b4cac27e836b1b6e37040b68d7109ae3c34a8a8dcc9e1b664c9b680091e19664e232863b00fe0b74031805d07b2215c8a08859220e1ed447f83333322451c0b4925d00da36cc6df803703d207bc6d88dc9010a041c99584ff09ee421c1d78034b323035ccc7c1691b65663627e998b8f123722cc4c16d1b75661e31d83a308ca0f7a325c2c32f9919163258644b30b327428b8c7ab30713d427d8246b30317247804e539ca6172472b597f97962f4428b8bdab2fb140439d4e3bb2f638ec2218dc4b2f7111c21f8dc2b2f311e4c25866100660fbacbbc1eb09ba052aa63c457298d65d607d87a0b2e7116c8d4597180aa0f4a8d4c0db091646a4036596f829e0432a47c3770af2523aa9bc3772a6d65b6429945f32d7004c1eb58e986e6081c1b64ef1845e17d26bdce0131d235ea6c4cef11b1165a634f8372b2cf16fc9c680ca9afb38dc6be827f1c5d659635798030db21c5acb1d6a90b8159760e093e48aa7154cc6e533d894e597299cc3f10c6d4c461198589262121e62c4823310f128c62c48878940b15dc99e493d8106021499c4935926a144c28b8a30926b281428a8a0c925f12142ec4551a74224bc04285130a2e) (q (ReplayFast.packedGroup 6 0x36ec8cdcdbd03ee36bc0f6998ea28b1eac427925b07f6101c6de8dc11b7e0b6c1d191451b6e08f48cd82e71b9a5fce232863b07b1466e8a28db70f56204c8cd82a5051545161709a20920309fcc3447a39b8224046e083a308ae68441ec914110d6241c6e584151b8e1b243c491450f4636f403f999eafb70dac6db567d9b7e37041d1845700be0224d08801108e659f46e697db1b665fcc03080ed33ae47143dd82e51b6a36dc6de863b03da63acce557f3811259f46e68dc11b7e35c4bf989018c722402bf9c45734224972bedcdc108ae36fcd088011336203c46b891c52fb636d2b3ec4731b8236fc23f801105ce675c20d87032cfa41cc6d9567d8e06004423982e733ae35c422b9a112cfa18e492e567d88ae017cd08926f243a36dc6de807f03da0b5cd125485913a21646df85d1342252146e0805f08ae531c1d192270dde1bc41ec84d91b9a18e46e4926f243a36dc6de807f03da0e4c88a54858ba252146e4845903de241c3788dcb1b9a142c32685453176135c2d454859b7e17446e58403290a35c46e6803d0de265caa73c4fb0e7552162e88213342211fc03382f708060fd46b880f71b7e61543d887fb32f60224cce9083332a089a9b1c47900220b9cc0a99d6a4a700441c751b185ca1e246de513f81ae01b2838c63907aa1af46da866905ba36ec92d9363057636f46db823d02d2101c6d78dbf06721374136913f330d0d4e23291b103f607e40f78dbd1b5e36cc17283530c7241c21a9c2e508ca0d4c838c0f134220c9c0b586ef1b8e13642e4907107b90d4e31d8db506a653ca8d8c46505b201fc92991b1120318ec48051b180fe0b64232805f34221f1442c88a70f5646c2929c05f34221f1442c88a70f5618e48d8d1b111c54516d08805f3362103c6d98dbf03de451281ac2d92fe524069c08db491b7517c1eb488989ba65b22dbd9991b690296883871c802340d46e29a1111b63704d028db5002211646e4820d041e08246d78dbd1b620ce40528d71240206ce3288dcb0f62686a052c8db1b82539cd028db5206a371400884591b92083c6de820d1b5e0ce41018db304124cdc46d8dc108aa370c1d8845b1b9a68442e891cb3446570c28586d50b6e67ea008d0351b8a6844d028db503ce2404a428db324a635c405280111b7a082c103820f1b5e36c499b8dc90b9a67f46e384db22f6214c0a381b305ba1f6c444851b0a32400c3a2967cb3fb494ccfe4011a06a3714d08890124a635c405294851b6668146da805d03ce0b6c05687fb002236bc1068dc90b9a46ac3778227344702cc0628393064e36e2008da051b6a017481a8dc5342202940f382db228e200c19c826d00221e82052d0351b8a684446d8dc1340a36d403e80a51b62081410382091b5e36f46e499eb09b6539e2008dc6a4a740d46e29a11340a36d4d11807d0006002c6d88205040e36bc6de94e724a5688e6e5903511b63704d028db53446373432683f51b7e689c16a82cf1b6e36e49ac8e3ab44f236c6e083f51b7e40d46e29a11340a36d402e81e7344b451c3d79854b44740d46e29a1111b63704d028db500ba079c16e91470f5e686ec2a83f51b7d521681a8dc5342268146da81e703fe07f410094851b5d684606d80df3421240646d8dc112026866cdb8d70b40f0aec1515927a6a6370a480c901340a36d416d826504c236f4d0f99269203236c6e089011b7e670e1fa8dca920368146da805d03ce00f4c2a9a1b0f56098c3e888a700fa002c6d88145040a36ba46dd0351b8a68146da805d03ce031c062845711b636bc1058205041a07fc6de8db11b9236cc16d807d01be451c8a091ab0dde240426c8dc733863734d0383d90746372c2058dbeb38740d46e299c31ae268146da805d11b636bc0ff8db301be115c1028db100fa079c1058dbd05b6451c3d791410c7601b400483d8b40f18e43754901b40a36d446d8daf041636f416d81e7040a36c403e90351b8a07fc6d980df041a372402e91ab0dde115c8a39141018e031448059c3a06a371422b88db1b5e08146d8807d03ce68146da805d03fe36cc06f820b1b7a0b6c8a39141041a372406380c523561bbccd38dc709b224061ee936d0c72670a46dd0351b8a115cd028db503ce24046d980df11b613846e4820f041252166de8db1266e0b6c19c9a0691b740d46e289011b66115c06f934b1ae2236ccd44901a06a371422b9a051b6a66c40fe8203040235c46d88dc91b7a036c270890091b740d46e28457340a36d426e88db1b6666c40fe82011ae236c46de80db1201236e26e90351b8a115cd028db500ba079c06f85d1290a1f6c3ea885910e222243fc83d726da531c28c851b2426089c007857b06ee451c16788daa06b40d46e55485b40a36d4cbb948534316876cc48d70a06b40d42098d70a06b372c81a8dbd0402082c103820f1b6636bc99b8dc901ae101c1fd8dbf1b8200f4a739486a06b372c0629035234636e28c4c46307f6370281ad0351b5e07fc6d980d7041a37246e59a051b6a079c13f83932312089c2e59a178822371a8c4d0351b5e07fc6d980d7040a36c403e820d1b9268146da82db00ba079c3fb87f52292229cd0e84631b9a685c6e05035b40a36d419c81e7206a46240a58db10412372426d84e11b8e0fe46e05035b40a36d419c8dcb03ce031c06287d90ca2441cd11827f1b72) (ReplayFast.packedGroup 6 0x3732145c471060636c40378daf03ee01fc02d999f01f200c411e83390852205c41b914705220a2c1c486870602668c87e8dc9100a1694328830a88531f54401814d23b61c72181c06f1b5e07dc1be828901f2191c0cb854522421f946da83031b864264343910104fe6862181c0f900de36bc0fb8647032e667c03f854522421f946da8339047a016c018830307de135c8aa9411085245a2181c6390606480eccd8dcca24311dc2388dc90a8e370a3f2c07f031e1f94ccc909b80de36bc0fb999f01f200c401783ef09ae4554838c33304f11f96037803108a61f9433097df07dd1f966e684610a16370a323c06f1b5e07dc03f805b333e1f843eb87d5015a05ac6da864705e21f92323c45300de36bc018802f0c8e19843f2cdcd08b66772323c27d07de0ccc26b941082d71f9441d88190fc2200c11e83392a36099c180920280df667c07c8031020e04246d8807d02d668940378dcd05ce0bc46dc8db53426017432390711b8268146e4997d1b86504c22f9120a0e305ac0378dcd05ce36e41788db520e201740838db105e636f41768db7047a684cd12807d333e03e46dd816d1ae205a40398db30f561ec43d9839310261f7445387fb105a0c641138291032e11749fa507184fe6872323c06f1b9a04243228dca80df68940b581071b6201f4084999f00de36e4171941d213666246b88dcb20e2191c6e050719b6a017423287bd3422035c6e28db320e266f284dd41d02d601bc6dc82e31b6a01740838db1344a01f4ccf909b0f7a66246dd99911ae150760838db102d601bc6dc82e11b6e0b8c6da823d344a0324ccf80f9006245243ef8291032e1a1c3448545087a370a037c06f1b6a00bc0848dcb1b760d3413c865331ad01be037827f335a66ac6b8406fb42601bc6e48467283a35c4cc999abb36e3702cc9c86f33255076d12805d020e36c403e999f234101be037845b08ca673c6e2406f80ba684cd12816b020e36c403e8109333e00c43e1882d220e50746de806f1ae266c46d989050de2664ecc98dca80df689402e81071b6201f4ccf914702d60324018806f33563702037c4fd07de18e4037541d81920bac6db823d283a688c6e05a2582d6032405a81071b620424ccf8031004600a405081f503d207cc6e48db31b7a420ccd8936505de37346b88db91b6a09fcd11950f1b81688e27e83ef0c8e372acd9c6a106e505ae0148023002205ac06599b31b7a36ecd10c3492c7166761a48dba82d7041c0b5999d06e5198e2398dc282d766cc6de86631b6a041c6d881093422677c6e28dcd08d611b42348dc11b9215a46e1863b0a8e6884d118d7101b2035c6dc8db302d6371c26c907102a233dad11cdb1342237142348dc308da37242a3846b1b9a688c2098668b44736d4d088dc508d6370431d8b92b44366b46dc925ba4b6372acced9b31b7a66746dd9a0786923c32ccec453016e198c6da805d020e36c403e999f015a1f0c8a387d7220e233c8a0999d1b9a68842388dc10c76688c00a941d335a36e4d0386870da61bbc1935a07805e681ad11c45307b168860838db100fa667c22986631b6a017405687d7333a37348a3914101f2370ca098dc908ee370431d99f0b33b03e423d847533fa3722cbed9fb333a65f2d02c4fd33f5677e011802900220334d0880cb08de371284dc10708ce11942308dc91b82370c84d98bab367041c96046638b32681232dc65b0cc61ceaccfd9b31b9a667ccef999f059600bc13b59b3b33e0b2c017827505be36f4cd9999eb40b00bc13a59fda826370a848c14d212261cac18c6593061667e1658023005200bc0088db505ba0b3c16a8dcd1b7236dcccf99fd0546471c37459fd9b6a0b546db82db1b7a0dac018802900460074ccf82dd1b9a00bc008869f33fa3724ca984b32ab613fc0865953b2a612dc2e159fd9b6a0b546db82dd1b9a1a846e1868705b636f41b58db1059e36e400880290596667cceb8d7100464d946d980ab01f2151ca0987e10fce1ebc42e842b33cb002489f599f9b6a0b746e684751b8611e46e083a508f6372416a8db7059e36e416d8dbd015603e41b58db10a8e504c3f3885d08561a1ca67599d88ea1a7421b599783f63c341a48dbc913b172422c889d0a161514b3f85a8b32b35c42e484593422372c1fa8dbf30aa59fc3d588970b521514285567f83f207bc6d799c71b6546c602c845934226892122d1b1330637246e682451b6e0b6403f845b34220fd42018dbf1ae20164cbd850b095e091c2808daf03f268928d8d8bb1037370c40d8dca91ef07bc8d5481b87ea4d4a2dbc6891b6d00ae35e823b0c72186c01583330ebe09c43338db508060b741368d7122461eac1fd8dc53422686a015c02f005600442db815d1b8a13f447b91b11b9116de01780110b6e36bc0ae881b0eba421a2dbc6390b6e59fccca807f048236daccac2dd00b6116cd08823b0022451c401826d06724cfc6de567f805600940fc81eb03ee37246d98dbd08ee4d92b35d66b2cfd663e16e84e10c766792cbcc45b08ca11846e28dc11b86022447b597383ee016cd089973331e1eac3d7884f0fa2052c0a284d70016004cc758dcd32f2370422b88e3339618e4ccb598fb42201b2cb9c1f700b668440018009000a05143ed87d52702216431c88e31b8219846e698eb88b60b7c8a3586980ba36dc03f87ab114e))))) (q (q (q (ReplayFast.packedGroup 6 0x389c1b9416b805241a46dc816b00460044d0987e5019601bc6d781f100fa063c02d999f01f21ef43ef8197021a151441b50698c8e37341458db500de36bc0f8807d02923704ccf80f9004600a400882e733be1f9406580f51b8a115cbf087a11b920ccc19c88fbaa2a36f23f2c6471b9a01bc6d781f100fa05246e0805b333e114c23a847b0f8a370c6e4885911f5196e3238dcd00de36bc0f8807d0292370402d999f1b72684c3f287c510b2196c23a847b1b86372447dc3a509c20f5a32dc18f06e601bc6d78011031e60e43238dcd1b7205ac32d828b1b6a0ce46de88fb1b9200a401180cb342607c4ccf807d00b61f943de87df01f2506c35099fc91f700a401180cb00620074017941b32d2556cca983728fcb36e40b586471b9a063c0a48dc1004600a4008845308ba032c6e199b32835196e6dc816b051636d40a48dc100de36bc01180290022196c6de87e508a6115c8eb80cb068a35c44738db28fcb36e432d8dbd3426191c6e6806f1b5e07c403e81491b82667c07c8023005200448aa84d709c213746e48dc708f6420ca4f9371334e03da32dc16b34260a2c6da865b029237040378daf004600a4008845308ae032c6e280ef068a35c4a3b8db282d7684c3238dcd051636d4037818f307236bc0f881491b82667c07c801101920bcc1768dbd1b6e0ce40b5865b032e118c22b85451b9237142e1915f0966456a323c28b1b6a01bc6d781f102923704ccf863b08ca23ec8348db93426664c3f28d710672191c6de506991f603240a48dc1051636d431d806f1b5e07c407c801105c20b946db8dbd047a679c19c998f09ae137447f87e51b92371c4009a110fbe3714a52819691f705246e0828b1b6a18ec0378daf01f2008c014801120d20334d0880cb1b8a11b42348dc911f6370a834c06f1b5e0a2c6da87e5067236f483492528fcb05243f28dc0a0d305246e08465051636d431d806f1b5e07c403e999f01f20ccc3d08901829237040378daf01f2008c0148011019a68440658dc508da11a46e492691b850a2e017828b1202684ca578db89203063c1458901005e41c432d490182923704037802300520044229846508c637346e482f10196043425b883789665c42145cdcb05166844d098dc51b720b8c8d1428b8c72372c324864f051605246e08dcd0fcb119432dc06f1b5e01f40f8842981f2667c3d0428b829237046e6846500de36bc0f8807d00b6667c07c8031005e0044199830b1b72684c13a98bf0f7a1f1406487df10b2065c2a29347087a370c1d2941307be47346e441b38e7204320a4d9b71ae206cc31c814900de36bcccf802300520a2c6da83391b7a10a405081f903d607c46e48db31b6211dc1b593651b6e36e411e827f221609a2214c06f1b5e05241458db5067236f4cdb8d71085206cc31c8333333e00441c7864785ca0bac6dc8db7342609fca35428b82920ccc0179177317e09d46dc8db705de684c1458dbc885306ccce68dc508b6480a200c06f1b5e008c0148011080106ce0d999dc880348bc07a8dbd238a0ce46da41b380de36bc23f84011b9206cc0f88db11b960fd46df88dd1c750c0e21f88dd1b8506ce018830307de01bccdb8d713422135c6d780f90366051a200da1100de36bc0fc8459343200c418183ef09ae01bc6d7999f01f2051c32d8852860701bc6d7999f01f2114c23b847108d637246e18dc503f20204d08885308d63714d08806f1b5e016c22984771b9207e4ccf84711b86020445387ab09b6371c1f984011b7e61546b84149829211dc6e4806f1b5e114c0fc846b1b8a684407c999f08e2370c04087a08293052432887b10fca35c41818db5085236e4035da1300d510a6017801108520b8c32343038fca35c40a486510f621f64883999f060601ac6dc80a308511f960a487db10e266c41fe83f7080236cc6e28dbf1b8e65eca428db908524d8ccdc406bb436372a003c00700d50c0e13f8901000f001c133414980de36bc3f28dbd106e028405481f903d607c42148dc91b6636c46dc99b1021635c41818db504fe052483499dc829301bc6d780f909ae0522834c4291b72667c018801107de18e432b826b1b9a2024378887123810c0e1778302906f01bc6d780f902891f960378daf01f207dc0a2442980de36bc02d999f01f200c43f282e305ca0b846da8dbd1b6e07dc03f8429228e6844cee4805a2221c723f2c06f1b5e667c07c80230052004406599d7019a03c46b88db303d605143d0865b8ca2000cc3343038052008c00880cb00de36bc01781f903d607c46e48db31b6249b432d8276851701fc0378daf333e03e4017801103ee0a2c6dc83031b6a0b8c18587a10c8f65e46e6866104ed0c2e171802f33fd0c0e323806f1b5e0ce411e828b1b7207dc03f805b333e03e40188429102e451c14886870d9a3734173999b0dd90a2e0378daf03ee01fc02d999f01f200c41818db10516370c1858db50672191c2148837228e499422a845f1b6637146e49233033e41a2185c30b0c8f11dc23c998a86170c0c6d8810b0cb60a2c6e1807f006200bc1f7909b09ae11841858dcd06664d02145c3031b62042c03f8031005e11c41458db50cb60fbc84d84d720e20c2e0378daf03ee667c07c830b0fa61f64328914910761ec41c492651b6666c46b8864705220a3c003830100d5191e34386cd25f6) (q (ReplayFast.packedGroup 6 0x1ecc3fd882d054e51f4237801106336054065431386260c64113822106f21432153da130d7a357417982ed1b7a36dc0f691f5120a0e4c15382270a1b173c9cf443d83da67ba200c46f002210046da827f335e35c21efc46f002266c40798d7107be09fc6da840185e2193ca0043dfb4261c0423783df087a36dc3d584011b6a0c2e178830a887b66c4214c0731ae11006891912921fa18e40b48daf067236f417986e70d0e46f21efd9b11ae203cc380846f0022021c176916123c2019c6d78dc102fe371c26e807323a661cc6e1926f0d4218e4c6594e48617193c9bb416b9b9605ac3278db5082635c42038dbf007a464c6d99145227d05ae6e5870108de41aa0a4c4d93379028e0f79368814304ec0c2406f9b6635c403780a11b721c1c06080b108a60c8c16285e3093501bec0a801100de0b9c8ec40a180ca05246da406f9b6635c46dc80a3015205246da80a11b7a0e4c0b5833300de17148e58227000a05363fc87af227d01be1998db31ae201bc0548453002217042df814d09ae151499b8db1232e052a0b5cd7100de54020a6c453002205ac2e040a19b6635c40a48db508a60044037814d0b8202840b5d4511b8611746e08661330609da050c011266e02846d8414d827652020a4c8e728ee029619988fa814302a422985c129be135c2a2919711dd01be17882f31b6a51dc6de4023806205246e0816b1b62008c229846308ba05346e44023804601bc6d94023804602841858dc907be66c46b880a5051721643da8072814b05246e080a51b9a0c2c6e4842908f605ac6d8803130e605362868dc2804702946e687bd1b6a0c2c6e48023005201bc6d999b1308235c413f8db880df02840528dcd087a0c2c6e483df085201bc6d7999f01f25f5a052c30b1b9202841ef842902d636c40a48dc100de36bcccf80f9004600a400880a51b72478c6e2814d1b6607ac9a58d7133ae11cc6e1808110a50536050830b1b92008c0528db908521ef46da999f0292370431d802926c203c423997fb064e4db46e186ef10ae233c15d85b70da502960a48dc10f7a36d431d830b1b9202841ef842900de36bcccf8023005266b414581eb1b6666c49358d71334a3712050c4290f7a36d40a48dc100de36bcccf865b014219ac6e6863b33d636f417282eb1b7236dccd699e922523714404885926de661c6e185bd1b7d028606484290f7a36d41858dc9029237040378daf01f20284d089a131b8a36e420082e705c205346e68db70fb218ec052466b88521ef46da806f1b5e667c07c82f305da36f46db81f70672475232dc4290f7a36d41858dc902d636c40378daf333e03e42ae8dc30102196c3358dcd05e636f40fb91ba8cd7196c0b58db1061637242ae8dc30a8a10a43de8db5029237040378daf333e18eccf591c91b7a1a241758db68cb70324214830b1b9201bc6d780f901426844d098dc51b72100417382e1029a37346db87d310b61f92214c7bd1b6a0c2c6e481491b8201bc6d7801109ae13746e384293422684c1ef8dc51b7203242ef840105ce0b842dd8dcd1b6e18ec38e94590fc910a60a48dc100de36bc26e8dc709ae1ef46da830b1b9205ac6d880f9004600a421481eb028636cccd885e10cd635c432d8dcd1b8618ec1d2880524d6371447188550ca267d46dd480581924dc2214c7bd1b6a05246e088051b7a10a417282eb05e636e46db8dcd00fe08f431d99ad284110a62148333100a494c6de442989ae10a2402c06f1b5e135c3de8db5067210a6214806f1b5e667c07c87a1061637240b58db1004600a400880811b8611cc2ae9711019510a61858dc902d636c400880c9085202046e1855d0b8510a603784291b5d1ef63de830b1b920ba46db82f11b9a01fcccf82e31b72684c0378daf00b60bbc6de81f70f8a21743f280c901f200448e688528fcb05ac6d881491b8215142ae89031b851ef60b58db1021600bc13a8277265e19246e5466b88f64dc232dc47320f9191e239850d8aba10d21efc023005200440669a11019611b46e2430b805e0f7c6da830b05de67fc1ef8db506160bbc0378daf03f205246e084e102d636c4ccf80f90a1a455403f97da8a1b00bc323430b87be36d40178dbd06161434d098db905c6191e480863904ed14366de81491b8203e40378daf061607e4270999f22aa10f4d06430b87be36d41858db934260ccc0378daf03f205242c7816b1b62042c017827904ea1434cf643df80de36bc1ef83390cd636f21efc3df1b7205246e086471b9a18ec32d806f1b5e07e4270999f01f2240490891548cd70f7c6dc81491b82191c6e6863b0cb600443cf465b829237040378daf01f20b841728db71b7a0ce4402920a8c8f0f7c6dc806f1b5e07e40a48dc109c2667c07c82e733be214c21ec16b1b6200c421e43df80de36bc0fc81491b821384ccf80f934260f7c6b899b11b66214c03f8db702d636c40a48dc100de36bc07c836b1b7a0ce4a4e920a87bf684c0378daf03f205246e084e102d636c4ccf803104fe0a2c31d8dcd07be10f603f80811b6e370c23a86a1035210f21efc06f1b5e667c0fc81491b82138407c8852851749d483683de82d705246e0806f1b5e667c03e90691b72684c0b58dc9032f118cbf0416ba0d236e4d0987e50cb6191c6e6828b00de063cc1c81491b8205ac22e84571b863714c88866b0e02) (ReplayFast.packedGroup 6 0x4cec0658dbd05da37341c1932c8cab001cce18dc08aab02940b582451b6a0b3c2db8d713426016403f91470b6e35c40b58245062a36d21d3c03d26f102960038dc133ba0e9c6e4816b048a36d41679a130b6e35c413f80a5054e36f40038dc100ce116c22a8dcd1b860224841446b800e673a1d3c16b048a36d41679a130b6e35c413f80a5054e36f40038dc100ce004422c846708be37146e68dc305e644ca052c0071b82008c008816f02ba13f46e4845908ce02946e242e98c760292003c0071b8a0ba4052c0a51b990ba62db8d7102d609146da82cf04fe684ca87400787aa05ac1228db5059e16dc6b8827f34260044cd2800708ae37343cd86391b960ba46db808705da032c0318daf074e245c18c43a783ee0e9c6de42e9848a36d42db8d7102d609fc167845734261e6c31c99a51b9a0f54003823d05d236f4bf183150d0e205c14843a7804600440f881f903d636c46e48db3243a1bfc37e878703a60d4e2aa81aa863301648d042e9848a36d411e807f08ae16dc6b8816b059e09fcd098059234216dc6b8816b048a36d4167827f342667240fb8daf02d6684c199949a848b091417782e906d90916032816b342616dc6b88059002209146e291331b86020418c8dc108ba0e940528dbb1b9a4ddc3f19501069a0b4c31c8dbd1b5e07dc8a14319848a3714032801108d60c6213cc7bd1b7509166e5816b0b6e35c400882451b82115c9bb86390c9e194c3248dcd05a61bc46dd83a70fc654041a686d31b7a36bc34387890e7607dc6e490291b8611cc2ac91b2848b19541228655002211e4a00416b8b6e35c46dc8dcb02d60d4c6e286631b6a0b8c32a82788cc70d4c6e28db902d6019c00887a30cc6116c22a8dcd1b860b9c04480ca8cc736e46e586630fa63732331cdb90f3e198c6db82d506a63714d0885b71ae201643ec807f228e200c38e83330f4605ac033802300221a246e1808901960b946de83391b5e66340ae46898cc636dc16a83531b8a68442db8d7100b21f6403f87c3103208f434482908fb31e8c3318db7047a36ec6dc816b00ce1e7c6e580110152466c17280cb0fa60c9c18f80891b9a1bbc1528dc30d124d0a3d1c6631b6e08f416a85b71ae236ec1a98dc5342236e40b5879f00b20324229847708e211e46e48dc31b9a1e8c3ded99703f236ba3d1c68900fe1f143e1883d10321b4c81a86ef054a0c8a331d9b51b710d4e6dc8dcb07f605ae6e583530e2205acc5e8db482d737046e583530e22101c6df83a3014a3734232879f0b6e35c402c83d92282496c33183271b7a36cc17080d702d5198e6e08353014a37342328dcb0f3e496c6dd8dbd0822101c0b48dc71b7e36bc26e83a3067207dca4c43539b9637141a98dc30cc636dca6193528cc70d4c6e18dc11b8a198c6e580110f4636d417194010cf20c9a3d1c79f0b6e35c48db88512292372c11e82d520521f4c6dd8dcd233640d4172919886a737046e284570b6e35c4d0886630f3e372c02c8023002202248e28db506a61e8c6db83270fa636ec1728dcd1b7a466cce5914110060f7447f84d706660ce4cdd47a3802236a43dd470fb396200c38e470b85c268021a9cdc11b961c0c6e68dc50e161c3c3c385b71ae266d46db83531b92115cd08879f0aa649746df46639b821e7c6e580c92ff61f4c8d183271b9a371437786631b6a19e49c04663854a114c2db8d71057636dc1a9823d2686372434486628f3f372c3e98dcd0f3e36d431d8dc10f3e36d46e587d31b9a0b741fd83f51b8a36fc3d187bc8fa71c0cbd147bd8022019c3dd85b71ae200f46e29a110f3e36d422d8e3b0112032c172986900d91e8e23b84711b92370c04083f51b7e16dc6b8967f23611e7e31c9380848f091c13b466b9b7e196e11f93328b6f16dc6e545cf85a6451a2dbc5b7080637022dbc5b71b72636ccc48daf08263714cd88db3342266a4145c45703d61374145800f32d916dec0a85b70b9e37322dbc4131b8a00442db99c11b85173e2078dbf08263714cd88db308061e8cce08dc92cfa370a2dbc47505ce675a145c1eb09ba236a0a4c4572369001e6e08db5059e017cd088453004600444378dcd08ea11ec6e18dc901020e940a487c3114e451c88387ab2282372c1eb99e109b20ccc6e38007082a35c20a4c1ef03f236cc6d799b1029235c4145987284f309e423c8dcb048b0914d07427988020044a00406b802211dc03582e308025002035c4771b7216dc1f784d709fa660c6d7806b0f561f4413c827706660bbc0a581f71b7916de1d483b1324d100620094f28a1b49346e4440181ea37141efcdbb06660d341a38daf32e636f218ac27f34264572189cdbf08fe143c034843f1b86108409ec7b50f561f4413f82cf34260044c5d83f509ae36fc44e8dc909fa36bc1538dbd027a0c4c3cf814a862707c41818db0827b00f43d591230f5a09fc1679a1300b2357417582f31b6e373403f90fd08b6229c18a813d28fd0a9e6d781f7100d05ae6db81ed339502966e5850d342e372c3268dc10c720a9c0778d7102d636e423787011b760f7c2008db504fe0b3c6d99a130d7a11fc6ae807330a653ac3d587b30ff602a48c49123105a0c4c6e4826b07260292286c2a71b9611bc38091f2880302d432786ea854f372cd0b8dcb1b7605ac6dc8401335e35c41ef8db3342611fc28780730f62))) (q (ReplayFast.packedGroup 6 0x15ec2604261803a04848c542458d660a6c355417186960e3a0b7d9450afa15e466e413d8e825e52052c73506b501be081987c80d703742e7402b8f060792011c2073059004617387070649003606f923e80131b8c37584750d55001e00480071b6a0b3c16e82d51b7237346db8dcb0e060aec19040078012001c05785b71ae20044ced8dbd05a267dc6dc8dc507be43d2004c00d000e03342db8d71001201bc011802b068a116422d806b1b9237346da82a711f5008e0528db90b6e35c413f80231b6900ae2db80a5000e03dc004802b339d008e0118008814b00240158dc1000e02dc05a801132f237346e5864d0e0641aa037c00900563704054800d1b5e001c06680b70b6e35c419980231b6a01bc22d84551b9a370c1d88dcb0c9a0fd41f78dbf09ae508cc2a406f801a36bc00385b71ae237141a280f51b66239c6dc406b805637042db8d7108b2116c6e48dcd0cc201aa015c00d1b5e001c2db845708ca118c6e283451b9a01bc6e44023847e001c05a82771b963be43279a091b810026015800933b636d2004c13d1b720024015800d1b5e001c2db8d71334202940f881f903d636c46e48db3068a05bc3d5912300463704cd28dcd2a2a0ccc87e97da8047001c0068daf03d636cc1a281f91b9207c46d88009016e02c4057802324da05c41818dbe82e301541d480350476421c13484fb0c7248120b7c007019a16dc21440a580120294003413d801200accd0800d1b5e001c0788db303d6029606685b7063235c2004c02b001a36bc00380cd0b6e35c402c827f1b72372c07a80f11b8a36cc0f599a1114e451c3d5914130aa02946df8009000a1e8413188e307ea3702052c007019a16dc0368d70805700346d78007019a16dc6b880591b7a07dc09e8db9014a36d419c802b1b9504f609e85b71ae205c413f816f047e36d20b8c007019a16dc6b8800d1b5e36f40fb80a50cda36d2052c13d014905be00380b50b6e35c413f82751b6904f66de813d1b6a05bc03e8db10102370c03f8db7000e02dc6e593830c921d7c39d855f2fe105be199800d1b5e07dc00380cd016a16dc6b88059228e45040b8816f1b7e372c77c93771b8218e40a44171800e03342db8d7100b237141a280f51b6649846dc416f800e02c405780231b760d3c32d413d866600346d78dbd03ee001c06685b71ae20164336827f1b9636e4015c02b114e1e843d5800500d900ae003800d1b5e03342db8d7100fe002c6db8145298619446df87b130a900360158157001a05bc6da400d800e00340788db3005605c46e084fd1b9207bc07a8dc508b213cc6e385d10b6e35c4a6b813d019a016412283eb173a31740e3825f114d0916003800d01e236cc07a8dc5005605c46e084f31b8e174427e94d71b9204f426b80cd0b6e35c402c99951b86028c130826516ad05c609e884f000e00340788db301ea371401584d7019a16dc6b8802308ae4db4c3983dd1b9a370c31c8dcb26b236dc16a87bf03de3c34286416fa1ea003209ec02b000e16dc6b8800d027a36d4200875d0f56033405880af00466154335413d8f56001c00680f51b8a00ac26b80cd0b6e35c46e58dbb30aa36fca618db707ea0b546e084570f7e681c8cd400d805600346e084fd1b9213cc6e385b71ae236e40b78db504fe001c06683150ff221ac0b88dc508b2172424599c326a61bc46df8dcb1b8637341d3864d027905c6015800d1b8213f46e484f31b8e36e400380cd01e636cc0f785cb044e36ec1c99a211b7900366dc816f1b6a0b3c2db8d7104fe00ac26b81710f56213c891800d05d209a400a83da801b16dc006800682e316dc6b88db904ce05be0158157014b001c05a95008057008c008815d338a02946dc802b1b82008c008815d000e033405b85b71ae209fc0b782e901ee08dc03987ab0b82674a0b7c0a51b720b3c2db8d7104fe00ac6e08023002205740b78007019a1e6a052c02300220574052999d1b790296003802b1b82008c008815d02de0ccc05b80b5014a36d40b8863b33b237320b8c007019a16dc6b880f11b6607b402c925d1b7e372ca61870f1b6d029601180110b320572015c171004600440ae816f0666001c06680b70b6e35c40158dc5068a03d46d9818d1b720d341a483511b6a36f4b69827f059e07b431c90368057008c008815d000e02dc2db802b1b9a02946dc80f1031a0d44ccd96d282d7145428b8c74805700ac0528db8805716dc6b88dc7004600440ae8007019a02dc05880af01e236cc0c685d106a26754b6983b50f5600ac01a803700d902962db847f000e0bdc006d9c701ed001e0b59a13000e370400680a508ee09e46e440a5800e37042db8d7102d609146da827f001a09ac6d781f71b7a0044033846b1b8a4cec6db80a506261eac89184ed225109ae052846b1b8a001c6e0816b048a36d416785b71ae209fc011801102ba0ccc18987ab224609ac276c63931764814c9343138b6e35c40b5824504cf36d413f9a1300e502960038dc107d600342358dc5000e37042db8d7102d609146da827f342602946d781f91b9213b46e380731b960fd418940a589ae11ac6e280071b8216dc27984fd1b8e3724cca881a801b11ac6e280a5000e3704033816b048a36d416785b71ae209fcd0980110aaa36dc04386551b7e00f41d3987b0f561ecc040800d224620b46e1826708e2) (q (ReplayFast.packedGroup 6 0x1bda281c3eb0eba129c2814ef990924ba274ec23327f138ee30097589bd30de441a4dcd86ee611a6d2cda5133d372ea8b94312bad372633d969c9b8f12a4b27920c9b8b37146ac86cb1ab5371636086c31aad370e03d8059019e51526e0c3633172629a6dfc60927b136ee1bc808f0afe414415c47b3860a1eca6dcc5850342462a6dbc6c12ae24d5a6dac6ab0d4a0bb4375481580fe205218cc571063136c6bdf8fac9b4b17ccb7285f6848f0d741af82ef048d1e46213929b0d150e6e6d8839b0f2214446db8da50d022fc26d2cdb91b6e36d46d28dbb0ce6607a6d2c6810cf6303c6d28bc29b6f36fc6da867b1b6d36eeb98976b0b3136de2ba87411b6e36ec1bb90d9158d36dec0f8db706ee5ec4a3890d9157136fe288867b0f662fca6dccdb90cf62d2a6dac67b1b6a2f526d2c38331691e461cd8db10a1e1a0433d8be317ca18043a686c32f621bd4b07956f11b22f742c7859311761d645ef9475095e64a21cdcdb10736145c5e587450a2e53b43b488f111d223d43d4904510921bec6d285c91776519c2e3c37d0cb50e6e2e2997f17d614445fb85750e8236c41cd8bc90706171c33a8c1b316a2d3a2e3c39b17920e0c37785c51b760ddc56694a70b8e5f2434287910eba0fac30b86bd0cc6477c337439b8cb6544c1be8acd043a0ddc8d6839a9b774c5c46285d12d2d36c62e28db11b7636fccbf4db78d8615d43a08db69b7f36c428b8dbb061a2d3a6ddc67b0a2236ec5a1830d179936f613190d09b7736ecb908bd49b7736d41868db89b6f23149cf890d1b6d36e63408b490d863e5446b890d0de636de2e4956e9b6b1bbc3408bd3167e18041b486c32f626414ab7837d0b924b743798bb911b236ce45d97589b631bbcc838bca9b5f62fc87b836c9b4f5dac1984da5870664eca8b4d8f8a2255026b8c5ff0e4e4efc3534d5d8a2a415a052c0a50ccd347628a946e99e714441324cc98cba48623c8d0f10f2132f624f874925b1241648298109457115c9a5491783d6088a482c5850b12537a481c64f315524061bc837717a123fe6d384411b4923ee6e88e9c824304cc0908b8891df039404e48e78d825d92442c4630b9613641eb88850a31233e2858419113b11a421a414d829a547a08ac0fd022921be0f0804b03bd2176028804d03c520f602c827f059e449a3e0c7c12fc60db241bd33125b520b608181aa9037012cae948199e32110c6f44809820607f40d54807896e12d483148058f2e4c8a3f2c52d23b91f6635587d388ea50623dec02f003a09623d9c6c329924a7a3d1d7610c4d1e7e24286f28f371abcc77978f0a165092387c769061a460a37fc5430eb61de237ec1532ad11a263b49181050519b636c92248cd70f0431246638c2e008400f866f04ea62fc06493468cb70d8c96e43ed82ae14a42cc82710cb612c41f685088cb70d8c2e7865580a201240c445cf806a04748be45b78afe20d22ccc36321d515561f594268a1b183cb9a44f3846e17ea276cc1f090a3032272ccf70b2e3472235c5931a8110a6104975488031cdc1ae4349af821a9a18cc4270652153218ac3792bc50c0e1bc808f0afe579213cc3cd09a21ce497a42698e6e0c5418c87370eba0c54134827906920a9412496db0eda23ac45683031a360f7e3589858874f067413043518d7a61b21a4c31906910d3e25195d0869b0dcc1b6818f2ef509e613487370eba5b6c18a858b026e133cc78850f077a1db447588ad069a2fe412982791a364d5c68f434d8b161cdc09b84cf0a1e0d263b684a30b3e15c4ad442698e6e1d74b6d83150b1609a431c8cf3026e133cc78850f077a1db447588ad06922fbc129827919fa4d5c68043498a1e1db447a884911d241145178a2b054a09243438c852a2e56341ba93e325d2119c2d182d301ba0c249d543198a1e431a18ac75d0e6e5b6c1a483150eba0c6466a95ef069a1db218cc2530eba09a418c834f069215ec39a97ab077a18dc358824886330c645f0434f84d20d2418a83a7069e1d7439b96db06a10d3e3ae85450b720d3a1d3c5130cea33521a7d16f11d241142cf90e728a6128c43e87370c8a194c3a18639069e13942739525082a119419c840b1e92363cc978f4e86a30c5433a8d1a869f128c2cf890909ce0ce47a9434d99aa592c68d43498eba0c5467e8b830692094c5f743498eba09a464283830e860dd4b6f8345a5be210a19bc6b105424f9c91c43158e860c54aba432581fe481a18ac75d04d20c541a2888d115a0c9419b8bef19e60d24a6d8d0086931cd414d82452b1e0dca19bc3250a26127c3b6833717f2167c1a443378a2609a43a18279066e167c82b8d1e866f144c3b688e910fa127c39e87431212139c19b88e10c0658bcad48d1e864b1d7419243498ade56a21a2c3251992519c1c18c78864b1cdcb6d4319999231e48b98b76862b1d7418a8cbd0af6613c1ba8c84862b45bc47a884910ea09a41748c7916ee0c4e1c197ec86071cdc09b98f105ab0ef431442698ebe09a462d916f11d621d43ae8c4505aa30dc174c51304c90b5639b82d5077a469216ac75f04d2316c168d16f054f61244754279b0ca0a6c35e836d06fa411a135c29b2f1d09a68b788eb10ea1d7c3ae8c450e6a1cdc33a8269186e0f348d24269893e144c2bd84c1077a0f0462d86370d621ae4124426781360772132c49f0782) (ReplayFast.packedGroup 6 0x24d61b1835d06fa544c39e89351d8658ac72c8b07170637346424e5989b239fa729c58f1cb2172c7294e599e3e3ad247dcdaf23ce08fc02486750ca645f4098817323be193c324867b0cf21054209816d00c23da447d808305863ae476185b91cb135763a48d5c91f708fc0b6841323ce36bc03088fb1ee302246e98dc09ed3544c2fd873b24b23da415d83729ed33da40438083276a0b243c085fc9ed3544c0308dc11ba648d447d4f1f8b9a395278bce930f123aea785c3d91cfd3b0e39d8ead896e3ab275cc7e5096255ea759c2330b12077a72ccebd1d6e39d472c8ec29d5b12d401a4e998a2e2dfa0dac0d3007e06d26e9c3b72661374628284af0b7d23ee6e888fb1ba6111c7564e65847e3906bf2906a82db103c0b641459ed205126fdcf8f1dea3b546fd85d122e138e62898517170518663af823f0cca18646e04e3187060ddc89d468983e242420a5c4653416052a0becbb7169e0c245b8416d881238c40be8eb9081205b47ea417d8d1245f472083f70d1238c471c817d066139663788ec682fb53bc31c823f04ea0b2c87b845700be05f40b68e591d663a6404091cf33e13906344823f00920eac7208f93317e09d4a7780c91cca477cc8e84369ccb0eacc3684369c830bc4d014e399d5205b47e24e3788b61bc42454e318d1210341fb8409047e39947c998bf21ea09d487b94ef05e238c478b817d1f8938c631c805b1c82115c7b98f1f09ba0f748a08f0b1c6238dc7b88e389e175fd4785817d1f613c7e78f817d1fb53dce22b87db0faa21647b984dd07b93906720901d1fd6408c26e97f508ca682a7b9c05b1f423dcc7f78f7181c267ca7b4c4dd3415399620483f7081a3dc47c980df03d6016c11f98bf21ea09d487b80b505960bc47328f6920163dcc7f7902508ae01fc1c986f122560a94154937f1c393da606f81eb00b617441458f691fd2403c03f839308b6445ca314f7183d61a2420683f7081208fc720901d200e03ec26e8f93317e43d413a8f711f3e0b2c178807f01ba214c23290229f2745f4344c11d00c208fc344981526651a26344875f06aa41aa732d3411f251a2699b840d07ee102411f825b00d20184c5f90f504ea43dca778161207a0b2c17881791b921f943448ec51d723aa474c92d91cee399422d80df0de2017c0f6807f20dd1a267e2933926821a2426e8fdaa6833e7c1458fa0a6733fac1458fee8d130e4c5b28c8f2d8a1a2299bc17302f23c1a848c4dd21214cd63af94d30c1e0ed402341698b021e5425793c70eb216ac0b48506a65b17f410185f2a473184491c8db4a103132484052eba5d6124cb955315848a11d4952530d8aee594a81dc23701ed3b1e81d8d471a3214446784e519f3a13847c64e498d66187c14c86a69c8b687c0a341f79c8a07c40f581f71d8d391672281e903e63942722ce491c8947b614d91eca5f71ce4abc95c30ac14bce3409766a5db19d4a6952e583524b7e25b810ca5bb136c8b452db887e1a2a96ccebf0ba23ae272fc05b00ba397a023c061008e4c32964c4af0a0d4af67f198811e814ac62bd95dca51705cc0be8330a1ff10c42c085ad0ac906d607e81b521fd4a1e07295dea50b01fc1669146a4eb1e143c09776a4db0a6cc36526baa4e15e494e47a386ea0c043d141c986ee0722934c4d909b63a3a844c73f2111499624286faa4c314b40c2525b95d2145c571525588ea10d2929cab7061a2cea926d493073148fe0ad810c88031d84200416982d217da91cc6e124c548ce126971ca44b0fec99c5207a40e1fe2908c067083d1006284840105de456a905c3832b31481e3ea9168a407129c4cf51ff8af257628fac5770afe2c928f9c21d2bad478e8229366a3c3651c2be857515d1477663e86cb18fd40be16d82d71e4109f6817827d05e261b2097c6af235a67ec352411f823e04bc01a517183d245c26dfc74d1b7d1f963ae87e4a3b70b3c99a414d807a05328ecc20f293d0a2e06f828aa3af037ca6351d58e9e583a8e9c57131ed473603f9902a32f00bc8cb43078c460c1a8e5c579250d41b629c906c89e7125427946ff86ce1bfa8e4c457244d437615e90dc802303d400851c1819e633a8dec03931d9389e23a8e26a3771364c3c41af835e61c28dbc06530e946d628f92f2a367160c9584809839e20228d8c6b1247146b635798eea34b129cc7c51a381d249c28d0c4af2dcd466e1ba9284a33303749305197803a5ea28c9c577251546262b7938ea2ef17247d544298aba10a286fc05121bd45c6068994ea2d307c4c715161855263928aec20726750d4e104810303ae0d4a176c2ed0d424a4a8adc73706bd455692a9546a29315dc1e085172579451609892e4a25315dc46251278a724bb2890c3952a89444610e948e925f15dc497510b8b2e6142883c6b7249144062cb8dca950f165cb448a87307d43f68b8946ea157162ca7e509b8eae559ca1387cb85e254022e9c49f0e92145c2ba8767114623ac47488f310ea21f44529961288a139c25285d3008607ac08980df0f9647fa84cc421240a107a83ec4a9279d41c635e97a09b9708746e5506d825e0f3c268506ba7060db2834d517061a4c544885051af6255ba81bc741259140d61e384cc9f2b14d48634f53a69e1da273cc5311cf120560f788149e9f1d741f595949e931b0c8244f198af6589a786c78d2156)))) (q (q (ReplayFast.packedGroup 6 0x1d3c26b89271232030c032805712d217044f08597288627fc39e8d1d2aaa145447588f32c520e1c1c290fd25ce229410d98af06da229c29c8829326e27344c38317093e0aec7988f2c8c9f3ab4324c2a106e51326029972288fb44e49524453895240fa1ecc7490e9626ca1aac06129110b6634083cd0a6e1dcc3c08783264909e62c584d484ef1cd439b8537214509d6b5b955a83ef14e413c4179820a132486f416da9da2fbc2898be0829714a477841459626167c58340ab9a56164c69e405b88b6119c2309010808f09dc094923500c2012411f827702f223ec201804705964ddca8086530c92193c09481f708a61f8c03b84130cf209d419986390156029c0b9816d00b6052c70f82d901fe051470842d99dc6111c6f0414b8156029c16c82d306aa0f6423e84dd029511f676a870b1d990f6607f9201028a1f543fc8dfb0e1637dc2238f6286ab0f6490087db0faa21643fc83551bf61c2c7b344539cae1cea1ecced90e163b421aac14931a23fd213ac3330c7202ac053823f0e76395c1ec82d905a60d543858f8d1f3609d476b43d99dce407c13a900886ab3dbc7678f6504eb03fc0a2405b808e0b2c9bb9501047e01847b8404784ee08fc47d82752fca193c32490f706aa0bbc02d858f0806104c03b8061008e11f4b6c427583ee04ec1b6885b2705016e11f805b1c8108a6cb6800f11b5016e47d827702f2012411f80610ca61924094873b00b6395c6d7405b88a601240b681f704ee05cc3f188fb0826100c31c86530c9208fc09492350452116c09d881903d6222406f817900c2016c1998275017603140648eb91d86170cb58405b80b6377c6ee87c50f42216400983d91dca11046ed4ddd80f602046ee4ddf80fa44da444c277047e23ec3248653008d206640c8de7008f022439d83b7008d2066220843f1bc908a61148f0f1e361cec2ac8818845307ac1148e0f318e386470b84dd1caa1cec07f92591bbd08a60f5807b01a208a47fb8ff108ca2222114c07b088608a480290010e7615662ac84732fe1114e47d840308261f8c13b817303ee05b473286530c92193c09492351bd6408480f90091e3a3fec70d873b09ba07ac1d180d10886236c80984530ab25fc26f5cdeb1c220a2c70fcfff088e387a708cff3088e38426f5cf15088e37aa72bc085209e3b0c4164e55b416051a47dce6504ee05e447d80c52a021d7c37e48fb809239548ef88fb0d6e09dc11f816d0252047403b87e300c2605401a83e5082e123c8db91c5246a0b2247dc1f7027608fc0b68daf11f61d7c0248e5523be09dc08e87e300c260545c48e571ee2091272bcb89006a0f9420b866508de639a72ac16d1caa4f3487b86b104a659da72ac16d047e09dc0b980770fc607dc09d88fb1caa612cc0a93349cab4f343c287810d62597c20b92ed08de126cc7993089ca75c442fa47e382f609da178d45d0b9d09de17883310fc607dc09d82769baf353c69496f319c529ce180830d183d24d639f874119c9216e47d98be90a30c341848aa08e2714c432fc58709a9186681984d284530e8c11445cfae9a642222fc4dd09b63e420cbc07d032d10ae3c48f80882b105427084db1fc910567f384dd1fd9100669e8d531aa24fd469541f7a3ce07dc73242f1a2fa53ba0fbc1f704ef23ec200422980be11948a141f7845208fc0fb804900c21f8c87b827707ca6054c534277b02a1862114c27702da07dc11480770092018433082f10cbe105ca80846f06c646741988173082a4f348d887810f0a126cc7985f6882b197c8ce866105e208fc8ef8363082e11bc31c98152106173c06583a1040e1ba434386b31ee248ac86e842b082a391a215c42b1d46117c753442b88c6117475844159e1639f44288e8110b6110c21585471bad08a6114827782f60604198422983ee05b411f804900c208a41fe827728ba511c8ef8415303e53ba20aceb92b8a1c1ccac427782da01dc0fb822907fa123c249823f0092018413b965f23be1adc20a82ef0fc643dc1aa91fb0662459409889350e0e1c4c30c86650f0e3dc404287390ad2163249ad9590dfa032a20ac23f04ee23ec87a827505e2105247dc75f233910560b682772cbe08a41fe81f70092477c03099590c321006c5f836c84ef05b40fb823f009252bca7793832fca0d8ca899833246a511c9ce91de845307dc0b6823f0092018420b984b0e324e0487a83e5302a173a0fbc23f0826105447d94ef04ee031406481f70b8a08a420087610b824a2c7298e571d6e174475e4401845208fc47d97e5233a53ba114c8fb29de05848be41f791f653bc8be823f11f609dc16594ef2f825f949c194af082a100c209816d02e605840bc8401126a39fc727805f045207dc75d8e711cc63a4c23280dd00fe07b488a42299cf60e4c73441f781be115c02f8a731cd63a6c7468e611d2e38dc03f886910da10fc45387fb1d2207dc1148103035a5462539c0df03da089c3fa87fd114e21c403f81c709161b0c73349358b1e17ec49a8f171cfe13645178b83190a393c0f7846309b2017c06f914711ee450418692271cd924d675a8e551d823a94bd98e951ce6037c0f6805f13c61bc48d548fb882a100c209816d009208fc03086530cf219ec32491e71b5e45f40b9813111f6163ca7a85fb1ca624d475a8ea11ee210fc75749359d8e24d45398ec32ab9) (q (ReplayFast.packedGroup 6 0x269c1298a80830745944148969062e0f644b2806300c2253c83b945b06ee26fc0c18399147e043ca05496580ca018c1be83590706271a1ecc3d912d20c5c032806300c214fc1aa818b021e04a410989ad1386144ca3789651d0a3cf4475833910ea222449149c38a7e0d5403080630316019c4e689c313aa53d4a4a49d5a92a0df42d5880906dd27360948317017e019c0318377126253d42d5880925ad270e109924d062d26b6030806307b225a429f818b04260d54094810f062e01941ac86ed06fa2594498837724992596289946f11d623d443a884921c665821ecc31700c601842ba851707b2084c10e89bf030626b40878cbc87b30f6428b85c5139a544ca1487431146130e03390771dfe018c72784e112c90f6628b85c50986270c4e683d9133245944b2c31700ce0194031806120ee24c47278eff1dd6361c1bb8965231d273628b857500ce018c29694f506aa163c08793b89387130c18b8213043a26b44dfc06300c214b40c549ad80c60184498895d8252060a261c5170aea018c030946f093e23ac43a84c3021e512424f85750a2e51bc475887509865114021810f11e6229426b85c5017e02c40318061133217644ae99230f5a44240c18239035a111c08980fb01fa373c0e88e4693330f64451498783de088a4aec06700c601846c184e11b311f8e18b80c1017e0ccc1c1838f0fc5255ec358e84924f28544c5960d04a6283a48cd16504711f8e03187e31cf613747d648898afa6582414d44110511f8e033806500c61f8a414c317105219ec34180c1017e0e3c48c80c30dd602c41938889137e255c361943b1f09222618b88290cf61a0c06080bf071e246406186eb01620c9c1c18888923301944e18a8912f20e0c971488980ce01940308f751f663e9c6ca8f33061a0bfc188950e90535d9c05f80b100c601842a197e722a91f8ec628e8e8ddb019487543178fc627bc44489ff0e8e1bb4414868513f6257406080b1064e0c5c033806504a6261c1828f791e4618ec7a9488990521bb44ae87e313de27eca208681135a36f44f447e38fc620a63768317018202c4032806112ba0c9cbde47e3862e030405f80190cf619d44ff89e914d626b43a590590c0627d4395c38f0e0f64641b646ed92ba1bb44f7806500ce19e433486d513ea1cac3a2831700c25ef4c03870704a6107c4f4850f20ad1bb6376867f13d2583439547db8f2e1e86249871a8ddb0c5c376806700ca4af2376c72b00c60c5c03286ed06fa0d644d686bd0e8e1e8433f895d13d2098cafb86012e051e86031831700ca1bb41be8359135a4f544ae46ed8c721e8437689ac8f8b161c2f946ed862e28b4031806522b61af439580c301824fec4ea86ed208e1abc28a851312d2657c4e647a18666030405f838f062e0194971895c8e5727fc18b8683212e6182385c51328890c5e18b87a10e161cac29689d48e571c2c28789690b2e510c4ff873d0f8a3474973892713c223b435e86c10d8637a44fa89ef30ca261a385c969018602fc03280630e1627542e08597288627fcaaa851525ce0df4b1486c3135a364c4f7470b80ce018c395945d0b1e1c2cc3047a1862e1e844ea85250fb51e8629f87e3062e1e844ff86ef0186030403380631052222431c86c30dd640342708ec091131d144f789190d7a222248cc06700c6246475f84e1201524664f7876711e21ea403380610cea27a4379847f0832236e1de935c91130194030895d11125ab46d6827f1ead22262c780c1017e019c03280630d821e244fa86170cde1d7c1c7885b882a3a52414c7e3062e1e844ff87450ece23a482288eb10ea019c032956f0f1627bc35e86690cea27a442d826513991e8637780c30182019c03197170a7a27bc37587db0d8627548068ec109c21e8481247e3862e1bbc06180c100ce018c28787db13aa20a44ff97170fc627bc37584d909b62662414c3170a1e1f6c4ea8513139a20a43a7806700c61da4474904510b6167c26c84db13b63aa49f08d6302ea101c2fa485b862e019c03297a12ade5ae435e89ef13ea185c3378737308920a618b850f0fb6275406180bf0b1e170c3f189ff0a26273440cc13127c11f8e18b850f0fb6275437780c301825c5c4f786eb0d86019c03187a1201e137476247a18d021e823edc06700c61caca2e858f0e1627fcc0b879523ee1a044f787a1a0a227a2385c6532afe27ba329c06700ca41c4ad54317818602fc4fd83170ca61e842c489ff0e8a1c2c3f185c30fb6143c96647db8e1627543d089ff0ece23ac43a88190fb6627c4e648198a621f6c4e647e393f6194c18b84930f2e3a723edc5890f2e4f0c13289e88ca70c5c4fd8969288627fc3ed87c50ca627523e2c969035a165c2e989cd0aee347447988a50a2a165c973955505be06b448c80570f8a43f4c5780df03da44623edc57708fe1d143e289cd0a2e1d9c85488eb0b1e165c4ea872b28e6104420294471e3227a23e2c7450f8a42a42c7859713aa147c39547c58a2a43244ea431793f60c5c4ea90b713fe1d14385896913c2194c23f852d0e56163c8548517139a04c4a4b46538a5a42dc4ff806700c2194a385d0b713fe019c03084930a4a194a18bc9fb062e1c2c3d0c49300c21a0c29e92108e1727fc249806700c214fc329d211083219fc33c83bd13d24ffc4f74317818202fc1b1838f135a) (ReplayFast.packedGroup 6 0xec0898f2b0f9a14fc0bf87b112d23ba410f806c829303040588327093e1d540d68183062e015c25f851304521dac29f817f11d623a447988f512d221d443e88a5109215d4cb084c1008624c412f814904320e0410f91ae870312940364219870208641ce414980861d54033806300c236446c097c3028242a4089973f029112963d587ad2212044c00584a50b2a229a498c06700ca018c0308f271b165f1477480d724ba115c85444bf8252060c1b480c101620c9c114853f02fe0304058832700ce018c03084bf1b02388c7268e6f0076035c0368e770f561044205884f1ce2052473644bf92d203040588327035a0c5c0338061028212fc77a8e331b22087c01d9344897f25a454d80c101620c9c26b80c3017e1384a17849b0b765eb2114c12903060da425d831700ce01940318061030a084c119896930ae3e3c7958e7309c20ce4a25948d073903ee0b780bf00ce019403180610452246c49894f528ba1bb407d8a8d0fca04a40c28233234103ee114816f12361bb40d68355018202c44be812904c60c9c033806500c601847148e5b1e4e362c7958f2f01f600ec25f81131e4a1f34203912f1e5124c6a4881829237150c2968a3e84530d543a582290a7e14b44b48a3d0ca712149a6422986aa1d2c18b816f097608a451e8653146e0e0c48d934d08fe5e7248dc06700ca018433a841f0cd211fc35e8f0c8ca70d543a583170ed223c43d486531466246c23f903104a6263a48dc06700c2107c43dc6330831194e033806127fe3aac9a642298e96019c031806129ea0d642c7806300c225a4451812930b505be1aa806700c621ec0b78229123625944a589310a5a53d4a2e858f0ca655fc4a1496592ca0c5c3a58377135a0d141cf49ad8a1e060c0318061042620a24b2c31706ee1d2c06080b100ca018c3b5918f11ea08744248969072e14fc1938f2b067239ca48dc229062e05bc43d83550a261dac47a8849123625a44b283772c15259683b806100c6144c3b588eb10ea25a493e810f030a15d4a2283bd11e622944a58da92da21044491d50900ce018c2c78ef70b9a3944738491b82de0d54289822910f614fc6d480c1017e01940318f2b1ce60ce41c78f88845305bc43d8355062e018c030891b045215f449182130726061408789650a264e44cb04965a87a019c03194f50b1e519a491c35502de0c5c43d891b06ee49341c1831684530c5c1bb874b0306018c03080570a1e14fc0bf876b12d223ac47985750fd6229410e9289307e54ec2ec845907020dfc07088a704521eac19c8d7f04fe01ca48dc91b061a252a0b7c87b06aa060c0b783691245253e03380631c6a388c26e8e329247060c18b894f06ee25944d6821302fe248c4d8ca3f018202c4033806500c625f419382631cb63c9c26e8f2a935b259418b894f03060304058806500c601844be832704c63ba410e8969065e266629f818492cb2a6c4ae831682df21ec18b86ed153605bc4aec30d12f905be43d835503060cbc0b7850f0dda0c5c4a7857d06ee1d040318061030a084cb4c4923862e019c03194f50b1e482a263d10d22d105be0c1816f06d22a320b7c741062e05bc33d8da9129e2a6c4be83770afa0c34263853f12d2516cb4c44c7862e0c3403280631e5639cc19c8dcc82df12ec18b806700c205bc20f841d08fe0ef426397170af65e6c4a7860f06ee51ec9898a3e898f060c031806112d241dc2ba8185021e131c1b4887528b652a20b7c74109760c5c2a1853f129e25a40b7945b1c6121ee25d887b20ee25a41aa818300c6018441483170a1e150c29689230ed623a4822895d2d1224c24aec3170ed623d442491f292571b54ae74923929e2a1c51f487b8a7e124c3f14229862e1dac47988a500ce019403199211146463c2ec8e4b1dda0e041bf846301c213841144829865e06123f1c06700c2107c33f979c86ab0c5c1aa892306ee1bb44e387c78afe54c2385c57d0e151bb61b4818286ab0d541ecc53f00c2018c1acc23321d10d5618b896907b2135c1aa850f0a8614e44e389b11a3a1d242ba849f06b223ac47488f310ea21f4452944500861bb44cc84e7307e129410c87c68ddb165c4b4435586aa018c0308185021e0d644d8806100c6130e098818486b30f644b481830a2249f443d88f328de0d621ecc355062e25a4031806113666174296858f030a510c08789c7026226c42ba8517256e60fc094892286ab25a40c1821302fe05d41aa89b330ba525c2c789b12886271c28b90a528950d560c1817502fe084c4b4835506b30da44e3435580ce018468e851511d623cc43a88a5255226d494c985f1361060e0c1831710520d644b483d90fc6280ca5687491a3a23cc45283550dda24ac10e84c3307d1bb6031806112ba05dc198435586b202fc058806300c20d54376818a8fc70d6405f80b10a5a26fc1aa86ed825208e21ecc0bf0162018c030853906aa062c095823886b314fc1aa813106b220a40c18a030dda270a1acc06100c614fc0c5823304260c5c414818300ca0f6449583770fc626c41ac837d24990f6629f83d89053060c4148a250a720f660988354830720a418b806700c601841ec8965030614fc1aa818b021e04a4109894f06ee15f44d684a1093e295451f85ab29e926b61cc806700c2210442288750f5213141de841908fe124c54d90310782))) (q (q (ReplayFast.packedGroup 6 0x15b4c7f4a3386423e0a518c7bd035528b63a49174813b039c04e464fa53e0c04bbe40198032193a0bcc01902f1186600c861885e300641784a2980323b0a512c0191d59173e00c85ce943f006475c4275803209d250cc01921bd047e00c811e942b00649194a0f80324572501c0191b8127fe00c8cc8866f006419b43ed80320fb2286c0190a19201e00c880693f700645c449f580322e7a090c019024120de00c88368cdb006433649ef803244ca4f4c0192665278600c988a93b70064ca149d580324ad24e6c01932cd271e00c955a93870064c1b49bf803244c24dac019314d26ce00c984093630064c1549ad8032609a115c0190455269e00c97d893470064bfc498f80325cd24c5c0192f6d25f600c961a92f300649f3496f80324fda3ddc0190f7525a600c936092cb006499d496180324d524aec01926c9254e00c91c6929f0064939494b80324aba4a1c01924fd24c600c922e92570064842490b8032242a493c01920c5032e00c80ca891b00642464035803200d2491c0192065246e00c903c91ff1624a5a8805060d22ce10e943e9103130c95245918b2243f23e4c3c10f9208623f1c57b078245243e4c7270e5222cc312472b893e4f12387c02f2c2d1bb60a892e48d7f593c09b92cb1b7117662c280190342176495d81330c9d197600c8ead312a00d22ecc1a110ba4b848c545bb8e76130e00c865c8983148c94c44bf84a210521a8c28906a112960989298882b006495092bb052e3ab21c0c3770ae65e0a1a3c347317d0d6600c81332fa10d563cb95e8862f09c4b1e422991fe35ca0fbc49f206d076e2c7948a836b165ca8441839f823cf431d8fdc82df10447a041438b26228a0a0c26329610466991824881870c149a640c1811e0ae205fc581100902c6365953c811b160c96240678f2e4f0a032c5450869018e09b827880c31acc3c340258e8e009200cc18306c6006202bc74b007f1da4013cef911e9009635f8f528033060c1aa8057004a009c39e874b065e094c00c803f079a0e040ed403f862e019c0328961143e05043878f5328721af433a8668803302c4060831f062e0194031806100321ad433f81f70136469c4b0898b1af625a46be8375060200fc046808f0aee04643e687b100da36046c5833920c9009e0128057004e1bb433f82291449009e02b818302de00941aa81830a7208a433a8681151a06d41979496804b015c1aa8183062e030405880270032009412c832f06d20d644be8a25150214e40ed9299292e0e0452a8a3f077a15c405f83271536050c845894f0c520ddc45a88ad1022235c14386fb01b61f2205fca3f14aa0c5c06180c1017e019c03186b732be25a42dd8591071e0e0c1cac4151d2d0d6600c802504b20a940c1832f00ae0d543a58359072a283c3b488eb115a4ea450c892700ce019449543958d6e14e494c949732be29bc1ca43d98a2a43f21cac74b062e1da4aa488e886b30d543a58183065e0304058832706b214e40ed9299292e0e041de839526ba29f21cac3bd0e960c5c013801926ba28cc524896f0ae2562c186917511e24d344a78377101e12243e4828687035acc389907686b30d543a5801900ae030405f8a0f20b2180c3958a188453019c030853927a5087e3a5917483b7018c0308539098506d60c18369028626c20b7c36914490506a34898a80af05bc0da887902de04a40c181b506aa05043a5805705ee12ec058806300c2006401289690aea145c3b388f3114a087c12c867f0d6a076c04d818500561c7c20291b10491087e18b818304a60d540b78141036a087c3a589690a2e1d9c47988a511d241142ba81290976018c03081db030a14b4b448a32843f1d2c8a4896884331d9c78c88ea83b7084c0bf85d908fe1f8a0dac35502820c5c02b816f036a23ac0ed89690a2e08644bc83011346094c78c8a7c8433145c18b8309061a254c1298f1912dd076e1ec816e836b018c030876b0a1e145c1ac89688283015c0a0814383060c5c1b4895d1535050602b816f0dda05040a18a3112d215d418b82f700ca018c030812912fa06141808d890a1e246c4d3839504a6127cb168a80828705bc0a086ed06aa0c5c06080bf00ca018c030867f0cf225f45408a8d0252098c0c2840b071e0f041c18f4482831bb402b816f09760d540c1831702fe05d44be8301134e050433c8a8d04c61f8c33f8a81134e1adc032870d241e101c0ed81d3078237bc76581b51c5905060338061004e006420e80fb84a60f4a02bc6ed02de06b41aa83170186030405f806500c6018402b8129028225f407d84d70eaa08640c2850f0a7e25a42ba838f0b820e0cb4491672216165c53a81491b46243c0a180df1e8e00ec440825f0701086618b8213046625a40a4c3831b1d03ee07d86ed06aa05bc0a080c3017e019c0318a3f29ea4c44a5385be82830c5c3a58141042608cc4b485170ece23d44248383073905063a583170252018c03081850a1e14fc296876711ea2124974874b062e143c3b388eb10ea0dd40a0898f285e28a412994ab078228ca0a0c74b062e143c3b388e9208a5a244b440fb82de0d540c180c3018202c407d814106d225f419389790a2651bc11488f30a7e05fc45289690936248a0a0c0fb02de0d5406080b1064e06b40c1831700ce01940318061025205241318e5b1e4e362c714814109ba) (ReplayFast.packedGroup 6 0x44361b89884a20f15ecbc050fd8af2466a4edc37113b543ae2bb8c449d233a4428b851515e943a699e85ff0c1e567c76250e397c60dd463d4acf959e0de45dc50df92022ba2854cbcd06f22b92395c72b2d8a08645ebcbcb06f22b8a395c6230efa0dd41bb8abf298a1cac55e4aefa1522f5c1bc8aeea1530dd41bb8ac8a14b1df4661834f199d2cde3b48b371b464d6c1e09018966f2cdc3b490a521520ddc10c9036a153086457f4b37966e0ddc65a50a59656428e9dd8ca8a12334241a78d26a10b15dcb385033a0663f02841d021276d41de6558ce31b5a2cb283accd90af22bfa838c32f2cca18a2837d03f25ad418e360953ca0a341442be856f15a9414661a857315a1413e56c857318a1411e5758573192540f62bb8c5aa06f368c63f503598ea400c57250339dee3f9cbcb8f1aa04b15fc2b88b189df315fc77c5021879e0f1c752501f9246610a623c73d106a45d445787270e921d2c3128c46a03b133426a84ab023d406658083771901404e1a7837d257e31da808cc2b06ee2b6a807c585285e4c0410980950baa163c20a4a638efa298a806cbe306f22bea805d3a5255a47f48c45009990e658463d5005963e40061bb8c9c9fff1b048ea4ffb8afe2c227c4c5251f113fde360979e9feb15ec2bb8b769fe71554b7f97009fe3068496b4fef8d965e7a7f6ca93251e29fa281c51f0a053f260c58fc933f13fae0dc84509d9715fc7654f89895e16acafe4c3398663e2461b4c338a2e14546194c3f98c2145c61f4e5b8afe396a7f4c57f0ae22aaa57ec57b15f93f9e2bf857b15fd396e2bd8e5a9f8315ec7e04fe58e921d2c6234fc9831a04040c54fc18afe2c02780c46f0dd13bf62c5813714de0f3c7e04de39e02378c2238efc9f83092c7cdc9231f353ede1e7805109a93e6e29c84cf0a7240d408f4f9386da63a41c74e61ab4239827c8c19d00693e3e15e81e09f1b145c28a8cc29f13144c6224f7392a60aecc744f71ad524b5a0d1c90b066105662598159034604327b7c3eb02aa5aa4a7a4f698b1a1e1a7b3cc9d0aea31ea798c57b1e6138a6af78e2889cb13942c995509ecb25e497a4f6389424e9a7abc1f908ce370a7a3c5772a453d16ae198cb08393cc62bf8afa95fb15fc57e4ec59ce63b145754f2d9d7a2a941ba8aa09e573ca4563837515d93ca61bb837917a930ee62e851718753c9e8cb89269e4b15dc2bd8c369e3f0d641984f1d841e082c2824199849e249c1ac81989e1715fc7854f1b8af6576a78bc5d315c93c5609892569e1f5c3c48d4f0b8aee2b5a77cc57716453bde2bd857f15a13ab62bd8eac8aab1d742aa4ef58afe2baa776d815094e41b4774c7e502a227d2738d4e11ce13b9e48688b726513b962bf8ab09dc715fc5944ed981ca0b2276bc6bd32013b562c391449da3162c09b9819099e12b4493451d8afe15c458d42758c1e1d74253851d234a480c1e582749d9f161ca594ecd834665ba765c57116293b161bc8bd29d8708bc0c24ec18b1e11fcbda4ebf8ae230d275dc24f302a597c02a860f0eba3aea75ec37906ee2cfa75dc3af138d3ae63cb995a9d6f013402881e49d6b28942b04deba49e570c6f54eb18aee15ec66b4eaf8af615dc66d4ea592463a92756c57f154d3a6674c8ba09d57093c12b89233149285635c8a1486470b8c07a83229c7360544934e239c72388a754c2730dd13a9e29296fc9d4b047cc214ea38c225ee21a4d38306910b8615182e12a553a865e7837915cd3a761e696b29d371b5ca0c4e97b3f61c5274ac75f0dba09cc333416b82d632142898c789d2704140c44e91ab7a2be2590c5770afe2c82747d5df05913a361278a029d0302dc06382389cef18840824e7386ea0ddc5624e71a7be01142104e6d884e57ca735c6212f7137be6f792be93170f1c4c54e69944a15a2733c37d1ccb41aca304e638066008412c4e61acce346a72dc57115ed395e05996249ca31abc36a87149c9b427412484529c9712a439d4e35843a2aa2719c377329123ee47d841a9c5b123c24b80ca9c535e2466a4e2396e614545bb4e1b8716386a70fc1a7071a0dba70dc38d019538661ac81e49c236524c268af69c1f1e5ca6b8499342a4062703c7450ada164c8544e058f0a1e0c38b4dfba47a062a6fbd0bf16fd37be953942e8b2315b42c845d38b2e174a178c15b05e137ae2d593ee9bd3043c8be4de78b0217f42fb85af091937962be856f162902963af82e505ce02926efc271305d376e09180349b83289441b4dbd8a7632a26dcc90b22f936b61bb90029b53063cbba4da5896227d26d1c8e9208a23ac88188e71b274c9c29d4d9186fa35c26c5c43304893626360879e9aff0a6c6bf98649b031af4c004d7f8d7a60041b64d7d87824d6a6bbc2511aed35ee1e086289aef4b840ce88809aeb068495f84bf041e4b5a6b9c58f1993129c2c38cc89a3b14749014cc9a75a14746d24cbd86f2613a5f7c5ab25912e7e29a87970b0e17da5c4c4330d492c1e35e991e953715eca984a8d8dbe1b840654361aaee0d82544c73f233d04668838118950f15e48ba41198b1604622c8c5150b212a061b190be94fb22ac45b976494df134c535c4ad0956094452ac24b0069292605a9074947f28fc5248441087e380a524cfb5088e3812114c2291aee10fc2238d74947f381c7e484431f6d28f68ac85fc946f)) (q (ReplayFast.packedGroup 6 0x3cc2395caf51332379c3a5872b00592bd61298aa115ea2cdc4cc8de720652cde2b594b295eb26645508de70e9600b478c917506ee2bd410c8ff716592bd6016874b22ea26646f38b3715e93c6678c920f0d6e1d2c3b488eb22061cf4823818f06e60a247198797299e415c58a905b0f431af43d050478e961da4475888d0e7a38cc82b96f316293c663a5917506ee415c57d499995422664738c2330252497c12982571b7b026c05a92932c720db24cccaa1046604a42c481df2656497c6de8045133136f65508233025216240ef818f1bce1d2c016876911d62234a59942f20ae3fdc6eb4bddad122f7257acafb06ee087a550c02d1bce2bd46de82532bc21d2c3b488eb111a21d48ba981506ee0dd481a8ac3157e463c1de8257154242740c79187158206a44ea92f51c722b2a6decdbd049138e62428a429b7b094c57acde7005a1d2c57a82492bc21cae738872b22e92bd671c8de7005a2bd4af0821f0e961da4474904506ee36f257acde71c7257843a5802d0ed223a482288eb22ea0ddc78c8af92d122bd271cc1291bce1d2c016876911d24114475888d302a09441259057201238e40c7836f25ae0dcc15e80229c733fac1c18e38a0132894b6d4feb99aa5bcc68d4e39ad1232fcbc58cf49bcf00b46f3874b0262161c29a84d5077a4d6cc2184ad095638e4794c131103239347659815256a39c673991749c9b161c29a8131276608cc0f281df256a38de0229792948f4e845234de7805a1d2c3b488eb111a379c93981bd026245d42b59126837b04c4129837706ea248455f8ac3213a063c99591871582160c97281bc9bcf35540168de70e9648acb2891749bcf0ddc3a5876911d24114b348dbd96125a248024d55a7665acc9e783c700aa12b401a824b0491279e819821e8c1b1d2c3b488ed11d61cf4ca4984d043e15dc58943d981b601b2088c485022109e60959815256e047a088d121269900b613c802d02220f642d2860c8e1715bc573460d8e961da447888bd11d621d429f860d04a638dc38586751e3639c48ba8bd70a2665840e18e1c8e1713cc80188d31d7a5d6c794460d95ca2b8c5788aa5258a144c33a825315760c841828fa08b4b14d42c3813129b260642568e3889e7320463e975b16c50f660168111063f1ad43cb853f092619fc12991a72322602418f90b909e6379cb8843bf884e1142088d4bd190e0f6463d827915d615f43a585130ece23ac43a996111d2411447887a9005a1cf48d08b6b1aaa32ac63d8c870afa21d4cb081110e16010c881851313ce27ac3a583bf1b7a4a9c36092b3070e0e142d286f3061e447c30692da9aab2bac9078c93036f2234ca481b72de50f6601682790a6a04c42c384cf09aa20643a583d889a3092c4f443d9877a127439e876926b623ac5759047192622344309949084e3fac82641bdb032249a016c3d904f21d2c39e876911d600b40b584d1037a094c6aa41bda3c21d2c3b488f3114a23ac8ba887504a6234c5eb90df24fa473cba5892f037a2aea268d1e102d61d2c3b488e9208a23ac88188750e7a094c6aa917523c22f5ca2283bd2cbe467a016c3d9026214e41e6825309a200b42568927017239321ecc2790e961cf43b488eb259265243a5922f02d61da447592570e9648bc8f092c90ed223ac43a94bd193a40240de859707b14b263b488eb2efe2baa917c76911d622344568f15275248ba962caa515e25d6c57652b7852e48ce1b998e9105909e69198279255f04a42c4823303be4cac09485890466079429f92aea27b1574104913ca56b1c4c1259020a55f0614129804480eb08cc29f812903ca077c99596c7030a094c03a809aa4ff1624095912684f348cc2c482330e961da4475927f025209e40ef52a7aa8632aa13cd233115a223413c92a70a26536c64352a7a4ae063c446849f2efe41340d08c92a4ff48cc3a5876911d622b44468279297a31ea13cc58904663e54095853527c212740ef8279031e0ef49ab904d1925495e92b8c86a46748cc939c253049148ce91992730e9605ac63c8219193949ce919816b035a48ac63d85d3190d495e78c8c74a4671d2c9199574a46b12a4bee94bea4675acc1de907d115a22349ab8e9d245f327464393c1192548ae3a59056a4230dd4561520f8b0252ca905c2bf06d9480e536928912992fd61808bf4a3ef0c145e651e7890a33526dfc2631b7d473e39e8aa516d264dc59f4123826a048c4ea51c784fe3dd27f7cfef1a49471633c8fdaa35f00c46d251ab9a9e51c46a451a59a3e149c69351a19d8a400c575519fa6523caa8cdcfef1651465ec268cce9113043c444518f8efa0ddc1ba9445157d40d61bb8375157938de85490349bab15fcc268ad49aef0ddc1ba8ab89aab2f34572993719090b8e6aa8309182d029617180a48fc760546bb44159baa10522eccdd50bb112fe6ea84be8a4f145c3f140e181c238da0b4c52702d145860679160946f145451b4a2b81ae28aa8aec6752e01155633a85549da34ecc76843178c360c5a8aac5852601052e2d9814a84ef1a0413b5081875a42028a1c031232d377603e8ddc926b1cf449a47d98fb21a9a1f6c75d07d944de39f8834a26715e4aea51218efa448241ec0d910790c562bf8314a13719cc84d4337810e0cda898c0dd33a100360f7800ca25715c4b9351178f2e64d288ac2dd2a1d) (ReplayFast.packedGroup 6 0x87a0dec02d004a3b5407e81910f2e1d2c5eb98151afa3b1435a867f0926469c1aa814b23225fecceb8ea72ff906de2c0924f0b56570c2fb85052b5e60720c8c7970a5208cc2c481290bfa63ec92f40fd84a61d2c07e876911d2411447588ad004a00b476a81b7037a070410f819129b65c6c83b41c19daa40ca0dec1b7005a009476a874b01fa1da4474904511d6223445681291d66063c0de94db2de65e44b8d8d28837b4ea4b8d8ce2836f03f4012802d241e52d40db81bd0e961da4475888d115a0ddc249814b29b60c7c58a41b7804a00b4a5a87970d6e3b5407e81912546087a0c8c377297a2bea07ec253036e03f410f8f1b005a009407e81b70a521d2c0e081910ed107062c482330a521e5c2fb85ab306a087a0dbc25301fa00b4012874b03821da447588ad036e440c446877d0a520dec1e194db13da324c12884a1084e5bcc2a493e9031e163c653836f06e60facafe82972b2614121e1d03718f50dee47588ad036e23c445e91030a52493c2d584af0846570cac393e909e6536c65341c181fa0094016874b241e124c0a59575115a22340e094db19260c7eb79818f25ad07069d48c7a832323ac4568191036f3204a6d8caa832323a482288f10f521b04b848ec10de5058e2bf857115cd03f60168ed5004900b6012802d01fa058c0c8874b036e0ddc1ba8769158623ac28b88ad206a04c48da93a91ce506de86f851717ae129c09898a5236a0ef49ad8ec482c7092407ec02501fa058c0c8c1912bc2087a0c8d1450ad6087a0b1c0fd005a00943a5816306ee1da447588ad032206dc57c94db04a640120dbc3770a2e52f41298afa83231da4476850f0262094c26092f1077a4d6c80297471629058e3a58163297a094ccc241638a1e04c497883bd0982094c3b4935b11da4014ba38c9281fb094c3a5876911d6440c44688ad005a00943b280fd02c64324a6d8a6104a2529c68d8feb0496109c0c789ad06e600c46d282892a22337a0b1d0c926be335207ec02d0a2e1d2c3b488ed004a43249af94a7038100b6012874b005a1dac47588e9208a03f40b181b7032257840de8b36836f440c44688750efa0ddc1ba8921036e2cdc10c80431d8a2b042578257063e42720dbd10321d2467a0b1c24901fb094c07e80250e96058c0c895e12709064609884c10c19058e07e8025005a1dac475874b06ee058c1bb877d0ed623ac4468875032206dc58a804315f506de3b588e9208a1d2c10c8af92d022bda0c8c4af04a260549158ee92335058e3be82a510c2148c09884c125e2415c1de9691162a109c80b845111f2103c6d540fd84a603f401290c9043e529cb7740fd804a4324016876b11d6223443a874b20ae03f40b1877d035a010ca538d1b172238e4694416396f2338c8f38a4281fb1df41bd81ad0ed623ac4468875008603f43ae867907d606dc125825112361f9439d815102c627ea07ec12907863fba021c4a1274a52acb7984270a92010c07e81f503210f0e49e8d7486f71df409490c90ed623cc45288ed1426335480781c1ae8e332a0dec57b043d06de29691c4805b00943a5802d036e06f4b2a81c1270a1d2c5eb876711d623a44469103208a605412b909d031e5bcc75084af063f06a44fa919e838306f4b2a81b7005a0094291813125e260541e593df124e18bc31995591c863874a7797cf03863d547958263154906f612481b784a600b63a5802d245632742bb938504923b12016c74b005a59549c2802d2caa00943a5873d0ece23ac4748861220641149158aeb04a206f463d81b70382324a0dbc875036e4e920e0c9ed095e4ca47748ca6837b148c09884c125e2324c1de9691084e11440e18e3c805b00943a590c9005a48ac7b39384805b0094864874b0efa1d9c475887520ae327463d81bd192600b4a5541bd93da1d2c3b388f3114a04a4807402d8e96009482b90c918f61d9c47988a511d6223443a8129078627b43be81ad054a403c1bd8c930f9e5bcc90a93a4804b00b4012831f0a1e06f455081c10b4a26644f3872b043d26661bb8375206a144c55f41bd863e009401681bd02da0dd410f82492bc106f60e080250a1e1d2c016876911d6223409892991da206f430641c1863e0094287874b005a1da447581c113322a8457a8b37297a3cc257ac8ad1b5a2bd2550c2330b1204a492f8e3703bd26660988f290b0e598a0e0c74b0ed223ac0e08998863f094c012874b005a1da447588ad15420c7c5808dd713ce0ddc6f38af58a262bd26f3c74b0ed223a4822971b2031375e9af8f28960304a418f8eb3031e08cc7268aa10e9600b43b488e9208a23ac44688ad285e4ea4b8d8dd69543009401686b7063e483ca5a995f1cb61d2c3b488eb115a1cf455085131c662bd6a6d8b0895431d2c8ba837726be2bea18fc0250e9600b43b488eb063e26669af873d1c66507a18fc02503831d2c9af8d551c510096016899915ea009418f81c10afa1d2c3b488f510922a847fb831315692a867fb8aca83832bd44cc831f004a379c3a5802d0ed223d442488eb103e2a8458081c106262dfa0e0c77d29060c240e082b896033fdc5f44aa19fee2c02395c7970ad64f0a012c72b15ea26645508de7005a0c7c3a5876911d62cdc8ba8dad11a614fc19088511f42009433a8f2a863f1cac18f8aa0966f40d48ba472b9332379c395874b20ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf041684075863e162403a8043004a312c18f874518ce06f43068c3c863f0094021872b21920c7c61e472b808600946258749004a010c62f85150ece23ac456872b187a3a74b5982d518cd1cae0128043063f317c293927318cd064636086cb18d9010e395802500860c7c0c88e711ded1cae012872b0ed60f0ca98476b84a60642395c1911ce2010a18fc1910086009493f831f103254c4291c57f0ae22b520c8c025008606443958ef70252010c119802503221caca1785228e5715ac3be873d0a6a206409884d5077a18348279357115e3752306ced51c99148e2bd8ebe8323148c02180252a620644614837706ea2b645e194b518d22d642cac6c1061a5ab20c8c7450ed24d6c47588ad07820642291c043004a14d42c3813109aa0ef476a8c471daa39341e1981509a106469d48c388087009402185230ad63c947858191148e04ac2ca4523aa62010c0129273063f094c1e14043804a010c7928f0b219204ac875874903224a64046850f077a598481e41918aee5a8a021d5310086009418f8191078735dc567431f863e0ddc56b8ad90a4e2b4218fcc271852149c61041918086009409881910a46129c97883bd063e0ddcc0a8ad904964d6c9ff8743202227a40a887e4863f0ef4614874526b50646012819106ee2b4c56b8d5d15b10646b62922e808709240128d55302a09441258191294e26b40188da5008606dcb068c3a80871db447588ad10ea22340214191b02a06b48048190836f587c61c4043835a0094021419198661db447588ad10ea2234021d3a91872010c628402583220f0c18f80250e961cf43b488ed036e3f9c40c9024836f04a4119927f285e1df42bd9196832300940c881b715de54c20dbc1b7078700941e18ef90c191c2e12786188c1b0f0c01281910e551656c0c8f26863f0644012860d0e162bbc18f8b2b043e15f42b98ce11032349a18fc191004a1c2c3068595063d1cae577821e8b2b2bbc3a5876911ea2124475881f115a16542b5872b0ed61e943e7d7ed0602492a3d2cab30afa2df23b5c1310a6a0b5426a472b959215f42b98be710322ffa385c60d036f06440db460d8e960c7c3b488f51092064401283c30c1a2cac6088d39043a45fc5d345958e961652306caef0e961da447588ad309e15acb46860d20ea36b42ba8b228c1b42fc254907087870644124431f804a32a401281910e960f0c18f8c7f0af606dc57785958ed223b489b431f804a06443a5853510323b545508163063d0f0e3a58ca10aee092418fcaef22e90a9e0438083273107060d483728323094c0e0802503221d2c3b488eb054e0c7c1bb8fe72a610c7e4568b2b1af62bfa153c2a706ee15fc10f42a78e961da447588ad04a62cac4a4831e8383094c0128ca90786070476a82a718fd07061e18025195227e43a58c8b0382134609892b487870094654874b1942452463f83c31916148c09888db25e10f0e012874b1942452463f89f90a2a1d9c47588ad063f0944125862912460ba61de98a48323094c17483c3004a1d2c0c8876911d622b40948eb304660c7ca5a925f012a4e2c4749045033a092c01a8da51af646aa18fd0c9063d0f0e3a5876905d200940948eb31c9a0f0c2bd8eb311d622b40d08d7b21210f0e476873d07860684852984c8787068466742e984a60ba486480250e961da447588ad09a234e466c83c107851346174802509a2529cba191a489a343243a5876911d622b418fcce121922874128824b253e26b48d78ce685d3094c3a581910ed223ac43a831f004a134468082e91a7113463a5876911d241148a496891a110c7e129874b0ed223cc45288eb111a22b4012831f143a33646618ce10aee1454094900f199e40b451b843f0c510c7e9d9858b025606440128a6f077a165418f850f218e1cdc25684d08b2b4ecc6ba993e863f1d2c3b488eb115a0c7c1e1c6291a710c7e1c1874b0ed223cc45288e9208a5a24c1e900f19f1064612980250322432463f8ca9054f0f04153958a8323094c0128c8b032232843a58ca91c9a070663f81bd8a2608620c8c025032232d44fb89f3035a1d2c28a876711e223cc3d488a5125e1214a84879f03de1bec2ca82d32235064643c874b004a06448648c7f1942145c10c8253195106460128c8b10f2009465089f713e606b42bb874b0a2a1d9c47988a511d241142cb916323aa429c2ea8387070a62bc243911881fb145cacd402d8afa1c2a012c0250e9600b407e8ed5032206dc0e083c3037a087c59b876906ee0dd446988eb158222b44469103084e5bcc18f93e9031e5b8c79541bd804a00b40c880fd036e07043a581bd22e90dee33a8ff2837b06f41e18025005a064407e81b706f61d743078f6f20de1cea0dec1910786009401680fd036e070476a874b22ea3a8421381bc87870094016819101fa06dc0e08529249e16ac25795c32b0e0f0c10f83750f4a5aba1e1c025095e00b42d58529249e570cac380fd036e06440e0874b22ea0dee4698f2b0c7e3af455241bd97ae234c76283c127d506de119812924be01346de4191805a009476a80fd0a521d2c39e8797032206dc0de876911d623a44769103208a0f0c1bd8ebb233d13ce3ae965f0c1e0ebc02a824f138d0f0e3a5876911d622b4476873d063e0dee10f857b1c210c7e81a94db1ce506f6012802d01fa06440de8ed51e36) (q (ReplayFast.packedGroup 6 0x11f601282510e8a41642ff829b0e0e63a423e52eba5d6030c2c3916f11d622b431483bd0a62358c7db92eda98243aa061c74522de23ac456862907822f5ca98844501854bae975920f004a1d1482c85ff25cd4bae01286af32be0094b06919f15fa3caca9844d58a621352973c29b25c249f4c7480310355030e7e08ead0186267a972c331327248ca971c2510d661d148b7905911d2411414d8d910e0d478e94f91e311554b6e1e09848a5b35944a9852cd88460a24355524d843a171c92652c98b1e58520dec749037913161e084c4a58b023c9f252b38c2e4cba953c57f1e49493e3618e3a933f15ec4cf470784a61c1a3b3c5830ecd48e635892389df31e5c92742d98cf23be213bc27705b14a8e2b795b2a4d70ddc9354199817206626bad8151ae923de06f88f68cbb495c32e5239819248e2885c74f221544ae301912aa4ff4c54261819d25c149f6122931508693c96792917489ab358c26a503b892a01dc81d5257810a02242b2524f89261604c985235ae22535a75ac4a9265d27b611989ed24bd091e4d18eb482b7056c123522f8d7a595a915c58303521d9a74dc6110d621aac74d986c82471ce409198f0a453653475645f9b2a25b5c2b144eb8bf213ac2fe52158b82603423d871a84df09bc61351e78aee4c5a8f0c3d1079226c2226c8f10f5223ac430844ca39f2d0cc9b8aa8a38b15fc22851b58eba271a0ffc22f046e19b20c4c18d031207fc0ae444d889a1e7c21186bd25a50d861b0836ea35f1e1c0f282330f3146ae8018aa4a34b3cac577863f11a546860478beaa33f1abc36a867906a9465e36a978f235a62fc2858668a1332bf47568fc10c7e3f9a097c8cf0d4a04bc8cb4995816626523ecc2990fb105f684c817ca337343469591d31aa1465e3808418a3232754514518f82e6107a8acd93d124d452635a867f234d44de1d79970a24f02ccb6451218c2e647a88fd03f2aee141a88dc37723fd42665398cb914e6426288ccd2b084e3542158c37505625e1cbf65111823a04b401a4a7d94fa4ea2518ca312ce90a8eb3a82a3207d43be1938e8e94630a8c51850eb86e663a451850e98cf21c62863c85d2315067e2c2819f04c129569d9813714de0f3c1e38a54a14f2dac5b4852716c542963a088dea1330c145ed50918d6e02d418d82eb1d1d420e2bf8571163941d6ae38ce4a0e31ce4352506f8782649282bc5873031413eadc8cd8a08f093c7b2503d9a7a2cbc10e8cac924324842b9857d16e940de0188f649c47388c5d18b8d0a222e027b2c9d51ec940d61e698a498671ef46195033860a3d4a6aec417083a11a46ae502b8782337280ccc8306ee2c0a80bc29b2465403e677857d16714026b0c8834a00b5e6484c4ff78afe2cd27f9c48d08313fbe213950c9c27384c01a4feb97d6023c5814fb987825c4a7d0c6010cd53dc624291109ecf1a9c354861d08693d5608280349c27289470945cf8986173a4ffc035086627fa5c4cbef010e130c5c480349e536244c4c90d093331d945eb89990a2642a2793c57b2c853c963938dbc9e3311ec6da4abd957a15f42b98bde997f152481584a1197d3c3e2429536957b2af42b78ac09df31b54774c6172df138de641837517d537ae6f58e3717b53b7eb3a882d0547031415198e89da307549184ec195fa1b0c7e0466b8782561433545d983423dc42ec4ebf86ea5cca1a9d6a906a64b5a75dd2931f253ace65b83771671375e6eb96549d4306942b146938c3e1a4a741d7cb2a8d1a4e2618693010e2fba738c3b5211a5b4a729ca250ac539360d08585096a10cc2b34e438192568a547ccef0d9633aa31ec6010c7a2a3c3134e3daabe558a71cc7370e6a0eea6aec0ef09351a7e39393948d271b8c261869f0d2602ec6ae4999933238de1ba837715993876b548ef09c2710cc1dd491b8d8233c21f0c3b107c236d2016c02d123538463c187769c131604ae54bd7a06a2f5a6f5c37906ea2bca6f3c923210537963008dbc9baf0e0c7854dd59a86165c6894dbd8e7e56c26d5c1ab25ad2a3654686689b4b0bcc0044d7d83f23b7a6bbc0cb091a0fa420f468baaa65a1c3454d5d8c3a2fbc84686ea9aab0f046784d27876a142268ad229196934067418fab06723cea676c73f1b7532f61bc80c0996b185c6334ca18d5e1c7a633d5591b4a00d2623c61726790bd617a80ca987715fc65e4c33a9822fba616c7411b75309e00486a697df1a9c354808909852cde1db864496470af41b94b01888e3cea57ac4431e712b76a60836c95af3ebc74383391e7d2b4ec0a8a2895a30aecb7d4007807600e40034acf81ae089a564c7390e6e3c3a55fcd0d0b3e34aa530c4e11f8d29360478bf68e170f3412b98590f0a0cbc3854a43860a36ea51bce091f72111c7e84a1d9a2a29d467649f98ec214a40ab8bee93e714946f549eda6fe456472949e78aee15c42bf8b12933f15fc55e4949929231ea26ac58709aa267c3cb84932a064bac99690ee9293144c643493d929621ba497c57f0ae22b02490caab0ade2a9a48dcae30ae631da46dcde5199615cc57d47a5997e15f4584476ba74225042b98a4c8ecf12a491a83ab0acd1cae5568573171d0c7e1e08c7880eb10fc2238e1280870ddca984025804a010c616807515ba0ddc3e340758086009418f80751ce2319a03ac043004a01d48648c3d0c1b) (ReplayFast.packedGroup 6 0x1ca280c469236250642ae836e89f304041d78a188973142428284af212908ae65097c683a732ac596821d1a7506661ba96448297605441b412f853600aa03ac055079a530201bc02b04821e5c01b93232d824524518403789261e14097867f0cf2530402a80490a7e106401580751cc6124c3cb809f010e00dc81d871b0cda052ccfd40378f7a398c1208087006d04be3c291a706aa42cc29f812e82bb36742a38d84825f124c09799b501da383c20f84f529cd04be91a99b481ef19e43cd875f232d01d61208a30806f280c8898daa80570664a608051009a45549b78249033253040268051327200ac1b7802306c64b5a015c19900564dbc124993930fe530402680510092015401b8021003a021c1b5812f0ad6162c0e9987f010e066c716818f32721a0c33c815d06c6021c144852d0832061446783e72126140427c80cb2d7e1cec06680f70bfe0bdc03a952f266a189c6de88ab116a5a3c71b9045111620442509279050e0a042a5808100da620cbd787af06ea3c4c606983d179101d603a8cad182a2eac6358383056101d63a2876922ea23ac47890e32ea621d4446880f24f201d40db8e2519be409c5cd4075a956110c03a8e1682bb1a0c0cd818f0cf212e4a89815d0ec6061439d850f0bfe08ac95d8e610e8a1db4475888d270a438cba995bf0a9508ae115959f2ab908aeacf8e50825f066c716818f009201540108eb704565acc34185b90d5e05fca8988cf025e17fc74b92bb1c52398480d8ffd087e405295dd55d195a30545d5917318d53a5eb77952f2aba3946b1986271b7a22acb97968e845708ac0bf92ba92bb5d0c64e402b83325304024805500420904015879709260b842108e510d5e149474b841a8057544c12486af30fe0664a608051009a455402480550042021c4ae9379005607740cd91971c5a108420d87150a5a67ea9bcc17f0456123c210495d83321b5ec5c94c083331ad4bab867f0482021c12491b107921b5cc7d8497091e61fc8f08e2d12de066236bc67f049246c4120808723c2092433f86b5010e09048d8897907920dac9bc86d727021e0c38f922d12ba0d640ee53818cfe46c41308978a6f31c543c18260a6df16243cb93c3298208cc75b536d90ba53029b4c5152b59359e26186a491df359c4778d60a4d31ea498e4e6d8ae239b2225c73f115a207c462862908960ae28fbc12b31f93bbe27b84ff210d0b1ec7d82c70bc51cae47588e9111a411439543498eb21de2069c0d3250909be9c1826f069139d63e8884f09c2118ccb594869cdf00f4036992301ae3bba22fc45f1cea13647374acb818a2b2a5f4cbe9061a0c145e54be997d20c046404395a4d20e52565c0b3064d0b16162832095772b2c1868aba97eb2fd45a18b6506122e2a5facbf523ee3232158c30105614d962c083530bea2024c1051b9819246e29b1c263158d4d86a068434a6b30db41728f92a6ab1cfc3a08b7897eb0c345fa4fc388ce11947e1535388de1baa88acd9d1e0a3cfc7f08fc301ae4452509cf3708c63cfa3b5c9410afa1dac5094f01810e537454c415b86620144127815b131d1dd6339877498273c041808c129e032d241848ba891f73c0447d4401a2321002709c3e11c254d3e1808dbaa697483c49a8b2f1a1a32b4b198d2b06ee167c6c590611aa14d16996833082470f3409186368c270b94ab5415b8e72184c0ad52eb8b264baa0adc76102b600d276cced91d1d133623c847b2b210f2e2c385351d4a248c1e584cca687444cbfd85c2a683184461348c18b1e230299ec6c320314cee34086fea0334e1cba74fa1847e0d22335cfa12676180c3359018a6774ac48458dbd0c02532a7d0ccef1f42355a99ccb71176a2e041ba9106a09f08fc8274d8b8c3a362a99bcb7106ee2ada99acb71169e0dd46f28bb09b17362c80b4fa38dc637147d149edb03627b2894c73f22514cce090824b14514cb63ad87932c061ddc0b28f8ca33b1b0453e4f8d9f1a46726d3cda70b314c963c986830ee94c4e36591e3264e29f287dca7519110b6e94f86c33122434445588ad05b6411446b956f0de61bd42ce90faa623503421d530dad961e3a09ac58b026a1324c7853098aee350a262d58309894c0639f857b20dd48fe361939ea2b715dc2bd8be08fcb055c3f28a1f04e2456a545c72715151f66259923e8f9315ec3e443cf8d665acc83e93cf079e1ce43ec8922a5e31acc6e99262a09f5f049c0871a9f1b43cc1af4f1988f21062758c57b18f1270e7948eb09317262c4e149ed8a625acc09590c9079e27b2743cf190d49391e7c6904e8cbb1614bd2865c8237067408d81de87c30f941f045bb924616ea6bece871afa391a743c1f103ea3a1a95dc3e7083148be0d08585257621bc00c52118e8a4d328e7c6cb14f9437e14d8f929baf1af4c32472bb20248bc9f647078e5615e4b3740c38c46030a088c29b30ca1b847c940c388fa030c383960d004a1cf48b788eb11e223d43d488491bae3c9479592f1188e234c86f926502221454854830d239d04468b788f3114a1d1408895090b2e42a286fd0df12024842978d78f0cf25304b2791969baf15dc2bf9655261a375cbf68ac28187009497180c2843341643b488e9208a3642061c7072bc23c94b06802501862f5c795874504320b644cc52eb8b2e2c126c8c6b3252e0a6c6c84707a5d6))) (q (ReplayFast.packedGroup 6 0x350c2428cb3025e2cd410e8ff701820ddc50291ff1c624334287837d18de163c6ea8593252e4ff4697858325f51246060849104231cfc1084491818205540978ff719662cd41bb88e5208a12446ab829b0d661a2c5d38611016a600c747468b818232cc0978b3506ee35346c88dbc892303040978ff719662cd41bb88e504a632cc06081551ab24114b8d8c6f0d821a1c45b8d4d0d16239c21382891a5e0db44f9837d2d961e32060c12f1fee306c659812f166a0ddc5d88301092235643818ceb0ec6210440f80c08ec732cc5d88313150231ba381ccb317620c040978b3506ee1d042a44491983612446a68cb3025e2cd43b18d570c22299c67587410f8915269a8932720a512466598bb1060204bc6768b34825f12446a1812f1ab212143818da51966306c18483750a92353439f93168e0715246a68a910e060ef4a6589738b1604dc5374703825e35642488d430a9235346598bb1061a499446a904511ae22b42428db70e0618922a4c49124e604bc6ac8253183632cc1ba86b10922350c3cc92490f0e33ac2b5874111be12143d49030825f15240978da50922350c1b6837306fa063c0d08d2f2eea344c864897319d53c6633f8e9b2361369624893088a93124412485490f061a7c6a18a5519d636941b9836d031e06841be8d2f12e75e2c4b94da5892209242a4878304a6355c248869f14aa35346a190dd3016063c0d08d2f0b26532cb49469f833a2c8cc0745498922092435b8d57023233ac2488d430aea32cca158d2f0b26128421385491126244ca8b897289231a7c1298491183525cea898c6e89232ec4659897305120db41b9837d03425fb4697883f0ae241140cc84910e8243146754973976232cc15885890d3e019c6ac8a9106fa4b441b78d2f033a25cc3a08ceb026e415c493497399660dd45d8830d20a91a7e5d88cb31a9a1cfc34f828912a6306c1ba8301056241549688d2e92a70a246a68bb11966055414d8d591aae371418694f911cd1a7e6a6873f176232cc548836d06e60df40c781a1033a34bc2b897751a2643144b98ceb0942066460d825102aa5c4c6ab87e30d66130c6d244919a26167c98641558d6e1e5c0aa837d1e32657c6758741252e0dbc6ab818f0af6239444596f332b634ba0aac7970d6e055450b8cea82ab0554108c2531a990556a5a8b350afa12ec39f8cb3296a2cd41bb81550d7a532c34f8a8882ab1e5c35b995f19d61d0478c815509221c6c17b878732b615ac69784a1196623f44499695252e355cab9904c82ab1adc78c995f19d61d043cb8cb315223ff417b89530f0e656c2b58d2f094223f4449822f2d2a4a5c6ab904d20c2063c2c7859f042205546894ffd8d6e1f6a78cccb306ee5d5c59a4ef185260b225d3c6b905364d024ffc1a913fd048e33f812294c31cfc5214973877a3474a65476398361a1c65983750ec6353439f87c5166a09248838ceb026e610cc0d84d5213a127469783bd031e5c4a3e2d34f17611d8e5d88c1b19660c0434386b52eba1d8c420881f166a0dd406047638d6a5d7459a8bb1183632cc1898c6f06c60cc48bf824f043a3b7c75c8d428e0736446ab46d9a1be4a5c17987e28cd700acbc745d797522e6c5c2866b16d6244c4528ba9170a2e6c2eb86d9155d175e48988a50b2e15e410e84850bad1b665d48b9b170a165c4b995090a222de483e83cf0ec519ae7ff916313722e9a266c74f0d825a921d4cfe114c23a2a0ffcfaf1f4e13647d640fb9ffa17d40ff870305ce42e420f842107521e5c3e280fa83ff13347fe87970be616042c487850f8a17d438f91490cf23bc41b1981525ae07fc0d5866b0f81133636c87970be616042c4856b0f0a1f142fa9015099919ae8f28f18899b0cc4404810f0f2e1c7c3418679229260541b9909f304264e43e08037099a4444b19866b269540567fe87970f8a1c0ca6b841f084248dc1d480fb80aa03ea7fed28b0be91b662fa86d90f2e17cc35e8ef122fa0474c4d980106dd1b6601286d9010e07fa36cc0250db23e4a42dc7af23810e561ca885a8a3713648dd8855110e146a133d83b04cd3d563fb87df0ff21f5407f91690326135c2a285b887bb489c1ee8fbf0c763cd2789c4411c193a863be98b6830f043c109813b030d3a5e3ca90409ca346c402a86b1049e34526d3c12b219d242e1b497311b4e5cec4854e2586d24f1a707c4a30b3e232a6e7c165066136ae1b490be8eeb1d5c3ba4d8586c63f8a66fc6cb23c528c63ab88cf8cee52da45ac75f0c1e19cc1b28775049e095cb768781145218dc8409730906f0d9430b875f0662392497880511ea9204618686c121e25c6a3cdc61d1b711d8e5d38ba917365ad45c84435982632ac5b5830517a506966008301172d053e35a814f2b02069421d84352362032405b84751d3650b438c4501800e01b20d2c36f0aae0694a2886b52b020224ae589268773373c19c8dec84fb4444c1c41a5829e1ad43cb871508ea501ca238eb92831053e35a83b923620eac0448e8d011211a435a83b90c2246c4a0c814f100e1cea0a7c4970d6a0ee430891b108d25064280873704fa093c1f894a30e6e10142349419011227840d285630f066594716814f0a0a60e43b1832f226906960d281071c5a1414cb287930ec509f687a823f04fa27849de978f0f063a848db43b9ab92632c1dc450981ae) (q (ReplayFast.packedGroup 6 0x28c79d80911b1a03b479182cd1e4205e40518f3b037f111ca5c83ab1e6902460f7818d0d7a028c79d8459019a02dc6b4803910b61ee444c84410892111c79c8f3507565064a5c85451e4240bc2d4874f272a0aac0df8090831b3d0c0c68f2301da36340788eeb00be028c79d869b0d92241c42d886a8d373634775807b01463cec00684998f5647020c6c07b00be028c79d82d30de2038447b886b1dd61ebc075818c85db029c79b805f1e7e028c79d80e701ca3c8c77582ed1e72020424c8f4305a61bc447b44999e72028c79d8f3f087e3cd479c808101ca3bac0f780e71e46038c6c6805f01463cec34d8f21059a40a424c88f68d37013c15e94c10c663d0224cc6390dde66fa176c0e51dd607bc0738f2300be028c79d8459019a0bb43d587b50f5e213c43892850932038479083a129723d0a176c0e51dd607bc0738f2300be028c79d8459019a0bb424580e10dde3d047a187051e424a1434d914109311c16a5c8b3724dd1a6e0728eeb01c667946c6449981463cec0738f2301c23d0c22c80cd09161bbc0718d8d11c618e4cdf42ed81ca3bac0718d8d01463cec066886b2282119c0738f2301c636340518f3b016e0b4c1668f431e421a8421b83a111c618e43e040a785da126479c83b1014e37b4073869a814f3cfc17684991e720ec40538d8d01da1a6e34d8f22814f126479c87051e4603c4053470587621a6e16982cd1e8652e479040a789323ce405380a31e7611640668eeb23821eac3d887b5112e1fec438848b088e142c79a85450b52135c36498bb07e63d0c32b8f3d0abe547c0d88ec88d2f11046f645dfaf7646f224cc0a31e7610fc11042ed81463cec79f845905da37b407180e701ca3c8c17c8d8d1dd6028c79d80cd08cf016443588690f5e0034001806c85f3028c79d80cd091603843778f431e821934cdf42ed81463cec22382219e6a06ee1fa8f4082f3110479c416f888e37b208ac43f1e7103be350990f0c8a506a051c0cd01d203bc6f68d8d007201b43d5884f022a3d0c0748ded01e63bac051816f015207bc0f681e903d63cfc7998ec91cba2414c378f3908863cd40bc83f11e6d05be3d887fb0f5a1edc3d587dd01de36340798eeb01d237b407a8f23019a05bc71581bb044245841c98f211e660dac8fe8ec882df028c79e87ad0f6e1eac42781151e8603bc6c680e91bda00e40798eeb01ea3c8c06680b302de0be479b8467080e3cd48dd8f3f093202448b082a505d912660d681b11d92040ca5044678f5a1edc3d78d8d00b210747a285bd0d423c849429161142606c42ae8ec885db0bb479042f981460ec43d58813022a3d0c07780e91bda03d479183fb1e8a52e43438f21059a0aa4147416f81d237b479c82f91e6e0fc40b742f981463cf43d5884f0f5e04547a180ef1b1a01640748ded00f603cc77580f51e4602cc22e987331a244c406984d709b218e47998f211e7e506c90e86970e0a126490a416f88863cd2051c0f31dd604547a18467019a11fc07a8f2301d237b40778d8d0a1e028c71583f902dd028e3d887fb0f5a1edc3d580591ad206ec93382230442458415282ad0aee0be479082ed221e028c79c446783de07b40f58f3f1e66397427891d882df3cdc3d887fb0f561f4408a8f4301de363402c80f31dd603a46f680f51e4603340b7845d14263ce42ef846709ae13c472e916928a23b22233c5df23b210a47998ec9072649020b7c7ab109e1ebc03d913101a63ccc790816f09ae476479f8e7502ca39720b7c3d730e60e84a5c8f38822b04540b78f3c831b47046c6411581ea3c8c16980ef1b1a01640748ded007201ec0798eeb019a44fc3d581151e7e119c0f788a6822b033407a80ef01d237b40798eeb031a3cd46c68039227e1eb43db87af00b23c8c05a870f1d9206c40f4844322c2024408a94171e723c841528e2b08ca4a4c0288f370d461a6c91294c08e1f1eb43db87ab031a3cd407a8f2305a603bc6c6805901d237b403d80f31dd603343879131114e3ccc0f58e5d08863ce4c3781ad22c20dac790470f88ca118479b88dd1e71063607a8f2305a603bc6c6805901d237b401c807b01e63bac06683f11e6e1194202913f0f56213c89888a71e6607bc0f481eb1e7e3b2472e817981de03cc0c68107015e05e426b84ff09ee0f5c1d08a1882f3041c07780f3016602bca71835713d20ebc121908702f2156c38747738e7e2392113c8690fea03642e88227061a54820edd2bf03b612fa3a9c79327951a2e34587731fea5bbcaf087c505620a2495047038ea60e0c36194328d171c0cb77868b3026456caf092cb00491a2e345915a8e07544caf0468badde1a2c38147c5a5a257823b9c5771d611c0e38182531e8d1d8e126825523211c0e75787030eb615ac9c695e106ca270c3ad973100a24cca381cd752bc11a2e8ad856b329512462a190e484231d5c3b9415583da229a097c37723fe592493540c18e06030424881551ab232cc0978b35042233ac2be874106ee2ec44a9830d2d2a0db2248cd4d196604bc59a8d43043a0844675857d0e820ddc8ff88351c620df443b8c6f19e6196c6894211818232cc0978b3506ee3fdc2488d43043a1a2c35b82110e0635343bf91ff0fe60df41b79297031e44cc6ab91cb051238fc9cd84410f124332381c2530181084610880c08d1703046ac82110922) (ReplayFast.packedGroup 6 0x21b423387af0ff647040398acf1bda0bec04b8f22807703bc79e8f3b00763cfc0788eeb02de39740b08d8d02ee05320b7c0df02de3b2407f817722f505be07581d502dd03c679d803b1e7e11640778f3d0b92057c72e84db01e207e476488090a8a16a40b988991b1a1ebcc9140f180763cfc0778f3d1e76057c72e92dd0ca21ec4c9180e182e6363201dc0f11dd605cc07780f11dd6057c72e8f3b1b1a648c3d587d100763b248b484d701c103c61de80ef01e239741068161083211dc27e85c081e33cec07880ea831b001491840f183d63cec0778f3d035a484c2238ded03aa3d5476440ef81de03c20bbc1ad01d503be07781651cba05dc7758f3b02f6363422b80df000a35a479a803d32460e8c92e87ab0f5a1ebc3e884471bda06347688ec8831b28ac26f84e303d6016406f807d01fe480400b832b0c162384399883131d60cfa0bcc0df0b9a39d43fa891681d7001422380e7a46237b2071c2cb05fe0c9c79140e1887e3ce423982312f961702069c1611b19013e897804f0ca23bac8b488091d9102be0af8eea803347043d887fb015e136426e8f3f1cba057c77585d122e23b242208018815f44bc0488651110e3ce428c85d10b923bac79f86471d92057c8b48e5c814f0ff46c640a3a3a237b2048d92b238101be0b98eea809f1374515403b9012157408a40198c8e3ce200ac5d1238644fa002c0a31e76033400a80a71e7a038c6c680d31bda039c0728f231dd6174400c804f000a00ec89f8f330f620e4c0f698d4809f116c22b84551e863cdc79c84f509f6502201dc01901a637b40488f35009e029c79e80e31b1a039477580a31e7617440738f23002a00148d486ef0de23d0c7a0921d26e61912002c01909ae024479a80d31bda039477580e31b1a00540518f3b015e001401d8e2b00de3cdc5158e5d09fe13dc27c406f8032135c0488f3501a637b40728eeb01ce038c6c68015019a13f41fa8e5d2f7a07ac722401981223cd40538f3d01c636340698ded01ca3bac0518f3b0ba2039c7918059002a033405980af01d63cdc22b80191e860b4c37880e1051646a44348e5d000600ec89888a729c638ac79981e902020d5c76483af1432156c037401981463cec0758f3708ae034c6f680911e6a013c0538f3d01c636340728eeb01ce3c8c00a80b702f244fc28480032f760634799971123f600642c087970bf9063602c81ed2262089a0bcc0a31e7603ac79b845701a637b40488f35009e029c79e80e31b1a039477585d101ce3c8c00a80cd0f621ed43fd88712a423d043778019087a3cca00cc0b7015e5c4490498f30c8a156c00c40eb844202460538f3d01c636340698ded01ca3bac0518f3b0ba2039c7918015077a024473787b10f6a1fec43880e1087e3d0c79c83b105f202a456783931e6658e4a6692430c9a1082069c0af016e005405a80eb1dd625a479180e31b1a01ec02c858f01463cec0668d69088211242238f391e6a0eacb6b86470d0e3b240698f4308b60b4c37891c10f56212c45386d303e61d348a882ad037223e2069c01501463cec2208f39088e3cd4b6b8687015e02dc05a80eb1dd625a479180e31b1a06fc79082cd0552034c14740eb81c6363401c80a71e7a00540518f3b0ba244fc3d887fb22e23b240c68f35088207d2071c0a31e76038c6f680eb088e3cd2075c0eb07ee3cda075c0e31bda01ec0758eeb01da3c8c0538f3d002a028c79d80cd02f23cd42208f390756637432385451d9206c40f48225035e064c71580ff0329089622b805f0ba21f9c3eb87dd10e202b43fa91d705fe0892146c4dd032b058472e417981c606346f640a782f237b40538f35031b028c58040a7881a02bc05b8015016a029c79b8179031a3bac4b48f231b1a37b40518f3b088e3cd40ca87af0816177a0cac01502f237b40518f3b08823ce42238f350756191c76496d70ab202bc05b80b5014e3cdc0c68eeb12d23c8c22b805f26e213bc278873b1cba1a740f894171e8506366f68d8d01463cec42d818d0fc21fe42238f35032a08ee8b884411d9207d6c6f8f38832b028c79d85c5224e15142208f390aba3b240d881e90329063626b84f1145639720bcc015014e024479a80ef88163d02048c0e51dd6039c79180e31b1a028c79d8f3708ae017c06680b7016a00f47a0925d00da18e43d587b50f5e21c404886ef0de23d0c90e86e71e6607b4ce5843f1e421a8479c409181463cec42791c909ae039477580e71e46115c02f80cd087e122c79c85c508523b2403e81e900d64a147a180ef1e4100560518f3b1e7e02442e48f3d002a03c679b80a787fe3d0200ac0b3016a02dc0518f3b1e7e1734775894f1bda03ac6c6803901e23c8c2e48f3d014e3ce42428447002a3cd47a183ab28320b4c21b81791056102cbdd41799e76111c79a8f23054a0aa40478f2100aa0904a60865d0c665ef438c8ab4814f028c79d85cd1dd602cc05a80b7129e1a5a048c0a31e763cfc0538f3705da37b40488eeb02f2063400ac0f11e4603ac6c680a31e76116405b8447037e3cd479083ab283210dc343801501a7216c40b401585520b341d5805f051a08ec00a89e1096e1c1406981f503f23b240838e5c8e0b45043d783d70bbe1384928869b82be3972048c07b00be028c79d8459019a07bc048914710b636342238f350557103c7a04091831a)))) (q (q (ReplayFast.packedGroup 6 0x2443d587b109ae136426e87fb1e7e397423685e5041a3bac74191711d9202140658e1b05960554799406d8032102479d4039802a006479d84091b1a0eac044800d234637b40dd8f3700a63cf48e087ab0f621f443fd8887007212ec1e989270202040c72e8ec909ba45a201cc0151e7a003400085c531a6146472e84d90202057c79f951900dd00660dd8f37002a3cf4006800508ae006443588690f5e48c46f691c11b1a05840b98e5d1dd613740f58012803306ec00c8039002a11fc029806d07a618cc20f406f9d9245c4775406d83763cdc00a8f3d08ae11fc00085c502c205cc72e8eeb0bfa137414581eb01be475c3cb82cb00261fd4a3182ff012d00e60068005007100660068005003200e61d58f3924e21a5a00cc4bb1e6e0aac6c680151e7a00e400c8dec809f1a5c01cc005001a48c200ac53f00010046075800d800217140d6800d1bda07640ea8eeb1d9207a40088f35002a3cec06f82230ff21ebcc918d8d007205ec79e4039800200346f680111e6a005479d81d91dd6075476481e90b8a06b406f82230ff21ebcc918d8d228200e40278f37051a4722027c50b022900e60088f35002a3cec0068ded03b23bac0ea8ec903d200042e281ad01be088c3fc87af324636343fb87df0a8a63840ca401580223cd40068ded03b23bac0ea8ec903d200040d685c50072363401e80d704461fe43d7806c802300346f681d91dd6075476481e9035a000400883f1002a10246c640158b8a035c11187fb2f9a192c15e82c71e463c8450991cc802300346f681d91dd6075476481e900fa06b400085c51e76037c11187f90ffa1ebc43880111e6e017c22b911d002a3634284848b05fa48b479140159e76004479b8457001a37b40ec8eeb000217140d680df02f6028c79e401180220fdc6c64011801a37b40ec8eeb03aa3b240f480010b8a06b479d80df04461fe43d780690a1248b41fa97bc801b00040d685c5001a3cd40088d8d009e3bac0378f3b019e470400a87b11e7e1fec4c3406f80de3b240278eeb002236340068f350002029c2028f3c814f021406781ad0b8a00148e087ad0f621edc3fd82232a3e07b479f8f3308da283c4988f2122c23c8a037c04f011600042c49596809f00440d681cf1d921a6c02784991b19013e3ee9216802301bc0278f3b0002003479a801102f63cf40d685c507ee3cdc22b80a3832a01ce0f5891709ba004c3fa404f801a102479a401181a208cc775400d801a033c068806f1b190036000800d1e7a004472e817b035a17146c684471e7617b4775891710b61fe2008c04f001b003472e801101a6010676480010b8a47043d887fb22e202ba008c00d1cba0ef40d680010b8a001410281cf1dd6004479b844708863cec79c89ef02c236340a691c11e7e1eac3d885e30aba213c3fd843904460a7c34a80a92cb60f7426b92228023111c2218f3b00823ce2006c50f001a137426d8f371e7e000409d84471e760ff42f2818a801b00040d6801110aa00342238f371e76110c79c850b0a8a010476481f1064901060d688dd039e3cfc775814d014d00460d680010b8a19443fd9169122e3b240e78eea801b0e8c02085c530ee46ec1ed83d730e63cec79f86390152119479c85e51e863bac91082a500223c8c15488cd1e410006094800524620004006803b9b1a00e62098f40801b37b403d8001007211a40068f35000a01648e080cf0f561ebc4278f4108220fec79e8f3723763cfc24d87090e221c343808f231e860b4c2329147244e079c26b9214807300e401d804f82ca3cf201dcf41001a3cd479c803b088637b201dcf3900020fec79b845d001a3cd4002803902c2363401e80590102020c0c681ad03b207547758ec901ae44fc0a681e90f563cfc453846d041a0b2c06540399e7200040028e5d1e8210441fd84131e7a3cdc6c684dd007202440734039801a3cd401e84431bda07640ea8eeb1d92131c89f400d8002101c7a040019e7603bc79e80010ba23bac0af8e5d1e7603bc79e80010ba23bac0068f3f00763cd401c8f3709ba01cc2078d8d009e44bc32891691d92157479c8091014501ce72e80ef1e7a00e479d80010ba2463c77540399e7600ec79a800101de3cf42e88eeb0072003479f847701c6135c118400180763cd479d807302be3974000803988ae00e2000c00d1e7e01cc0778f3d0002135c26e8f3708ee08c2000c073000a038c79b800103e20382071c00d1e7e080c01d8f351e7600141fb84771b1a605406d80cb05964dac070cec9039e3c42000c0ef1e7a3cec00080130f5603841ec8d8c81c305cc039c03b1e6a0aac0394097a9a23c8a009c84f0fa20f5c009814680e73cec775800d1e7e00ec79a8d8d025206346f68015a3821ec43fd823a801b00ec79a80ef1e7a3cec00681ad002a39740b08d8d012e3bac0f7951f22ae01cc3fc84d90f5e3cdc8e083f51bda48b4bde4097802a1a6a039d51f0ff644bc01c40159e7603bc79e803b1e6a01cc00a8d8c80e700340d68f3b00763cd41fb8f3702f201ba006cf3b01de3cf401d8f35001a3bac0af8e5d01c2005600a803983763cda00ac0db03f2000473a94e8801b03bc01d8f35001a084c155818a801b07bc79d80df01de3cf42e4803b1e6a00140b08d8d00b201cc48386ef24e237b403d8039238200543d580e3001901ce0f780df10d6) (q (ReplayFast.packedGroup 6 0xe0c64f41e98652474a054c7710d6202a20ecd1b300d907563b488eb11e2207c3d481cf91a20d44b8a41c98d6a048a0dfc303259a0c520ddc3c9279906e618d8ef083670a941ba8a9b02f906c61bc85b6835f1d04b23419786d241ea0cac6c32d59064e5268b10827338b48744125824a04e4823418d8c22299a0bdc68132b905e6339821082df1dfc98b884908fe0e7c10998c082a71bcc9cf88d90e4636ca076c7411189004e35a8eb90025019e3658dbf312e5632009c01302de5852009c25300264d0c8a4401382a6605400980ed0b6616c403386b50f2e46543158ad102f24d62076c5b102a66054009879700ce1ad43e0871a802716c42d986b50f2e19c4307875d01da250c36e80130e2d03b633885b30d6a1e5c495871f01da3a9a0bcc98f0b8505deaf5871480cf176c033416f8d6a1e5c03385eb0bd2177407d871b02a62b44129924706d9059e3a6943282ab471c6ca41538cfe184435a97570f2e1e1c2c092e70c6e00dc74d414d853a596a0a3c74f0b2e127c2888741279207dcc1188fd237e45440f680df1106116c16f997509cd045604f8d6081eb157c81f40f18c2209141268255328210cc01a40ef89421caa075cf671c864a5a073c263000102a630780a90c6d038e0478d6081c31d6cb8c40d7afe618ecc31885681ab2b7c3618ada81a715f40e4403b80762eca068d9b526b1033e04a82c880df0944125825306621d6c9a2811d0a8637243bb981f1f1a39c43c0816102a60a9c6dc89e907421064c06806f27060aec000835b05d664e49a98e3d012f368413f8f8480df0cc4128815f06da01bc179935280df2fbc71e8fc71fc23c244428fdc80db01bc04b836518f24d1403640a794163682036ccdb00da2f8404b806f06ca094c66a824b0eb62ddc506868b014e0aec16180b906ee2be4b2d8f1f2ad650341d78a3e81730c34c27880b10820a04c4c916a815f53bc00040a987e6426a04bc06d17c2025c15d9358812f025c05380a919b601b45f0825319aa2ddc63c873f186e01b45f0868b0ea20e0cbb78dcd19b21b6457c40a9946201ba053c06f012e028e1b38dc8812f2ddc0378cd7012e1e4c66d8c79061a1b0c0538c3706ce028c7c2830b1f05029e66b97f7070652c2051cb7700de1d6c1b398a93169025e037849100de30dca7797f706d20002048c6bd0fc501be0368be100de336466e82532a6a3352037ccdd18f201cc0368be106ee2be43f18d81252d01b663c8b77060201bc66e873d00da30dc1ba868b2c8d01be0378cdb012e1ad40488b770f2601b461b82a50ea2012435e95f10e2e444cbfd80f50f764d6204bcb77060201b461b83750d16335439f964681232ddc180806d186e19f433b8cd72fee4f6cb20406f8d161bbc027c369009d01b6048806d00de024666e837500e71a2ca98406f86ea1a2c4a2960319aa379466b406d99b61a2c02fc367009f0c241ba82a5064235ac2a4404986ea0c041c19432807300e42aa981502b500e6c0a80390c1e08fc4c7837a807353bc9bb80bb02b500a69979414802b00a400a8049302a411a014d81500520f2400a8926805360548d8852d002a01244ea86370f021e1401483fd124e60a46ae84390b5614140b385f680530054296841707c6249a00ad95d008e155400a862f0c6a00e4037840d07ee012402f840902a201dca7a80291d0e1b8c7a586e3004a011c129937f009d00a60a88031005200bc036406f80920fdc206805f006200a401780c1004a0544a7a8e8700db191c239941922224b7a02fc029005e0bc2027cdc5009e1104710404f9ea2408c31d90068073005420683f7081212cc0188029005e054403b90e129ea624c01c827d0412191c33692d28073054431a84b3005200bc01c832f021a094c10482e112561e5c2598151021a0824376836d0083390c2df4015802a00e6024803880771b0c3608bac807300c4014802f13690056296836302a212cc01d850700820ff41f391b1006200bc0238555009200e435a92f5232a1e5c19780150dda5a8201cc253008e15548d8995d007100ee8d880470aaa657439a803a808346c425980470aaa65740a890e128ba00eea23825300730c84012817d1f4500666128c972eb6326200ac0b9041206cc01a4013816a0b9cc964011909a1f3408b400580b2035c87c8004801b19dc3a94001866200340098f350022000479b83fb1e8100460758f3a800b00f489f400180263cd40068005246237b457a8005001a48c46f680111e760f5400a8f3d0002171401c8e5d09ba006450985e51dd600ecc898ec88077481c8b84039802a3cf40098f35001a05846c691c10f56213c8dd8f3f30de010200cc005001a48c46f680111e76005479e80131e6a137491388590f6a470401d40118026004479a4013802a3cf400680010b8a001400c92710b0237b40dd8f3700723ce42de85530fa63cec79f85f514263d0c06a84d91012057c7648d7d1cba065c07f80131caa21a4362848a80730034002801924e237b40008581002a3cf42e2845d074a00e46c681611cba05cc26e8eeb07ae07ac068807310aa517c0d886510ff63b24cbb9463105a0dfc1038f3280730034002801924e237b400a8f3d0002024426c8f3f009e176c79d4019802a3cf400680010b8a00140dd8f3700be006479d91a31bda01ec01c8f3908ba01b46c691c1019e) (ReplayFast.packedGroup 6 0x45d20acc0c30afe3c94480852702a32a045eb410daca202f676295308177021c04480bb017a4e5a020c4a70082629203bc03302b1010686483c700821acc8a285870b06132c03b8151021a62840b68e81211d05b628f84a7275e06141fb945d1d0d0546abb92e0821b129c28f95fd00ee45142c180410d660f1c83f94f50852142c1f382950dd61a9203bc04100ee02149704077878e01048a2858302b2132c3c186b3094e41b428f803502a205b40c28409081e0fdc03b810d0e2a1414104866c82db0f1c253906d008245142c18159006a05442c390c90a3e3a04a0c829b0d6648647b38ed9136641fa0acc6b30c3e0a64214404180820f1c1e683bd094e41b4864851f15020dc41b7836d13b655dc12082bf05760a4c13c83e1275e3a947cd815902da1e0c3a18759004a030421e94f520ce0f541f383f50456371431e8400887b03042c785bf22be11b438d8dc5080218048a58624835706ac21cd90d00690f86c0a83e10069010621c81310a3e3c748648a81275a130402094f52aee4b5a21cc51f07ee10e4100820b1052062a21cc3f7078e605412584a720da432428f8ea51f36047c01a8151030a0434943951d06d64ed2214c6a724aa1aaa20bcb71156e08745d1441196e22adc88d8ba2881737cc6bc827f1bfd0f8612095b7213d05b6017801d0c42271a029c3db07c21d24289816d0e7a0094a89876911d6014c4a48e3315f5014ea9a83e10a260094a89805318fe2bfc1bb8a2c87c30f84205860d1985102ea9a83e1804a544c0b6873d12922c248b7837707bb6524475416d82da014c12989992a6105b618583db07ba391c012951322de3a444758379115a05b49d482531c510f76029953087b704c48be802480a7014c1ecd51300490a76750903080a7014c72d83db00a60f64287829d0e9240949ad83bd0262197a14ec053053a54d41edc05307b615fc2b88b0487b7014c1ec85130afe15c458a85a515ed0a76586857319f1014e1ec881900a60f641ee8fe71e62004c7e086c1004a45bc14e97a111e22bf426c88bd0c1251d214ec60f0ad61d7cbd0858f24ae0f6c017801d1451014e2878053053a1e941eed5351fcd0a76287805307b2004c14e83dd096e0f847568fe70d82426430793cd265e1ae477b82fb133d0f86587857d19890f761ec80130a1e014c1ee83db87b619d484c43db9f823f9c1ed860f21310a761ec80130a1e014c7f38fc10c6618bc14e83db07bb15fc2a843db942a48a44cf429d896e06a414e4053a7424a642548d6300a60ef41e383cd245600d450c82430e863fec061935b1d6a4ffc68743d987b2279c345850f09490f66345850f313e15dc3458e9d2d6664fc3a283bd26b659c21ebd6e117f10f4e596830d15d50ebe6b59064874b64e456840d785ba035a1d1c30d0602302a1d0d0c3204d0e4eb868b4686ff0da46e44367a76625ca1abd5611a7d0cfe1ba881f2cba613a195c75721d90ca6361974e864b161c810901c86370c3493242d580d253c20c3c1a1030d01be1b2806e844f1d146c8905883674844641406385aa018a0c3c7671ac503a65b7827d16be06cc5db80e91742150c1b48227171637dc1c1814914ea061c8b3415b8a1a056a13ecb6f04fa2e2c0d98bb70a5e06cc5db8b6f04fa2e2c4bd80e1303e19cc485427d83662edc0748ba104fa14446d58b7e84fb03a45d09513156a08741bb827d172e0c6c1cc9557107d0c6e0d98bb70eb60d944bd837d06b60c561b6836f066209049c181a900a2370213ec0e9174208741bb92a9114222a44468849230e59241cc41b381d22e840d98b8b0b2e14548b7946711d623cc1be888d114a2dbcc1f8ab5257e0dbcaf38b9683672dbc0d98b5f2a2606cc5af80e917422ad41bb924c836703a419981b30a1e3a6486b84a7018640d45d441b3870603a45d0876d121223d42c7859310922e5c8f992b9156903a64bd80e904aa2dbc55a827d176e1cf40618ba904a6093c12b8b4d07962dfc0d98dba84fb1e5412a8b5f01d22ad45b7838304fa15045cb85731c4a2e2cbba818f06de0da4c1092d70ef63f242098e1c8617544c95742ff8ae23d8a078d93d01e101263a8804885f71d2c81942f98e924da2178c58b14a90bb61ba92aa85cf03ec88b42e18ade4912169c61b1bbd0b362c591f68587291c34542ad8e7e41ba155c4b11a4d0aa6a898aa0848f495c123429d8b0217e2147c257208d0a3630e83e08517185c349427d81d22ad440c8b7f0afa1d045b7825516be0ddc13e8bb701862ea41298b4d0366591a13ec0e9156a20645bf857d0e822dbc2c083770f2a15041b493070eee425c3188757106a2ea4b0c8bae84ab09548218bb722de23ac43a89f9171603a455a881906c62dfc444833084ab03a48218bb722de2ad45cb857312f60d8c198834f246609045c583ed25ed03a60749164849b1e549e3823a81d3544c5af858916de0e0c119824d02520da492f8bb70e7a0954873858f04fa23ac3b6850f0bea03a475b86d9013509f609481df16de1b640d08b4d172e0dd48964255aafa2eda126d513004a0da45db423ba12e150482198c10bee104c7414227a16e0da49e38ba1070642dc0bd8ba90e7e446c86c8ab4844b61b4111c28911a10886c0a8f912ce9084645f973683ef12148f341f3a96a07ca0fac6d903e74a5c84890de83e30d949a241eb98ba))) (q (q (ReplayFast.packedGroup 6 0x6849658a97082a37646ee94b5153a389c3608de0882b43640b692cb152e117445f89110892280403c8095012610542c785ad0b5e545c06589c90526596a0b6d0d902da295a22ed0d90892020403f928f1506004c96a8a9c82db1174448886521b215c4040807b08a20ef41b3825302da289a232cdd7038d117686c807d010249e4513804108af4bfc52044558b0a068495082510d3e0a5c51284392c76503cb6d445386ea01ec03f975e8893436422495131391112686c8a0114e225fc1c1840b14ae11244d491730b1e165c95c8a408893436450083830816295c1998d74887b0e0c205c07d01024b1c8b6983c88030e0c4db43e180f601fc54982ed13ed0f5634887230efd0f3e3ab953e875f0d640f1433f80fa020496342e385160912168d1d11479095694788c9104e095214ed28f2dba230a12ac07b00fe0de415b4243a4f21d0482f41bd92a215f4040807b25ce17fc3088a8307824fc20b6c3c1150505962c285831259056e040807b00fe4b3c8c9414d84a62a0a080c16d01820d94b98932d02da030486c816d0182053424887830f021d6c12598152e6201441b28e4106be040401a83b5281a27a41ad820b2086362c371815f02c2607c0b2815b05760af41b5841926ea47bc2728fcb1f764454221840a82b7092cb988051302a587451290430eb60d94720835f020200d4a06835b071612443c1981f0ac2395c877414d837a05b4060973100a21d6c1b2815b064209648ef94c1241a053484f824306b656ec1be90d91e56410c229868b09221e0461383af086a5b0c17141bd82da4cec060416daa2645bc47887a911d6207c0de8f2b02b61cf40b6825500262c844624255aa6215fc7728ac716660c0414e41bdaa26094c8b782d111d622b4c0a8db922fa362cc0f8d072752343a0b6d16f02da23d442488eb02b6544cc0f8bf3170e2c2c0ac8d0682db45bc0ad82d102da0cfc1a78a811e4d05b616884d722de23d442488ed11d6056c1ea83cf037a144c12a8375309e05b4a898ee484ab3c545f241bda2de23ac3a2815b037a0dd40a8984f02da02fc12a8ee525a21e9a0dec1bd27762f9435f8ac687af0dd422543cf80a60f3a1eac73d174a303cbf681b106fa4afc59443cf915a0c1c79595311dca4ea460b815916610cfe47a884911d6207c5fe8b9306020dd492597ec863f405c8be42d182b6544c1688b291dc6010a168c15b22de135c47588ad25c6014c9d48629077a0f049dd8ce706ce2cc20adc15b303e32243a78253194e0b44060916f20b223a430190451b2232ba168c15b04963904c0f8c8906ca5cc43ad835b021e36ac74b837d18fa29d464f415b82b6327c168904301810b460ad8c9f17aa45bc47588ad05a2329c9d48caf063e1abcbab8c3b15d90c7e5ea8b6d05a21d94658868506420c141b18f8285a345bc475881f02b6327c5ea8b6d302a093c12b801319620c14ca696eb195e1af430886b130da263c1448c892dd20acc3be8f2b01160d3c2c48c95301e2e220adcbd50b8a056c060916f02a223ac653824f1c820b442cc8c8885a31cf4aaa837d06de063c9418c95257e64dc576415bb02a0d94b98875b021e0b440ad90bf049e322463e8e41315229d2168d73100a2043c3ad836523be48341ad837d0532371c25790fb18f90a66b988051298243648754295895649f213cc29904f20a6401280c302a20a545e889e5079d0a56061858b052a0a6401281510d7e0b4419f8bce852b05ac14c8025018605445e689d9079e0a54642429982d60094061815105324ecc18f83d5079e2ef21eac31f0186009414c86bf27660f3c061858b02a22efc5e0833fa506432c2c8431f8186009414c86bf02d6054419f831f07060f5ca33433f853205ac18f80c302a2310c1c191e928cd0c7e14c82d1804a030c9d983ce853305ac01280c302a21d143b488eb11d2411496d806d0db22f745dd416b804a030c0a8829905a21a2cb06816b05b245bca9888eb11e21ea496d806d0db240e418d8b4082d711f41688299018605440b58be5178a145c1e083832dea2424b828bfc85a3432406142998186432413cc15104f211f45e5427981861d9401281510f921b64cbf42658db200920b5c0c302a2301c9ff83bd078242ac036415182a205ac115ca81018505ae0a887450ed223ac4568629077a5aca0a8c22b02a201cc1ba816b15d23c5c571416b845601cc1ba816b0eda23ac43a827900da09946424279845601cc1ba816b0eda1a2c0a88279052b149c63a42798ba6404caaa422b82a208ac0398375052a09e40a8807306ea0a543b688eb115a188c8538629063e149cba58c80852b544c92d4279845601cc3b688eb115a0dd40a882a5253e567c2ff980504f22ba45eb8a6315cd09e612482d9193e31f45318c94845708ac01280c3054a19ac13c422b8c4608ac0398375214e0c1414a831f05a10a563b284850a4e06ca13cc07306ea583464f852718f908ae34582a51e4a0dd481c8527194505460d6837901863c94b06916f0af21a2c47588f5115a212431385ff02a20564b368eb5193d056619f917e82a31a2c3838eb517390436086815102b20de4953415982a204340ac8aad15d205b61ba830122de112c4754159ac1a030c2bb85271e4a2f5c1ba8f2b0e8a45bc3af90591b8e1cb4c128ae682a30434061815915861d142bb852702a2) (ReplayFast.packedGroup 6 0x5941bb81bd00c2161c5088a4f24f106f61bb857300fa020403d873f011a239447e87f31116219c0e5854d089e05e6109858f08fe17ea0b2c07d010201ec4f5817924f20f040b2889082b701f42b989b92ee903c644a87f3039a043c075d0cf0299000e0a687950022002c03e808100fe03ac463889302b6000c078857324f24bfc0bc83772a1905e64e7804113ad03c6005808100fe277452583770afe38fa001c00b002205343ca80eb118e224c0ad886711921fcc45f80f100062772078c6b9002205343ca80eb118e224c45b807d010215cc93c854f0e4a285c4e7837711c903ae0a68795001601f4040807f01d6056c96a951101e2071c009817914a614cc93c8a2082b701f40408a510ae649e497f854d143635cc51d40f180fa020403f92d5251e54447f68a4b038e49e43ab8677215e2842075c14d010201fc449825301d64b54a888fed1462071a075c00b13ee294453b83770ae60952008c00f02da020403f893b01e2224445f8011128e4b54947894d002624fa008c0f1112222fc449801101d503c6005816d126e01f4040927925fe24b4020893281d705b449286b31252002c489958d05361af4075400f801605b403e8081001e24a449b92c7087a224449288bf0023002c0a6816d04a60d9449f92e5251e251a007c00b029a05b403e8081001e0ddc4ee92c7112222fc00889f7252e405c1be9731081626ba008d28f04a627aa007c5790016053403e808100f6003c4ee8a4f258d003e2bc800b029a05b403e808100fe4a2410e87e90fe2222c42392c7001e094c1b28a4b25ca38fc528400f88020e62005c01102b627f4007800b2522218c42f88af208a03c46c8862713d505a6040807b07824c740b2c8652389056e008814d0016003c3c986b3289e273c0b689290af2020403d80f104d627ac0e383c10c024fc2008c00f0016053400883770af24a243f487f3208a056c046816501e229fa0b2c79328ca09ac0e3874d05361acc97092970aae0df49df86a882b7003c19f8010811b1cfc3bf4011801e002c0b6808100f600444a6919310be411494b837d029a05b48b195391266071c3ac84af33c500460b6800b01e224fc00785770d660534040807b0f2651940b283c108a2218485b8683048624ca007c00b0d660534008800f13c5004600586b3029a05b4078800f14be24ec1bb857f0e7e01f4040807b11be1dfc43287f308a207341de83c1021e0234036400f8f2a656a005c2a5029a05b40b481bd02b6002c4a38a6906ee15fc2c093072a0e410c39f8975052a2702005c16d010201fc96a86c11192231c45f91030fe6219c46b80032ed22472001c00f0016000c03e808100f601fc1bb857f238a4c7471f81cd00220f120adc15b128e0cfe9449277252106f60b4814d02da06f44a38a9306ee15fcca585810b0629a450d92890e824a72121c5112bf506f60de814d048605b4040807f067e652c2b5858112760ddc71f825314bd0cfe040807f129a29b41bb857f0b0238fc98f8a7e84871e4c3ca8a6c837b05340b68577037a1e4c121894c837b05b42bb814d010201fc0de8243126625342cb994b0d6e58dc0b281c70a2219dcafd88752a5a33cc1de965f127d090e040807f06ee4a243f787f3117e0f520dec4af029a1d64040807f037a1a442ff873a837b05b42e2814d11921fcc85b920282d305344fb816913fa1e4cca586b7289e16044e789e3037a42dc4eb41bd82da24a435b814d0f2615fc288868304a657ec4f59103251d05a60b689290afe0534040807b00fe4b54360815b118e278c43387950b0205a4227931f13ae11fc29e89eb0e9e17cc30188c0829b05b44a8857f048628040de8a9d02da25441bb807d00f601fc0a689a905da209441187f1039a4a240878a7127c24294513414d867e1cfc0a6433f940205b44a88377253a28040de8a9d02da25441bb807d00f60734087917d12fe272414ac30d2c8d090e50081bd153a05b44a8837700fa020403f8a570ae60a544d482432a1a2a5a14ac07b00fe0bb422e888b1039090e0b68951140201f403d8a570ae60ddc19f928914e207340878243144e610c39c8294848705b44a88a0100fa15cc1bb808104850cfe0b689510ae606f454e8a0100fa020403d807f0fde1fa4411888b05da49e42a789a9144e128c0208a40837b28040b68951037a29c494487e91116105419f8a56882b05b44a88a01037a29c494487ef117e1fcc2bc8377010201fc20a8a8308920f5454b44498fde208c500816d12a20ddc03d807f01e20adc4d4441582da254450081bd14e24a243f8857906ee095639f88fc837b05b44a88013150606f452b8581082a2a5c12a94b31351105635781bd1d72295a0dec01315061e5c500816d12a20ddc03e807b0a8a15cc20a8891112a208c45f87f3251e07340e58a97021e084c2248a2712fe06f49f289a88893161cc6485350e26610c8d185bd0bee49646ee441582da25442b9807d010249e42a6854f144e163c2518cc9148105b686c808100fa105440e888b02da295c22b90d902da295c20a881d1116020403e9279144e4314224445d80fa020422987250a9d05b620a8823108a4364500816d13520dd422e8a9d0612573495f445da1b2112420a881d116e004c541928f017e2a5a20ad0d902da26a4500807b27ca25fa0b6c44921b201f403d807f02da)) (q (ReplayFast.packedGroup 6 0x462cd86d12f41003e2bc82170b3a1752006c05d00b20a12005c745042e16744514003800627c4006807b00f2047c00788e9208a207c3f58011029a002c4cd9289123d004600886af00061afc091802b21920db41be90e71cc205448f4899a80f701ec08f881f027501ee03c811f10c2207c005808100f601fc1769193133501e608f800f111a207c008800b00fa020403d807f0b0e201403c86bf218a04ec176899725fe264209dc00b00f601fc4d297ef01d101e60088587100a002c03d807f027601e446989a52faa03a203cc00b00f201ec03f82ed133a093c12b83ca827708ac001411f801e092c00892e105361acc446811f006206a409d804102b6000c008807904a2092c491873b0c2e071c3a38f8682b7094c03e8081146a4bfc525413b80221cd4214411f823e0cc4008829b31d2094494b8079110216ec1798170823f004403c81371b16047a091c0790245003e47490450276056c007881f029a2674040807d111a49e440f814d132e002c0b28dad123d0596008807901e1003e040807d111a056c93c8011000601e4129824b04a2292c3a2829b252e4b841be89ff001e29fa0adc81f14220534129898c829b002c03d807f06ea0ada09dc00310c204ec47a88490022002c03c814d02b654c42bf892d1c9a06846f7837305420d620adc01100160dd41bb898d259624b20a6c00311d24114476801100161cf4504984d06ea089c4c640118022056c00688eb10c2053409d8a1a829b00440ad8003004a020403d88ad10c205341de93ff0c4a11440e385ff0ae21d7c7258a50829b22340b293b7029905960ad807d010212742548a510ae2153a0a6c01102b6000c005808100f6054453489a10a4e15dc0a68a1b0eda23ac3f58861251211444a383bd06cd056e14e8010829b000c01285171502286a008c00300160094008807d22de23ac44687eb14ee01e4040814d15261ad40098a69258e4a2452889470cfe068495f91432eba3b841a58762829b05340e380030022002c3a286c31ea60c344ba414d8006004453b916f11d6207c0ad83e104a62682008c0030022453c46140118022000c0058025029a071c3af873d00fa020403f816502b645bc4758691111a17fc396904d1496392c5088dad0af624fc462837503b626720adc003004a1d7c040807b00fe183c3388e9502b64c447b58e15057a4a4a0adc003004a01e40ad4165800600940a681c700f201f4040807f14fe45bc34888eb0e5a22348268a5302b7201cb76414d810201fca88413b810201ec98540f1833e03ae7268926801f1e34a9c86bd323a071a005c00300f601fc00589fd001e26244af830522de23ac40f82b28023000c040807f2a5245ba007c00b13fa000c040807f001a23ac4749103208a4b544fb929706fa4124a9c8464801b45bc001400b801a004c4f58797001624a42c48003264627dc8b7928d251d00360058929001a27dc14e927313d50036001800d13d609e4005951312510036005892900f2094c127825700563d940cf8f188017000c00589e3002627ac3a2916f20b200344748603131241146c889f68017000c00689890016273c28b800304a61f244f5400b835a002a006c0030e7a01fc181400b8006094c54080c313d5000e006800b000626241bc807b00fe04ec0058003001a26241bc807d00f603ac0878131039a15f44e7400d8016000c0a68377001a25541b4800f1306410c4cd9289043a1fc4423943f268a2692007c003001a05341b4800b00fa0e0c0078213043a266c9e3824d132215ac2c09775132d003e0058377029a01f403d80112bad0036005837700f601fc006800f042608744b580f102771fbc41182b681e30534005837700fa01ec07889630afa28e2078c14d0b0e0da4126400f801a002c1bb814d00fa01ec0079289039607144b585730afa043c4b3930f12c5003e3f88847001a003c4ac95d70015004642090cf0fd6043c0e2400d80160c041bb807b00fe0abc41287f12512003c0a6801106d2003441188450625003603d89bb138a004c00680f113790046180814d06d2000c377832102da01ec04f8df8801f002c1bb8003029a05b403c807d00f601fc3ad800f0dde0c241768321104621141cb837d06ca3b4c1ae835b062a55da007c00b06ee05340b6807b00fe003c0748301055e20943f890432405003e0a6875b00160ddc03d807f06ca2514b0181c7001e1804bb18626801f01ec03f897106020abc4108823101a21141409899072d002e0b6800b001e2492005c01102da24a448e8003123e0c04005892d0e820534040807b00fe0d9409d894d0642114c6fc8f7b1eb21a2ca859306827705b448e89290006247c0a6807b128a580c49f80f1838e18043d1401182da24a4005892d0e82000c48f814d0ad6114c4a6800f03e22492007c16d1252000c48f891d06020dd403d807f0626210440f82ae801736ac0a64003801e002c0a6807d0102004400189e3148a15cc078806d02b61fb43f4883311164bfc2a6854f2a0a28bc2c787290e621d642908a810a0e26ec09d834082b7053400780030022278c03e807b06ee002c5228573147103c6522857301e2278a001c253000503c61bb807d010201ec07892788007000c008800b02b6292c00589dd06ee05343ca80610b0e05a4504415b800605343ca801100fa020403d857302b6) (ReplayFast.packedGroup 6 0x9b4c8f8801100631d400b80a50b4e04fc27441db815206cc1f18c7c83670b9c64086c3036631ec0ed8c83267602a201cc0390711076e8b788f10f520b9c64081db17965d3c5b141db87f206ce0d982e7312232020d9c37d05ce3204b068c8321a202a43ad825b2d1502a61738c810366076c64180a90d7a1b043618c7f18fa1844c368153b17e0f3a054c1db190606cc0bd8c7501521e5410c40a983b6320c0d9868105ce30840bd8c750eaa2d8c64089d101520be4b8b853d310e31f439a814106fa0c5c488878b0b1e167c63b8581257e38242f98f1b142a11fc5eb8152862f0b9c64088bd0f525d6cba78c7f252e2f2a17cc0a903b6320c0d9817b18ea086603691d512221ea4173879f190102a60ed8c8305ce320436180a9065631f2054c1db190606cc1738c810d821b0c63f8c7d01521dd20edcb6303660b9c64081db18fa1b0cb7582531795076e0d98253004a0b9c64081b30d624f341de8c210e962d8c3b4844d00da19d439e8bcb14862b8c728830a836730841738c8118f6065c641874b004a030c3b488eb115a0be463e861716c608645e58be90c520bec0ed81b3088a1af482c825b323e1cb42ec8c752ba231da10ccc7b19060094610874b04310be61738c8118421d2c3b488f1117a493c5b141978a860be463e867b032d0be663d82e7190230845b181410f660df45e5929700f631fa173c2d500da0c5c63b859305ce320c1f983ff05f231f4afb97a128ce23ac35e837d111a4b4c2119573258d0c5e1738c83062e2f2c39e82d500da04ec571993713e10ffe18b82e719060b54036868b05f24774b5397a12a6231d42c7859317ae4ae463b4317862e0fe61298c7a85cf0be463e8b6303e20b9a18bc31707fe0fe463f82d504f2320c0fa90d917ad0ffe16a82f918fa18043458dbc87f30be49898c7c862f0c5c0f88c8285cf085c61042d596c6004c1f98c8318f60be463e90b70d0657e429e849318420b9c16a900487e731ec18bc2f92c1a31f217cc2f9002631ec5188c830e8a4d7c8cf8c7e85f328c417c8c7b07c60be463d965f077a320c1298bcb0c1e1ad439e80250cd606fc57142f9990609e433c83f3062e45bc47588ad0ebe05445e5806d13a209449d48c7f235a185c16c8423145231d417c8c7687e745bc47886d5311a31fa0bbc1770e2d0fc666786c119a10fa614d9315048a58149b043e386c600a201cc83b007109ce1c5827328c10f8600983d5a26e4172002cfe9329a4092001c0030009051e001814685b7000c16d43c580064472191c003107901ae001806a85a7000c44d410b800651b2084c00310a504160019198802f000c00b40ad800602b2052c003228d00e600187c28053029433a860f007260bc7e280290c72011c6cf810508de0424b5d8fcd31a221643da810b01064704706410b8cea00e47e286390052041423780a502125aec7e698d110aa194430782d312f2042c99741098c1e511c1e241058c1e19d401c982f008e02947e282d30052107c1ff841a814b041401cc0290c1e1d7c1f286612fa6456433a95c31f9a04247ea803907e60f5201cc6750052570c7e681091faa1d7c30786612fa600e41f18a1480730c8c33a863907ee367c014866100020ccc01c83cd1fb641ec1f583e90c1e02940098e951c464a4cbde8f61245a1c7470691230931029683d80a502fa3e0a052c0a50dd10c8e33a80290cc20fa4307875f288e639c1ad41098cea183c1f898c31f7a63ec2218e0c805300e433a860f0ebe199ca69831704e600a4ae1810907f20fc483d98c3288e0c8cc7d90b127a2537460e40298c1e19d433386b1327a4b4cbff8029144a142a084c6751faa570c1f083f307ee04221f0c6751f9a0f5621f8fbc8213183c33a866720f61084780802912f204247494039807245741f0403987aa183c33a82d3305e3f1413980391fb604141ff944711f50ffe33a84050c6a3f541ff8fcd08ea645a1ffc63931a2215432886752dda042c4bc83e381063c4a085c33301f204240858e89224a3b82082c6750c1e0b4c3af993d236225e40828330807319d4307982f0072011c1398fc505a61d7c199850f00a6107420f993d07920f440148979145203e4084810b113a3a2477086891f990f5633a803907c2183c3af83e907ca19841ea97d31faa0f8c8ac805287c3183c33a875f0cce534c18b804707d20f941ea8fd507c20f8e7ed83f323623ef421b843f1f990f862878053084264f496983d11452142a1eac3f907e23f6c8d88052879723fc12443c58ebe60bc7548664844b15dc24283752726237c35e882304490d7625883e32ad90d0672191fa867f58e40684315874a0db2176c73f0e8230e215bc7830ef50ace2c9859f18890abe3c99612853b069464c4295ab0633ca142cd2332aa326a12acd252e2e346a126d7392e4a2f3a121c251124508ae3419610842f098c057c369015d076e18291832b15072e7bf83ff1ef1071e175808712de37ea0e2c2bf298106f643d8684830f34dc5cd826318b5017e5ba8c7720861a2c3ad806f06ca2f7c992805f19a105c60ce87d882db60541e68eaa82d32cec3608b3882cb0a6c4ff92e082b7063c9d8414da5a250ca09dc1a100560dca091c50f030d047e3a0921e81030dd46f2407f86f2379203ed403274501ee6df88b9117a440c488932880f30f04c2488d70635))))) (q (q (q (ReplayFast.packedGroup 6 0x45bcc0a8745014609ac11382a31b461474a9842a3843e030c8b788f10f5223ac0518b19172a325c698976920062a041f842278d6e19e48d383550db63dca10fc73d0146087c1968b14843f089c051821f0546028c18142a38026279ca98421f849e094c76f8331302a028ca9882a3000a087a151c70b1cb5089e15182270e8a028c12983d30ed223ac478881f0f52102c3e38ac087a72aac39e80a3065b0f748b740579932069402b8c5685470a8c11343038f8e2c6a151c2530e7a0a8c6008b1b01d24d3c64c42a3802609ae4f380a32a61089e972806b06c63142051c32d044e0ddc649822706ee028c64d822706ee0cb406182a325ca09ac64b42a386c6030a113cae706ea2b040518b1d065a2c54061916f11d24114113826b1631028e181875701460a8c4678b1a8547028c573830305460f4c237836502222b544088b1888df0cb40518b1515ce0f4c972937b1631028e18180a3065a0ddc6498303054604446128c970ea211bc64c84098d825b74204446f94620c0e1818b1706ee3252181c3d3065a1df41818ae7162a0204560846f15aa01ec1c18b19316a07d458d446f865a0c0c58a81f106ca1d6c7948b1a86070f4c19683770606324c23781f106ca1d6c7948c9888df309403d8c97252e07d41be814119310f4e5b3837715550cb612982a385460c0e1bc8377179d0a8e560837515cd09ae8b788eb115a4ea41358b1506ee324a135d16f11d2411447591030d0e094c127932905465bb4080421f97fe2ff431f8b4480d70ccc012806b0d5e009c0618aeb0e7a08545e9810d06060a242374215a52e0a6c0f9d639067e3a3a035c3330186009c77a80251956087c76289b902223d246534027804e0e0c19980c3004a1d2c39e8769209223d447686bd109201ac1cb8e7306ee6194594406b80d62abc1e98301158a09ac594406b86ee16da013c3830666009410a802705ee01ac35787970f424122035c0270666030c1c18f49004a1d2c074843514f62cb43b4904928ce098c359837711e223a43689179117a4114417829b03de01ac850833d1ae21f5419640278666030c1c18f490e9607cc596876906ee009a0f9c333042a0e0c06180250e961da447a8849072e07cc739421581860e0c7a486390e9600943b4904928ce23d435e8849042a47cc2cb8593165a2c2458a86af021a2abca778e4904a2098c0008b89065e1bb210ac74b0ed223d442488e9105e23c445e838320921b44a338a5b163e0ddcaeb8397042a01ac3ea8b9b04c6428419e872f065b0cb4a43864088df004c75c975721d511b61e0969288cf62fcc8d4465841e283c96b445d923633ba22bce2920e9114e3618c68889f1b2c22744519a921b046a5444f8d86353a226c29b08890cde3588675279a06ec19b91e106b2099e0ce96391c8625bc133444b8bb20922224d82103b911161b6837306fa063cbc5407d80fa462221ed1f32b6a549a210cfc906dd107e35e8e04883b50fc424808c88371cfc0cc40958126025494b927f1c351056360840888175d3c1a896e88813230c487960111cd10162c48060880318ec00043ff882610248d843f98cfe2d841c1801313021ad40608253169e0dd40b6868b17021d049be8bb50c2246c414783bd037e2adc0cf83f380563c621d0c30107420c4a1e7c1bf15d90c5e54a91812bed0be6009822b060201240b38ae118c60df410e836f22fe063c42087eb21f90516975814485cf495c729425b8cd211eccb142478dca443210cd5cb048d06ce0d48e688233046468382530365046608081b30432344435b873f191231241c182e71a1e00940608793062e2434446825b19fe0be488d8b0b314633dc08c82ff19810c5e17380250182322462495170b1e0be418b8a6516150c5e10c8d1103661adc6248c892a2e0be475c8cf705ce343c39f83770ae6237c4588ecf29b6330217ccc8918920e0c0d982191a221adc39f8cff04f2139488d80c131462c2a173c1b3043207d4688425b83663224a5a8ecf161636b46604219970e06cc6448219020231241c1916b06ee2c2c36c88111a1d08665c38c890366210c422884911da1ea48b7976901821b0468786b3043202341bb8b0b02021b6210cc56b260e36ac34541b399122fcc1ba82191a0e096c6888309036609b6225884084b7096c5f98c8903e22e1c624831310822fcc644830104320f5c683425b818209b45f9421999122fcc1ba821900263444184825b0642410c6248c8906d236ac1858d6b19822c2c2be964684b7096c060421997e60864060826d8e8a0d140d9cb8719120c4c0d9425b8e8a2e1c644859503aa343a10ccbf304322c2c6448375170e0c04a898c4904b61ad4a1a98a309c9096e5f98b871a220c841b48c89060235ac67f837503ed08665c38c8919fe08748bf88411b5633043a0993683b72a0413c41b38202312209fc56b0d164c1c95840db802e094c06bcc7b01ae02a40378c8322de23ac4568017036631f43af89d12752189c63f85ff04a2092c51492e681af544c054406f802e06cc63e80a916c65c5c0374017802e2f2c0d98c7d01520b9c6408321111e02961b2867b1f05005e0ed8c7b05ce32045e581b318fa02a419989cb190645bc47588f111d222b440787a910fa2d8c447974f0c521bec3a286c90d8e1af482c9185050e17fc39686050c0e096c06d803d01ae) (q (ReplayFast.packedGroup 6 0xcdcc36400d80ae013c090802d22de23ac478881f0f52003412981cf177d003602b830d009e45bc47a884911e2203c00688e9208a1d1400c81ad07065634a8b839d0d8e1b240f7934d0b9a037a02bc121005a013c64c825318020dd402b4121805a013c00c8121193203a462b874b0ed223d442483130db23002090c02d024203840374121805a04840a2804f00321d140488f52828b013c13c8745003205149ae83bd07820b3406b4145809e1d143b488eb028a0f5c5df4145809e09e43a28f530d921da447a884911d241149a6845b0b8a00640d683832a2e642c1ce81ef1326037e06f83c4824300b40278c9318a2562c47a884901c25d4c97440e18db20062051c3bd09a9013e051804f1a562e64601873f19365a3c18094792d0a03841b6837d04da5fb2070c01901c2334c09b80a3009e530402a871281c3013c6958b990146300c39f857b19365a3ca3c40b9a8ae612477388aa81470064a8980a2814b27ec0908170814731643a8824b009e34ac0518cd3078200641288a5919361b64b418d3326ae22ac82288b72a2e14ec9948d3501821adcbab955d2e7a26b2051c0190b161a7c178404f84a6013c69a8c0314b200640518d3304921b040528c9b2d1e0c240b3943301821c843a7935119f609d4b3940a586fa013c69a80a31a661b046018c9b2d1e0c241b6828902da334cb3987410d1e53fc2209392814718443588019009e34d452c805f0542028c0dd93cd07be0f448f0897919a659cc8da837d06d633ec13085891a461214288910a8147013c69a80c11806006474e8b9919a659cc3a0968f2679017e30886b1243661b421481bb32660db2027c0190d6a0fccbae402daa2600660d28dab009e069402f80a5005a02e439f97170032028c34580e1028a2d9c5c7838322350516051801900be02940d2802d2e2e013c05c868b01c21cfc0a28bcf146201bc6dd41458d160e0c20d8bdf17f208740a4841d17da42dc60040e196aa2efc6128c4f0602613c10e9696817302e4628402d814a006402780a301c200b45c88bfb1926236c6288ccb060206ba016c0e100be00640a28c95005a01fc5e7414581c2029402f8019028a2efc629905100fd05160a280e100be00640b1857d157a193c66641638706051407080190146106c5ef82ad17f9051639f80e1014a017c0d280a316ce24845aa8b9304d60e0c3c9868326fa446c8328b95171e0bdc2498ca081c336ac0d240a580320694027829880bf00640d2804f15562c545738ac10602017c56a81f106422c6c3d980a5162d017e555801915820c040278b150e7e069405191730c9e591c2c78b172e2e0514281868a8033069402780a300322e4458a805f18a202e410b8d24817318e433d8255192647cc8808dcb107e33d42c790450a5657d47a7405f972207c46498d29061a017c31c977904aa143c7b8405f83e234a45c88c93061a34946d586c300be49a437a4019834a028c070821f0032279c0b183650eb636ac0b7873f050a02e48048c9482c700644f3821f01c21cfc0518163309e210446b8285053a065a142c73f171e2e4c242923e832f038410f801902c6279c0518773113e30949278c9482c7279c0518d211636315c046884923e6326200cc21f01c2069429e879521ca065c2c380610546006464c8d2d18ae019c69840198546069429e879521ca028c142816300310a8e0d2853d0f2a43940518fe904d50a160d2853d0f2a4394051830d0032148cb049024832f069429e879521ca087c070873f009e028c142816f04d6613c42088d7032e0a76186916b2ed2591c1be86c1252e31520cbc197260232520b7cd2d2602334200cc73f0ee6227c0b78019192905be186816e84d71cfc0748b6716aa45345c9421f834a1a0c10f8369212d087e0d2994b1b561632070c1a50eae5c5c07092950d6e163498c40e1834a5c5c4f381a52e2e19ec39f80a3011a231442488d7043e09ac55580e9171e3c3c28780e123e62d52135c1a50e7e5c5c05188c511ae087c04688490cf609ac5898d211b9a1bfcbb8426b834a087c18d81a50cf62c6c8f986ff18ad087eb8b89df192232646c4879f192e054e35e991d0c2e20dc0a941a5843e069464d424d8782422a0d2c21f1732013c695873f163a06949a78c02834b087c0278d2b0e7e2c7405181a51a4659e410e911b1c620df4b41865b150233ec0a38cd2834b087c0278d2b0e7e028c841808d106a212445781a51a6a52cc2c38cd32602536c060919f1a65069639f88c511ae2e648b5976906fa1b0494b8d3280df093414e404f84a6087c135804f18062c745cc8d3502da0c146168cd2809f09dc1358285009e4cec0d2404f84ee0a14051804f179e2d9c0378741267a0dfc64a404f84ee0a14126817b04ee09ac051804f12722aac5608af70e82591c99e8ad5116a2c5a027c27702f60a8c3a096472676013a151cb7500be32ecae08c35220262d4036971719990a162bd857f15ed06961908c01163603a462b8c99034a023c1c181150331013e0278bbe84d7087c1158b99002659e458e8c03014605b4669874119360c04142421f843e188c061826b06c64b92135c21f22de23d442488eb115a09ac9d48bff16322e540ac8c9684d7087c061916f11d241144759103014609ac08093291632325c15186b7060644a468f4303b2be36b4667426b843e) (ReplayFast.packedGroup 6 0x2394486888b116e087c08e92b7202e00d46a8932901825cf455f919a843f0ddc5428215029a094410c8ce5200624344208935001a15cc5d5917d18d60e0c718951722d6084c2c796151aa50866098824b203d08565d5814d182a085449a8a811daa31ac55f9172842b0534006857306ee087a0a6c219042a2cbc1bb88191756339449a857d1b5a210410f8c15241e354c186916b2c8e0df40a6421fa8f22eaa10ccd3d043e343410c838318d6085481e8de9289a2a04672421f84320e0c2e38c6a8433085481e8d3d165e0ddc1cc883f208a458c686911b218224d210aca85042a085e2c281a125424afc6ba84bf052611542d6894b2f4e386a10ac58503424db49504153aa2631ac8648ce5042a04f469e815321b650d4486888d02a631ac5d594a70602003460a82e1089a446210ac13d1a7a0dd460a90c919ca544c0948c6b1aea0034bc58445031e4374224413d87065af203bc2171aa65e4403b8781027a43242028ce51aa2446410a413d80ee1e04bc8800d0ae2085c6a98cad031e07bc2c48c150d764d44184837506fa231442088d70706520c63582130ec20db434c93fd0e763394275813d08fe5a6a10bd791001a07bc2c494b30f2e201460a8d51223215c465681f706ea063cb118c09112612842a68d7319c907de03b81f71aa61adc10b92d7016608b49f942178b1201dc0fb8d53100a3544bc8800d195a1adc60a837503de39b4060875d15020f820fbccad2f2200342b881ef06e60dbc1be9351057e305203bd791001a01dc96081f680ef5d5c6a98cad2f2200342b881ef031e067410b90c519ca128403b854b24f2108c10c8c1506ea4d44184837d0f124e4c1b68441051253fa10cc19d05360b8c12286a9019e185cc584077995a00342b88a85112623f41ba8c1504a21b6403b85ce842f5d5c6a997911aa2446410a90c919c90856360818f001a5bccba2889111261c9c45f89132c024b520fbd7571aa616246568571034a34340f79351182a151454292e11aa24464b1f80c10d3e0944b9e843883df431449a41a58ae2151465684d70e9e167cbba878f031e243448a888d1092466c9708bab2fda30520a9c5c50b1e165c05592b91a1905366358d5317560c340a68b2f06da4a5c1448d510d825cb4060875f29ee440c80198f519ca17fc725414daf224b2c6868d510e9e1b040a6411f921a22348cd41119502338a071cfbb1f6a151c76e40dfa6c62ae2057c119170a4c045b9401981de02bc51880af01de07c46118b650032054c6454019815e038c00c40af803203bc646811f190e02bc0888c8b0d664a5c10a837d31220d9406f4111823e321c6468111190a1214c4e411196ca03bc82197170221054e03d8118823f094c00c4111823201ec61140ed80321ae497e80ee803303bc00c90d92151037e6e48118815f4364077401981de006464680df0032323407780af14620462057cb6504c618e419980af01dd038e0d280ee81bf07c4611401981be321c0718c8516ca03bc3ca873f2e2e14f408c90e50f661b0c9808c23179a38ec06d88bb003216dc57240e3890a15dc06f8c870dde1cfc07789d911be1ea4b78923f03ee4e7c645811902a62fd206fc0ef1b5603bc1158c8d01c6322c36089d301b61d042bd931d117e1ea407681190ce6094c06f8bf52e3e3212076c8c5121a1b04b678e6d2bda48fc9b3956f05ae10943cf848903f60b4a071c0ed11ae03bc115811115ca094c04f811f179a0c845fa80e2823f03bc1158c8d16ca094c5218bcc822303bc1158c8d16ca1ac497e8da7190a036c242811f104e094c5e68bf52dd20d4437b40ed81de1ac40888ae525fa369c06d868b01d9044607790031b56036a077cc8f01de2d940f78bcd0222321c12b824f13b2322c012994d1d1a40dc64640efa2de23b40f78bcd0222321c39e86b10c2206c457295131d3a036c1858c8501de058a088c11113e107be8b788eb04a6044464341a583e207d2088c8ad253e044408c41518ae20032088c1512e2e1d5c45686292752322c64281111b4e065e1e080da8223185c39f8ae5326e2f3494b92e1048a044439d838d01e9054645693a91916189c647916f11d241140cb81511b222f320cbd16f11da22b431483bd032e030c1e082cd01b5065e4568629077a4ea464586170e7e27643af873b032e12a43898a6b001a04dc854984c832f4b6c06d41718ada412cb4f85d482df09042144167869e00320b1c5d900190526035916f11ea21243a28ad918520ddc5ac802522f245fc4dc8bc280930e0c02497e90561051630886b12ffe1e0c8d88013043206a4b5492d71d461702090c6b10f96119a070c6c31e19037e3ab988680df1a04358863680af0a6c359804f86da3e4c72182f31ecd00b6c59958c803304dc29b82f1095a52ea006c01921b2015c00c800d009e00b4012806f054a0fcc6498c5107061abcbab8d1b2aaa33d406f8d252f1e1b5493186170eba61fc150850b2c61037e00c800d009e00b4012806f054a0fcc02b8c5119260c5c5c8406f80de013c01680e1004901be02b804f005a0094006801907e62fea02bc00d009e00b401286af00325d5c13c400d809e00340168024801b013c016800d16aa1d2c5b380570242094c0ea8b44801b013c02b8121327a00b400c800d184a562c478880f04a601bc5e7824f05020bec13186bd192a))) (q (ReplayFast.packedGroup 6 0x89c8278e6b06c20df41c6904931361af4a6787da8087018c0958b08801f0f640078063163e59448009530801f04442bc916f0e8a0094007800d2a9e0d3c1be8a8706ee196c00c400f82b2010c0888025066615e48b788f3114a23ac013804706fa0db456880a900a604ac00785972d4e4bbcc1f86cf0d9a086c05640a986da0a4c1b781a7302a04e47324047822200948b788eb2aaa04ac054804682b30444012916f11d2411447586bd20925a9cc80837d001a04acc028e650cb25182095c7650e7a38cc0774111804a0f648b788e9208a23ac881806326522ca496c874500c60444a33812b15022bea095c06311460e44575411180c625042c785970b262c24006973d1c3e09441f592f902d5010e8b788e9208a1d140138043004a0ccc08898ad2d725d2429d85950b3a0c3c17e80ada2de23c4407838900b320e4056805d00b20a0a088c3d901e345bc475806301e212ec83b40f180c604440124043a2de23a482288f10f5223ac881874507b2018c0138a5b1a762c7cb5c97492de21b0429d858f03f60c3c17e845906fa1f1c3be836d05124b5482d8423087e003416997ab03b1009e0218253004e03c428b876d11d621d4095800d295642ec21f8e068257009c07885170aea010c2e280eb1e5a5f3a075c249033e64f407540f18086009c2e2981502b2003409580f1049104ae0ac800d008604ac52e8aa682b304ac02180270b2605648b797a111da1af4b268423084e4b4c55941598086009c2e2873d1d3a09245a0813b01d2089406d414d924e06a476692d682573af401385792a61010e031812b155e009c2bb804316d504ae0a6802700c604ac00692c30b1e165c95c8b84825705343b688f3114a23a482288eb111a21d4031896d004e164c7039901255a2424240848703da0b7c05687d720162de42c5812b279e12740b8414d804e018c28b851516f243245c24143924640d2013c063036200940a68b6b17362d64013838310f203a436c806316d61cf45a489ed26a22de40a18158829b06c40db801301d2169429f80250d62093c12981db167e2cf41c18f4902c60dec09093cd0552267c1de814c83b71d1400980e90b4a14fc01286b104a6076c9e6916f03aa23ac478801716da1ea4abf96ab0b1e11fcbda8f2d2355076e01286110d62094c39e83bd02ee3ab479688c5108206fc5528aa310a24ba20dbc1b1004a1844358824f04ae094c031868712ee1cf45b48b4701862d5c1c1935101d219fca23813b077a06fc55641b1a2de23b4a8980630e7a06dc5b58aa504a606c459f41b7a2de23ac1b1951300c606dc55790bf1b5a2de20dbd51304a63cb40db85a51d5a54c20dbc25322de23b4a89873d155a06c45a341258d1604941e68618818715ac7cd868a80c7018c0db80c30e7212ac25481ef0d66092c0fb8428818706dc0ed93cf018507de043824283df00940edca81036f06dc061826500c506de306951322de23ac45686270bfe4a7c9d488ed00c61cf4128824b02021d7c569800d25ce613457f837718fd055ec448157143d06ae2b0800c834b302c1d1839282b315bc0064073a9f60032031c15900e6030c8b788f510921834031862306c62a04c9c80db06da0df4792899f2fda3ab20acc073018645bc47a884911d622b43068a8101b64ea457f8be702b22df2039c0630c4606ac0d28072835727b40ed406380c606ac8b788eb2a264b6c5eb41ad8a4a3fca0d5c0c304f2188c0d2c1290a7e08cc154925f008a0614026825931f63bbc2fa406383b61d143118531034a018c3b48d6311d60ef4c2441a58a620c9400d825880c7188c00f876911d622b403192ec82ef0f24308993d0d62093c4938359033e10a413391e082df162c7db898b0066187c0b7413b82760fca0a6c73d07064d440b18555029a094cbd58b4082c7094c5a5414d8e7a0e0c9a882531685051635892d330da10c414f814502ed050e19980250d160cccc0a81430b5e3fc20a1c1a121fe4a84917829f1295011e0ab83630b3214b4023818a8153058c0a181570ec202a40d2960704e61bf41388e810472053429684b9341e3f6a0d2c363028505ae4fd98050355058ec0f81438152050a0a9c0c300d630a20a1c0c304260522054c21304664324a89814302d6009405481628287544c119816b004a432410981a5036e1d2c0a983450285054e0a98024834b544c119816b004a4324109876d11ea21240a1815386ea1b640a8d0e3180a5d0c225800c82870e641cf837d1372304c015836c815302a43a281431939053628793af07d6374209ecc732d6a31c208fd7751a2d02ae677845d225501d603a8cac80ef0df4ab9995680eb0534006807502a201dc68680ab137236a497040ab829a01dc55f8d0d015606b4597858900ea52cc6a9800d1aa2047c2664077815606b4597807703ed02ae0d68b2f027a34f403a81531a1a458c486888d029a544c05586d9233501d60d68b2f1756053460a8075015645ccb5e4075843e30540d68b2f175605340068151042a24d40f78d0d0e26069403a95fe82a305340a8421f835a04a4597421586ea51e20d6c14d035a085469e80ab1b9631ac1b1821f0dae43aa10fc14d042a02ac69e8dcb18d60d8c0d6903d150a45f46dc82511502043c0198ce5289a34343f29888842b2a1410a81ad029a094410c893519ca00342b983772006) (q (ReplayFast.packedGroup 6 0x3bd402c84d118260cbc5194011800e0044002803f241e0c7a01fc011000e094412980050d5e45bc475888d001e018cb28803f001a0d8c540981f22fa04742c68e610b7232fc7ef9815084642d46b3403f8022092c1288005302a0592008c011021a001c002993d049e280c01bc031051e398a008c0050d5e001c0098e63017e00dc21487390e6a187c906801b1405001e0358253001e1d140038f2b014200445e2803f17a9004600880a100d6003c00387450e7a02b40248dbb15d9012600286110d62012401340ad801e001461581d518d900460358253001e001c79580050c221ac4013873d00264bd40c6868b077a0044a3c83ce8143001c0358253000a1844358800f004e1cf4005801325ea06341de80a1002300445e240a186020f3a008cf2b158e2f5460380fd17c9002e0058c19061a2f52005c301060a32c2003c06b001e0014a77824f04ae094c308993d004e57dc47588f111ea203c42480bd015a098c1418143000e2fa4005918d0626234c8018af0801701ac12980bd000a64f412b824f001e53bc01380ad04c600040a186112bee23ac47a884911e2203c141800717d20364034832f11d220bc82288bd0e8a2aec005853f002264145ec8385070e1b0cabf97590c861cbc231834309c21efa008c3832bae0cf410980a08017036401382632bee23d442488e9208a23c445e800f01be2f44c828bd90022002c1c286c32e521efc32140dfa3e60692003c0d900020cbc12992f5051e19fc9ef80f91bea38bc00385010f5a442408b81130386400a056c0bd004e01ac1298745078602b406f918d060230ba06fcbc7061a2ee205ec0272bee23d442488f10f5201ac12991851ff20f0c05e80df01ee2f1c5dc86c32afe1be40bc943e81ef009c7fc80bd0e7a46346dd8ade81e344440c240df8786009cafb88f51092003c06f918d15be30bcb058c6081bf0f0c5e380df177222cc5e040bd80d6094c0138ff907861d14056c0131e1645d2035c111000a018c05689b900d6054c0a4946720922b642298213043a163cb0a8c5a815b003c031806b18c9016679893e11d95003e007800500b202f40568617024204ac3ae83eb1f1203c407b991f0dbe1b842c48f93302a53044a58eb6825702f40568121024b14fc1544121801e01640568111804e018c39e806b02a62f0c9a78ad8817b02b400780bd021903de8ef89030cc503c61f586171dd25bdc5649830817b02f402c800f21921a2c05680052a62018c87181510bb20dd44ae800c817b003c02c80ad01e2018c7f280f7022202f467e82690ed2371c0b340bd815a003c07b80f10b1604dc863818f000a016405e80631fca009c090955525060df495f800c8243018c6858bf1060a194a088c00f01e203dc00280630d7e421207bc0ad001e0432078c0ad001e016400280630eca115c3b6868b1fca03c49c290e30bb256fc0068e612b5103c60318ec52f9d02f6335810c815b35fc0024059801e018c05680050c2e1d7c8b788eb0e7a544c76280591c963cc4462405980c63b1402c40ad800a185c021c75f07d100967ed840d2f79003e00780050d621d941299859279a0f8c012804302ee1e647b44043800a1ac40dd8253004a185c214829f04ae0f8c0078121327a1ac40dd93cd0cea093c1908177048e027c4da832f0a7e40ec0218ec31aed010e29f86b1279a19d4c9e83ff07ee3874546402584ae0014c9e86b10376093c01a8675196a0f8c0908807004a195c0e086a10352654412d81b2804b001435881bb07c604849e68675001e19a41fb8005327a201c129802706425ef4197814c801f0014358993d0c2e19c4b2f978f0daa46b4bff8241075600d4007814501ed003e36a926c800b00140078025049e095ca9882c30185009600780250d6a02b2012c025001e094c8b788e9208a23ac8818005008615aca98824901e102b60028253049200940078253017a009a021c3d9004a003c127825704a645bc474904511d6440c0028043015a54c4078caef26520f8c79540ad85860492021c76523f100160078013004e1d141ec8043004a02b40029175017b0f8c8d24005925e001428e40ad80860f6400780271cf200943a2801307c602a48d291748153267c76096eb1f81010e129800f801e010c1ec8f1500c601667659530801f003c1ec80631d89010e00783d9004e018c021805922de23ac4749103208a02a45958ac5329a4ca45968b2920ba5cf4cb840a980c60f6400780a922de23a482288eb2206010c02c8525201a0de46089329181e3e243ae800d2546163c7b7911f213902a6021800f07b2009c0549531004e0f64007804300b2018c46d857d16562b14ca68ef9165902a602c806317c63384a98994d11b63be467140598d16018c05e40539d8a2312021c00f07b2018c76280532f9e018c798400f87b245bc475800f0086018c5958ce11b5a32a2021c063001e010c6a780590b0e018c53c85311f6e086202cc06322de23cc4528d390082014c0da8d088087018c007804307b63382021c3d900c6003c59580431a72145c851400f87b2003c078916f11d2411447887a90e8a0f6401396b92e925bc429d8595061e0bf422c81fb00b201ac1c44059a2de23c44078058808f0fb4c0f400f801e010e35b916f11d60f64a598eb90ad600341a78043004a1d84c0a94b30d6e3ae43cb83d90926) (ReplayFast.packedGroup 6 0x1dc08b40478242008c0e4807502460f2a011c023001a05243a0814d008e05440ed8dad1082047c06f81a502860e0c8f9812b241e00946e68144834b047c06f81490e82011c0e581db029a0544011800d06660694907812b22360df432d8147022d0696012811f01be05340a4804702a236b442081cb00460034090814522d60c341be836d1b720d8c25a933115a206ccb85411f82921d0402381cb03b6047c0a64047808e037c011800d02921d040a681a5257e0df40cc8024834b15ec0a44047804600340908216804705240238545034a04ac2508741029a008c0a883812c92446a011d51302561d040a681430706446cbc58151031e09241b7844525ae0af40948022808f053402380df06ea05242b78741023f23143bf8841104e1f3c01240478292011c2b78741023e094ca5a80750396093208fc025028605341c18121028a37340a0815101821624128869f13f6092c633811f031e0dccc108f8e808f05242b787410242544c0e588e5111601dc023811680ef167c03b95a4827b24343c74005800a04f208fc005023d02ae00280aa848b001422e4075800a01d2121c00505f104fe002813e847b00141fc4229800a3faa0b4c00502d1089e0028416844b00142084193800a064a060c0050181087e002851a843700148d041fb800a4cda0fbc005267107be0028a7283db001481541dd800a420a0edc005201d07660028e3683ab00146f541cf800a35520e5c0051d65070e002955c837b0014547417d800a05f20dbc00524a506d600292b0836700146e241b1800a13b20d6c0052c690696002954c833f00142da4195800a5eba0c6c0052cf5061600296588303001454f4179800a331a0b8c0051a3105be0028d0482d700146524167800a32e20b2c005156d058e0028b2682b3001459d4153800a2b320a8c005167105360028cb6829300146774145800a356a0a1c00518e104ae0028d448243001454c4117800a345a089c005186104460028c40821b00145d140fd800a2faa07cc005183d03de0028c0c81d700145ed40df800a307206cc0051355030e0028d46817f00145e440bd800a31ca056c00515e502a60028bf6814300145c6406b800a2d3a034c00516e1018e0028b6080bf00145884059800a2b82029c0051701013e0028b02809300146784045800a288a013c88b208a0ad486d4025800a2ed200bc005183e1b0460e4011af4a0032007c44f08a1001e254800c800b0044002800704a664f4024824f0b12003c1d38978801f001c008800504a664f409d80491d3a1844358800f004e1cf48b788eb11e223b4446880f009e02d405980b71b6a108c012818f03420034285927917d2005c14380690ae261340d6854f06ea1852012c00500221ac400786110eca001c129993d0276013c0248495337e08d405991b1049e16240128fa1004e431c0f092d7065e0d6402281010002025c14681bd014e18ec287827f0395013e0088005000e094cc9e813b0092095c2c486b10136603c4938e4d00be0a7c027848d0be25622027c00500221ac40038253327a04ec024858904ae026cc078927051a1e1c02790c703c217bcb95404f800a001c0088253327a04ec024858904ae026cc0789271c9a017c14f86b1001e18440cd80cb085e3a1cc474049800e00140088253327a04ec0078059001a013c358850f02de45bc02985172546018c6058c0700920652031c00f22de23c43d488eb103e0014308993d004e1d940318ec708d6263c61f83a11945018e0078005004e073c8c68c9e80a7001c0028011327a0164006804f0d62143c0b7805322dd0166008800704a603aa027c007000a00443b688eb10ea013c9d28e9d00a701b4474904511da0164b26404f800e0014008876d11d2411474e804f00a601b402cc4231dae4b4a027c10f0662004412b800f000e0014129813b0eda23ac43a80250d6218447d08027009e52ac21183bd25a648e4cdf93530136110c21f8dfd1be2385c13f81810451014e00380111d3a01b4ba0916e809f043c2a28007000a0044129813b0c221ac4007916f11d6223493c818f007e0774026809b016602dc198836f1b6a4b5c1a59360807f0cc41b19820804b0014008800704a604ec1904011804a00fc1908063007e003c3b2916f11e2203c34280250022001c0028687004e605421a8daf0bb23cbc3de8e63050e013c1b68f931eb6390c17982cb047a0a449a3881709861ebc02691c11c01013e73194c121ba01547008f8b088e3e7c221889d1f2d00fe0128011000e001401cc6af0bb200ac0274025800a004436c80068023544c003c00f004e001c199916f11e21ea401282530202004401f81951e925aacabf830d061e0bf424181fb130a00e201fc011001e001c080918d004d0046008802504a6234c0028025327a095c127803f1bce094c008800f004e02a4a98403f804a093c12b8005327a45bc475873d007e030c462403f80220094129803f22de23c43d4800f004e3cac361918d032a1e7c024c1a517a100fe8fa88d32a610096008803f004e001c0318005021a094435982a70eca1e643c3824b001e1a14024858306c6607c8be811d1406115c1458b891c2609bcc58802480932a042c6403f80c645bc475873d007e014c0078007302a004400286b3252e0a6c1c5879b184d00fe008800f0eca1a140318f310ed6)))) (q (q (ReplayFast.packedGroup 6 0x1d4041837300460a2430193a3118e219c2b883be812300142c481df021e0784052837d00fa52d4c0a825300ea073c070808307160dcc011848d0512239c2fa80911186143c292874f10ee4e940bc40e1a5ae0296002822d000a162459181e08123418c0e7408da5c20dcc14487390e6e0df403e8005296a094c03a8091014a12c41d683b50956038409386bd048a19bc1e0808c824f01d4011860305121a3446188bf115e244409381cf099a536c0bc412785125672070c02300ea03040d9874d2a790296002981506e60a5c15e8589075d02461db81a880fb0014c0a858906de094434f837308720a4c09f81a5001a0544107894b2f4e2582002c0050286085c002812302861e643c3836f00fa0014091814306fa024414b82c103c2078cc10820101c207d40d291f1027e04ac05240e18046108cb1f80c10ebe5034b83843700220296093908c8123050c1b9407d800a050c9704005800a4b84002821704a601d40118571012200140c080c30b26109cb1b80c100fa02f41b98289052e49ec463889304a207240528c6680fb109c2c9825300ea180c39f875100fa1cc49f6836f11260df4489983c8123001412980750122008c36080e1084e0394aa9816f1186432445794db00d9038601186c104a601d42c9837305124b04bb64091a5c2001611c8005018606740c7816b05e2094c03a810d03da01b425098492e26235c01180912ed101f621388cb01c212840b890c900910016a898239033a063c36c856d0046001403e890d111a08aa03ec25300ea180c2c99709307a0df41b6828905e201f40244239831e08e405c80228473094c03a8571004a180c1158891117e4c849d1422b884e4b1cad396f302de43240364217804a0dba067c0cf110107d60a18123034d07a6198825303d201d4144829b233a008a0f4d8e906e6077608198d883b703a45b68b6b12b60b6c5b441d1811e02fa0e5c47303590726061902d02e1070e09081aa8383001c09084ce837f11a403241bd8cfe184408b93fb327a1ad431b83c9051e05141b783732c72390c19f846503420034a5c8e04837308ac35a86110c6e0ef412180ad01b61d040df41b58a8a16fa0d6c54522a506a62a2843a801b158c00641a78aca00320d2c567001906862b4800c832b10c40064185834e00320bac43300190546216800c829b155c00641498b5a00320a3c55d001905160d4800c82870684006413f896a0032095c4b70019048e2c2800c8243160c006411f8b02003208bc4af001903863a78e0e812b1d3407040838106025200ac67f002901be308806e81f715d40a340f38af61312078c4850f3e42b454588d681cb109c2cf81e881bf15c47f740d79b2663d2068c1dd036a20640c240b9804a4a5a058c153043a03aa049c01907062d4a023cad9155e098c594403f847a01a2012c047150202c4023809304a601d40118025007e1adcc0a81f306ce085c1b983bd001a070c0c796928163011c01286b7219207ca049c047150207d202bc4a11f71011e01f868b004a0df4c0a837304a60944125818f00ea011c10b819d001a00d4049805700465dd466f80c12e7a00340e1846d02f1024ea898047804a00fc1be86b703e6011c919917c808f094c49a8075049609441b9981513fe070401180471b820f0405c80c0804b0a6c5688024808f011c036408d868e038a043c3771b79011e06b911b009d009614d825300ea008c1be808d004a0dac023837d0536008c129807501a2024c175808701be02c2049c6b70126125caa581e081bf031c36d813881630df414d8023008e094c03a80d106d6021c14480251c3625947b782bd189a078420f953c808f00fc14d8023052e0dac1758087051200941be86b704a601d40688047092e38b42478e1b247a36bc05880c101be3dbc35e8c4d2a79037ea92866907fa0f9407840b18e9a02c2023c0470e31034633c808d99be0302023c18505121af49cd976d2a7a163c3a680c10cf21c7c3c180470aca158c1db94b8808f00342c9819506ee058a01fc6b7002601d401f87db0d7a011c144829b14fa008a023c6b72eae424475c923322fa3e4a01fc03f071a0c74068403f8d6e3ae4bab90910026011c1c740258402009499f80250d6e00fc00997571d72011e1b1917d074a587201fc201004a544ca8e4025808e009410086b706c60e3cc1081d103710096012804704021adc11c80e502ea0b241b5803e808f011c01282010d6e65648b28a4904723a0407282c9049647b4144836b0046094c198982104a242fc03a810f02ae04fc1188a7d00461af438d81390f0606f417381ad0989011e012820101e62462012c7970d6e51942f885dd0bd203ec38d40238246008c0238041022e0534012814501be054408f812b2202023208fc0471d9e008a06fc023008e048477e4025804a008c0238075029a048418680df02a20d9c1de811f025604de24293d6823f04dc95a40df829a0094186873f00460ddc2bf9647011b2a040a14047823e011c0918074808f011c0a28149029a037c1848375072e21044248023225202340958571303600320a4c0df029a011c0a2830906ea0df495f836d001a0a2409180750e7e4152091c16d0045011e023811f82a2037c011814d02da009403a830119d9011e023800d0242008c0e480750e7e053406f8375049215c4472888b218a) (q (ReplayFast.packedGroup 6 0x11401c80750e7e001400d80110942007c0be808d20a60a241b6837306fa063c83297830b2605aa00fc033001a006c00884a100120114002803900ea1cfc015836d06e60df40c7801f06ea51e4bc185930219007e0b5859329aa462200dc02f02660cc402a804d0042006c00f858b203a05fc70c4033805e008400d801f00120114002824900ea00e43c286af006604cc0268e190116217402a8331031a063c048817f2039024639f819f011a5e0a019c0050f0a022c002800904921abc3c2802f0042006c00f8045007201d439f804d1c3243240be885d0426063c046877f00662124250839f01b502360be837503b205ac0b383c1026d00ce3bf88fd1092209c44988a5073e0ae42a7816b088241e2017c00500120924c0a8033001a00bc12c4033800a0024124878501161abc0be80330c2e011401c80750e7e53048ef836d06e60df40c7975100ea05ac0b397750b26006458380f0806700240228005049200e403a80c10c025304c0a825906e6050c01786af1b7a0dd40b387b300d100be01780330c3e0232022c0450d1501e604481a4808b001412485710586011202bc0b3045a066c9f9400980121e042c48057046604a429492750bee0b1c0f24057800a0492004c057000a01e40ce819b2eae00342c482330011023601a82a117de1aac23a806480133adca60828b17de0db435582f3001244e423a92b3076e019203cc589000a01e2045c14300f34db41b9405780ea0014183850f00ae00343c086bb02861624c0a836f06e659d4175801f23160b440f0822d129625f40a485f280af01e401184270ae201d400280390116015c35d808d077a0f0468e8010811b180c54493eb06ea059a02bc4270ae2180c2c4808d218a0b5425083c100ae03cc0ad93f0811b15c439f978c811701d439f80390032085405040798046109c2b880750c06569c44888bf27460a241a640398072001403c80f9002601d447f850f0552022c0a1818f0072004c03a8589100a008c00290c500ae03f2045c0390b1220140464079aa2600e42c4800500f24b5cc1080b3247501e600280eb2a2602fc1c18daf00f20304035803901b2063c0a1819d0ae25dd405490c52e7a03f4493807500ae00b401186bd224101f6032939680f3001403c9513017d01e6002806b01d600e42c48333046604a41c18eb703ca050404d80f9016a201475d40458286001c09a858b028601f43248ddb231500e60028249008a1e64a8980050071011600280eb01ee011400692490b260044a8980bf07065e2c0c7844506de4b5c035833f00565aa44ca81ef03623e72022c00501d6092435786b10362001407b807501f2092404580bf070605f4035809500f2030407e9069188e0634022408b9502001407b807501f203f403c806a810704ecbae4011800a03f4041975d2eae04ec008868b00ea030404080da8107014c00280fd00920c1404180c10e9a1b0cba788d703b2036c40f943306fa088c1b640838106036c2c4800501fa014c00698150ae2022c0dd83a7124d022e49a821481070044024800501fa0034124806d0c2e164c02983050106076406d8321286a04442428dd30ebe1cec0df85591f39020e00880050492185c006806d0b261a2c07e86a50d7a0764024805301061c843c589110f525d3a041c0492032014a008c0050cd65d72006c143302a048c3c3801101160234324807d001a04ac1b78373006a0bac49e400d824601f4324800d0bce020a046c0052139022e00280c7029207d4211819508e211d41b792d7004659d41be966b2c7e0302008c123000a09240458011032a07d40d2847b20e1022ec3f83728023048c002824900fa1924008808390de046c01a4011824600440fa820323e100460028249024601f4324808310ba26c401a963906e6004409586a327f6658a041c0cb04020dba03ec13f02ea0692022d3b30b16050c00381a50c9204d40ba89a6800b0014a5a8589302a01f40cd819d01160dac02280230d6602341c5808323da41cc75b80438986010c613408d8d66605499f9139019d011603e800501160dac1be81430336063ca5a825300ea1a1c0488e43071e4cfcc7382ef035a02340228041189a109c360853b220a554a022c603054a1b0421383192e8a3e647b68f4d0b46168406d804506225e12046c07d000a022c0cd8091071e0bbc34394b51c86639c1be819d0286063cc0a808d084e58fc060825113f6647a048c25300ea01f40028143031e52d40488041014a015c02440a584a601d4301808b06fa01f40ce8143031e1b0421387912c7e127406082510295024612980750c06022c1be807d033a050c0c78005296a0bc40cf808d0d821e42046d40502e1022e002808b011a12747ca408d86da01f40a1818f04a601d4144829b0046180c046408b80fa050c0c78005296a094c03a929706da008c14486030116023694d93a28117008c25080db00920914473910311ae5da4029407d86de0014045809104a601d497080230c0652d42c7807d302a023424e837305120a5c9d18923118e02ac44982fe811b001404580910b121a7c0464091841e60542c4886f0ffe132411a85e10bca4b5c70d84770831023600294b504a6022c970820f0b1e0df403a92d70046052c1b9828903665db2045c005011a3e540028233014a00142c481e101224b5c045825300fa) (ReplayFast.packedGroup 6 0x4e011801301b6003400b80fd06120044027821b01a20c8408a80328027008c00680110d8203443a0801703aa231446b8044801b001400681d501a2004c49a88df116200b403a8d7b01fa036c9a7804e802700340ea802d0026005407e80db009e08a4036830100420874477809d222654746af4015802600340ea80d1005a1d04462887f121a00bc07580ad02d6023c00a809f00321d3c24f85110b2e458c07d84e7067219fc1998daf1be900be0ea87410d6a00bc010c0d128f10036006802100121e049e1402d8022014c3a0806900d60dd42bd88fd112623144868015014201dc01880fb021a004c01681f700e900c60b280691c620e0c86d82132592089a017c01301ee008400a81530152165c07580b11b9651346f480be805b047c4024025840a07f40c5401d8b3e0462002c00501a2094c03a8017004a0dc400e8023005a00bc018836d06de0a241498185006e058c0b5837727361b2c060828900464e6c35e8ad1027100de03a80230c06001406880370072021c06d8295003100e6012836f028a0db4144807500460dc408b825113ea473c0604037804a0dbc0a2802300ea00dc08b800502ca02b4012802304a20dc400289f5018239940338058806f0014027829500bd00c60988017004a0dc41b68297005a0dbc0a28251006a048400383c709a500be08f94b2805b005c012836d051200b40c7825300ea00740118603000a034401b803106ee4e8c46388932ee65bcc0174037802e00941b68289005a063c00e80df004500c606893a3118e224cbb996f3006e009c06d402f806e009c027402d842e005a00ec0b9002f001400b802d25c2007408180510061007600b801d23da0a6c016965b252e1acc05d8331069646e49cb940d1b71007600b802d003a00bc1984031a5c20a6cb2d95bb0d6602ec26182e3184e03d4959402fa5c20a6cb2d86b30176040c0258042803b005c01692e10536596c35980bb000a00bc00e8031028a026405b807c805f4a5c1a583e9009a130a016c02d2c72001400b829b0d663a3c00b829b26b100b694b8017802e009c017825300ea008c30180050d8200b40fd80370e9e10544578625077a00e4bb496f1090a0394039816a8073235c46a9103208a035a01bc01906ee017a016c6c10c061cfc00280d111be2394462939b117e4114420828901ae0db43a7837d003245ac0504017805e094c0118005006e00fc36081fb002e0ddc0168058802f01d400280230c06005c45780390c4900fe01b802f04a601d401186030e7e001406888df11ca22fc82298f505120014068836d01ae0df43a8805902263734031403980720ddc0cb40398782013a01bc253006e06cc37186851b0900de0179815000a36e41b1933103d204fa017c25300ea1cfc00280d102b2059c1bb88df116200bc0118a81039e4d5a017c253000a034403a873f02ce05641bb88df0f52060405e83832236030c1288219039e03440119357211222bc0fd801706ee05640b49768802f059c0178112802b004400b80c1002a605406881d502fa0c8401b803901f2059c04080750c22263c01380490e82059c0be9647017900e600a8017007e1d0401c403f802a05f40ea80170182009c02980db0e0662d47338110807305f406080d103aa237c3d49304806f030401181b30dc635b40204017802e183caac98152e7a249a00bc01501a2009c03a89350072008c0ea88df006e1ea498d806b002e5da40754039802a009c49a973d0eba185caac873b022e006c14482a1302a03440ea817d007203acb238056807303440ea9052806f03a407c947902cd005600a82d900aa005401c81bd0c220304c0a802703aa263c33f803700ca4b4c35e81b9007d01960a78e4300c9015600a80390c2206f402a981502a603dc2c980eb1b96263c05f4057940602fa01cc0c101a200e202ac0c101a2004c01cc0750c0207546de4015804e005400980390182075402a40158046605400a84f300ea075406896c2802b0754c0a80270182015400a909d051e00dc12781070206280c75d8a4924c1015601180d1126a010646f821111c900e63ae802707a900be3a88414805707f4c6c402782da3bb46d5851f21ae01040ea851f21ae36ac03a80c10c02129c17480d11511006ec7498d906e500363c2800c8023544c0048257000a0034358824900ae4b5c31a862d1d76093c0a180c9044206b4503830a801b002401580212a2600e4002802f06ea059c0348129001a22443d48177279a0ca4060400d807200bc1ba8005004205f4a89811302ce002412b800d00360044250856f00aa16240b58593004e235493240558f0e46bc8c5879931f6063c2a5858f0b3e5ed429480ec805f00bc034800d003600443a0856f00720084017816711ca222c0158009267a030412b8077049e3454077402f8042544c01780bd000a05f4006801b002215bc3a08549007100be010800502fa003400d80110ade06ba015c00d003600442b78741000a00ac46f87a90046008401781670d8201160be86f4805f003400d80110ade0084a89802300561d043bf8039005e00ce3608ebe805f212405e831301d100ae002824900460084a89800d003600442b7800900720dd412b8167022601a4127909d0d8201ec110818f01824d24b9e80ec804300140418008803f05f4832401b82da0026019800d0012))) (q (q (ReplayFast.packedGroup 6 0x404b81611d1500ae1c181da80530014012867b06fa0db4c9c9621051200a401d8b5d14fa2d62014c005302a005c3c1837d06da0904198836f020600943b789e9203a0bb4c9c96210cf61b8c18a810f317e001c000802902c2025c86c80d5032255940978c5e805300141be836d317e00041988051302a0dbc0818241006a005c012876f13d20ed4c9c96210cf61b8c18a8007055600a420c97eb26ea00ac04b827f085500ae6c18d99014e137408c4029800a6054198837d06de040c1b68241002e00943b789e921ba00842098a3e804b00141be801700420cc41b68241217a64e418a9621317e0dbc00383490ef241ec99587430dc6645472f80252f7a3e0c7f18fcd02e611840828f06804b03a45ae84090bad0086002833106da09040039621302a0dbc0818051006a50344d183b10ede357200bc00506fa0db41988241217a0a4c02881c5302a0dbc0818035317e001c9c487770ef60cac3c3932b0e6e1cd42b5800906a6005c0108403081e05cc71c8423029a009456b801501ce0072012c37d06de0cc41b6993921ba001c0878289031e378c012950d2a660e446144025987a317c4398c4a804300141be836f302a0cc4081836d0482014401a90bd05261dec9c4932b0eee1cdc39a81c50f0e00240eb801706a615ac195993921ba5884c5f8007004a63640a68029077a0fd4015802106fa0db4c9c86e3062a62fc0008097001e422c3c49437202100ae1be83b923d611046804029800a0cc41be836d048242f402881c50f0e0dbc08181d7302a00d43bd802531b20534149938926561ddc39b8735002e0df41b690dd147d00865ab8b5d0126175c14a8b50802f0fec2038413077626fc0c54007800a1e5400b800706fa14f484b868106de0db4198810300a207143c393653136104c012401b82e6433a003c005212e001c209833102e60082003c0050036425c34082af002e3a5c3ab94ef0e6a001c014802b000205548dc82c531620e9435381ac805700142a08017278e00bc00282af212e1a0400d800700523a5c3ab93c7317615046d58795047600dc015833100c202bc0af81cb072900ae002879500360abc84b8681000e00a486c93c704761ef4015836e805300149e38541002e00a43de818900a22b72014c005278e1e5408f823b046e08bc04480171d2e1d5ca7781a300c21e1c0a886e3058a0afc17a4007800a006c84b86811d2e43643ab87370a8236ac00b93c70f2a00a4018823b045e08dc01b802d000e06940d5932b02921954065836d05265302016c033005900de00290d91e5a482c3c340338ade15cc553402da6aa00b2018c0050a82005c9e3802f805e00340c5402f800a433c2a080170bd64d92016d5a5015d00a6002801b212e1a0400b8e970eae53bc000831502a9006e00290970d020abc00b8e970eae53bc3a187350a8236ac9e38795067e390c90490cf00a2006c3c3823b038a05ccc1080290be6163c89e86ad000200b404b8e3d001e0f04c24813c805b001400b8e970eae53bc3ca93c71b56150484b874321b20abc7219209219e006c3c3823b04261a0402881c53042063c01485f3227a1cd435680010b1e043c01d802d1f9e10fc7eb402da6aa1e3c48688ad0c52011c5b580d316f100a600280171d2e425c34090cf00a21e5400d8787038a3e4c16590d9278e08ec0b98541001a390c157875724120cfca7785c507f6101c40d85e50002008c016802f0052366a017c03d00e21eac409884f005e3e0470591db1ebd00be01e803103f200bc2318fc31f8d00c674291bb1cfd00be1918dc31bf100b66cb8fbb1cfa380c7ab8fbe80470004bf580231eee365a011c02304fe00a66ce821f1b31008e7bc821f1f01006e0028017219e0474721963921b2425c2a0811f26ca006c20981c68043001429e80170f2a4d942fe401f843e3eba00bd043000900562cf85931705004e86c8004801b0cc40b0815f26561082004cdab000b00340b68004800f021403c40058012001400a80750e7e03440ea800706fa004c251859f2ae65e0a009c013000a075403a873f01a21dfc413800d004e02a40c993e50141001e0028006802b003429c81310381004e002800900ea0754068873f001a14e4472888b004e006409880770381001e00a801703aa034403a873f001a009c46f88e510ca41140038019015a1d3cad29163011e45440b5858f0146004c21191c4800f034403a873f0332075400680270142034403a873f03320034ad280070262610c112401783aa034403a873f001a009c07580a902a644ec3a7911b0426454407b858f173d00560ea80d100ea1cfc00a801f01d5005639f80d111be208c00b8167002a056200bc0d10e7e4d440568a6100d1005696280e88027001c0e14011818a4352006c005001a004406880130092056407c816706ee1d0407481ef2501004e00880d1001a004c06d804f06ee014c00b80fd06420c342a4821b0229004e006801101a21d0400980ad036e005c0ea854902a5004e008800d0026034400b80eb03aa05f43a0877f104e32f2009c741002203440068015002e60540098dcd0e824d44035401386fa0dbc0c7801306da0a84006801702fa004406883770e82591c6d6877f11ae1fcc98281cd0182074450183630052398a00ac10f06ee1d0400880d1001a005c198817d06c615248328383017d) (ReplayFast.packedGroup 6 0x8600280030c72002c00d973100a24cec0f886e30eb60c848ef835f0002058436180968037001400180190012003c003933b000a07c4a899731021e006c66f8a1c8037342c67181d31b1d006600280032ece19ecc0f4015b16a624464e400d81b662d4080400b800a43640028dc9000a002c001824b0012094c9aa833100a2043c00c81f104fa003c2488781054e055c00a911b154e29d4554400b800a000c99d8005003a000c0f88321003209f4004875b001e001cb98810f217a1bfc2a1981f047e002c1af815f1e063bcc006830907350066002800303e209f400380191736003cc488dc917390066002800700062da40f8827d001e094c13b8321168e0e4c3458d6b26a100565b6989116d5003606d80190a222da2005c00b14ea38d400c400b81b608745534003800a0abc002800d0006002c6d585431b921b94c0a8e43071e434c3758207066263a484f810f023a44441ae8119004a00b4009c005327225e4037400d800a0abc002801d0006003408c80130016003c00d8dab0a863eb400a85111eea036c1868ce880370074001800d0026002c13d800100ba001c62e825d04be001c6a0800f193e0c347ba956b31622b2c8dc832720e60c8415d8fab1f6617040668efb054a3d7422d9561102a3eba006c0050026002c00e827b0002003c0018007004e05ec85b868b001a3ecc00d8187193e0d5c20d9297180d006e00290b70a565d9c007801502aa104c00d8db0801b001485b800b1aca003200ac00f2ad641cc6d84013800a00740078d6f0006001c5ad8b9d0ea2004c013817b2ece14ac85b868b16da2e947d680e926a25dbc1cd92971759004e0028007003a000c5ce800f023236ac2a1930316f5000e002800b0c7209ec000800f000e000c26b8e9f2ece42dc3c1801321a600546b28fb32d9a0b741f383f507f613f40da89cd1f4a3eac73d80cd08b64dac76d8147087e3ea200ac639001e031c0f38209041a080c56586eb1db639ec77d8f751f665b3407f80dd059e0fec084845b1f55004e00280030a561d64005835d00261b94c0a838f066241fc103909f00a2271a009c0050c72000c006852b2ece05ec013800b04f6000400780071f5a5b347d783f507f63e947d585c900da0f040c3400d800a3a7c3c090b70a5605ec00586eb0dc60f9c23a957932721aaa001c0050c72002c007800d0026588400186eb1c8611ec23c81fe8007004c006800b0c7209ec000800f000e0084c5d8015068211dc2e082311f663ea490281e71df60b742308fa500063ec42018d94802b001431c800d00260084c5d800b001e005499586e51db63ea47d785470342069c39b8e10802b003400980210c72003c01280151f5a39ec26d8fae802b002c13d800105ba62ec0038e43071e0fbc90281e7040e08041d981a101c600547ef8fcb1e0a100c230800302b9005600a82b2804b3a2c7f084db1fb90086005863904f6000400780072d9a1b941a08028801b001431c800d0a860014005800f000e5884375802526a6390c23d8030801b00140058639001e001c01080132c4200ac3728025001a3ebc7d685c91f620fec7d54021800a00842a1802b800a002c31c827b0002003c003962106820094b6684771f6208c41fd8db08043001431c800f000e0034c5d80132c420094010802b1fb23f7c2e883fb1fa500ae2e585cd1fb60fec7e840218016003c0158fb300423c22015c0052c42002c31c827b0002003c015840307f6016c01780319f5e45dc7d6402f801658e41c7832703ce08047be8e4f0216361a015c00b001e3ec4783802184020e3a009c54300090036002800b0c7209ec000800f000e4af4a1b8683004a5b342a180010306172c1c782011dfe18ec784400b800a003c00380c50192008400990f705d60bcc00082af0a86372486c8a49005600440069547001600bc95e8183286e00a420980250b966602017c00507de0eccc5d8403056e06aa014c001030650dc26d8e5880170014009800721b229242a180c500420bac96b802b2a8e0034008818f066204b408781451b56372415782f305ca032405a8029023200bc3bd87770806104c2078735075200b495295df0016117c51b402d801e001c016402f8232003c00387810f062fbc0188737035662ec01740318232003c00396d3005f0ea4016c35714ea38f2015c005066204b486c87591d3e045c0bd878103e64832014cab116da2d6c21e8b9c8027001400780070026292477d836d0662090414982af0a86372485e8fad25e60084062800f000e00447d785cb004a136c26c8e7b1f4e4cacc6698bb0341009608c8c451a0605045c1401d9b92001200ac01504c60072010c005018a0cc496b90d903b9003e0028dc9000a003c1be875b20d60d6a00bd33b0009003e0028543000a0cc4028837d06da09041b78103302a003c4bc868113aa5b543bd400f800a5884c0a833106fa0dbc081836d0482014401a98bf000e0c54c9c90bd054a005c3c180250cf61dbc37189e9203a00a4015800104c60ce40f5802d1c7a003c15589570a220462007c0052c42009433d837d06da64e419898bf062a1b8c0148007048242f4152836f0206605400b876f13d2014401a87830056000419c802d001e1cfc80e8e3d04c60cec19a83b50042058400684192fd6281c23f85ff0c4e22ac3ce8383097a32c46db8cae805b)) (q (ReplayFast.packedGroup 3 0x5cb9880512a260004003868b001607c400791df002600545928d3b00fe302a000c00500020064004800b000607c40078013003a046487985431f5a14440068ce880270014001875b06be004c6e79778802704040014001800a000c0f8875b0c72005c248878100025cc405d8051023a130c137835b00260bccc9c8c268027001400181f101762fbc6198e490025005e00b80028003001431c800303e21b8c00c800b0eb6006c2a1933b21ca1e04b9880511cee008412582a713d239c4013835f06b600040b08419014e09fc3098024804f001431c800303e21b8c00797e527b9009631c800f1eea3e147bc90f30801) (ReplayFast.packedGroup 2 0x28369000a372400280010032000c0f8875b001e001c24887810a865cc4028811d0012092c1538e7113d2002c87993771f5a3e9c7d28011003d002e00280030eb60024125849100325cc408e878103e20a9c4f480511ce2150c000800b000e0d7c1ad820b02c21064c0686130045002600280030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44340 : (runProg 6 (evenMask 217) (s44340,get4 s44340 0) p44340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h52 h54 h63 h64 h76 h82 h84 h90 h93 h94 h96 h100 h102 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s44340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7818,(R u1 Z3 1)⟩,⟨(R u71 Z739 71),(R Z4463 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1853 100),Z5289,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2509 57),(R Z6990 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z4686,(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z2032 38),(R Z5614 u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u100 Z2706 100),(R Z7251 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1193,Z5018,Z1193,Z1193⟩,⟨Z2235,Z5798,Z2235,Z2235⟩,⟨Z2910,(R Z7448 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u76 Z592 76),(R Z4184 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1559,(R Z5155 u84 84),Z1559,Z1559⟩,⟨(R u126 Z2377 126),Z6753,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3201 126),(R Z7694 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3530,Z7847,(R u65 Z23 65)⟩,⟨(R Z779 u12 12),Z4579,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1870 100),(R Z5433 u96 96),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2556,(R Z7036 u52 52),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z3759,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1067 93),(R Z4904 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2089 57),(R Z5634 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2761,Z7268,Z2761,Z2761⟩⟩,⟨⟨(R u90 Z472 90),Z4056,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5037,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2271,Z5820,Z2271,Z2271⟩,⟨(R u57 Z2933 57),(R Z7568 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4239,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1659,(R Z5175 u84 84),Z1659,Z1659⟩,⟨(R u63 Z2415 63),(R Z6847 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3324,(R Z7728 u52 52),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4615,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u38 Z1928 38),Z5471,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2637 u52 52),(R Z7165 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3803,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,Z4929,Z1112,Z1112⟩,⟨Z2157,Z5756,Z2157,Z2157⟩,⟨(R u63 Z2827 63),Z7289,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,⟨(R Z1364 u28 28),(R Z5063 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2287 76),Z5844,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7595 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z667,Z4355,Z667,Z667⟩,⟨(R u38 Z1729 38),Z5215,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2452 u127 127),Z6894,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3386,(R Z7750 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3672,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z4652,Z924,Z924⟩,⟨(R u7 Z1993 7),Z5491,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2658,Z7229,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z4964,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5775,Z2207,Z2207⟩,⟨Z2864,(R (R Z7360 u28 28) u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z574 76),(R Z4150 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1393 u89 89),(R Z5100 u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2342 u125 125),Z6057,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u121 Z3060 121),(R (R Z7650 u28 28) u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4442 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1792 100),Z5270,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2487,Z6931,Z2487,Z2487⟩,⟨Z3445,(R Z7767 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7826,(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4559,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1857 100),Z5294,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2518 57),(R Z6997 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3732,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨(R u38 Z2046 38),(R Z5620 u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2735,(R (R Z7255 u28 28) u52 52),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z3880,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1197,Z5023,Z1197,Z1197⟩,⟨Z2239,Z5803,Z2239,Z2239⟩,⟨Z2916,(R Z7452 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u76 Z596 76),(R Z4203 u96 96),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1574 u29 29),(R Z5161 u84 84),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2390 126),(R Z6791 u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3231 63),Z7701,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z784 u12 12),Z4590,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1885,(R Z5437 u96 96),Z1885,Z1885⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),Z7096,(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z315 7),Z3764,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z4912 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z5639 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2769 u125 125),(R Z7276 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4071 u96 96),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5042,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u76 Z2275 76),Z5825,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u57 Z2940 57),Z7583,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4247,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1689 65),(R Z5180 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z6869,Z2423,Z2423⟩,⟨Z3335,(R Z7735 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3619,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u65 Z856 65),Z4626,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1939 38),Z5476,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2643,Z7179,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z332 71),Z3809,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1126 u94 94),Z4933,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z5761,Z2171,Z2171⟩,⟨(R u63 Z2834 63),(R Z7322 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R Z517 u12 12),Z4108,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1373,(R Z5067 u84 84),Z1373,Z1373⟩,⟨(R Z2316 u61 61),Z5853,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u57 Z3021 57),Z7609,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z675,Z4363,Z675,Z675⟩,⟨(R u100 Z1741 100),Z5220,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2459,Z6898,Z2459,Z2459⟩,⟨Z3413,(R Z7754 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,⟨Z940,Z4659,Z940,Z940⟩,⟨(R u71 Z2007 71),Z5496,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2662,(R Z7238 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z364 71),Z3858,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z4984 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2215,Z5780,Z2215,Z2215⟩,⟨(R Z2875 u127 127),Z7412,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4162 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5120 u84 84) u96 96),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R Z2347 u125 125),(R Z6409 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7671 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4446 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1797 100),Z5274,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2493,Z6941,Z2493,Z2493⟩,⟨Z3451,(R Z7780 u52 52),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3515,Z7834,(R u1 Z15 1)⟩,⟨Z754,Z4567,Z754,Z754⟩,⟨(R u100 Z1861 100),Z5299,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2538 121),Z7021,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z268,Z3738,Z268,Z268⟩,⟨(R Z1049 u29 29),Z4704,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2064,(R Z5625 u96 96),Z2064,Z2064⟩,⟨(R (R Z2744 u54 54) u61 61),Z7259,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z447,Z3884,Z447,Z447⟩,⟨Z1202,Z5027,Z1202,Z1202⟩,⟨Z2243,Z5808,Z2243,Z2243⟩,⟨Z2923,Z7464,Z2923,Z2923⟩⟩,⟨⟨(R Z620 u29 29),Z4219,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1609,(R Z5166 u84 84),Z1609,Z1609⟩,⟨Z2402,Z6832,Z2402,Z2402⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7715,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z795 76),Z4596,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1911,(R Z5441 u96 96),Z1911,Z1911⟩,⟨(R u82 Z2599 82),(R Z7116 u52 52),(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨(R u71 Z319 71),Z3780,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u18 18) u54 54),(R Z4916 u84 84),(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R u121 Z2123 121),(R Z5644 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z2803 126),Z7280,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4086,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5047,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u100 Z2279 100),Z5832,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u57 Z2947 57),Z7587,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z654,Z4330,Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5185 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,Z6885,Z2432,Z2432⟩,⟨Z3355,(R (R Z7739 u28 28) u52 52),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3644,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4635,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R u38 Z1949 38) u54 54),Z5482,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨Z2647,Z7193,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z4956,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),Z5765,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z2842 63),Z7339,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z523 76),Z4115,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1377,(R Z5092 u84 84),Z1377,Z1377⟩,⟨(R Z2321 u61 61),Z5858,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7625 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z680,(R Z4432 u96 96),Z680,Z680⟩,⟨(R u100 Z1754 100),(R Z5240 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2472,Z6909,Z2472,Z2472⟩,⟨Z3422,(R Z7759 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3696,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z958,Z4667,Z958,Z958⟩,⟨(R u71 Z2016 71),Z5504,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2693,Z7243,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z368 71),Z3862,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z4988 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2222,Z5786,Z2222,Z2222⟩,⟨Z2888,(R Z7421 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z582 76),(R Z4167 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5125 u84 84) u96 96),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6713,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3117,(R Z7680 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z716 7),(R Z4451 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),Z5279,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2500,Z6966,Z2500,Z2500⟩,⟨Z3456,Z7798,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7842 u52 52),(R u65 Z19 65)⟩,⟨Z768,Z4574,Z768,Z768⟩,⟨(R u100 Z1866 100),Z5304,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2547 121),Z7028,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u102 102),Z3753,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1056,Z4716,Z1056,Z1056⟩,⟨Z2076,(R Z5629 u96 96),Z2076,Z2076⟩,⟨Z2752,(R Z7263 u52 52),Z2752,Z2752⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z3923 u96 96),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1207,Z5032,Z1207,Z1207⟩,⟨(R (R Z2264 u12 12) u36 36),Z5814,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2927,Z7474,Z2927,Z2927⟩⟩,⟨⟨Z626,Z4226,Z626,Z626⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5170 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2408,(R Z6841 u28 28),Z2408,Z2408⟩,⟨(R (R Z3315 u96 96) u127 127),Z7722,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u96 96),Z4603,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1921 u102 102),Z5467,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2613,(R Z7143 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z3786,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1102 u18 18) u54 54),Z4922,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨Z2131,(R Z5650 u96 96),Z2131,Z2131⟩,⟨(R u126 Z2816 126),(R Z7285 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4092,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1358,Z5052,Z1358,Z1358⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5839,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z660,Z4342,Z660,Z660⟩,⟨(R u65 Z1704 65),(R Z5209 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2448 u127 127),Z6890,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3375,(R Z7744 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u82 Z913 82) u84 84),Z4644,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u7 Z1986 7),Z5486,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2652,(R Z7200 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),Z3828,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z4960,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z5770,Z2194,Z2194⟩,⟨Z2855,Z7349,Z2855,Z2855⟩⟩,⟨⟨Z532,(R Z4131 u84 84),Z532,Z532⟩,⟨(R Z1388 u89 89),(R Z5096 u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2332,Z5866,Z2332,Z2332⟩,⟨(R u121 Z3047 121),(R Z7633 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z689,(R Z4436 u96 96),Z689,Z689⟩,⟨(R Z1788 u36 36),(R Z5244 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2480 u64 64),Z6920,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3428,(R Z7763 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z194,Z3712,Z194,Z194⟩,⟨(R Z967 u84 84),Z4680,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5610 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u100 Z2698 100),Z7247,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z387,Z3868,Z387,Z387⟩,⟨Z1184,Z5014,Z1184,Z1184⟩,⟨Z2230,Z5792,Z2230,Z2230⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7442 u52 52),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4178 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1520 62),(R Z5151 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),Z6728,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3121 u122 122),(R Z7690 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4456 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1849 100),Z5285,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2504,(R Z6982 u28 28),Z2504,Z2504⟩,⟨Z3471,Z7809,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R Z7821 u52 52),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z4554,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1854 100),Z5290,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2512 57),(R Z6993 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z4687,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z2033 38),(R Z5615 u96 96),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u100 Z2709 100),(R Z7252 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1194,Z5019,Z1194,Z1194⟩,⟨Z2236,Z5799,Z2236,Z2236⟩,⟨Z2911,(R Z7449 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z593 76),Z4195,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 Z1560 63),(R Z5158 u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2380 126),(R Z6754 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3202 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3531,(R Z7848 u52 52),(R u65 Z25 65)⟩,⟨(R Z780 u12 12),Z4581,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1871,(R Z5434 u96 96),Z1871,Z1871⟩,⟨Z2560,Z7042,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3760,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1072,(R Z4906 u84 84),Z1072,Z1072⟩,⟨(R u57 Z2095 57),(R Z5635 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2764,Z7272,Z2764,Z2764⟩⟩,⟨⟨Z473,Z4062,Z473,Z473⟩,⟨(R Z1231 u84 84),Z5038,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2272 76),Z5821,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u57 Z2935 57),(R Z7578 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4242,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1663 1),(R Z5176 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2417 63),Z6853,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3326,(R Z7732 u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4622,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u38 Z1931 38),Z5473,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2638 u52 52),(R Z7168 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3805,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u82 Z1114 82),Z4930,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2159,Z5757,Z2159,Z2159⟩,⟨(R u63 Z2830 63),Z7291,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,⟨(R Z1365 u28 28),(R Z5064 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5845,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3018,(R Z7596 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z669,Z4358,Z669,Z669⟩,⟨(R u38 Z1730 38),Z5216,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2453 u127 127),Z6895,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3388,(R Z7751 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3674,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,Z4654,Z926,Z926⟩,⟨(R u7 Z1995 7),Z5492,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2659,Z7233,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z361 71),Z3837,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z4981 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,Z5776,Z2209,Z2209⟩,⟨(R Z2872 u127 127),Z7376,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4151 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5117 u84 84) u96 96),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2344 u125 125),Z6269,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3069 u127 127),Z7660,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4443 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1793 100),Z5271,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2488,(R Z6936 u28 28),Z2488,Z2488⟩,⟨Z3446,(R (R Z7768 u28 28) u52 52),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3509,(R Z7828 u52 52),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4562,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1858 100),Z5295,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u57 Z2522 57),(R Z6998 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,⟨(R Z1044 u29 29),Z4699,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2055 u36 36),(R Z5621 u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7256 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1198,Z5024,Z1198,Z1198⟩,⟨Z2240,Z5804,Z2240,Z2240⟩,⟨Z2917,(R Z7459 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u76 Z597 76),Z4214,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1590 93),(R Z5162 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2393 126),Z6807,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7710 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z785 76),Z4593,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1897,(R Z5438 u96 96),Z1897,Z1897⟩,⟨(R u82 Z2590 82),(R Z7097 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R u7 Z316 7),Z3775,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1084,(R Z4913 u84 84),Z1084,Z1084⟩,⟨(R u121 Z2117 121),(R Z5640 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2770 u125 125),Z7277,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z479 76),Z4082,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1250 57),Z5043,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2276 100),Z5826,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u57 Z2941 57),Z7584,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z647,Z4248,Z647,Z647⟩,⟨(R u65 Z1692 65),(R Z5181 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6870,Z2428,Z2428⟩,⟨Z3351,(R Z7736 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z4627,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u38 Z1942 38),Z5477,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2644,Z7189,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z333 71),Z3818,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z4934,Z1129,Z1129⟩,⟨Z2180,Z5762,Z2180,Z2180⟩,⟨(R u63 Z2836 63),Z7324,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z518 u12 12),Z4110,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1374,(R Z5068 u84 84),Z1374,Z1374⟩,⟨(R Z2318 u61 61),Z5854,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u57 Z3022 57),(R Z7621 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z676,(R Z4429 u96 96),Z676,Z676⟩,⟨Z1746,(R Z5237 u96 96),Z1746,Z1746⟩,⟨Z2461,(R Z6899 u52 52),Z2461,Z2461⟩,⟨Z3415,(R Z7756 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3691,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z942,Z4662,Z942,Z942⟩,⟨(R u71 Z2010 71),Z5497,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2663,Z7239,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z365 71),Z3859,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z4985 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2216,Z5781,Z2216,Z2216⟩,⟨(R Z2876 u127 127),(R Z7413 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4163 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1487 93),(R (R Z5121 u84 84) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2348,(R Z6493 u28 28),Z2348,Z2348⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7676 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4447 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1799 100),Z5275,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2495,Z6945,Z2495,Z2495⟩,⟨Z3452,(R Z7789 u52 52),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3517,Z7836,(R u1 Z16 1)⟩,⟨Z758,Z4568,Z758,Z758⟩,⟨(R u100 Z1863 100),Z5300,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u121 Z2541 121),Z7023,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨(R u93 Z1051 93),Z4711,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u100 Z2073 100),(R Z5626 u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2746,Z7260,Z2746,Z2746⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z3885,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1203,Z5029,Z1203,Z1203⟩,⟨Z2245,Z5809,Z2245,Z2245⟩,⟨Z2924,Z7465,Z2924,Z2924⟩⟩,⟨⟨Z621,Z4221,Z621,Z621⟩,⟨Z1614,(R Z5167 u84 84),Z1614,Z1614⟩,⟨(R u63 Z2404 63),Z6838,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨(R u126 Z3301 126),(R Z7716 u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z797 76),Z4598,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1914,Z5464,Z1914,Z1914⟩,⟨(R u82 Z2602 82),Z7121,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u71 Z320 71),Z3782,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1099 u18 18) u54 54),(R Z4917 u84 84),(R (R Z1099 u18 18) u54 54),(R (R Z1099 u18 18) u54 54)⟩,⟨(R u121 Z2125 121),(R Z5645 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z2807 126),(R Z7281 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4087,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1341,Z5048,Z1341,Z1341⟩,⟨Z2280,Z5833,Z2280,Z2280⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7588 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z655,Z4334,Z655,Z655⟩,⟨(R u65 Z1700 65),(R Z5187 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,Z6886,Z2434,Z2434⟩,⟨Z3357,(R Z7740 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4639,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1977,Z5483,Z1977,Z1977⟩,⟨Z2648,Z7197,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z337 7),Z3825,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z4957,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),Z5766,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2848,(R Z7343 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z525 76),(R Z4122 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1384,(R Z5093 u84 84),Z1384,Z1384⟩,⟨Z2323,Z5860,Z2323,Z2323⟩,⟨(R u57 Z3033 57),Z7627,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z682,(R Z4433 u96 96),Z682,Z682⟩,⟨(R Z1763 u102 102),(R Z5241 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2475 u64 64),Z6911,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3424,(R Z7760 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3707,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z961,Z4668,Z961,Z961⟩,⟨(R u71 Z2018 71),Z5506,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2694,Z7244,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z369 71),Z3863,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z4989 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,Z5789,Z2224,Z2224⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7434 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4168 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5148 u84 84),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2358 62),Z6723,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3118 u122 122),(R Z7683 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4453 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1846 100),Z5280,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2501,Z6968,Z2501,Z2501⟩,⟨Z3458,Z7802,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,Z7843,(R u65 Z20 65)⟩,⟨Z773,Z4575,Z773,Z773⟩,⟨(R u100 Z1867 100),Z5305,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u121 Z2548 121),Z7030,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u102 102),Z3754,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1058 93),Z4722,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2080 u102 102),(R Z5630 u96 96),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2755,Z7264,Z2755,Z2755⟩⟩,⟨⟨(R u76 Z467 76),(R Z4050 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1212,Z5033,Z1212,Z1212⟩,⟨(R (R Z2267 u12 12) u36 36),Z5817,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z2928,Z7480,Z2928,Z2928⟩⟩,⟨⟨(R u93 Z628 93),Z4227,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1630 u64 64),(R Z5172 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2409 63),(R Z6844 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3318,Z7723,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4607,Z811,Z811⟩,⟨(R Z1922 u102 102),Z5468,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2632,Z7158,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z3787,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u82 Z1103 82),(R Z4924 u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2136,Z5753,Z2136,Z2136⟩,⟨(R Z2821 u102 102),Z7286,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z493,Z4095,Z493,Z493⟩,⟨Z1359,Z5054,Z1359,Z1359⟩,⟨(R u76 Z2284 76),Z5840,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7592 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z663,Z4343,Z663,Z663⟩,⟨Z1706,Z5212,Z1706,Z1706⟩,⟨Z2449,(R Z6891 u28 28),Z2449,Z2449⟩,⟨Z3382,(R Z7745 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4649,Z917,Z917⟩,⟨(R u7 Z1987 7),Z5488,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2655,Z7216,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),Z3829,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z4961,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2196,Z5771,Z2196,Z2196⟩,⟨Z2857,(R Z7353 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z535,(R (R Z4137 u84 84) u96 96),Z535,Z535⟩,⟨(R Z1389 u89 89),(R Z5097 u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2334,Z5869,Z2334,Z2334⟩,⟨(R u121 Z3048 121),(R Z7641 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z693,(R Z4438 u96 96),Z693,Z693⟩,⟨(R Z1789 u36 36),(R Z5245 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2482,Z6925,Z2482,Z2482⟩,⟨Z3430,(R (R Z7764 u28 28) u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z968 u84 84),Z4681,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5611 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u100 Z2700 100),(R Z7248 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1187,Z5015,Z1187,Z1187⟩,⟨Z2232,Z5794,Z2232,Z2232⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7444 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4180 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1521 u26 26) u29 29),(R Z5152 u84 84),(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6729 u52 52),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R Z3123 u122 122),(R Z7691 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4458 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1850 100),Z5286,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2505,Z6985,Z2505,Z2505⟩,⟨Z3472,Z7811,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7824,(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4556,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1855 100),Z5292,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2515 57),(R Z6995 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3725,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z4688,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z2044 38),(R Z5618 u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2714 u84 84),(R Z7253 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z422 65),Z3878,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1195,Z5021,Z1195,Z1195⟩,⟨Z2237,Z5800,Z2237,Z2237⟩,⟨Z2912,(R Z7450 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z594 76),(R Z4201 u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 Z1571 63),(R Z5159 u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2384 126),(R Z6769 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3207 126),(R Z7696 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3533,(R Z7851 u52 52),(R u65 Z26 65)⟩,⟨Z782,Z4582,Z782,Z782⟩,⟨(R u38 Z1874 38),(R Z5435 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7077,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3762,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,(R (R Z4908 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u57 Z2099 57),(R Z5636 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2766 u125 125),Z7274,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u90 Z476 90),Z4063,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1232 u96 96),Z5039,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2273 100),Z5823,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u57 Z2936 57),Z7580,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z638,Z4243,Z638,Z638⟩,⟨(R u1 Z1672 1),(R Z5178 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2418 63),Z6857,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3328,(R Z7733 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4623,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1935 38),Z5474,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2640,Z7173,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3806,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u82 Z1115 82),Z4931,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2161,Z5758,Z2161,Z2161⟩,⟨Z2832,(R Z7292 u52 52),Z2832,Z2832⟩⟩,⟨⟨(R Z514 u12 12),Z4103,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1366 u28 28),(R Z5065 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7597,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z673,Z4359,Z673,Z673⟩,⟨(R Z1736 u36 36),Z5217,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2454,Z6896,Z2454,Z2454⟩,⟨Z3390,(R (R Z7752 u28 28) u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z4655,Z935,Z935⟩,⟨(R u7 Z1996 7),Z5494,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2660,(R Z7236 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z362 71),Z3839,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z4982 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z5777,Z2210,Z2210⟩,⟨(R Z2873 u127 127),Z7377,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4154 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u90 Z1424 90),(R (R Z5118 u84 84) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2345 u125 125),Z6273,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3071,Z7668,Z3071,Z3071⟩⟩,⟨⟨(R Z704 u94 94),(R Z4444 u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1794 100),Z5272,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2489,Z6938,Z2489,Z2489⟩,⟨Z3447,Z7778,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3510,Z7829,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1859 100),Z5296,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2525 57),(R (R Z6999 u28 28) u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u38 Z263 38),Z3735,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1046,Z4702,Z1046,Z1046⟩,⟨(R u100 Z2061 100),(R Z5622 u96 96),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7257,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z436 u89 89),Z3882,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1200,Z5025,Z1200,Z1200⟩,⟨Z2241,Z5805,Z2241,Z2241⟩,⟨Z2921,Z7462,Z2921,Z2921⟩⟩,⟨⟨(R u76 Z598 76),Z4215,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u93 Z1591 93),(R Z5163 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2396 u102 102),(R Z6808 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7713,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z788,Z4594,Z788,Z788⟩,⟨Z1908,(R Z5439 u96 96),Z1908,Z1908⟩,⟨(R u82 Z2593 82),Z7099,(R u82 Z2593 82),(R u82 Z2593 82)⟩⟩,⟨⟨(R u7 Z317 7),Z3776,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1090,(R Z4914 u84 84),Z1090,Z1090⟩,⟨(R u121 Z2119 121),(R Z5641 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2771 u125 125),Z7278,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4083,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u57 Z1251 57),Z5044,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5829,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u57 Z2945 57),Z7585,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z652,(R Z4318 u96 96),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5183 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z6880,Z2429,Z2429⟩,⟨Z3352,(R Z7737 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3637,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z897 82),Z4628,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5479,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨Z2645,Z7191,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3821,Z334,Z334⟩,⟨(R u7 Z1132 7),Z4935,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),Z5763,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u63 Z2839 63),Z7336,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z519,Z4111,Z519,Z519⟩,⟨Z1375,(R Z5070 u84 84),Z1375,Z1375⟩,⟨(R Z2319 u61 61),Z5855,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7622,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z677,(R Z4430 u96 96),Z677,Z677⟩,⟨(R u100 Z1752 100),(R Z5238 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2463,Z6900,Z2463,Z2463⟩,⟨Z3417,(R (R Z7757 u28 28) u52 52),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3692,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z943,Z4663,Z943,Z943⟩,⟨(R u71 Z2012 71),Z5500,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2664,Z7240,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z366 71),Z3860,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z4986 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,Z5783,Z2220,Z2220⟩,⟨(R Z2877 u127 127),Z7416,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4165 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5122 u84 84) u96 96),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2351 62),Z6529,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7677,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4448 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1805,Z5277,Z1805,Z1805⟩,⟨Z2498,(R Z6961 u28 28),Z2498,Z2498⟩,⟨Z3454,Z7791,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,Z7837,(R u1 Z17 1)⟩,⟨Z761,Z4570,Z761,Z761⟩,⟨(R u100 Z1864 100),Z5301,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u121 Z2542 121),(R Z7025 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z290,Z3741,Z290,Z290⟩,⟨Z1053,Z4714,Z1053,Z1053⟩,⟨(R u100 Z2074 100),(R Z5627 u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2748,Z7261,Z2748,Z2748⟩⟩,⟨⟨(R Z462 u12 12),Z3886,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1205,Z5030,Z1205,Z1205⟩,⟨Z2248,Z5811,Z2248,Z2248⟩,⟨Z2925,Z7467,Z2925,Z2925⟩⟩,⟨⟨(R Z623 u29 29),Z4222,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1620,(R Z5168 u84 84),Z1620,Z1620⟩,⟨Z2406,(R Z6839 u28 28),Z2406,Z2406⟩,⟨(R u126 Z3302 126),Z7717,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3603,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z799,Z4599,Z799,Z799⟩,⟨(R Z1919 u102 102),Z5465,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u82 Z2605 82),Z7124,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨(R u71 Z321 71),Z3783,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1100 u54 54),(R Z4918 u84 84),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u121 Z2126 121),(R Z5647 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2809 126),Z7283,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,⟨Z1352,Z5049,Z1352,Z1352⟩,⟨(R u76 Z2281 76),Z5835,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u121 Z2955 121),(R Z7589 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,Z4338,Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z5188 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2438,Z6888,Z2438,Z2438⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3647,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z909 82),Z4642,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u7 Z1981 7),Z5484,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2649,Z7198,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z338 7),Z3826,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z4958,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),Z5768,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2852,Z7346,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z526 76),(R Z4123 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1385,(R Z5094 u84 84),Z1385,Z1385⟩,⟨Z2325,Z5863,Z2325,Z2325⟩,⟨(R u57 Z3034 57),(R Z7628 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z683,(R Z4434 u96 96),Z683,Z683⟩,⟨Z1765,(R Z5242 u96 96),Z1765,Z1765⟩,⟨(R Z2477 u64 64),Z6912,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3425,(R (R Z7761 u28 28) u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3708,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z964 u84 84),Z4675,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5608 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u100 Z2695 100),Z7245,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z370 71),Z3864,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,Z5012,Z1177,Z1177⟩,⟨Z2226,Z5790,Z2226,Z2226⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7437,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4175 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u62 Z1515 62),(R Z5149 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2360 62),Z6725,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3119 u122 122),(R Z7688 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4454 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1847 100),Z5282,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2502,(R Z6969 u52 52),Z2502,Z2502⟩,⟨Z3469,Z7804,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7844 u52 52),(R u65 Z21 65)⟩,⟨Z774,Z4576,Z774,Z774⟩,⟨(R u100 Z1868 100),Z5308,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u121 Z2550 121),(R Z7032 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u102 102),Z3756,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1060 93),Z4723,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2083,(R Z5632 u96 96),Z2083,Z2083⟩,⟨Z2757,Z7266,Z2757,Z2757⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4051 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1224,Z5034,Z1224,Z1224⟩,⟨Z2269,Z5818,Z2269,Z2269⟩,⟨Z2929,Z7482,Z2929,Z2929⟩⟩,⟨⟨(R u93 Z631 93),Z4231,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5173 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R Z6845 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3319,Z7724,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),Z4610,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1923,Z5469,Z1923,Z1923⟩,⟨(R Z2634 u52 52),Z7159,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3789,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u82 Z1108 82),Z4927,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2138,Z5754,Z2138,Z2138⟩,⟨Z2825,Z7287,Z2825,Z2825⟩⟩,⟨⟨Z505,Z4096,Z505,Z505⟩,⟨(R Z1362 u28 28),(R Z5058 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u100 Z2285 100),Z5841,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7593 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z664,Z4347,Z664,Z664⟩,⟨Z1712,Z5213,Z1712,Z1712⟩,⟨(R Z2450 u127 127),Z6892,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3384,(R (R Z7746 u28 28) u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z4650,Z919,Z919⟩,⟨(R u7 Z1990 7),Z5489,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2656,(R Z7217 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z342 7),Z3830,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z4962,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z5772,Z2198,Z2198⟩,⟨Z2858,(R Z7354 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z545,(R (R Z4138 u84 84) u96 96),Z545,Z545⟩,⟨(R Z1390 u89 89),(R Z5098 u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2336,Z6029,Z2336,Z2336⟩,⟨(R u121 Z3058 121),(R Z7643 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4439 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1790 u36 36),Z5268,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2484,Z6926,Z2484,Z2484⟩,⟨Z3441,(R Z7765 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z969,Z4682,Z969,Z969⟩,⟨Z2024,(R Z5612 u96 96),Z2024,Z2024⟩,⟨Z2703,(R Z7249 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z392 1),Z3874,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1189,Z5016,Z1189,Z1189⟩,⟨Z2233,Z5796,Z2233,Z2233⟩,⟨Z2905,(R Z7445 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u76 Z589 76),(R Z4182 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1553,(R Z5153 u84 84),Z1553,Z1553⟩,⟨(R u62 Z2367 62),(R Z6746 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u62 Z3193 62),(R Z7692 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4459 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1851 100),Z5287,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2506,Z6987,Z2506,Z2506⟩,⟨Z3475,Z7812,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R Z7825 u52 52),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4558,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1856 100),Z5293,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2516 57),(R Z6996 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3729,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z4695,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u38 Z2045 38),(R Z5619 u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2719,(R Z7254 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),Z3879,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,Z5022,Z1196,Z1196⟩,⟨Z2238,Z5802,Z2238,Z2238⟩,⟨Z2914,(R (R Z7451 u28 28) u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z595 76),(R Z4202 u96 96),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 Z1572 63),(R Z5160 u84 84),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u126 Z2386 126),(R Z6783 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7698,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3534,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z783 u12 12),Z4583,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1879 38),(R Z5436 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),Z7079,(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩⟩,⟨⟨(R u7 Z314 7),Z3763,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1078,(R Z4911 u84 84),Z1078,Z1078⟩,⟨(R u121 Z2112 121),(R Z5638 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2767 u125 125),Z7275,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4070 u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5040,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2274,Z5824,Z2274,Z2274⟩,⟨(R u57 Z2939 57),Z7581,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4246,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1675 1),(R Z5179 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u63 Z2420 63),Z6858,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3333,(R Z7734 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),Z4624,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1937 38),Z5475,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2642,(R Z7178 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z331 71),Z3808,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u82 Z1121 82),Z4932,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2162,Z5759,Z2162,Z2162⟩,⟨(R u63 Z2833 63),Z7298,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z515 u12 12),Z4107,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1372,(R Z5066 u84 84),Z1372,Z1372⟩,⟨Z2310,Z5850,Z2310,Z2310⟩,⟨(R u57 Z3020 57),Z7602,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z674,Z4362,Z674,Z674⟩,⟨(R u100 Z1740 100),Z5219,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2458,Z6897,Z2458,Z2458⟩,⟨Z3412,(R Z7753 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,Z4658,Z938,Z938⟩,⟨(R u7 Z1997 7),Z5495,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2661,Z7237,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z363 71),Z3854,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z4983 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z5779,Z2212,Z2212⟩,⟨Z2874,Z7391,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z577 76),(R Z4159 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1430 76),(R (R Z5119 u84 84) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2346 u125 125),Z6305,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7669,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z705,(R Z4445 u96 96),Z705,Z705⟩,⟨(R u100 Z1796 100),Z5273,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2490,Z6940,Z2490,Z2490⟩,⟨Z3449,Z7779,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3512,(R Z7832 u52 52),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4566,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1860 100),Z5298,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2535 121),Z7017,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u38 Z267 38),Z3737,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1047 u29 29),Z4703,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u100 Z2062 100),(R Z5623 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7258,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,⟨Z1201,Z5026,Z1201,Z1201⟩,⟨Z2242,Z5807,Z2242,Z2242⟩,⟨Z2922,Z7463,Z2922,Z2922⟩⟩,⟨⟨Z599,Z4218,Z599,Z599⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5165 u84 84),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2401,Z6815,Z2401,Z2401⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7714,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z791 76),Z4595,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1909,(R Z5440 u96 96),Z1909,Z1909⟩,⟨(R u82 Z2596 82),(R Z7105 u52 52),(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R u71 Z318 71),Z3778,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1097 u18 18),(R Z4915 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u121 Z2121 121),(R Z5643 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2800 126),Z7279,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4084,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5045,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u76 Z2278 76),Z5830,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u57 Z2946 57),(R Z7586 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z653,(R Z4319 u96 96),Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5184 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2431,Z6884,Z2431,Z2431⟩,⟨Z3353,(R Z7738 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4631,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5481,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨Z2646,(R Z7192 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z4953 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),Z5764,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 Z2840 63),Z7338,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z520 76),Z4114,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1376,(R Z5071 u84 84),Z1376,Z1376⟩,⟨(R Z2320 u61 61),Z5857,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7624,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z679,(R Z4431 u96 96),Z679,Z679⟩,⟨(R u100 Z1753 100),(R Z5239 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2467,(R Z6907 u28 28),Z2467,Z2467⟩,⟨Z3418,(R Z7758 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3694,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z954,Z4666,Z954,Z954⟩,⟨(R u71 Z2013 71),Z5501,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2665,Z7241,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z367 71),Z3861,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z4987 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2221,Z5784,Z2221,Z2221⟩,⟨Z2878,Z7418,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z581 76),(R Z4166 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5124 u84 84) u96 96),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2354 62),(R Z6533 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3102,Z7678,Z3102,Z3102⟩⟩,⟨⟨(R u7 Z714 7),(R Z4450 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1817,Z5278,Z1817,Z1817⟩,⟨Z2499,Z6963,Z2499,Z2499⟩,⟨Z3455,(R Z7792 u52 52),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z7838 u52 52),(R u1 Z18 1)⟩,⟨Z762,Z4571,Z762,Z762⟩,⟨(R u100 Z1865 100),Z5303,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u121 Z2544 121),Z7027,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z294,Z3750,Z294,Z294⟩,⟨(R u93 Z1054 93),Z4715,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u100 Z2075 100),(R Z5628 u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2749,Z7262,Z2749,Z2749⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z3903 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1206,Z5031,Z1206,Z1206⟩,⟨Z2254,Z5812,Z2254,Z2254⟩,⟨Z2926,(R Z7472 u52 52),Z2926,Z2926⟩⟩,⟨⟨(R Z625 u29 29),Z4223,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5169 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2407 63),(R Z6840 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R u126 Z3304 126),(R Z7721 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z35,Z3609,Z35,Z35⟩,⟨(R u76 Z802 76),Z4602,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1920 u102 102),Z5466,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2607 u122 122),(R Z7126 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3784,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1101 u18 18) u54 54),(R Z4919 u84 84),(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5648 u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z2813 126),Z7284,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4091,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1353,Z5051,Z1353,Z1353⟩,⟨(R u100 Z2282 100),Z5838,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z658,Z4339,Z658,Z658⟩,⟨(R u65 Z1703 65),(R Z5190 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2440,Z6889,Z2440,Z2440⟩,⟨Z3373,(R Z7743 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨(R u90 (R u82 Z910 82) 90),Z4643,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u7 Z1984 7),Z5485,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2651,Z7199,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),Z3827,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z4959,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z5769,Z2189,Z2189⟩,⟨Z2854,Z7348,Z2854,Z2854⟩⟩,⟨⟨(R u76 Z529 76),(R Z4130 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1386,(R Z5095 u84 84),Z1386,Z1386⟩,⟨Z2330,Z5864,Z2330,Z2330⟩,⟨(R u121 Z3046 121),Z7629,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z685,(R Z4435 u96 96),Z685,Z685⟩,⟨(R Z1787 u36 36),(R Z5243 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2478 u64 64),Z6914,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3427,(R Z7762 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3710,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z966 u84 84),Z4679,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5609 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2697,(R Z7246 u52 52),Z2697,Z2697⟩⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨Z1182,Z5013,Z1182,Z1182⟩,⟨Z2228,Z5791,Z2228,Z2228⟩,⟨(R (R Z2902 u54 54) u64 64),Z7441,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4176 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 Z1516 62),(R Z5150 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6726,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R Z3120 u122 122),(R Z7689 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4455 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),Z5283,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2503,Z6975,Z2503,Z2503⟩,⟨Z3470,Z7808,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3528,Z7845,(R u65 Z22 65)⟩,⟨Z778,Z4578,Z778,Z778⟩,⟨(R u100 Z1869 100),Z5310,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u121 Z2551 121),Z7033,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z298 u102 102),Z3757,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1064 93),Z4724,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2086 57),(R Z5633 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2758,Z7267,Z2758,Z2758⟩⟩,⟨⟨(R u76 Z470 76),Z4055,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5036,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u100 Z2270 100),Z5819,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z2930,(R Z7484 u52 52),Z2930,Z2930⟩⟩,⟨⟨Z632,Z4235,Z632,Z632⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5174 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2413 63),(R (R Z6846 u28 28) u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3322,(R Z7725 u52 52),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4614,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u38 Z1925 38),Z5470,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2635 u52 52),Z7164,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3801,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u82 Z1109 82),Z4928,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2151,Z5755,Z2151,Z2151⟩,⟨Z2826,(R Z7288 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z506,Z4099,Z506,Z506⟩,⟨(R Z1363 u28 28),(R (R Z5060 u84 84) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z5843,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z666,Z4350,Z666,Z666⟩,⟨(R u38 Z1717 38),Z5214,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R Z2451 u127 127),Z6893,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3385,(R Z7747 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3671,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,Z4651,Z922,Z922⟩,⟨(R u7 Z1992 7),Z5490,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2657,(R Z7225 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z4963,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z5774,Z2204,Z2204⟩,⟨Z2863,(R Z7359 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4139 u84 84) u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1391 u89 89),(R Z5099 u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2339,Z6041,Z2339,Z2339⟩,⟨(R u121 Z3059 121),(R Z7649 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4440 u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1791,Z5269,Z1791,Z1791⟩,⟨Z2485,Z6927,Z2485,Z2485⟩,⟨Z3443,(R (R Z7766 u28 28) u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3718,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z4683,Z976,Z976⟩,⟨Z2030,(R Z5613 u96 96),Z2030,Z2030⟩,⟨(R u100 Z2704 100),(R Z7250 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5017,Z1191,Z1191⟩,⟨Z2234,Z5797,Z2234,Z2234⟩,⟨Z2909,(R Z7446 u28 28),Z2909,Z2909⟩⟩,⟨⟨(R u76 Z591 76),(R Z4183 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1558,(R Z5154 u84 84),Z1558,Z1558⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6749,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R Z7693 u28 28),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4462 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1852 100),Z5288,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2507,Z6989,Z2507,Z2507⟩,⟨Z3498,Z7814,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44340 ok44340)
