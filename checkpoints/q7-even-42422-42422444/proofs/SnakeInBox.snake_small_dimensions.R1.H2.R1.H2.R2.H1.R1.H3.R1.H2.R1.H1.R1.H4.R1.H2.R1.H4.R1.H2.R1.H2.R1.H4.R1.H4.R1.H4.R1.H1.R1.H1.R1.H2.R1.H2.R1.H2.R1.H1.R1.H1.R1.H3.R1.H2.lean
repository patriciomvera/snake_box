import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31539 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 13960151120) (lf 155653)) (node (lf 22542605918217) (lf 1116998268757737496) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 9150485882748046737466) (lf 13490512069) (lf 13490512069)) (node (lf 1071986469458690218) (lf 6051198665889813790732) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 614411) (lf 116557561364520) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 954865381221548072) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192721) (lf 9150611986836148224064) (lf 62128917192721) (lf 62128917192721)) (node (lf 811091) (lf 7231817312605183361044) (lf 811091) (lf 811091))) (node (node (lf 1677893637) (lf 1008911876090232839) (lf 1677893637) (lf 1677893637)) (node (lf 105015777091735) (lf 7822257251347178405932) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644833492) (lf 1026940568519524438) (lf 16644833492) (lf 16644833492)) (node (lf 3383707) (lf 107762206408726) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 1080990363735162982) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 7822284278442500816950) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 11812167728) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 122056528871456) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3187075) (lf 130855172161606) (lf 1597579)) (node (lf 129205167038635) (lf 128649974693912) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698504387) (lf 8634058113476532584506) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 6493947545257412608012) (lf 1974509) (lf 1974509))) (node (node (lf 1433745) (lf 864785695515344940) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 954873077803057192) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353737) (lf 1008916274136924232) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147447) (lf 91269397528596) (lf 8121147447) (lf 8121147447))) (node (node (lf 100066162565254) (lf 981894675969933323) (lf 100066162565254) (lf 100066162565254)) (node (lf 1531963) (lf 8633941012189639344172) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 8855464095949909688410) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211543) (lf 6493992588950267789338) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 123151745089560) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161600707) (lf 8855337975369133785142) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 5682272789415183171592) (lf 1876069) (lf 1876069)) (node (lf 3178833) (lf 108862657576996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 9328459800) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 1117018059967332376) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027366541) (lf 900825484362317888) (lf 14027366541) (lf 14027366541)) (node (lf 132507192058063) (lf 7010501415318493364236) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731785) (lf 954863185621057590) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 131948912230440) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 8634103157169387765832) (lf 14698569923) (lf 14698569923)) (node (lf 16712122552) (lf 7231817313704694988822) (lf 16712122552) (lf 16712122552))) (node (node (lf 981871590588432522) (lf 1008922874092453972) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 499771) (lf 8855392013067104190508) (lf 499771) (lf 499771)) (node (lf 1843421) (lf 9150621013826612281444) (lf 1843421) (lf 1843421)) (node (lf 3244321) (lf 7674737332057157451802) (lf 3244321) (lf 3244321))) (node (node (lf 15235080355) (lf 1080958476085461016) (lf 15235080355) (lf 15235080355)) (node (lf 14295834821) (lf 8634058111277509328950) (lf 14295834821) (lf 14295834821)) (node (lf 61029808136231) (lf 6125039683181291503624) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490139) (lf 108862791794726) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 125353386082328) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 1080958476085461032) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 1008911876090413120) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107217) (lf 114358605185036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 1204243) (lf 1204243)) (node (lf 12349489300) (lf 1080992560946429992) (lf 12349489300) (lf 12349489300)) (node (lf 14832804037) (lf 8855419056655101018196) (lf 14832804037) (lf 14832804037)) (node (lf 16577716415) (lf 91269531746326) (lf 16577716415) (lf 16577716415))) (node (node (lf 10478164998019837231116) (lf 1117012563684425818) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 12819325111) (lf 9150611975841031946284) (lf 12819325111) (lf 12819325111)) (node (lf 1843297) (lf 747685507328426016) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 96767761055776) (lf 3522861) (lf 3522861))) (node (node (lf 1368103) (lf 981886979388424216) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7822284280641524072506) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 96766150443016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 7305766433879904206896) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 108864402407486) (lf 548883)) (node (lf 1333091880732508168) (lf 1008916274136809496) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 114912455598217) (lf 8412670162993851039802) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 7010429357724455305228) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 123154362794024) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 1053944574500093992) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078722576) (lf 8855491103254022799424) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023635) (lf 6051252713483388846100) (lf 2023635) (lf 2023635))) (node (node (lf 116558232961156) (lf 1053947873035026439) (lf 116558232961156) (lf 116558232961156)) (node (lf 100617327796375) (lf 8412553061706957799468) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278219) (lf 1053967664244621398) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260681) (lf 130851950936086) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1117021358502264839) (lf 14966579351) (lf 14966579351)) (node (lf 106115221553312) (lf 8412580088802280210486) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 5903588682303826657288) (lf 7181492323) (lf 7181492323)) (node (lf 3522881) (lf 91270471270436) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 1026940568519524376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314768067) (lf 8486511182484352008250) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941677) (lf 7305604284502109274124) (lf 1941677) (lf 1941677))) (node (node (lf 1695883) (lf 94567060389932) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 1053952271081603112) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906933904) (lf 1117002666804428872) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2040055) (lf 7305793440084505690132) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768329) (lf 1026930675263766600) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178124558541550665754) (lf 900814489246040108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 999919527894007962) (lf 8855491117547673960538) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375385) (lf 6272640667264605274138) (lf 3375385) (lf 3375385))) (node (node (lf 1008911880453079184) (lf 131948911853592) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8338874188302428700867) (lf 8412670160794827784246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134604257418382180388) (lf 7231799291609604079624) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375445) (lf 6494019617145101828134) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 100064886702104) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 1117021358502264856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906414733) (lf 8486403099391829803072) (lf 15906414733) (lf 15906414733)) (node (lf 16040943823) (lf 7453250294686092181516) (lf 16040943823) (lf 16040943823))) (node (node (lf 5436219409) (lf 981884783385329718) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1117012562409111592) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 8855473093253559795784) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007725) (lf 6493974572352735019030) (lf 1007725) (lf 1007725))) (node (node (lf 2214813709) (lf 119855827861590) (lf 2214813709) (lf 2214813709)) (node (lf 1564735) (lf 1080958476085805100) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 9150639029324633423974) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 828752502127362080) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 954863182198259736) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 9150593966940080570422) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 7674566185375712411656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408225) (lf 828759099868315690) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 131950455947288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 900819985864507432) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1116998268757917760) (lf 14027448523) (lf 14027448523)) (node (lf 132507124990128) (lf 6493929535256949604372) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5570256915) (lf 981886982677020730) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 7084369473998944649260) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 8634085149367948017748) (lf 47834326425623) (lf 47834326425623)) (node (lf 16510599358) (lf 96767089967126) (lf 16510599358) (lf 16510599358))) (node (node (lf 2214846487) (lf 1053965467167572064) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 9150666019036560490540) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600452128) (lf 10738376736) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408183) (lf 12349341728) (lf 3408183) (lf 3408183))) (node (node (lf 56628003282983) (lf 1053944574500093976) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007486189767) (lf 8412580091001303466042) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 999900281473581064) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 8191291214212866113584) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 114362363281476) (lf 1204357)) (node (lf 58827831894059) (lf 1117002666804314136) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 981886979388653626) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 5682272791614206427148) (lf 7584194661) (lf 7584194661))) (node (node (lf 9887652990688889487364) (lf 126453166161960) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695688745) (lf 954868679756480552) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573321) (lf 8043735289215570313288) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 1080969472745799744) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 9150422824656682041388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 1117019159478976598) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195149) (lf 6493974574551758274586) (lf 3195149) (lf 3195149))) (node (node (lf 4362346527) (lf 94560953106456) (lf 4362346527) (lf 4362346527)) (node (lf 5033746499) (lf 9150449851752004452406) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 5682263782215928414216) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 828759099465662500) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 1026943867054456856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906513099) (lf 8634103149472806371386) (lf 15906513099) (lf 15906513099)) (node (lf 62129856897103) (lf 6272613637970259607564) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 1053936880133685292) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 981901273039798312) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5704933443) (lf 8634058121173113978952) (lf 5704933443) (lf 5704933443)) (node (lf 2023607) (lf 122055723565076) (lf 2023607) (lf 2023607))) (node (node (lf 1261025489527685128) (lf 1080973870792310856) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015911211163) (lf 8486403088396713525292) (lf 105015911211163) (lf 105015911211163)) (node (lf 761947) (lf 8634103170363527299168) (lf 761947) (lf 761947)) (node (lf 3490073) (lf 828755800259641370) (lf 3490073) (lf 3490073))) (node (node (lf 2885984291) (lf 864785690750451736) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 1008906378532274230) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497435301) (lf 5903651732698609958920) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490133) (lf 96768163708966) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 105562444922904) (lf 1105927) (lf 1105927)) (node (lf 130304007577771) (lf 864785690750451752) (lf 130304007577771) (lf 130304007577771)) (node (lf 1062970472298791052) (lf 954868679890862144) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 8855513644349823500462) (lf 7674638245168773726220) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940557) (lf 1026920779659116598) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1080987063388209192) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 9150666034429723279432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 893021) (lf 7305631311597431685142) (lf 893021) (lf 893021))) (node (node (lf 4093861909) (lf 131950455947350) (lf 4093861909) (lf 4093861909)) (node (lf 34638576148511) (lf 8855419034664868462636) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195727) (lf 9127813128) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 828753601639006240) (lf 3522857) (lf 3522857))) (node (node (lf 55528357404677) (lf 1026920777309929496) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369543813) (lf 9150611981338590085174) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941351) (lf 90169080578056) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539297) (lf 936849888971980842) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900799099506311300) (lf 100064618266664) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 1008906378532012072) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 9150566950839874437184) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 7674521155976508391444) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 1053944576446644282) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 8043600165833586163756) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 8855464092651374805076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195139) (lf 999900282413105174) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047702576) (lf 837769592020877366) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025212065) (lf 891803993939427366) (lf 123710025212065) (lf 123710025212065)) (node (lf 3391803) (lf 7674728328156437577760) (lf 3391803) (lf 3391803))) (node (node (lf 127005875298467) (lf 954868679756480536) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035941177349128326) (lf 9150449853951027707962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407546245323) (lf 107761266884616) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539307) (lf 891817192172601406) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 111063962566726) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 1053958868151468056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 1116994970223034426) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726117) (lf 82472767504396) (lf 15906726117) (lf 15906726117))) (node (node (lf 81605370723245044590002182) (lf 136348770959400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416572945) (lf 1026926274868150312) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027399313) (lf 8634031099575349706824) (lf 14027399313) (lf 14027399313)) (node (lf 958549) (lf 7453205263087864905748) (lf 958549) (lf 958549))) (node (node (lf 84023517546408279781031942) (lf 954873081225707592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 8043645201829859950636) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 8412724223781565628506) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7305631313796454940698) (lf 3244303) (lf 3244303))) (node (node (lf 6510092321) (lf 109955994943512) (lf 6510092321) (lf 6510092321)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 7231790284410349322248) (lf 15504007331) (lf 15504007331)) (node (lf 3424585) (lf 882806693040783396) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630814725) (lf 100064886702087) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1117015860944044056) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832722061) (lf 8855491099955487916090) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 7305631306099873546252) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 837769595577647158) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 1117009263874179112) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 102157552558725185994768402) (lf 8486511190180933402696) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 206716307161204) (lf 6272586621870053474326) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85232590957989897410068490) (lf 116557292945492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 8043735273822407524396) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305051) (lf 9150621011627589025888) (lf 15101305051) (lf 15101305051)) (node (lf 3391773) (lf 96767358402586) (lf 3391773) (lf 3391773))) (node (node (lf 12013838499) (lf 981879282806915096) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 1080963973643943990) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062975421309026468) (lf 828747002958528520) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424599) (lf 104464745218086) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 119855827861528) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 981879282806915112) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 8634031095177303195712) (lf 5436465223) (lf 5436465223)) (node (lf 1657386792662171728) (lf 104463000387596) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11879587985) (lf 1053942377691824182) (lf 11879587985) (lf 11879587985)) (node (lf 12416606357) (lf 1080989262411497512) (lf 12416606357) (lf 12416606357)) (node (lf 14295916741) (lf 1080980466318360660) (lf 14295916741) (lf 14295916741)) (node (lf 1941725) (lf 6493992586751244533782) (lf 1941725) (lf 1941725))) (node (node (lf 4093911053) (lf 1008926172627337306) (lf 4093911053) (lf 4093911053)) (node (lf 12953575611) (lf 8855446056262632734764) (lf 12953575611) (lf 12953575611)) (node (lf 15101321375) (lf 101165137092630) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 828759099197227040) (lf 3260715) (lf 3260715))) (node (node (lf 11611185285) (lf 864793387331960856) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 8855491097756464660534) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846502) (lf 91268592222216) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457381) (lf 114360618450986) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138699) (lf 105562176487464) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1080963973643681832) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 8855446067257749012544) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 6125012668180596998164) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 900825487650652224) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 8855256905078282829868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711852233) (lf 8855491114249139077204) (lf 16711852233) (lf 16711852233)) (node (lf 3449251) (lf 104463671476246) (lf 3449251) (lf 3449251))) (node (node (lf 6375858207) (lf 1080989263955099748) (lf 6375858207) (lf 6375858207)) (node (lf 1441187618913386528) (lf 8633913996089433210934) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101304993) (lf 1071947979034574886) (lf 15101304993) (lf 15101304993)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875))) (node (node (lf 1035927981061849222) (lf 1026926274868150296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 8265042167208377647162) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411962027) (lf 114358336749576) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375473) (lf 13154844740) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 14899675230) (lf 286725)) (node (lf 26940786663433) (lf 954873077803057176) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399367) (lf 954865381355978810) (lf 14027399367) (lf 14027399367)) (node (lf 1071986469458493610) (lf 6124985642184786214924) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155211) (lf 9060401192) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 102260353220648) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 8634112159970596012096) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811059) (lf 7305604288900155785236) (lf 811059) (lf 811059))) (node (node (lf 5704458261) (lf 1008911878707740736) (lf 5704458261) (lf 5704458261)) (node (lf 101717107859607) (lf 837764094462738476) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644735176) (lf 1080983764853276758) (lf 16644735176) (lf 16644735176)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 106115624272048) (lf 864791189785149494) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 1507451) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 6272640672762163413028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8191291228506517274698) (lf 1335443)) (node (lf 129204361715875) (lf 131948912230424) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772246211) (lf 8855419042361449857082) (lf 15772246211) (lf 15772246211)) (node (lf 16175177901) (lf 828747003226963980) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 864785695783780396) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 981894675969933352) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085524113) (lf 1026930672914841672) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 828759098391920660) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 981894679258415176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 8855301941074556616748) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253867162) (lf 9150612001129799385178) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227927) (lf 828752501724708890) (lf 3227927) (lf 3227927))) (node (node (lf 105563922088080) (lf 125351036780568) (lf 105563922088080) (lf 105563922088080)) (node (lf 15235342531) (lf 9150485880549023481910) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426180) (lf 5903633718300100444168) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244369) (lf 114360215797796) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 94567060045848) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 1053968763756265496) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832771213) (lf 8043681241621995257920) (lf 14832771213) (lf 14832771213)) (node (lf 16175194319) (lf 90169349013516) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473609) (lf 954863185889493046) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 136347495612456) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 8855464086054305038408) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 8191048005539336503318) (lf 1007723) (lf 1007723))) (node (node (lf 981886983952621706) (lf 1053958870366240852) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4362575917) (lf 9150539918246993887276) (lf 4362575917) (lf 4362575917)) (node (lf 1810645) (lf 8855491123045232099428) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 6125057710773940551712) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 1116987273641295896) (lf 12013887651) (lf 12013887651)) (node (lf 15369576645) (lf 9150566945342316298294) (lf 15369576645) (lf 15369576645)) (node (lf 13208400242012121219142) (lf 6272613635771236352008) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244383) (lf 114360350015526) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122313) (lf 126452897726488) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 1116987273641295912) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 1026926274868330560) (lf 7449731147) (lf 7449731147)) (node (lf 132507191877809) (lf 5682272796012252938260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 864793392365174842) (lf 1543675923) (lf 1543675923)) (node (lf 101167016476820) (lf 1117021358502264872) (lf 101167016476820) (lf 101167016476820)) (node (lf 14832803989) (lf 9150566961834990714964) (lf 14832803989) (lf 14832803989)) (node (lf 16040845503) (lf 93468555034646) (lf 16040845503) (lf 16040845503))) (node (node (lf 10478164998020239884300) (lf 1026943869403299936) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 12819325103) (lf 9150620983040286703660) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 792721503199559712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 8781442900588476366880) (lf 3178801) (lf 3178801))) (node (node (lf 25841275035683) (lf 1008908577555300376) (lf 25841275035683) (lf 25841275035683)) (node (lf 98531217785703672605851654) (lf 864793388808405050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 882806691161735176) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 104465416306736) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473779) (lf 8191246189211708604484) (lf 77978150488493595035746308)) (node (lf 1333091880732491784) (lf 1026930672914726936) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13490495625) (lf 8634031091878768312378) (lf 13490495625) (lf 13490495625)) (node (lf 7584194667) (lf 7305577262904345001996) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155085) (lf 123154631229480) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1080966172666970152) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 9150639008433912496192) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 6125039689778361270292) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 1053947874981527616) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8486340038001930223660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 1080989262411497558) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293449) (lf 6051252716781923729434) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 1117021358502264843) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 8486367065097252634678) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 6272523563778688778248) (lf 7181459523) (lf 7181459523)) (node (lf 3547567) (lf 6494019616045590200356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1053962166686400536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 8634085135074296856634) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 7674539165976971395084) (lf 1957999) (lf 1957999))) (node (node (lf 1302663) (lf 94567328825388) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 1080973869248479272) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 8265123239698251857992) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 107762072190996) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 1026930675532202056) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 8043681230626878980140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 9150639022727563657306) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 828753601236353050) (lf 3408153) (lf 3408153))) (node (node (lf 1008911880453079184) (lf 136347495235608) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 8634031089679745056822) (lf 1613893) (lf 1613893)) (node (lf 130307497681093) (lf 7305586267904576503816) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391829) (lf 93469628776486) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 102263641554968) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1117024657037197336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062970472298791108) (lf 8633977051981774651456) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16040943791) (lf 93467883945996) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 981884783653765174) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 1026943867054456872) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 9150620998433449492552) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007709) (lf 828750302432985110) (lf 1007709) (lf 1007709))) (node (node (lf 4093911067) (lf 119856096297046) (lf 4093911067) (lf 4093911067)) (node (lf 35738356244535) (lf 1116987273641639980) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690001951) (lf 9150666050922397696102) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 90170691190816) (lf 3309863) (lf 3309863))) (node (node (lf 55528088969251) (lf 100061329932312) (lf 55528088969251) (lf 55528088969251)) (node (lf 125907571875973) (lf 8486529194683838267446) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 87970057289736) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440993) (lf 7305703380186586021930) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 954863182198259752) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 8265123235300205346880) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919390896) (lf 828744804740546580) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 1008908580172857402) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 7379517379178834346028) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232641372183) (lf 8855446078252865290324) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973728446) (lf 882806692101259286) (lf 15973728446) (lf 15973728446))) (node (node (lf 4228128799) (lf 1053965467436007520) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 7084387493895012302902) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457250336) (lf 10738425888) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 1071957877122252832) (lf 3424567) (lf 3424567))) (node (node (lf 56628540153895) (lf 1080966172666970136) (lf 56628540153895) (lf 56628540153895)) (node (lf 927851487757353094) (lf 8486367067296275890234) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133265261609034) (lf 12349145096) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 114361021104176) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 122058944790596) (lf 1335429)) (node (lf 58827831861283) (lf 981901273039798296) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979639883) (lf 1008908577555529786) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194605) (lf 5903633720499123699724) (lf 7584194605) (lf 7584194605))) (node (node (lf 11611021453) (lf 128652189450280) (lf 11611021453) (lf 11611021453)) (node (lf 35737416605737) (lf 105558888153128) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178595529) (lf 8265096218100487585864) (lf 132505178595529) (lf 132505178595529)) (node (lf 135255098540210) (lf 7010483405318030360596) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 47832447049751) (lf 1080969473014235200) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584816600607743361050) (lf 1080992560946430038) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 828750302701420570) (lf 3244301) (lf 3244301))) (node (node (lf 2214797329) (lf 100059182333976) (lf 2214797329) (lf 2214797329)) (node (lf 5570617411) (lf 7822320307239519846454) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 5903624711100845686792) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7010555471708161441828) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1035951066443415576) (lf 1417261) (lf 1417261)) (node (lf 14832722117) (lf 8855464078357723643962) (lf 14832722117) (lf 14832722117)) (node (lf 61030076833871) (lf 828750301761896460) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695903) (lf 1080958477897957420) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 1008922871206674472) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 8855419050058031251528) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 5903651740395191353366) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261025489527668744) (lf 1080973871060746312) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 102816351084699) (lf 8633977040986658373676) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321749) (lf 8855464099248444571744) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 7010528444612839030810) (lf 3522841) (lf 3522841))) (node (node (lf 2886000675) (lf 900814488306286616) (lf 2886000675) (lf 2886000675)) (node (lf 11953868501719538221060) (lf 1026920777310191670) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 129757741859012) (lf 6051225685288554807304) (lf 129757741859012) (lf 129757741859012)) (node (lf 3539285) (lf 891813892429758502) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 109960223064088) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 900814488306286632) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970471896088716) (lf 8043735284817523802176) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974385) (lf 96766418878476) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 1026920779927552054) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 1117015860944044072) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 1008922871206690900) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 892989) (lf 7674566193072293806102) (lf 892989) (lf 892989))) (node (node (lf 2214764557) (lf 131950724382806) (lf 2214764557) (lf 2214764557)) (node (lf 11732412989545260630046) (lf 9150566939844758159404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321435) (lf 720658411603361814) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 91270202834976) (lf 3162411) (lf 3162411))) (node (node (lf 11611185315) (lf 1053942375476805656) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 8634112154473037873206) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 6272640657369000624136) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375461) (lf 12349423658) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 100064886702120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468971) (lf 1026920777309929512) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 8412724209487914467392) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 82473304375316) (lf 1007735) (lf 1007735))) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 8264961094718503436332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104419007622332438) (lf 9150611997831264501844) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 12349259798) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1035953267949748324) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047702560) (lf 8043618185729653817398) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101321425) (lf 936839990213214246) (lf 15101321425) (lf 15101321425)) (node (lf 3440955) (lf 8191237162221244547104) (lf 3440955) (lf 3440955))) (node (node (lf 127005875364007) (lf 105558888153112) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 131407546245291) (lf 108860778528776) (lf 131407546245291) (lf 131407546245291)) (node (lf 3162479) (lf 12752191550) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597575) (lf 3473785) (lf 8191291226307494019142) (lf 1597575)) (node (lf 129204361732267) (lf 1080980466318344216) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198019) (lf 8265123232001670463546) (lf 13893198019) (lf 13893198019)) (node (lf 1941739) (lf 6051225687487578062860) (lf 1941739) (lf 1941739))) (node (node (lf 1187979) (lf 819749699241558060) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 1053947873035026472) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079633) (lf 8855392028460266979400) (lf 16175079633) (lf 16175079633)) (node (lf 2023543) (lf 7674566191972782178324) (lf 2023543) (lf 2023543))) (node (node (lf 819742003734659206) (lf 954873081494143048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245066907) (lf 8634085152666482901082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 7674566195271317061658) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 116553870016536) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 8412616117599299239990) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 7305577260705321746440) (lf 15772442819) (lf 15772442819)) (node (lf 3162443) (lf 12349374500) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 9060401163) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898341) (lf 1035953265466703896) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906463885) (lf 9150639005135377612858) (lf 15906463885) (lf 15906463885)) (node (lf 132507192090831) (lf 7453205258689818394636) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1140957193) (lf 864791193073483830) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 123151745466408) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 8634085142770878251080) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 6493947550754970746902) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120409073901723) (lf 981901276059746388) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816283967642) (lf 8265096202707324796972) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853205) (lf 8855491120846208843872) (lf 14832853205) (lf 14832853205)) (node (lf 3440925) (lf 8191210137324945391642) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 1008900880973791256) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 1116992771199778870) (lf 14295802051) (lf 14295802051)) (node (lf 129757741613220) (lf 7010456377123196321800) (lf 129757741613220) (lf 129757741613220)) (node (lf 3359067) (lf 8191237165519779430438) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 119856096296984) (lf 1122439) (lf 1122439)) (node (lf 130303739076749) (lf 1008900880973791272) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 8855392024062220468288) (lf 6376005711) (lf 6376005711)) (node (lf 1657386792662171696) (lf 107761535320076) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14027071633) (lf 1080963975187660854) (lf 14027071633) (lf 14027071633)) (node (lf 12013838485) (lf 1117018059967332392) (lf 12013838485) (lf 12013838485)) (node (lf 14295916693) (lf 1117009263874195540) (lf 14295916693) (lf 14295916693)) (node (lf 1933532) (lf 90170020102166) (lf 1933532) (lf 1933532))) (node (node (lf 6241394701) (lf 1026940571136852058) (lf 6241394701) (lf 6241394701)) (node (lf 12953575607) (lf 9150593961442522431532) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 765696606900404250) (lf 14967070927) (lf 14967070927)) (node (lf 3375405) (lf 7305703374689027883040) (lf 3375405) (lf 3375405))) (node (node (lf 15369347237) (lf 900822184887795736) (lf 15369347237) (lf 15369347237)) (node (lf 56630151028807) (lf 9150639002936354357302) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071983720075411622) (lf 6494019600652427411464) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506533) (lf 855785096081817648) (lf 3506533) (lf 3506533)))) (node (node (node (lf 106507) (lf 105562444922920) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1116992771199516712) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 9150593972437638709312) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 6272586620770541846548) (lf 1007715) (lf 1007715))) (node (node (lf 14161240211) (lf 954868683179196480) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 9150404810258172526636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711950537) (lf 9150639019429028773972) (lf 16711950537) (lf 16711950537)) (node (lf 3482023) (lf 7305793441184017317910) (lf 3482023) (lf 3482023))) (node (node (lf 10805829787) (lf 1080989264223535204) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 8855274924974350483510) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890896033) (lf 101166479269930) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277119) (lf 108862389141536) (lf 3277119) (lf 3277119))) (node (node (lf 1035927981531652230) (lf 1035933474257109016) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 8412616119798322495546) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 122054918258696) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408241) (lf 936857586492899398) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286731) (lf 3359091) (lf 15973417070) (lf 286731)) (node (lf 26940786647049) (lf 109956934729752) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 8043735281518988918842) (lf 13490512009) (lf 13490512009)) (node (lf 1062978719843958954) (lf 6272559594774731063308) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269899) (lf 9328836648) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 981886979388424232) (lf 12819226795) (lf 12819226795)) (node (lf 12396716465226540187664) (lf 8855473088855513284672) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 111830139851395718072385586) (lf 7453178241490100633620) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408787) (lf 1026926277217255488) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669479) (lf 8043618180232095678508) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644833480) (lf 1117012562409111638) (lf 16644833480) (lf 16644833480)) (node (lf 3211529) (lf 108861718052886) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 1080992562489983082) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272032) (lf 8043645207327418089526) (lf 106115624272032) (lf 106115624272032)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 828753601907441700) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3375485) (lf 122059750096976) (lf 1597587)) (node (lf 129205167055019) (lf 136347495612440) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772377291) (lf 9150566947541339553850) (lf 15772377291) (lf 15772377291)) (node (lf 1941733) (lf 7010456379322219577356) (lf 1941733) (lf 1941733))) (node (node (lf 1302667) (lf 900814492534374444) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 1008916274136809512) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178546321) (lf 1053952271081717832) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798647) (lf 96766955749396) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768341) (lf 1008916276754251848) (lf 18143619768341) (lf 18143619768341)) (node (lf 32439015923739) (lf 9150449846254446313516) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253801626) (lf 8634112174264247173210) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277079) (lf 7010501423015074758682) (lf 3277079) (lf 3277079))) (node (node (lf 123156108132496) (lf 126450682626072) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382426148) (lf 6493929528659879837704) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342673) (lf 122056797306916) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 94567328481304) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1117019159478976536) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513037) (lf 8265042170506912530496) (lf 15906513037) (lf 15906513037)) (node (lf 16175194287) (lf 6272640659568023879692) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957257) (lf 100064618528822) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 1008926169741606952) (lf 1499315) (lf 1499315)) (node (lf 981901281160872082) (lf 9150611991234194735176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007707) (lf 84672461881366) (lf 1007707) (lf 1007707))) (node (node (lf 981886983751221386) (lf 1117009264881107028) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 532541) (lf 981879282807259180) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 9150639028225121796196) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 6272631663363885400096) (lf 3162407) (lf 3162407))) (node (node (lf 15235113123) (lf 864791188308672536) (lf 15235113123) (lf 15235113123)) (node (lf 13490495621) (lf 8412724203990356328502) (lf 13490495621) (lf 13490495621)) (node (lf 13208400242012121219110) (lf 6493974564656153624584) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3318163) (lf 122056931524646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 128651921014808) (lf 40134926016521) (lf 40134926016521)) (node (lf 1062946280693858444) (lf 837769590141796392) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 1053947873035206720) (lf 6375989319) (lf 6375989319)) (node (lf 132507057660081) (lf 5903633724897170210836) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 900822189384204346) (lf 1812127763) (lf 1812127763)) (node (lf 11946721428) (lf 1117024657037197352) (lf 11946721428) (lf 11946721428)) (node (lf 14295802005) (lf 8412724220483030745172) (lf 14295802005) (lf 14295802005)) (node (lf 16510730462) (lf 828759098526138390) (lf 16510730462) (lf 16510730462))) (node (node (lf 1302559) (lf 1026943869671735392) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 8855491092258906521644) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 792721503602212896) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211569) (lf 891813892027105312) (lf 3211569) (lf 3211569))) (node (node (lf 30239321546787) (lf 1026922976333217816) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821735768159698950) (lf 8043645209526441345082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930565173323) (lf 891813890416492552) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457383) (lf 7674737344151785357360) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 108864805060676) (lf 1106053)) (node (lf 1400875) (lf 1053952271081603096) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 8855392020763685584954) (lf 14027399305) (lf 14027399305)) (node (lf 7315742821) (lf 7453151215494289850380) (lf 7315742821) (lf 7315742821))) (node (node (lf 3020038157) (lf 125353654517800) (lf 3020038157) (lf 3020038157)) (node (lf 16040583343) (lf 1116994970222805032) (lf 16040583343) (lf 16040583343)) (node (lf 15101206735) (lf 9150666030031676768320) (lf 15101206735) (lf 15101206735)) (node (lf 1859795) (lf 6272613642368306118676) (lf 1859795) (lf 1859795))) (node (node (lf 30238247673875) (lf 1053947873035026443) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925158) (lf 8633913990591875072044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1117018059967332438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 6125039693076896153626) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 1117021359777448042) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8633941017687197483062) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 76974940848136) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7010528450110397169700) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695816810634) (lf 1080983764853276696) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027415749) (lf 8855446063959214129210) (lf 14027415749) (lf 14027415749)) (node (lf 62129856929895) (lf 6051252709085342334988) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 981879286095626284) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 1117002666804314152) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167571) (lf 8412697192288196706376) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 108861583835156) (lf 16712130743) (lf 16712130743))) (node (node (lf 1261025489527685140) (lf 1035937874518523976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 94905178115550791936065562) (lf 8265042159511796252716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510321755) (lf 9150666044325327929434) (lf 6510321755) (lf 6510321755)) (node (lf 3424537) (lf 91269800181786) (lf 3424537) (lf 3424537))) (node (node (lf 123158188531856) (lf 819749693805658136) (lf 123158188531856) (lf 123158188531856)) (node (lf 55531042021443) (lf 9150539923744552026166) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497681061) (lf 7674521149379438624776) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424597) (lf 828759099599880230) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 102263909990424) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 819749693805658152) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280788394124) (lf 8855337980866691924032) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040911055) (lf 828759097855049740) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 1008906381149601846) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 1035951066443415592) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262509879364) (lf 8855491107652069310536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007677) (lf 7010483406417541988374) (lf 1007677) (lf 1007677))) (node (node (lf 6241394715) (lf 123154362794070) (lf 6241394715) (lf 6241394715)) (node (lf 35738356211743) (lf 8265123224305089069100) (lf 35738356211743) (lf 35738356211743)) (node (lf 105784551419033653416149022) (lf 9150666053121420951658) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 6272640670563140157472) (lf 3408169) (lf 3408169))) (node (node (lf 55528357437477) (lf 981884780365135896) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674949) (lf 8634103147273783115830) (lf 15369674949) (lf 15369674949)) (node (lf 127008828350631) (lf 6272631650169745866760) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 96768432144426) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 136348770959384) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449485359) (lf 100061329932328) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 8412697187890150195264) (lf 14966989007) (lf 14966989007)) (node (lf 132507124760752) (lf 7305586274501646270484) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403094675) (lf 1008908580441292858) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 7822239236948668891180) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 9150593983432754987092) (lf 65426780905495) (lf 65426780905495)) (node (lf 135255903944894) (lf 891813891356016662) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 6375612447) (lf 1080987064931844192) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 7379535399074901999670) (lf 1581121) (lf 1581121)) (node (lf 1585320401323032608) (lf 792724802137096230) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522871) (lf 104464342564896) (lf 3522871) (lf 3522871))) (node (node (lf 88858040197222780681601030) (lf 1116994970222805016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 8633941019886220738618) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261609002) (lf 104462731952136) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 122057602613296) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 7674755370644922777670) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1008922871206674456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1026922976333447226) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 7231799293808627335180) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988677) (lf 131950724382760) (lf 11610988677) (lf 11610988677)) (node (lf 62125695672361) (lf 981890277923356712) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206729) (lf 8412670170690432434248) (lf 15101206729) (lf 15101206729)) (node (lf 991349) (lf 7231844334202947633172) (lf 991349) (lf 991349))) (node (node (lf 84022336846697872777953286) (lf 1116998269764829248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 7822284272944942678060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350219) (lf 1117021358502264918) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162383) (lf 7010483408616565243930) (lf 3162383) (lf 3162383))) (node (node (lf 4362346521) (lf 102258474024984) (lf 4362346521) (lf 4362346521)) (node (lf 6644359235) (lf 900819986804178998) (lf 6644359235) (lf 6644359235)) (node (lf 15772475619) (lf 6493920521460625080328) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 7231916400593078714404) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 9059893259) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 1053965465221333016) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906463941) (lf 9150611983537613340730) (lf 15906463941) (lf 15906463941)) (node (lf 13503516619794991923246) (lf 7010483400919983849484) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695919) (lf 1116987273641295879) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 1026937269984591912) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5839151171) (lf 9150566955237920948296) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 6051225692985136201750) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1117002667811340360) (lf 1269787) (lf 1269787)) (node (lf 104466155454634) (lf 8855337969871575646252) (lf 104466155454634) (lf 104466155454634)) (node (lf 794717) (lf 9150612004428334268512) (lf 794717) (lf 794717)) (node (lf 3277083) (lf 93468823470106) (lf 3277083) (lf 3277083))) (node (node (lf 11208532131) (lf 954857684640038936) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 1035927976699150390) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129757741858980) (lf 6125012661583527231496) (lf 129757741858980) (lf 129757741858980)) (node (lf 3359063) (lf 999900283486847014) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 116557292929048) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 954857684640038952) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298741900) (lf 8265096213702441074752) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 62129856716849) (lf 12349177868) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 1035927979182309430) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 1035953265466703912) (lf 12550824083) (lf 12550824083)) (node (lf 12544308438262509764628) (lf 1026937269984608340) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 761917) (lf 87970996813846) (lf 761917) (lf 761917))) (node (node (lf 4093911061) (lf 136348502523990) (lf 4093911061) (lf 4093911061)) (node (lf 106115691405487) (lf 8412724198492798189612) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195679) (lf 720658412006014998) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 6494019613846566944800) (lf 3195179) (lf 3195179))) (node (node (lf 125905692565667) (lf 1080963973643681816) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 8855473083357955145782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 828753600028393480) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391845) (lf 7674737340853250474026) (lf 3391845) (lf 3391845)))) (node (node (node (lf 109960357789828) (lf 102263909990440) (lf 109960357789828) (lf 109960357789828)) (node (lf 4228243495) (lf 1035927976698888232) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 8486511185782886891584) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 5903651739295679725588) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1080966174479351866) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 8412535047308448284716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101239497) (lf 8634112170965712289876) (lf 15101239497) (lf 15101239497)) (node (lf 3326211) (lf 7305766419586253045782) (lf 3326211) (lf 3326211))) (node (node (lf 4228112407) (lf 1053967666190827620) (lf 4228112407) (lf 4228112407)) (node (lf 11806208975238779502624) (lf 8264979114614571089974) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15101321377) (lf 11141029926) (lf 15101321377) (lf 15101321377)) (node (lf 3473723) (lf 107762877497376) (lf 3473723) (lf 3473723))) (node (node (lf 819750800901554310) (lf 981890277923356696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 900822185827434554) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900137643) (lf 111059801817096) (lf 130307900137643) (lf 130307900137643)) (node (lf 3285391) (lf 891820490707484740) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 114362497499206) (lf 1204363)) (node (lf 102815948431523) (lf 119852807929880) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698537163) (lf 8412697184591615311930) (lf 14698537163) (lf 14698537163)) (node (lf 15906726061) (lf 6125012663782550487052) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 819749699509993516) (lf 1187975) (lf 1187975)) (node (lf 62125695639569) (lf 1080969471201902632) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101206673) (lf 9150539933640156676168) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 87970862596116) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871553228934) (lf 109960223178824) (lf 86871553228934) (lf 86871553228934)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 9150593986731289870426) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 6125057707475405668378) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919787536) (lf 5771690008) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 8486403093894271664182) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 7674512142180183867400) (lf 15772442787) (lf 15772442787)) (node (lf 3195211) (lf 104464611000356) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 123154362793995) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1053967664244621336) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832771269) (lf 9150666026733141884986) (lf 14832771269) (lf 14832771269)) (node (lf 132507192090799) (lf 7674566187574735667212) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2214731789) (lf 864791193341919286) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 125351037157416) (lf 3959873587) (lf 3959873587)) (node (lf 14295916739) (lf 8855446071655795523656) (lf 14295916739) (lf 14295916739)) (node (lf 25233924212) (lf 828747003898052630) (lf 25233924212) (lf 25233924212))) (node (node (lf 120409073868947) (lf 981901276328181844) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362575931) (lf 8412670155297269645356) (lf 4362575931) (lf 4362575931)) (node (lf 1810651) (lf 9150639026026098540640) (lf 1810651) (lf 1810651)) (node (lf 3490077) (lf 7305793443383040573466) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 1026915279751708696) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 8265123229802647207990) (lf 15369543875) (lf 15369543875)) (node (lf 1892455) (lf 84671522357256) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 107763280150566) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 123154362794008) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1026915279751708712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 9150539929242110165056) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792661942320) (lf 7674737324360576057356) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027202705) (lf 1080963975456096310) (lf 14027202705) (lf 14027202705)) (node (lf 12416491669) (lf 1053968763756265512) (lf 12416491669) (lf 12416491669)) (node (lf 121510330785989) (lf 8265123246295321624660) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577847519) (lf 6494001593950499291158) (lf 16577847519) (lf 16577847519))) (node (node (lf 10478164998020239933460) (lf 1035947770391609434) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12953575599) (lf 8634103141776224976940) (lf 12953575599) (lf 12953575599)) (node (lf 14967070879) (lf 101165405528090) (lf 14967070879) (lf 14967070879)) (node (lf 3391789) (lf 7453277327278972731424) (lf 3391789) (lf 3391789))) (node (node (lf 15369281669) (lf 954865381221548056) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 9150666024534118629430) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 93467615510536) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539301) (lf 891813893100847152) (lf 3539301) (lf 3539301)))) (node (node (node (lf 221195) (lf 109960223064104) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 864793387331960872) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8634103152771341254720) (lf 1712209) (lf 1712209)) (node (lf 1007699) (lf 828747003763834900) (lf 1007699) (lf 1007699))) (node (node (lf 7748434236364146507923) (lf 105562176667712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 7084387488397454164012) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354475966664) (lf 9150666041026793046100) (lf 136354475966664) (lf 136354475966664)) (node (lf 3514795) (lf 7674728322658879438870) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 1117018061242564708) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 9150422830154240180278) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101206689) (lf 101166881873968) (lf 15101206689) (lf 15101206689)) (node (lf 3350935) (lf 7674755349754201849888) (lf 3350935) (lf 3350935))) (node (node (lf 8486322024707295297670) (lf 1053947873035026456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142137864) (lf 8633977048683239768122) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 129207851638955) (lf 130851011411976) (lf 129207851638955) (lf 129207851638955)) (node (lf 3441009) (lf 13289062470) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286739) (lf 3391859) (lf 7674737351848366751806) (lf 286739)) (node (lf 1333091880732508196) (lf 981894675969933336) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027399365) (lf 8265096210403906191418) (lf 14027399365) (lf 14027399365)) (node (lf 1071985919098699946) (lf 828743704692031500) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1400971) (lf 119856096297000) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1008908577555300392) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771728) (lf 9150620994035402981440) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 7674539170375017906196) (lf 2023651) (lf 2023651))) (node (node (lf 14295408773) (lf 1035933476472012864) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 8264979109117012951084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1117015860944044118) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 114359276273686) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 1080992562758418538) (lf 12819095703) (lf 12819095703)) (node (lf 106115624206496) (lf 8265006136212335362102) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806339) (lf 5682227753418909384712) (lf 6778806339) (lf 6778806339)) (node (lf 3506497) (lf 7305658340891777351716) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 1008926169741606936) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314800843) (lf 8412724206189379584058) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 7231817308207136849932) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 954857688331354156) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 1026930672914726952) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353681) (lf 1080973869248593992) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 999900282278887444) (lf 7986667575) (lf 7986667575))) (node (node (lf 13745439023113) (lf 1008916277022687304) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 7822320301741961707564) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990912328639266970) (lf 9150621008329054142554) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293463) (lf 90170288537626) (lf 3293463) (lf 3293463))) (node (node (lf 123158188531870) (lf 128649974317080) (lf 123158188531870) (lf 123158188531870)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076771388835266596) (lf 828744803935240200) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342675) (lf 130852890460196) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221601413) (lf 100064618266648) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1080992560946429976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832672909) (lf 8412616123096857378880) (lf 14832672909) (lf 14832672909)) (node (lf 16040943847) (lf 91268860657676) (lf 16040943847) (lf 16040943847))) (node (node (lf 5436088337) (lf 100064886964278) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 1080983764853276712) (lf 1532083) (lf 1532083)) (node (lf 1744981) (lf 8634112164368642523208) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 6125039690877872898070) (lf 1007675) (lf 1007675))) (node (node (lf 2214813717) (lf 1117009265149542484) (lf 2214813717) (lf 2214813717)) (node (lf 499757) (lf 1008900880974135340) (lf 499757) (lf 499757)) (node (lf 53332690034775) (lf 9150666049822886068324) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 6493992592248802672672) (lf 3211559) (lf 3211559))) (node (node (lf 8338730055520019054755) (lf 900819985864507416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 8855446061760190873654) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400238163494748198) (lf 828750301493461000) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342687) (lf 130853024677926) (lf 3342687) (lf 3342687)))) (node (node (node (lf 40134926082057) (lf 128652189450264) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719403) (lf 864791188308672552) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 1080969471202082880) (lf 7449731143) (lf 7449731143)) (node (lf 132507124990160) (lf 6124994653782087483412) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5570224147) (lf 954865384912748602) (lf 5570224147) (lf 5570224147)) (node (lf 12349374612) (lf 6863008545114027376684) (lf 12349374612) (lf 12349374612)) (node (lf 990909030104334484) (lf 8486511196778003169364) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16510730430) (lf 7674638250666331865110) (lf 16510730430) (lf 16510730430))) (node (node (lf 2214846491) (lf 1035951068658057312) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 9150638997438796218412) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348640) (lf 101165808132128) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3359031) (lf 999900283084193824) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 1035930175722176536) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007083520195) (lf 8265006138411358617658) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930565173291) (lf 936849886690279432) (lf 59930565173291) (lf 59930565173291)) (node (lf 3539303) (lf 108863462883376) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 8191291225207982391364) (lf 1138821)) (node (lf 58827831877675) (lf 1080973869248479256) (lf 58827831877675) (lf 58827831877675)) (node (lf 936859236700815496) (lf 9150539925943575281722) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742765) (lf 81373255860236) (lf 7315742765) (lf 7315742765))) (node (node (lf 3020005381) (lf 126452897726504) (lf 3020005381) (lf 3020005381)) (node (lf 1450033) (lf 900825483422728232) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 954873077937373256) (lf 16174948559) (lf 16174948559)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763))) (node (node (lf 30238650343447) (lf 1053947875249963072) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 8855274919476792344620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 1080990361923141718) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178765) (lf 6272613645666841002010) (lf 3178765) (lf 3178765))) (node (node (lf 2214846489) (lf 1117024658312331376) (lf 2214846489) (lf 2214846489)) (node (lf 5570601027) (lf 8855301946572114755638) (lf 5570601027) (lf 5570601027)) (node (lf 15772459235) (lf 5534689829625983565832) (lf 15772459235) (lf 15772459235)) (node (lf 3227973) (lf 93469494558756) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 8633913990596238000266) (lf 1117012562409111576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832771275) (lf 9150593969139103825978) (lf 14832771275) (lf 14832771275)) (node (lf 62129856929839) (lf 6125039685380314759180) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695879) (lf 1008900883591462956) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 116554004594728) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107603027) (lf 8486484168583169130568) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 114359142055956) (lf 2023655) (lf 2023655))) (node (node (lf 1261021641035644936) (lf 1053952273028038728) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015911276699) (lf 8412616112101741101100) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 8486529217773582450784) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 6494019610548032061466) (lf 3473689) (lf 3473689))) (node (node (lf 2617548835) (lf 837764092583575576) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 981884780365398070) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 82472499068936) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473749) (lf 7305703377987562766374) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7231862348606289805445) (lf 105562176487448) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 837764092583575592) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963874826322060) (lf 9150485886046581620800) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040911023) (lf 7010555458514021908492) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 1008906381418037302) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1053965465221333032) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262509879316) (lf 9150639012831959007304) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958525) (lf 7231844335302459260950) (lf 958525) (lf 958525))) (node (node (lf 1812111373) (lf 128652189450326) (lf 1812111373) (lf 1812111373)) (node (lf 34638576148527) (lf 8634058105779951190060) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 9127763976) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457321) (lf 6494001599448057430048) (lf 3457321) (lf 3457321))) (node (node (lf 55528088969221) (lf 1008906378532012056) (lf 55528088969221) (lf 55528088969221)) (node (lf 14295801989) (lf 8855464076158700388406) (lf 14295801989) (lf 14295801989)) (node (lf 135805726941383) (lf 828752500516749320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3514795) (lf 909828291207708714) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 94567328481320) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 981884780365135912) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 8855419045659984740416) (lf 16040730831) (lf 16040730831)) (node (lf 132506990543024) (lf 7453160227091591118868) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12013707411) (lf 1026922978950807610) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 819749695953223724) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104422856248672326) (lf 8634103163766457532500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162371) (lf 936849887629803542) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 7822257256844736544822) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321437) (lf 855775196920397862) (lf 15101321437) (lf 15101321437)) (node (lf 3359035) (lf 7305793446681575456800) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 900825483422728216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177416278150) (lf 8855301948771138011194) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 109412288167125515646877738) (lf 8191237149027105013768) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 130853695766576) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 8191264204709729747014) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1026937269984591896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175256455500754599946) (lf 1080966172667199546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 7674521151578461880332) (lf 16175177963) (lf 16175177963))) (node (node (lf 774698310208405636) (lf 136348502523944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 1008911876090232872) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948553) (lf 8486457146985404858440) (lf 16174948553) (lf 16174948553)) (node (lf 958565) (lf 7305631310497920057364) (lf 958565) (lf 958565))) (node (node (lf 84023517438318590189256710) (lf 1116998270033264704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526455) (lf 864785692227010604) (lf 12953526455) (lf 12953526455)) (node (lf 122610379350171) (lf 1117024657037197398) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211535) (lf 7231844337501482516506) (lf 3211535) (lf 3211535))) (node (node (lf 6509830169) (lf 105557411561496) (lf 6509830169) (lf 6509830169)) (node (lf 13356277955) (lf 8043681236124437119030) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 828743704423596040) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 96768029491236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 9060024331) (lf 4630683653) (lf 4630683653)) (node (lf 33538393350187) (lf 1080987063388209176) (lf 33538393350187) (lf 33538393350187)) (node (lf 13624713357) (lf 9150620990736868098106) (lf 13624713357) (lf 13624713357)) (node (lf 132507192090855) (lf 7231844329804901122060) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7600842271574581133446) (lf 1116987274916986924) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 1080980466318344232) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5839151123) (lf 8412724213885960978504) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161204) (lf 6125012669280108625942) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6107389979) (lf 1117002668079775816) (lf 6107389979) (lf 6107389979)) (node (lf 104466155454618) (lf 9150485875051465343020) (lf 104466155454618) (lf 104466155454618)) (node (lf 761941) (lf 8855473106447699329120) (lf 761941) (lf 761941)) (node (lf 3375389) (lf 828759098794573850) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 94563771711512) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 1053942375477067830) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909249589412) (lf 6272586614173472079880) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408215) (lf 12349390886) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 9060401176) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 94563771711528) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 8412670166292385923136) (lf 5436465227) (lf 5436465227)) (node (lf 62129722499121) (lf 7674701295563557027852) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14026940553) (lf 1053942377423388726) (lf 14026940553) (lf 14026940553)) (node (lf 12416606373) (lf 1053967664244621352) (lf 12416606373) (lf 12416606373)) (node (lf 14832804051) (lf 1053958868151484500) (lf 14832804051) (lf 14832804051)) (node (lf 14020074998952721350716) (lf 6272631657866327261206) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 6241394709) (lf 136348770959446) (lf 6241394709) (lf 6241394709)) (node (lf 106115691405471) (lf 8634085127377715462188) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321423) (lf 101165137043478) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 93469226123296) (lf 3244331) (lf 3244331))) (node (node (lf 15369281699) (lf 1116992771199516696) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 9150620988537844842550) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 7305658325498614562824) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424613) (lf 108863060230186) (lf 3424613) (lf 3424613)))) (node (node (node (lf 109960827576454) (lf 105557411561479) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 1053942375476805672) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 8634085138372831739968) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 6051225691885624573972) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1116994971498381370) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 8633895976193365557292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950549) (lf 9150621005030519259220) (lf 16711950549) (lf 16711950549)) (node (lf 3350935) (lf 8191210135125922136086) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 1053967666459263076) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 8412553067204515938358) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305041) (lf 11141079078) (lf 15101305041) (lf 15101305041)) (node (lf 3506491) (lf 7453376406470775062560) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583015338118) (lf 1008911876090232856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 8043681238323460374586) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 8191291192222633558024) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342703) (lf 936856486981271620) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 122059079008326) (lf 1335435)) (node (lf 129204227498147) (lf 123151745466392) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772278987) (lf 8486484160886587736122) (lf 15772278987) (lf 15772278987)) (node (lf 16175177957) (lf 6272586616372495335436) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 837764098019508268) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1116998268757737512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16174948497) (lf 981894675970048072) (lf 16174948497) (lf 16174948497)) (node (lf 8121147479) (lf 90169885884436) (lf 8121147479) (lf 8121147479))) (node (node (lf 100065692762246) (lf 981894675969933319) (lf 100065692762246) (lf 100065692762246)) (node (lf 136352328261814) (lf 8486367059599694495788) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 8634103167064992415834) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 6272631660065350516762) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454623) (lf 119852807553048) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 8633977046484216512566) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 81372987424776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244363) (lf 7674737337554715590692) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074084997) (lf 9060024344) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 1080989262411497496) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906513093) (lf 7822320312737077985344) (lf 15906513093) (lf 15906513093)) (node (lf 16175194343) (lf 6272631652368769122316) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 128649974693928) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 8486529204579442917448) (lf 14295916691) (lf 14295916691)) (node (lf 16712130745) (lf 7010456384819777716246) (lf 16712130745) (lf 16712130745))) (node (node (lf 837756402512576650) (lf 1008922873824018516) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124077) (lf 8634031084182186917932) (lf 4094124077) (lf 4094124077)) (node (lf 15101305045) (lf 9150666047623862812768) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 107762474844186) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 1053936877918584856) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 8412697182392592056374) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808365639) (lf 6051252706886319079432) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440987) (lf 7674737338654227218470) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 123154631229464) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 1053936877918584872) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 981890277923536960) (lf 5302214727) (lf 5302214727)) (node (lf 1657386792527724592) (lf 108861046964236) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 7674638256168252833928) (lf 1116992772206690358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12349489316) (lf 1117019159478976552) (lf 12349489316) (lf 12349489316)) (node (lf 117112149942421) (lf 8412697198885266473044) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577847487) (lf 828753600967917590) (lf 16577847487) (lf 16577847487))) (node (node (lf 10478164998020239933452) (lf 1053962168901124186) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 12953575583) (lf 8855464070661142249516) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 999883787524096026) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 8191147090228696973344) (lf 3457325) (lf 3457325))) (node (node (lf 1026915284114751620) (lf 102260353220632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 7379562422871689527354) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 828759097586614280) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359079) (lf 12349472816) (lf 3359079) (lf 3359079)))) (node (node (node (lf 352267) (lf 116557292929064) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 900822184887795752) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192777) (lf 8855464081656258527296) (lf 62128917192777) (lf 62128917192777)) (node (lf 1007667) (lf 7010456383720266088468) (lf 1007667) (lf 1007667))) (node (node (lf 1220629) (lf 981890280943468608) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 7379535393577343860780) (lf 105015777091751) (lf 105015777091751)) (node (lf 15034122440) (lf 1008926169741606998) (lf 15034122440) (lf 15034122440)) (node (lf 3547567) (lf 8191237156723686408214) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 1053968765970890854) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 7379562420672666271798) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 11812118576) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375425) (lf 114359947362336) (lf 3375425) (lf 3375425))) (node (node (lf 26940786663461) (lf 1080969471201902616) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 8855337977568157040698) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071986469458690250) (lf 5534689831825006821388) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3457393) (lf 13557497930) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p31539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f602f81fc83f3017c0fc41f780be07da0fdc05f03f508c604382308453021c114422b810e08aa116c0870459413e043904e845f021c1175053810e414a091c05d024501de02d8076812f020c04b411d80ba0472039c05b00e540f6042903c828302140a0413f810a04fa0a2c08502890fb603083ec87df01841f7502b873e41d23a9c05f2055085e3a98216a1bb017486e512d8b3600a287ac0eb023f017408f475f90021d7a74cc0c321e9048602e81209c77077c706c6250db51d960668083012e411c0d247558c52097a39ac7350292051c70647359c76053c74c471b8eca1d5201dc03b019641a209cc07d02710d4e38d835287e315e436d421980c20fc209cc1390e6a0862895c61d04c11d6631c86ea8e6b1d6439a51298d121ba2842c03f2109449e24b844aa24b038c0928114a24702140c290f0a24310142eb511f836a077a828c08720a1447602d803f00e5446e01f906aa1e3037423680b68f4343c4048479780a602043cb87a0a1e743cc0ce479d8f26208c3ce50eb855602da874c0d90349026604c90e9022d10ae044842aa1b7017c13e80b689070fec241400385de000a403c0a3056d1f1601580908f471c1c3ab47a188ae014c1c883f907c51c6638c8098890b1e8424247198e321c1c036471d8e3a02623bdc0530252045a3a5c7070f451c5638a80988e371c6c04c47279052201c342470b80a608040178068800f04a4060820304d2000e029870b0f8a1d2c0f680070006436a385c0530e161c9c875471b8e361fd43bd50e18016026487086f0a23301740c4811c8f1f20443c750f1a1e2026238bc7170131416e04c848320b61c5288bc2810ccd44568868378a227033c15750e3836a438a888c52d0966151c28850cf80be433a10ac07f0429443e1a1829306f11dc64148770a1e71c8c3a047598fea1d6212bc083019e095c879510d902e1e0a37bc6f70f49442e0e482e4a21309f40fa46b98d72441e36b88151052209a3a7c8010e9d01be04f80ab00dd1aee34a84af0a5e1aea37ec6fd0f61433e13e90ce8f7b20a43de510585360dc240bc819102d420618b83848f5720a43d547538ea6420414f476f86e21c06380876ea2070e24872c0cd21c9440623780b6a1df032c87750d3813e0294869411b80ba061c180811aa1ff20843a9474990221d22383c8110e0d43d602b820321e943f602a809921d2046287dc8330edd43e606d857d035543de01e8070a1eb00b4034471190461c4282ac6850dae415440250d98d0a43643e950f3808a025a878c71510421c3a877c0830076025a3cbc7970def026437b871ca1db1c6404c479590221e52875c069000204523b2c8230ec901be01e806ea1cf439c04c472390221c8a874c72310221c62873c71b0e4a0452872c08321a51c7e410871ea1ab01a404c90d50e05438e144805f05fe07d23a2c8210e891e464108790a1c3208c38b4143810a050a86fc09f055d4376075811aa1b70454034871f10421c0a86cc8331009435e04390d6a0e7022483947eb90521faa86bc28504591d8e14f80990ec643564108714a1a7010c04b50d180be0a24867c1b503e901d602d8074a19b017c14481b503ed1ffe32d86fb8df61ffa204c04108111db631f86e68dff1bfc3b641c1837e070434946bb899e1ec435d86fd8dfa2072865c535032e159a864c69d0d6d431e09b815ca14342843b746f9902e1be43c18370a18b1a8c1ee84eea18343042b550c3858a0b82860c7cd0dfa1e1c1b950bf8daa0dca3bfd07700511c06380877ea17b159c34c84ad0f961eb426750bb83d63d3a85cc29b16bd42de0db804503bd42d63bf876790661d9a859c7ab10521f22858c53d0db542be2569098a15b044417b50ab83d60bd2404c8090d0942a624f866aa14f1cec3d6c8190f59429635486e68e631bf439850a38f821f3c3bb47bb90661eea850c8331025427e06c82aea13b144434287bf103220223dac7a9055b20cc3da42a5855a0a9405b509b838a0a1c11550998d4e04442785097850a08a284ac2830455424e2a18625079a112a848c61b211f14f4212844aa11b205c40c87caa1171a6425684cc837306e40db833aa1130cdc19d8087036e0a14115508786b20cda842c05b01aa01ba841c08908e20e7c215508190421d8a83fc0a3016606921f5c06107d501c602d80d300e11c963fa8724a0fb0b1c16f507b815202bc01450798dae1f5c40c882aa0ef06e40dd8692a0eb018423883eaa0e711cc21550718c4218a45af506f81e21312836c54108a141ae069906980b601ba833c0eb021141962a08454835b027405581a8834f06b404f81a6a0c718a436d5061856e02c40d4505f81b20ad282ec4830f22416e41087a08af715ec36d457182fe06942b886da8813016c06b840900e1416636b8371104e20a43c0505783ba075c014505590662092829c5f320a30a1c116504f837a08a2826c6950d721694825c8150fab20a43ea5049848e1b5c3af88011059411e31490458a821b6a821c52d0a21410624884a3016d40fe34a869f0d7540f607d8140a0771a3434485dd0bae0a2c0fa46bd8d2a1af281cc6950d421aea81bc34506822fba81ac345068e2c8a819c4bd097e00a2818c60f15c140be30982970cbd40b636382bd06960cf4193502b837a0a0c0fe5029852e184c123502783d6081a35bc6950d6d) (ReplayFast.packedGroup 6 0x1adc40a92418faa1f3c33d85a49cff39fc0a98e249c13051c0a48e08a0cf0a0c0de81f689bb036492081b522121acc13e81df055e0acc30f858d0b660dfc16286db0d260b8418784dd20cd490613e9238a47f19d434084eea47b183c107880f21f60c9a0e1c1c3038a1a4a91dc693038a0cea91cc1b503ed48de06c8381055d48d60c18331027d48ce06c923182fa02da917c541086a1b6a916c0d902fe02da915c47907dd48a60db8228a44f00949019225a0660422911c61123f948862c2904ca43f16a490ed04b0d6d486e026913aa433482405b80850675441e34a90390686441a90bc343052e416290ad19d0bd9484e32d87ed8df6206a17dc7ad0fd90bce179867905f548462e981fca41f09fc1b5520d84fe0aba905c7cd104d48260438285016d481e14481f48133015404c47a38f460852902c1b30429480e2cb871b8d661a4a14fc267053e1c6c10a52018c4a16e28ffc18101e6048a15cc18306620a141b542b18572028415850bd8daa42f28fec5830b4947ee25684cea3f31df43e951f78a7e1b6a8fac0ed027d47ce1e185b2a3e31ce43e451ef86320c3a8f6c31d071147ae30b86daa3d31f5c3f651e78c3e19ba8f2c68f0b71478e3d88826a3c314b42b351a18c1a46828efc7ab0faa168c34084cca3bb12ec27351db83b60b928ecc2c705c9475e16282e2a3ab0f342dc51d38f5a1dca8e8c58f0bfd473e29e84250a41473639e8826a397423435b51c98b2600a28e3c7b1103a1ada8e2c7ad099d470e40a86b6a383164c2c88028a37f12ec29051bd8d1214828ddc5390db546e62a08820a1d70a8c87551918a5e46428dbc645016d46d68868372a367182436d51b185520e1a39bd0fb0e6d46be1108600a35b14ac36d473b8e761cfc40b91ab8dae19cc35b51a98442469e1638334a34b0aa433551a3836e08aa8d0c08100fe17ba8cfc6b7233b205c3f6415f8332057a8cdd09b232e1efa8ccc773232f205c35b519588da129c05b45ef8b0a17ba8c9c4750ca146462578512800b43b400281eea31f020c06680b69e7714f42934ef7872e10041f547a78fca1e9a761c42b073241920b9cec302de05ca761cec31d7e05dc79d4ec382ea05c40bc8ec282e705cc0b88ef6a31b1c443c9470f8e3e1c3a8c5c5950bfd4626140866308de19428c3c017028146160c080f3027d460e3148452a303146c81e517f82ea0bbc08a517d81da05ec09f517b83be0b241705135817e00d4048512d8c3244d2811c13f028603ec2905017830e047280ac59d2259173e2e7845b08ca40522e7d02308b2405a2e4c5c90b9e1a4a8bcc663056d45de2cf8692a2eb03640d15173881a01da8b8c6b10dc945be1d183a10d2545b62a0844aa05340a4193516b8c861b928b4c74903d9459e16282dea2cb1c0c22d8714a2c7062409151618c3618128afd0b506e1457632486e4a2b703543b25159801e41a28abc58f0b65455630b91538c72180a8a8c4430db5453e05881a2a29b199436d514b84b21b6a8a4c18b06d5451e2a186daa28b188436d514386ae02da8a0c68f05c143c613f818b21e144fe08480ef05bd44f61c583e0a2770e6c1ea513988ee086289bc47707dd44d62c78604a26703ac08e5131881601d2897c3d50c4a41b2892c46b07d5444616b869284b7096c36d50dda1f6203a830c6250895410e83b81de890b1c5424250298ef21a127bbc18b0abd20be417836a90670b1c19d483188b23dda417c28d0dc920b61c583e29057061c86e48298f121b5a412c4a10cdd208e24b866e9043186c36d4301860220660c38120842f01fc11a81b1042d0e7636b878906e506a62a081a887370e741cd86929023034c3b2c03d20d10c4e021876486170c2c3458312842f099c10b47a180f61e823cbc45f0f2d120e062848290130364830480182d244923bdc1690ef5001e0b480068f8b01ec3e2406d80a601b2034c05300d101ae029806a8bdf1b0c2f745ed8d8617b22f5c6c30bd5143e362850e8b4f1a5c2d341ed80ae07b2048c07b01210f8e02c83e28833020420c43e180b20f821f2c05907c907be02b81ee8233015408c411780aa045a08ac0550229105e040841689a31a6426844d58d321352269c69909a5133e34c84ce864f1b1c19345138d8a144a288c6c50a211fde3629042865b1b1c196432b8d8e0caa194c6c70651133634c84cc8fe70d0c81445a98d2e16a22d1c6970b45169634b85a48fdf206440447e390321f8a3dcc8190f711e6640c87988ed720643b5472d90321cb23ebc8190fad1f3e41488248ebb20a43ae473990521ce2379c8110de51c5641087148ddf2084377479b90421fca3c5c8210f351e263c587888ef31e2c3bc47618f161d823a8c78b0ea11cfe3c5873e8e671e2c39947cd8f9e1f323e0c7cf0f811ec63e787b08e7b1f3c39e47e990021fba3f2c8010fc91f6640087d88deb20cc37a47df90661fa23bec8330fbd12e63be84b88feb1df43fb47c78efa1f1a3d2c77d0f491d0e3fa87428de3208c37846d790621b5a413c82f0dad209641386d6901f209436b480d905a1b5a405c82b0dad1a164078684900b203434247a790161a1237ac8050d0912e63d384b880171bd400546f38de6002a378c6f100151bbe377800aa213017c884509b8d8a444284bc087213542560439094a0eb021c84b50718c4a41c20fac05f03e9)) (q (ReplayFast.packedGroup 6 0x53c7094dcd8106021c154926a91df182430e862711e6496c47747358112020c043825d04c60a3c1bd83810552182430e8e051b6a23d447987350bd2196a6e1c325113e2216041808705ba18a41314325863a255c19288b91b1621d435086950112021c1a3888511da14d481c88150f9e1b0c479912d11de07349214d8b8112021c307861511e644b447748858d42221447488878a7238c2442d0450a621b141a388818c123a32420ce8902923802192d249064a221442088811c423812440c00f07020df48358881026e38444434841814a026c6c582dd108238126c5cd8b014e007c0fa8233001e021c0428f1f1f06370c6e68f8a9b8702140438f1f014e48dc71f4d8b814e007c0fa82330106021c7128e411b16374c72282051f5248dc0a48f4c9b17029c04180870402376c6c592370292370a720c09b22b1389604380851e6937361018dcd20d638fa708c0a5013614ec29c8eb5034a3812442c3252492029c00f81f504660224041800f010e083c442837b246e390489681df1c220c8c72c823d1f393846119801f001e077c05381f501060214708887311a607347934e119c2208f475b8f249c23384470e82ef1c49390646c8db71b6a38862a18eb49b6b020c042926f1cfd22161078325063a255c00f833f046602240078087110a0e1c1a48e411c4236d40ef912d11b21a8415e91990651390610786d91b6e150c72048d58d421a7446a4e4184663ad47884db78a7a4982442c0a5013621062a081a4864b4924119800f064a0e041be906b108222047108e751b692206053801f03ea021c0428eb91e523cbc7998db705de39ea420c00f20d60df41c080a7003e07d40438e411c9e3b5c4208ddb1ba608147d44841811202144398841026e221c29385251b66221425585451d7622026edc20103fe376a76bc0a7003e07d40438f831f163b5c6e68e7b840621ca727c00f003e08cc71d4e4186fa0e0411980830646393c73a8e409c9f08f411a8e4e9ceb003c00f8e3a864b492418e89571cf639d4192833f0d8e08cc4109145130e381409b8eb51b66256446585351e410c964108233041e0c8c1928f8d0112021493085271b661a4475a82e49f1b02240078087003e077c896886711b238d4088894e9ceb08cc04d8089001e021c00f80851f1a083c7c98e211b6a077c16e912d20d2219c4b581971d6639d40938db09f2708cc053809b1f253e3605382330136020c04380851c3e3e3478f82451e5e3e4e8a282b29f1b0b747024e218106021411e82351c41390672082391f253d161078d5a9e3b0224041849b08a139ee18e8957067e1b1c36d86091e3a39ec7028531041e186c46c8f218d423a3634a86b89cf70c744ab86db1e3a2084718895f041e3812718c089010a154c2924e05810e39ec7028149029e3a32702ce7b0106021c70281471c6138fe04180871c7e05247a24f1d9d6a36cc04d8765003e0b7405381f51e4221cc053801f03ea08cc04d86250c36188446982b31e393c8675a8db301361d9416e82bd04661a54053809b0c4a186c31082b3070e0d247c68f1d12b63c844bb4f8d8d2a221c4498f218a62498a78ec087039a36d4930820f1f1637341018f829e2302240078087003e497a76bcf8d1dae0bbc7c14db38112021429d8db29bff398c6ff81491cc9368635390ac92af492447b8da1026e258429e88f72492368409b896111c2022404285250a4e255c2a284ab0976251c4368ebb8a6e1a9c088810309e21ed42674eb5803a003c0844dbb895e133a6dac083010e021470d8f1f04723c826d9c4bb0a4d3686044800f010e007c0428db5046636846d982dd03be44b44c6820f1e660df473d4db39b4236d4053801f03ea226404d8083001e021c042886d20d236ec70d8f251d6a3c7c6d9823906f60df40948f109b7702240438085039a25f4896898d041e36dc1008f289b4336d447080a7013602240078087003e021475d81f511323adc0e6897d225a41a44c68da1041e3ca26dac34111c20af445b8db51b753ade78e82ef1d6936d645b88e1014e026c041800f010e007c042886d1d7609741c0906903ea22646d08f0d1b6a04a475b4da185de36841008eb49d77029c00f81f511c2020c04282dd1d760e04937d26f05de398c75981531c213aee44c809b001e41a4436808512ae044475b8da104063aea6ddc09b0106003c043808506521dcc3eb886d1b76098412e86090c4e18740e4897d24b626326ddc37b07023afc8348f15025236ea937c083010a3c3473c81531c39437640686fb0cb1356e3638087010a0cb46ad90dca4db187436d526b8c460982787c60f041e0cb42f687758fd21dd23ffc7ff101939ee0418087010a387c78781531cf549a63f485eca4cf0984053809b056d49960ed8262a4c71b1c19f923ca4c304dc4af51538112021c8a9525fa25a18140ef925d8d1e0b924c3d25d130e184c458525d8c16183c459525b8b0a1692929c6c7247939fe04180851c13382473f4e9386921ba271ac6a124a538267048e93029e38d292cc7710ed139fe73f8f14a4af09641595255810602147898e2302a639f2929c2f70d6e1bfc40f52518f62207481c524f826e4374194524d8112021c307861511b244b4469524b8dfa133a924c01d014a048a715c153028e38aa923c6fb101947168e2880aa48b478c26652438d2a) (ReplayFast.packedGroup 6 0x393411f8fc8915b01c445388f5064a22e444f9249014e026c00f88ad10e9216e298853710b522b614a81f5056622ae7728fad05de3f6a453c32500e20b0c47b86951172227c6c5896b11da40e4453881511561f3c04180871fa608fc72a48ab8d86384c47948a78a6614b442dc8e71b6623a22b4c5450ad1211634a85350d711cd67e98e5504723f7a03cc7a9055a13c2038d24900f21cd4038885b11560224041801d001e021427b8109114e2114256810302223aec7318e6f1bfe151428685790a4a22b242dc32510b604dc00e800f09ee13ec08492550af215f404480830042003c897844c90b70cfc19288c710b6083c46584f70a82370a465c089010a257c4a78db30a72149429389430a8a12ac75d886690b70074007885b0a7e15e40848e04918f0d2435483850aea1ba242dc2bd064e1dcc3d68e31129613dc49e885b118714dc08191fa80e31cd403c80710a82230c7188960918722dc4b5898f0c260cfc15e81370a6246e47a2898c8e6b01c41618079057a1cd44b88543118620844c648c39b66258429688b70c1e083c6d98961067e04dc6ad473580e20b0c45b833f12e201e415e86c7064a251c34c853312ca1cd44c78613101a1fa4463898d041e498c1a488cb13061abc373862b0bda16042c2897d0c4a263c4b880a90136230c8f984a8918702240418087089e230c1e1847f126d232e352858920a9231e04480870c3618142c0859520aa1a944c1473580e20b0c4a389710a6622dc03c83250112020c310873508a214f44b081371c22233a39ac621128e259429988b7067e0af40448087092e231c896898d041e232c3d4873521f61624193898306921db6357876c9197133426783ab01fe45042d94735841e1a6419f82bd0d8e1ebc3d487e921f61bd446583270d361cd2463c899126e251c45b8021001e007c4be83d503be0ebc46348cb8c56083c30788cb0bd925960448085095612bc79d8960919f384c4c648cb8b1218fc4c148c7839a3e62461c20f1fa122c607f84ce9073160c34b90548c5f194437245e58d561b02294c39121c1105600f81f485870c94120c6a90d810236159838880f31b1c1928089010a227419f924d00f2233c04688cb1b66230c34c8533104e1ec4463824123f6151407f852905831a4417042418d8e493419f85330d32209c3d884ad011e063426780ff028e4952047d20b0acd023609b88cf0a5a141c44e924d067e1b1c05480a5010a157c463909b0a8e1f046af882680f30c940468541026e090444e4071864a49242f288b100e2233c4b28079011b221c4654079918614dc926833f0d2a1b1c09b84af101e1eec3ef91910a22118409b88c30a6e493441c833f010601e4043808512d6150446e8dc311b2083c20a8e1f1d72356c046808f02ee1a0c16182c10bda1bc4317871692d715046e949659b6614fc46581370483021c0428f31041e208446c4071a4920c942f288b112ca36cc038824123ee2562120c695014e020c043801f010a14c409b82bd067e1b1c7988e231d7a090436b877906520bbc0fa8f2a80e317949248325057a0cfc34a86c70106003c042860900e214c409b86d71ab6388c75e8779047208f41948f371e460d24177838509ba3caa038d249064a22c44b28db3057a02a4010800f12b225ac42d84f50afa252c49183eb00e204447768da707f23bba4b5c325070a0d246d98e3510b604444a549658bca22c44b2896b130e250470085311c493806107860f057a0cfc71f8d5a930f0cfc3078e0092d722c44b28987104225aa4c3c965130e370c4a14e3f826e3896718893c930f17944b2833f0d8e14dc71286a10d2a374c4c386b89c4b25946e1c089010e44b40418021001e186c6e14e218c561baa709c61722a525962f288b10a8214ac36c82bd0d420cfc34a86c70112021c4a0853d12b212bc09b8e1112d644b430289650b02185482a4e11857a0cfc3078f44900b2014703c7b1099936de35a850092f7187c36d4977902a40e2458c5350bca0cfc34a86c7064a22c46db86a10d6e20543e786090c26183c30a897b22a625da6dbc5350d2a49346dac7cf12af205435e48b18112021c8968535067e1a543638083010a22c481c88150f9e182430786db1b6e3cc41208e2291630224043912d11b2083c7e948858c561cd61a486e68bcb0c9444e8735114e14dc1a082bd0d421b1c2f245e79d2239f40a48e068bcb1a5404480870d6e20543e78609110a1c9c2c08605116217942f38fce910b022404284ab095e3cec4564735913a0c949248db3115a021442281371d7a04444554325a4920c744ab83250e6a221444e8db506821a8436391b31c22229c6d988ad0a623a32708c3411c0314dc35086c71d19374e3108f1c9b87114c228849507a936d63508db50a86229a6dac52b238e211408191fb1155221604180871b860a3c1bd8db5110a374c36388d30c220d0470085370a62230c6d988ca9c031a5474687cf0d361fec32d862b0dcd22166e180a7003e07d44424ddb8106021c6e9c62724c936d6053801f03ea373446e888586f60e0444283239c0a39fc1918db49b87020c04388ef8c52098239ac31d12ae22e435091c3064a227c6e19249063a255c45c86a1014e020c043801f010a1f540fa88750d6e206c3a786fb0e6a07244778261051e0dec1c082071cfe36d41778dff028e))) (q (q (ReplayFast.packedGroup 6 0x438278fc3f907f63fd278ec611011d0c6e356831b0d813c46030805b203e3bbe1fc8dfa9daf0c741204eb78c4e1b6a748c85d08fe21a273fc6ad063225ca73dc29b06f1375e030805f00b6375c7c382051f5d39d6466896703d622226acc83f1ab2211a738c61b0ca139be2a188209cb3393c72c8d9700ba016c735c1251b4d396602e8e4f00b6371a727ce4f025204ac7354e4f9d22049c7654e45824e3bba720c4e30db538fe0948f669c6302bc04e862109513896444819b10f138460ff8de09c0b23340cd88ba9c03016c6e54dff825204ac7394dd3924a214c0cd88f89b870bbc7b64d8b825204ac7384d7b929a066c47e47b580c2017c31f85de8ad709043da831d0ad535764b083d49ab307ac4314c17887a1b6a2b5cc170ad635640ca819910b935664818197109d15ae055809d035602bc02d8f7f095235642b588f91ab6213a6accd5d10b915ae7bf856b0fa21e246ac4d5d80b624946adc0671b95356602f805b1b963d4c6ad820306ee198c687c3492149305e055809d035620fc4448879033615ac3e887891efe222443c883f033602ac04e81ab015e12a4310831910e20d141b99147107e017c02e8017001a21fc08481031d160bbc73247b5848213e43da883f1106222443f84ad063a21e40cd856b0f961ee484c831910e11ed63da831d0632343c6ac8c169a1f1aa405780ad01564294372836b1a1e157a60bc31d0632357402f805d00b6305c6d78dfb1bc237643718ded06de0bbc45d4c1780be305c3718fed1abf080c7e24c1780ba357c1018ee91fc604a460b4d5f80be01747708fb11f7204a41b7884e9abb02ac04e81ab015e02b47c0855f1a1e0dac8528d591ab7017c02d893c9ab302b404e9178927b24f46e54d0f802e00341638d0f02120b92687c6a900c2017c68786e30bbe42c400680191ab21a4c28d833b04aa077c30c90889ab3006c00680190b5a077c30e859e9a1f1aa48528335066e145c28d86db0d2609542f9909699b3017c02e8361059a0c523dac06100b6103c18c87b4927f215449f819b11f51ed61d58cd91106222443f887113021a9c29984ad09e21ed42664cd98d5202b404e8cd91a1e356430f866f063a076c1574d598036005c00c86210db60b5c333853d0c7218fc26291769a1f02b404e805f00b637e47e182031fd60c7415b4cd980be016c6fc8fc304023e8a60bc2ef108d261e030805d00b63bb46f281291ec9260e431885307ba215a4c0c83f11060444438497f840608047c8497d8c4e076c8f282de92e7017c02e82c5062125c631385ba92cb08046fc496180c2017c4afc58d0bb9254e030805b1bca080c7ee494f80be01741ad830a8bfb17ec2fe85d6929742d41b949478d1a1a440e34181830204723cfc04122611e3e20b83b30f1e1e7a4a1c5950c0d24f67b082031ea523d635886e691e707040fa48e9874e1a4a473c0f7024504660ba811891ab46d435e47778a6e040c1b984cf0f5a1e0a33cc1a1093a15fa283c69d0d3e1a8434d8bb912a2254c68785071a0614e42a986e90dca227c1a4836706d20d84315864d0c8e319c60b80b71a260cf43bb86d10cf212ec29b8cd88cf319e433a85230a4204d420883290eea17aa3bbc5390d3e19e433986b50d2a48f45a487770c121834685849d012611541e683c30a051dde33c86730cea1b5c40787790fbe0ca42f5813508221492283c69d0d3e343c3508bb90cf21a6c33b869511aa319c283834906ce0da41b08c17067a239c2a28777182d239e4a989510d361b94315864d0c8e02dc2988d130cf219cc33a923d169218a447348dd901a1fa42f54777826e0ca43bb87c10a621442283c69f0cea1a6c33c86a10d3a23546338d0f12a625445dc86e90dce15642ab862b0c9e191c05b88e9182e0b34283895312a20cd405b849d11e608ac049862911b923ce01181f1023a0c52474cd13067a239c3148b49026e3c3a473c49d1a26141c09b8f0f1692024c46ecec320d923565dc8d0f06b6227c2ac86e70c9e155c4a98951016e068484048d380be07dc00f80b6919f14c436282bd026e4272465c63f118f1abc37248b9807a01d2456c3af114f16142d1489f8d620d6c3744899875e477a44ac6810996169a449c42508a522462c685b2911b0b2c08282e490eb18b42c485ea87730ee41e5802890b7044477940e5864a0904072423f8fba1d4410340e5814e007c0fa80711b9a0c9407288dd112a04e44c040e580e2373419280890106021c11f80e510b644b430e8605111a098413186030b02184414781c90c56196c16185a490b7224405480a711261944316900481cb23540388dcd064a02a40538089010e03947e98fff0d6e20543ea885b0ca225fc2f4900490b702240418087225a1874302897304c6160430881c90b490396053801f03ea01c46e6832501520224043813901ca1944896885b0c22234a072c0a7003e07d409c80e52009216e07280890106021c896861d11a60984131828f0392196c91182c38fae1ff2072c089010e18ac31680e511b108fe053801f03ea0c944c188e1113204e60f58fb681cb1874301407180e20b0c47b88a7064a22e43509249115a0d2435b885b0d421a5444f8d8b010e021440a88130ece08fc3e786c50cfe1b0c6bd8d591aba0bd413781b302de039409c423f91ea227c053809b0106021c43a82b3052a) (ReplayFast.packedGroup 6 0x15f40d243f187e20e0441d4d9da01a0fec80e483b815a02743d1c6210c520ad21f8c38107e106a6055809d03510fc61f881ac8007000c0308f7a864315846ce40039b5213bc004812b018202ac04e806100be017400b800d02a6051c41d8fbf1e0639747a08169012e04fc11983210006095c1278f9f1faa1c2c0d7826f0f45000e00b80ab027e0c8402e80611e06017c7df8fe51b5a3a6410180030e06401c87f9235240a3f5241dc00909de0fec41d815300c2397c04e800d012e18a40558017216205026d6c061002e09a413a826f1fc248d47e5483b828e0184702883b1e7936a60048dad1b6236a26ddc72301c620040f286f29b5301846d44db187e638c48a84dad80c200241768da982a6397a176c54105d936762b18db09b3301fc0d986f09a9f16cc1f2c68d09cd026640d86b68013026400483e507e638c402d8efb1b3d0f961f2809900c2016c6f986619be20fd46fc400981320f94030805b001237cc02d8df100b619842be8dca8cc30fd46dd40098132018402d80091be50bb622286da801302641f2866105da1b6c2a2818d0afe11140b6805d00b636bc6c680bd0011198600b800d0aee14fc08486608e93017402d8da907ea36b2330c05b1b323672004c07b07ca026417684eb1e2211943a4805b00a2353c6cf8d511be23ac41fa8df90db618244aa80091bfa19844a886bd0fda1962788c05b002e003427b81091b3d1d2604c805f00b6376204cc06100be02643a48fc09dff15dc36d47498e9202640308ead1df739047944eb1802e003427181088e931d241fd809907e6018402e8f05203a37bc7bd8129015a0274030883f040608047f38fa10cca495a6fbc245012137be2be8e308e930f9404c806120191bde40d86bc813337bc03383f907ee0bb41f2805d01321d2477e409987ee0f9437b83f707ca02642be8def02523dd204ccdef07ee0f9402e809902523c0204cc0991ee937be17683e507ee1bdc6f2c4eb10ad1bde02e8f0087cb0f9437b47c780ba016c0b681771b451bde37b87c69077111c71447c78f8e3aba37bc83b00b60fe46cf44878dee121a2a7c54f0e3920ee03083e51d5907b60d781ec8f8f10f438ac43f0db5153e3e3854e813302ac04e81a480031194028817709d620ec061820304d21c5404c8703000201a23a4c4eb1105177e0ba800287b709a40d782450f4202441ed87130e9207ba1c9c16903390bb66d8805b07260bb42b98dfa85db0e4c176805b0bbe37946fb83f507ca37ba6f2c2ed1b620e4c2ef83f30ade37941fa805b0db637c4272856a9bcb0e4c6ddc05b1bf133663588cd88bbf0e4c277c05b00c237ca1cac52f1b750e4e6d882ed00c201741c983fb07ee3ca427b839520363c0c2ba8f79025221ac42b869f0d6e204c15684ef0966154c42c439580c215cc80f439385da36c41ca85730ade0e4c79484f709ca215c36d886b2022182434f83f90d6e205440987d5055a48fc2d1862510c115ae00d800d0c4a0f521f2c4e51e510e560308017001a0f941ca900a87cb0fcc1fc83e50aee15ac27290128ad7404c00d800d1c1a0f521f2c017001a0e548074393802e00341c9839589ca04221c9c06100ba0e4c1fc900b1df615d46f243938726403c77e857502523dc21c9c5730afa3bfc0948f7285e3188c36d42ed8bbe0fcc2b583f907ee3abc7558eb10ae63c42004c5c104ee43b43ca83e500120e541c990fd05e20bb435b8f4d8dea204a7a2ce310db53cd62c2860d0b493cce2c685b49c2338446ec4f29802e00340844f198b06168a788ce31182d177e0308eac8bb7177c34385da9d5300ac86a4e919ff20fdc7fe4e3987ee3fda714c4490db538167028f19029e38e2702c153028e38a26f2c1291edd374e21285fe8f6b1abc3da4db187e601e428244178722105a6c9c0ab230d361e29d86da9b0b361c6c98d85029236426c3cd871b12053c6d84d8782a6051c6c34d7b89c21b6a49fcf1f1bc9223e02d8dea8ad7016c6cf40799d22223c03c893f022215ac27c8ea88ad701e4748893f02223c4409381290ad611f4030805b09fe103c1d58dd31af639fc4604d7b895a13443d587c91af5374e73f88cc9af714cc2b3493f9e223a4403c81270252223c2b5847d00c2016c48e894d09f2103c49c83ab0a66159c85984d480f33c4444780ab1dae027474881ab0ad611f4030805b1c0a3ca46e9812b09f2103c49f83ab1af61a9c256807909a13ca602e8ed49c0b02ac76b809d1d2206ac02e8e051da93c4679880ab1dae027474881ab00b63c440888d7b1b953c460558ed7013a06ac7008ed71d22381673f8e04911f02ac76b809d1d2206ac2b5806100be017478886a91e5238046bd8f310222381444785dd0bbe1a3c37183149e63017402d8dae9e53018402e83f91e0a04a47bd488f815602740d580611e623ca4441888f1c4a0f747bd4f29815602740d580671c02066c6bd896700c2016c7944f3180c2016c43c88fd120e019c794c3dd1be53a462b58f290d523b5c055809d10ba06ac74887b5109e017c73f8d5903323d4a794ced70ad611f4030805b10ba213c42984f9081e215c42a83ab095a14cc26687ab0f9206642b34f258c3e16ca791c2a907113aa673f88be9b3718847484d9980c236641fc83fb1d513666030805b1b360fd46cc4e5980ba016c72c4ebb895a3aea086c10f021a)) (q (ReplayFast.packedGroup 6 0x3ec83d842a9ef7027c7bd4f8b833206545184f87822238d27c1c42b08d211527c0d1cb0acd3dee0a080a3004a10aa7b9c34b1c613dc6001893491f3000c47c492f800624ba35cc69f0d713dbe13d82309ecf18446da4f45893202da7a0d1150d6d17be30685ee9e7b1f7c3fc43a7874e10aa798c3610d621bb2788c6af0b1a1782787c7b10fb53c0e35785e090eb1a748cf88749dfb0f0c4484db186b236c2769c58d1da53bee02c87a09dd7037415b4ed38d56175a760d06f0d253ac6354916a9d3341a42074e918c1a31ca35dc1030d7539c641483749cbb423435e4e5b8f9a1e242b6865706f139161ee85c29c770ebc8454e31a36a40e2714c4970786103a70bd1e90b4938563058d469c03065c4fc4df7850e19b248cc003123137be0cc815c9bcb0a1c3344ddd833215b48f8815c9b7706f414182309b631bac37486af0bf5367635486e8930b066464649799a9a18446a2497592ea182c306897892eb25d430889848e771a5439d4d9b867e3c3a3cbc0c50f2d1c1634f87048cc311f433043f186820fc2016c61d0059366602b8d98915b183445648938a7a224a6c9c27f2465208e3108822833b06140ce418181e6060243ac60b10e935761459210982f14cc8fd47c581761f124c1c61923a125860c29180911f17e484b483b8506413a41ac4771ded200634583348f170a3c1c346fd8dfa40fa17fc6c10bb2175c14482ff08ee3bdc2db877b836a07d23a4c35b11e91d060e6861523f909f613e81fa8e4b06d40fc47238c22168a390c68f0bb91c7e2c786190b691c5e30d86008e27197c3f686bc8e170b1c19b45fb88ea0a1c2fd86508e0f2cfc3098cf88e0b12b4279466187f236722efc6b30b1a175a2b5c0d5056d13be19d824d211113b6161865a888306dc0ef442d8976148a20cc18523e90fc629890c687b71a4c1cd83d98b3200a2190c39722490bb60de909484b745c41b540478c36166c21185fe805b088412f401b808e025a004c07700ea028c00a83ea800b02bc05686211ce1000e02e805b000a000c055809d005a002400d81a51b45006e02e801b10763b5200dc3f900ba02ac04e81a51da50026016805d000a000c00483f304b60fdc1fc801b06423d14176432180ba14f46c98321087a38540a48ec086430174176c1531c2d006e17684470886006a176c3f700ba0bb42208f0085db38a400d402d800a000c004802d04b60fdc2bb857d00ba1b6c176843f1d9e054c70a425b800a3cc2016c0051e62000c002805d07f23c1a00dc05d0e920fdc1fc8efc800b000c01683f707f2006c0029010822f15bc36d400590760024016812700060fcc00283208123150c2734005801200b4093800307ee006c071805f00a215cc2bb8f7504b63eec0028091022d096e004802d024e3794001402d8006002412d81250036016c330847d0059096e00183f304b60c861ec850484b7006c001805b0cc2215c2b984eb1bf507963129044806714bc25784cc803700cc004825b0036049c016c05b1bf220ec6e5401b8006079400d84f707b1006e01681e50d7e0fcc001801b001a0c820f2c3f303c9096e1f9825b0ac2141412d85610012049400183d99bca01e212dc009024a00b400183f30036003442e825b0d7e13dc190cd5d1305096e1f98009024a079643585030066000c1f9806100be215c1e6898309da21842ed862b0d6e206c37d87b510d2184432c41e38d5e2582019c00900660494190885d0a82000c1fc805b02a638a46c640338066000c1fc805b07b2177c6c641778e8e07ba019c00307f20024071802d0066078c12d81e51c0215d405f808b00f611641fc847d015a017c02d8051003241b4314861b045637646fa8ddd1dde0e441378d9902ee1c5a0f2c4e1001a00641ec81ad07021b6c6cd86291c7602fc1fc805f00b601446ec8de103ca37421ecc3f91c01096e21a80031af6078a0f2c1af04d207fc6fb83db0e26043c8b441e387e60fe42b5808b07e20fcc2b5847d0156027483681a51c0106a6905856c833b14740a0411782a6396a048c56102d20304056809d001a110404887230e4a1d04384819d0e160db404b849b056e096c7ca4091822e404a002c1690182038c74c820304d21c0c383871f0e8a1dec1ee83d9000901963e68786805b002407f802d1cb2016c00183f300ba01946d383f707f23bac7228def182d01960168009024e223a016c05b1bd600b4032883e805b000c1fc802d200101a68a581de805b0184748802d085a3ffa016c0030122002402f8fb71d323f7c3858f9b00ba3bcc071802d00d20fcc028808108be0e440f1872122fe3fcc0d48f69100205a46dd81e721d906a6057809d0afa0dfc25481a92299078e02e8ef300be3edc056809d00a21bc46cc81e503c63f4c873824d02d205d41578f6906fe3fca048c00307f2002401680ad00c2017c02e805100321c0c382878b0e223a447db8ef32002038c21684411ffe395422f8391083202446cc85e3046608ac7e943f188661b6a08bc17709d6045a001c0611ffa0024277800310760fc22efc0ab013a06942bc8e2887e30fc46d88127106a177c1be81ad0aea049c030805f00a23f0480e8fe7203e09a40628e9902ee45922efcdb100c2017c7e0901d1fce402413480c50406177a6d8c06100ba3c126d6c0ab013a068a6d4c29706860de241dc0ab013a) (ReplayFast.packedGroup 6 0xa240fb501f8a66498a7c2c4210895377e968906d19c5373e3ef85ec92ff377c6e7897f1f0903de07b86929ddf407c777902485a30b241658028859f0b3c1684ddfa5fa377a168c2d100514c2e7d784eb1db93f8e7f18ded04063ee2984cdaf09d637ca983cee909d63f9a43ec00310f94c1614581f6a6070b9c17282c5063d4c0644682e5059200a297fc4cd006612b467f52fd840a07fc6ea52fb86960cf471852f99bd63f7c1018fb69f5b076c1324ddf9f5a25fc6ef52f7895a3042077c0ef01e21a4a97ac6ab0bb94bce44488cd0272259a8a1c1db0b710d561aa91429d871144761841b20e54bc621886daa5df12bc297926ea5db468c8d352eb98822dfc08889eea5d32e344fe811118c94b9e00188a4a5cb0e5c1f652e38b0a17aa970c35906694b7e25784ad1a054b7618f82de98bf12bc2568c5ea5b71a5c7b34e458c5a391292dd27d24b54b660e684eca4df49bc40752d7892a140a96ac5c105e5436686c92228c8b0d8c32286e6a5a7488c64352d1895e12cc66d52cf8c5a08da8cfc363233e0cd2966c49d091a02da965c6950d710f662cb83d8a24f18841e09126a5931a8482752c783924b0a962c3bb09cd413e2c2860d209d4b0e11d85a4a583013427352bf82223b2a910c60d24412ebe34f86a1175d4ac625992b0a017402c3e952bd8c2a18345b352bb852e1be295cc63f119619a48788666a56f1eec3fb46f78392412a11dc7d90ded08de30a8697046e1f3c4078f930ff61f7c32d8235255508de11b87fb0faa1fac92d823b25554ad60e6904ba0961af25a7c6150c1a2d3a959c62b0bd92cfe30a860d167d412e825925a84871f543d5925b0486133a958c6a70222151c6d852af863e41f26d8cdb10a21409e3ee8751204d13b6306829b09da496a93ec7dd0faa1e243fd837124fa196a956cd9d2536157a91fc29315650b0e36981cd24b60b0c11b4f3d9e7a4aaa70bc6ad06321b02121c0ff221508de2c2865b046e090c70b92aa96bf0a5c1a1923e96bb2d74305860f0c1a2d7a955c5850bd948ee91d9114a0f31b0c83c88a6a5531d843ee52a78a6614b464852a586860a5c817928906e14a8e14b92170f9e454e1a487fb22a64292934c80d0b0a49a2950c29b1ec14a7e2c486a50c5a4a760f585c4a537429423d8d9ca533156c20e85249b6336c4278529788e6157a7a2c47511d210aa245c48b1e894a5601384c4a5270d8c8528287234d134e94984d2a0ab1a9c82a47bf89661efa949c7af0fb2229a58ccb19039a2a523dfc5470f7e426a948c66f210a103a947d16f04314a3634b8f92a5170a2c479501b8d86183c80d4db58d2a36d2944c6fb0f09466e34f919aa50f0a4c81342ff8b1a0bfa942c5451fa14a0e05a828725011c4e14d8712a503157c375527f8d5e1b9a93ec62b1a1d49ee1a49279841a469a3f6c7ed0cbd49de14a865aa4eb0a543895273852e1ffa938c319218549be3dd8510a4d71514932c3491b39426625985472131498614b865a8ff30eac7f643cb879616da3bec77d0ff1495e14b9256a4bf06d42ee5257852a2a5a3abc1c904951bce32184930ccd08560d886f30eae085292ac1b7234949362c685b6a48b187c2dd523f83360de291ec54523011fde25787f68e37163438d5215a42a1ada383c7070c16183c5a04f4d9e9a432291bc295048d48d6299852f1a3948ce149837090a7000c429521da3be0cd2908c52d19c5482e23984751fa148162c4862d0bd947ce19b8339010e477a8f8c085010e0ce28f2c0a30abd478e2a38d16a3bf0b4c16a802897071adc350869f1705474605a80a305653e767ce9180a3970d641c251c98d8a1b0c69551b58d8a1b0c5e051ab903e46aa7c1cf8308a5469613d822aa33f0a1c3734bb18d3e1a845d851998abe11ec3735191816a157a8c3c335111e1a4a8c0c3590dd12d468c08d290c1e2d428c0c60b0c262d3a8a6d14d0c1e182c5b4517f8c16183c5ac51798bba17648b8c47907d53bf63128efca2d30b341b08336a2cb0b341b08334a2b31f3c3c08378a2a718ac32d5151a1de103a8a6cd4d0c262d9a1edc6af07b540360cb808e8f7f1efc3dc90989b631ee43df4d439b6240325aecd430c2618445ae4d439a8618545b24def8a6a37ba6eec5351bb91cee39d815ca2971acc8a0c5990d2544c60678096a25f14d42988d1ca22f019c099511586760cdc142822aa1ff18848a350fd8756139a876c53518f5404e3069012a1cf14ec25d804d0092139a86ac29320b1431e30f8666a167188c8d250ad8a6214d466e46f98df21ada84ec60d243a229a84bc6150f9d425670388a6a11b0ebc4568e079c0e1f6a840c4af20db12b4682506b8fae1e0a827c1cd2099406e1a18826a027183c58e500f894219b2806c3591001402e25686f49f533ea43ed500782760d9489485229fff160c34e904c9fef16ec2da83d123913fd688b866e9fdb1a649224fe1826a05727eec49b0afd3f6e3d9873302593f5624b86669fa706548874fd18d521b92474c3a511d13f3e09a85229f9712ac2674fbf83320e727ddc28f04bd057e39f878903320d1419d8335026a0d240af837501160a3c1304fa98f6213527d0c46908ea19aa7cfc4c3027a148a7cec68b210d3e661b086b10dd13e568f184d4900320043744f938d8616143068f91a0f2169246ec6c30b0a183446e4f8d874a)))) (q (q (q (ReplayFast.packedGroup 6 0x217490f810d05210a764b681e312c613a4175862b00be017473f82c50d6625bc1888317236a240a148c28f039207fc6eb410d92da0bac31586110d421adc40d86fb0cb2196c14e800309d216f441e8459021a0e2c82e83e2821b0a4414e86a10d6e204c3b388150faa184490f85a30396073c0ff86830b0e043417c41e383c613a22dfc58d00c2017c97a44e98b7e25bc02f805d1cfe233473a885d09d23b822dfc96d12ce0bac05780ad0ca218ac34e80030d6e249440d86fb0b7e240c14d865b0c12184c30888af12c60f0c2c791428b7f0bac4b3869d0d6e206c3f2862b129e39d42e288130ece233434182f910ba2334274c11112990bae9138fef00be1a5492089670d3a1adc40a88130ece1d244668e75250a0bac17a82bd11d60d647dc42eb92da18b44b48fef0e92233405780ab06921b9c94086eb0d0e2534175861d0db614542ff42eb92da02b404e806100be017415988af052a3ebc76e8d6d0b7e13a41758726a50b1d2473a805f1f8d46be30e91aea483017c03085da9fdf017c03085db12da240c14d809d015a0adc7f78966a44f25bc94280789fdf018402f8fef1fce17047d851d5867a0dc24a7c317129d46d630886bd0536484a893c61f218b0f1c44850ad8ba64c126f7c3451bdd11862a28460a12f185c98c4f1d8c1a4b8a761c53d25312f4e30692aa9783150c8934bab8a6e42b2453c60d114d236631291d49127186c44948818c4e4c7a35dc027244d043602a810c889f1a5c78e42ff8d560bfa226c44f0db21132018c3fb006201aa35cc03f0efd197634b909688eb1a5c92042a78d720a9c1a08b78854f1ae423a865d0e9a2f041538bdb13a60d141a38b8d15ee0d648d38bb7070e1a7c12886db0d7614fc5d546b98a8211d432e874d178214c45db82a717b646d434a86db0c121ae23d6c6fd099d1d3629c932e854f197423a82a70a1f15042bf42a78f5a2e3432e888109f62e7c27b8bab176e12b428787b70e9a274c23a88d911ae15142ac8557218a02dc5e98a7700ce29dc354831d070a0e2437182ff051e0a9c5e6820b039a2bda3d6c5410f5a0d0c99b47ad93a6065427b8bab0cba11d42a0857f0aa62f0429791b5176e12b434c89d30206133c3d987ad0e7e058c0458ec30c12202a440c8810c9e2f4c9a68bb70aa62f0425985450cba13ec27b8b9f1756143c3db90c491034d345db8553178212cc2a280b50d521974852828909f613dc5cf8bab0a1e1edc8628bd30bb617642cb83ea90070654853465d892a126c5cf8bd9176e22049a58b8d0cba1ff440187b90f124cfc99d934d0a8a154c5e084b3218a2f4c32790a514ee0d24882534d8d521b941468d9ca67f220446b88d9259a15649a58b8d1b3a0d945bc833d06921974401878913a606541b9465da6962e3444086a909362f6423e85730dca18ac99f865ca697220424e848d11b2235c99885731b3922065db849b17b21274246854108fa11d446c88d717b640fc40d86fb2692197c147888126620e1a440cbdb176e40fc40d86fb11022e329a4c54123654d1e01e8072a68b1abc32786e68fdb1fb435b5343853641629a0d1890dd54cf6465863f0eda43c43345061a5721db2440cbd9205e4cda3bbc2cb05c1143e23a87ab0f7a15042bf85450aa62f0429780330a1e0eac1d7841120c22f3223ac9d3267a2f6c2ba8bb709ee2eac2568475171a22043748349031a0d143bb533f853629da99ec8810aea1ba423a8349171a0d140c688d488eb22042ba84750dd14cee19e929316f14ce60d09330910322045c685790d5e2f4c3548bdb26722f641788af7031a432440f8789221e29da99cc6a917b622045c6869b0af2063435b881f0f1236a499bd06315ed471e1a1829706e9220623a8bb70d522f6c3578bd30d1615e444085450aa62f048da84b30a621a5486486db102a18243de87cf0a220d0409a833716f122065db86a917b6274c0cf81a10d5e2f4c34d868b0d1215e40c688d911ae1bac8db90c9102a1b6c30491c70bf614845e091b50a623a34440834716f22bdc7ce8255028203b417251c78d522f6c34a868b0d1215e4304833516f21b1c1a087cf0a6214dc5e08bab0a42148c917917d09cd46de32191b69fc3471c8fd447593a606840c688d911ae0d649988b790aae11d4344869b0d522edc5ed88810a5614c45e0841d0a4122061a086c711022eac08190a723f62f043d985390a461cfc7f048818a7e220436d447586b22de41a086c711ae23640d093310aae274c0cf818d0dca193423a8bd30af2408c2928bc10a62429c5d584f70db62edc5ed86090d463a32853c531095e040c26790a707e14cd61c19333850248b2998c35f06ba02da997c5530afd4cb60cc85350acd0a861328263054208c2995c04100e94ca6300883b0bc14c3e98782b2a64f020c04484528a4f02140448526a64b0d2c1b853238b220efc2d94da5825604946d253218d1e1a1c18745d18ba21a4a98fc59303aa16d298ec26304ca0a8c1184e6b858a480a31ec63d261e19aa727c20f048d365e7278dc71cd6365a98dc3bf097a139a98cc6370c014c5e042808706754c560c58336a627026c05382aea6231a248bc530d816a4c32987c27b0502180286fc0b121bd4c3605182aea5fb0b1c17045cf956607ac673446188c2173a931c2850461405e1889017061941b61a19232a04b) (ReplayFast.packedGroup 6 0x221679d84190a410c1e31489bb0c3628d478b8a310d5e0c1c92d8a39249607248b3907d05be273c4f182bb0d420cfc10786b7102a1dc43f58327110a2f4a92dc3070c5226ec30d8a3521e228dc31b8f1714621abc42f80511342073414a8f350fba1d8472789e32526496c1a3927d13ed496e8e58359230241fc91683829c9f0cfc72743078c5226ec30d8a3521e228dc31b8f1714620c1c51c831d134227dc92b81cd0686496a183cf171462186c51a85850c5226ec31b8306a4cb22141b8524b9e2e28c430d8a350b0a18dc9614307a1e64b0a0e0c6930bc207041835241a58e2232913c62b0cb145ce36383411d1945b632385d6860f0a2418381f4a1e3217c02890f0a1e707344d050f18c42418284bc1cd1f1308ec79a46379e2e28c442f80510c1218543068611137628d451b85950c8e18dc21688cb0eda107c0c5920921d642a278bc58d0c4a16cc1e68efd09fd3c4e32387489d7f44248678e9785920b7a74ac2b11d17189c0ed8f329d0b189c2da42ffa14a0bfc7e84e83858a0b1c4e789e3067a4c92740c63f0c3e4cf43334e7d88f64cca73cc6471fa139b623d84732315398e0c293149c231abc32385d891d707ac4754dab9b5638446e84dab9b56080c1008f969b573e241028fb080ab014c02a80591b5538de0ff8dd89c673f4487890a49c3b14e40a0419d8c3a088419c83350d1e03e40ce86048e2b165484b47099c3a1c2438a4e278c4a16ea711c0ed01e2148a70fc49b22d918de31b918a9c3b054c38a4e0b82a6051c70e4e038ca211ec3744db1850e08c26d2c6a503d60a62235c46b07dd1dbe816834b0edd365e7cd8fdf03fe3eda6c8d3310dd1362e34c85370f9d2e565ca814f028e38da5cace2702a63c5a3cbc7971c151d0e3a18e02926b3a040a48e948f2f3a5c0a48e828e8739e40a48e8a8e2b38cc0a38e228e13053c7894415882a02da2d5c2031c8d0c160fd81f7060a07021ffc1c304510e4e0c1833120450c8629f8714853f05ac75f415987fe0c82035c02b00d5010629f80410db5037e3098611165d010621f8040817b1a8434f8b948083054c0a480410116063429f857f09ea13dc26c84e5017a1b6c0ac8a11126a06343a6855701be0a7a0acc041031a14fc2bf883509ca13dc05e86db0c1205640ad83ab07260f3430d8a4114921a5c83c43938292054c6d281811b3e04a46c583f91cd902f629f86db031a14fc27284d909ea15fc41a81530292010404580bd0e9a15642ab829f0282005c06f429f853e063c41a818d1d063a1c6c88d9722320624011802501ea186c1ad86b106061a4c1d38e091cf216ac2cf8e8504ea16f43cb40bd90a615140a9815b029202f4045818d06da15843a680df1b2236940158a0500d6281c34f8709096636c43a1839281bf155c2ac874d028605041ac862900460b5419a861b010a469406f4da59d063a1c1fc8d9086ab0af4194429f853e060473e40df81be0d541c34d95830a04fa0c4c189024135b66b68da51b29365e73181291b210a7e0c68d968083010427a807480fb01fc03e8e1e836306c411a829e822b05a487981148ec701fc13382350ec53fc67d982ef1fe10a0e06b9172837b06f414181f4a43f1dec01f91e1814241a2238c0d3035501ce090811f013e0044039439f88e20e7c10c51d58332065c4f9496d8c3225b26ccc05500ae0be20bbcd9902ed470e2128f3aa36b14e42a98522a2870a2c0fd50a38a8e47827d0c535011d1e9e3d385c28c773e8431d85fea0bb10a42905011862e430a7f7c5311f730d043e74faf862e459a0f4c5850fb21fa40f485a49ebf428c2884f5b8f9e023c3c0854524ca0dca73fc69724d139d63638197068206a22e0c5c11ff939ce82281a49c7f18846f4c62905611c6602987189baf07040fc486f810e020c12e886e8723117c1c883e0845b08b411481c50bfd35b609581291cd125be7af8f5b09d63b224b6c58f0c0125a631c8668885b18e430040c38a7610b2036c0c300d9259e2ca91ae92c73bc471f8de891e31b1c36188f0929b04dc84d4925815e02b430e86230ca1039e07380e3099d240e05780ad0be21942475c2bd05e92336030805b0862103a457c3f7202122261e38f2490bb018402f8fb309d63ed241ec127024a372a3e3c5371d19043615d86f480a32224028896f1cfe04322c3c05d1ce50436086805112de253403c8545119a2174088854f119639d22a7c05f00ba3b82274d24b0d6d0a6615e834b05e90a4630687d50fd647f40f4cbd30392083412f40518522259c34e91c300062494086805103d20aa441141e9821a1f5400189250522259c030805b115e1d04714896280a304340018925015a027402882af1045014614889670d3a1adc40f878910361f94481810d107a018402f805d00b60144274862b0c7225a42c485c50b8639d40f48cd90d6223ac19e82c5062a0d24371837106e60a64101818d1bf61f1c98484650a9d13a608686230522259c34e86b50d6e207c3c4890300be19a414784e9063e4bca274ccd911ea23ac1a491d487c7188c154866885d70444770429d8d26136c17242918f6a04320f1c6b312e504364b680ad013a017414e88cd021a25bc4a68241063a217448182b702220a6c774410d853a2334001892512da078c4b1861105d618ac030805b0d421adc40d86fb0cb6196423e840f0756)) (q (ReplayFast.packedGroup 6 0x40441c18385061a012426e4e438a6e390a725c297238e4a2432d4e4382064712122c2451ca6390c11a8e4aa6bf12548325297830a4a5a9aec0b103ed4d6e1548382a40b182c90253598c5a19629abc6270b714d561a1865c88131024842866e844f00a42ce82271ec54bbe08390e723b13d8e21291609ebb076408382e49eab065414b8f5d1ec617a47aa52358a6e14d46765211a46a484467644538896114c918c0d1012d3f36362869925dd1d6e309862d0b121d6a7c7c28d246109161228fcd047a3e5a122c24504723e3a841c44d0c52420c29e8454a6a715fc28053518a2e05029a7c5730a0920b622c83f510594d2e2c785b8a68f1874132510181ba440299ec46d0ae6157a07cc0f901f64cf299fc33704614cf62e685d50d2517462e585d0a6771b9434385fe80db080c03651018502440299bc3f522794cd619e876ea667070c11851198a7e139a38cc0c50e3111e623c821881ef03d407b40d580b6035405b40f381e6446204cc473013130863618c208e13012408445e78e12179a610c6c50d8e3082997c13b0e153e6e7cd8fb7040237aa992c33b03060cd22d5ce530b56363298fc1850a2e050a98cc2831b554c5698c93149b873b546e18f52a633065c0ca8a96a62b26840cc8996a60b3a946cf82031d414bd607c813ea5e7035c9a34df187f20fd46f852e381aa01da4bbc6171c2618e44bb8fd10cce15142b98078a58f06641f85253867a0af41a592529f93083c7e452b3867e083c14b876ea53b189494e52ab904e1cf40ae52a9895e040c26750a1a0724284816496b8c3e47da4acc9591b6614dc29a896b1281256629a853112d6256294ec543079a4c9a738c33d1ce1485e041808722553f563108fd49e17029c04d87a30db5237634b88dc9287022404389429b9f1a2c34785d68eb7393c1078dcf0eb53a2630992169cef43ec8164841908239da716ce2d1e16053c744452988be14a2717c53506821b1c0cc91589c0b053c71747979c0a1e5a94dc0a7014a01c41b547218d161c8294cc4e507a920ce0438085106545b6357859522d93fde3128ff6a50b1a2c16f45b38c4a16ca1f2c543079a0f9446c51418d5e4502934c5350a6e301a79dc0250982365679d8d950a41496e29a8c54849f093c13f833b030602da919c5310a6e301290ac5310a6a306a635c5350a6231aa8f9d1f3043a48728f9c029027a47ca20ec41d0aa21482896c087011244b20eac59303aa236268dc5350a62346a8c3c6c30c163a327c4d07d25fa01247c4514b868e14d43e7511d8c22196a886d085071143c62088f1ca18f034c88e50799b9a01c27f9c2f30dff1bfc3f34fbb811628ca25cd10d2191002e25c800a8f231e443c64031818a00c27dcc60d20f13e4e107832c9f13088411381de9e2f1a9494e49778c2e18e44bb86669d07187c86389779c6619a24abd14304fa19a24a3cfb71de60bbc7f946378b1218b490a4475863a11d228cc17f02f63e7223ac3592536367423a90a486670ccc4b0918688eb4cd48e543078b2a191c30042a1867a0d2c8168371041a3eea11dc34b0f35022e78b8a310476191c51a86c30c560a848788a371342022c18386370d2e1b6c295831d13ee0a6c32d87fb068a1f3a11dc23b21e228dc78b8a3113420c1c31b86af0dce0d2428c89bb039a0a544a3835913ee0d0c91987810db614ac23a4947934226ec0e689e3128e28d472792a91e69251e2ca8601037a176228cc6af0dce0d248788a371e2e28c44d083070c6e1a5c28c89f705361b6c295879b13c6259c51a86c3068a41623cdc6c7067a416228cc519054308ec4e790f1146e3c5c51889a101160c1c31b86970d5e16f451c831f0d4240e415086db102a206c4dd852b0f361b9c1ac89e30fe71b1c7dc479b8df643c451b83070c6e3c5c518862b0c8e196c51a81e9851e07a22f1c58125650a8614a81cd2072413c40a87d50541146618e808a84773c5c51889a1011618dc34b885f00a208ec0e481cd13760c6418b82c5260628e407f8a1f0d3e1adc40a8519142a223408386bb0052452c0f884bb128e289c10e86c51fde278a28cca1f0d3e1adc40a87ab0a2b12b429b84ce84773c5c51889a1011618dc18c8317147227dc82590f1146e0a6c78b8a310c6e16f411d82a18b52169433a86b710361d3c37d820b040e196c32f80c5006209dc22e87030f3618d2045c08b048228e20dfc28921a207d40df82de84cf073479a4099874a1464215408b860e1abc42f8051011628d42ca86470c02462c04c89cf058a1a4c1d29167218601240db81b381de00a204cc307011628d4323918b0b2a180478b8a3121e228dc31b86970d5e02644fb86e50db61b9c28a8359144e278c4bb81778d8a3fba04cc6a1041a1adc40a875d0ee240b44f1822120fa26ec0e487f28117255c78b8a310116273c8b381c91f11022e7c989bb13c6496c78b8a310b0a1b0c2f190f1146e0c1c31b86970b7a02643ec88a70b4a072401c82df05ce0b2407f817713ee1b6c150852b0116010c36b913f0e7e058409b853b144d05de15e86a106961adc40a8813103e1dc439387670f1240b41aa838f05323a0c13381b301d20a6c0bb40998d42026292dc9570682278a4abcf171462161431b89570faa492c2d250f386b20e0a7c9c3471e2e28c434b925b21e63e4a92dc52b060e1b6a925c1c920f9) (ReplayFast.packedGroup 6 0x48e4359809b036a016c34982e101f648920b3d21f007e41a405092390d66026c0da805b02ce172c16285d120660b84136c0ef0211059e2e6921f007e41a405092390816177c88f8233007e41a406b80b90076421488d8f011e0e3ba470c8ed51d8a3c24782803502ce11741368efa8b9b487c01f9069014248e4359809b036a016c2e683e7059e06cc1704f158c524d7a28fc5fd05da4cfc28f933323e610aa759cae514c60a5c54f41f7a3c207da6fdc0eb00de0472181c303243d18de35985df0b1a45bc0d941b18d3a18b4864859d1ffe484c40d81b10df6032432c459d8d3a18da14fc4a70cd5087e6268199197905d67f484eb1fc905c69848dfa82df18742ce821f0c0105a60b8816f02d205d478a4171853e059c0b88ecc853f0a7c759512b844244aa029c12700a5467609e918d898603f2802d337231a44d2197c183065e4bd2254c09f016612a27ecd0c9233a48120d9c05b007a06ca73ec6890d0e148c36c86008b8340142e08fb6884f109c3034b0182a2362a3cec3471601154625d84c3021108e67ec8e6104723faa20bc5390aa214921c8c4170f3a0e42228c89f06b60c5c73e401b8a82126c3378451019e006a6f7cdef0a6a4732955c34525554fde345868f0bb1006e228801b08954af695e8b610c1e35129fac6b127e7154c37453f1a6f217829f7c7eb21e14fb61a4839ca16b42d41b953eb832e429a9f4c13727a54f9e34b86110fe54f961a5915f1b494f8e9e992591b493ee634b8fb8a7c30f0c8ab53df8a8a4cb29eec64723154f6e0be882ea7b30d2c7afc537026e12bc7af83549f7f14d47df53d781fa0f629eac6c71b694f4e1a58354a7a33a749e7c83d1da9496e29b925aa79b28c43068a34a79733943068ce8a7930a0c22a53c7893619ba748ce9118ed2f665e7860d17b14f0e9e18a3f0c1a291a9e2c6e9030620ba9e1c6110c1628f29e0d3bb18ee065451a53bf946e06644ff4985930a34fa9d2c6470e2d498630992609f1f16549d240db81b63e3a954c52f25513c2e18e8f0a9e77108479d4e4f8c1e393a23ac83308e938de1028e368c77185c31d52cf8d1a4b3a941d2830ed949d60589274882f117c20b533788b24cda98ec629216142de12990b6a58b150c962441d8a72107270fc6211c3d38462ca8e1080d702ec03549038c42240a216c617085919e62a08678a37f14ec8df51578c32455a03ec07b00f91aee01086ba8d73016c35c48058d322012988c623263908de361823689a7183426951ab8d2a46aa84ac60d212937761a28ddca59f130498852b98d864b3a941c7b5257149d61ae9282a00f184c93a4f858a7a3e1231ec6170c793e362ae90068a3f147c7c65351872e0e8427352978a3a4a5a3bfc0490efd3fee0c280ed26a124fe49f8ffaa77b0a240fd53bb832e06644fe53b98d2e38ba738c6c71ce1397672e90caa76f150c83153b58df6489a9d9c34b275d4ec690586508a371a4434491810a36421a8b5c1112511156e2ad916a8ebf1d7c1254f6ba136052c85146558caa3daa835c74120d6443a9d7c2bd1b414eb634c91c4a4df14c409b926ea427484c35b4e438d32390a9d5c5831e2d4ea61a3861310153e3e2378f8ea49f0af49275343868a4d0a9d3c34510151eb629b81030f593f762a08fdca1cf12ec8739042a46f154c7e84ea98c2648da029c07b00a602ec754533b8c1a18545904f318aba3cc4292852103061a243764607816e156c32486071e631b6499d46078a4a148481186890d1a460479886ed0572181a9d2c6472316181c30e883aa7471a5c34c8c94a743076c981539f87863c929cec425110a130c084804b0086224a94cc04b2531403629a900ca73714ac8a253999ea23b7c0948dd4a72f0a240fe53958632459a39bc31d05be1a2c36043f1826e0d040ca834b07e21cdc1aa40c38a8a030a9c9c29b1fbd354e0888d52a72318948a3538f826e0d529c6c7c10f7a209c3e481550acd13761ad84dca71739f437453898a661a643638e7124d6023a85ad0b505e94d2e30c934aa70f1b1c15e8726a70b3d8c34691c28f5b12b43d646858b061a8c34253838976109444284e69ce7036473953818d5e155c32686e49c4f0f0c7134e7d870a0e0c73e86e6a6ff0d1c1a28b1aa6fb0d1c1a08b109f2b1a647ca537b827e05140c28520a6f345bc1f553778026008c0845375851245228a7c0a1229d3fde01180271fee0f529b9c4550a7a10ac22653718d5e1ba2417c82f0dd145565fc819b17bd14a6040852891d7083c90246ff91d61bfc78b47758bda1dd41935111a382076c9ab4f4f83b64c027a3c0ed028105ee076817b02813d0e8b783ec8e03444436044378c0a10dc1314375869640b438083749ba7186c6e94047804e08a41178287008d370621291549b7f36fc6e08dc504023d3a6e0c20503fe37026dfcf471b7e080c7a1536f804600440ef536d807e01d27e3d1c10b6d3e9e30e822104c5387670e86da9f4b18848224e7f8c1a39fa6fecfc71f4e08046fe496592ca3d2c7d285631f4525964b2936d04023d4c2b18fc4a6db372c2b18dfa92cb25947e1536b8c721b9a9b4c34b032a38c29b3c623055219ba7f0c6a71fc1497692e85b6879f0f3c04853658cf641321e5c58d07954d8e0ca88d4a6c319dc339853723894a2635e812d0e6220728e3c0671bd513761628faf062e))) (q (q (ReplayFast.packedGroup 6 0x1f0c3ca913d07c212c426848a5802e00344528109015602740d1887d1176014427d883f1106225c3d6887e91770004002805d0ac206642808319130220fc43f81031cc92296002887d09ea13e4000805f00ba20fc4418e25112e0c7c81f8345058a207c3c4837311430d2435883149053240c290450b8d22139a005c50b00151ed634e860b0c5a484a2b1c62904c905d6030805d0a8a25bc2b181751dcd1bf61a4862b24fd0c2e1bc8d651051078e0e491d8800f1bf429b908a8003078c3da800710aa13d400041ad867a4f4a000c2410f6a21ac0288857207e20743e6869f000a0664000932c800f1ed4120886b098e1ed4002805f00ba005c006800706920c2c423834b1142212a003c4c70156017c02e805b002e003442b903f035a205440f87710f561e2408492fd068a14dc425813f06e247ec0a38db927a63cac0038ebc835b40fc40f8789035a0dcc07f833d25fa212a0d6d03f102a207c3d58789217e47ea000c7b5000a018402f805d00b606b47658f651ea2371c1a280011e81217642e8ede9083042472c47b58f6a36b47948e588f6b078c055809d0f6a13d40d547b583c60904002805f00ba016c4c384f500a2066c76587b512aa044427588df12c60c2c37089728f6b0174028819b1d96016c4c3805f273222943da88410d6e20743e688c509d6432a452c2ef068a38c20f1c241000a017c02e805b00063dc46d68853068a06549cc8ecb03c622fc1778e3083c7000c02f805d06160d2446a86d3068622940f1916703b624b40e48fff12511456441851510fd21e6030805f00ba21e2450c10925f921e67f88ef4909f368c1fb8ed08f6b1ac44b9454f88fa1fb2002c54f000a02b404e805f00b621e415b92f88a9f153c3da89068b83125c335454f800a153c030805f0b81153e2a788bb000a017402f830b0dbe25ca2a7c00500be04e443c4005800a24442a78fa500a1153e47e800512221ed44838561109e245403c89770a8a242c43c8d9d1fa216242a7484f800a244447c806100b6213c7148904909f21e447e903f102a1f54002891111f2018402d87411142188c42788f5892e103a427c8fd0d3e001448888f90756101c84e86670c72242a121c60d0485094e3059358800b23d448a88fd0d3e1adc40a87ab04a623d448a800500a2397442748f5800a23e427d80788a9f0d2431583191176213c0888f1703d63fca002c005122a23f432980ad013a018402e805b109e0c6443c82b711764c1c08893090406153a382c62b118d1776030805f0b2a191c7814005800a241c357865300c2017c02e805b1c22176c4af85dd0c5624144ba858111fa1a7c984904d2426081443c40058a8a23e434e86b710261d9c15680050c5623d402886e50dd623f43588349117613d442788fb02224b5438248f5800a18b448586b50a8a23f42a388ff11ea12ec8e748f58ac21402002c8fd0b7a23d434e86b710361bec40a87ab000a0144129c84f11f2230c27a88fa800b194c05680af0ca215142a388ff000a473c212868d0976181447d853321160eac449909108fa1964309861111422414129935691eb1ad42a286e511df1ac418f48af897640f2420c69f0d4223123c8d33127151df63308df9115e407235dc68f0d161a442ee928b1b9d19863308df11be5195632382fe8c6f062440c8d9c8bfb18941e685431a9d16ce1e185b28bbf4a7c2eac77d0cb517362c981b50b69147e8f48f1c8987062c46343b5876a21020a4c4c3029e052474d44c39c1e051c71e440d9eea3cfc0a38eaa876b38b40a981471c3507de29c853f098904563b08e4e806b00d41fa838b105a1e441da407f80fe4db207ccf611ca6052479c407f807e06d4205807f1022487c83480a124720b6c16e86b301f2042c1878115223e00ec78a803f036a01fc90f9069014248e416d82dd0d66026c02d86c10d7600a40828500822b1acc04d840d112218dc38d86d90dc6136c360935280ff06d403f803f03ed01fe26181b505ae438c01f805b00fe47c48d38337037a41a404f8115037a1acc37341158d66172c2e8830320790386149829b16d1020634b869919e501fe070847d007e3bf488f807f036a42b426190e30baa1b9a03fc6290816421490f803b04c21acc22685fd1b7501ee03f807b01023922071d03309cd038601f906901ae02e404f809b098606d490f83190076421416b90e3223603e402d840501c2140481985d111e9038635982e9036a158407085cb0ba20c0c81e80e31d3638f40a78f1a81c73abc071811481c31acc17485d707b203847bf8eaf022b04940a981151cae0dbc72844c385c20b1490f44c1885e4bc2184c4b318a50c0e34982fd8986130401441678caa3d6207dcbdd191a0d2c61e40f981f2487c18483031bf60b8207cd21f01f60bf4871803f20d2028491c80d70146026c01d90850816016c0b3844d036a03e435983a50a3e3bf4477911e874b0e9473540f987ce03e40144167a43e03ec17e803f20d2028491c86b301ae026c01d840b036a016c0b385d30ba2177c01484c10b99177e205803f20d2035c050923902ce174c90f80fb05fa0b7401d86b3231a17368b68f450899059e02d803f20d2026c0509239243e03ec17e82dd02ce1acc89041678d1a4f5a07dc167243e0b1401f9069014248e404d805b01f60f6407682e081f700fc834921f0142) (ReplayFast.packedGroup 6 0x20743988981032e04b2002c005000602b40038017001a131c0844007800e000c43e84f510fe000c44b883f0002131c081901110e2494428a4007800620fc02880010156027444190111302001c0d28e58800f000c41f8897000240444389039103a1f34398887d07e620dc003805f00ba0e041bd90cb032e14d42a4854b1cca15b40988ec71d9a040413a871880b719cc33e84e8806f12b49d640198c520aca003c0190006225c003847d000200dc18b8871207220743e680510a6a000c028883f032e15b201bc0690033000c003849510f9001e001806100b6001400c8037081e13d41d5887f000e220a056c4f510fd00de00280370782140201bc005000200641f98003110601a418b8871130220fc81f881d0f9a20dc02880ab013a017c02e805b034a14d4865819702ea3b1c2a4854b0ada45ac7678da304d200dc38c4069800202ac04e81a5071100660018896800b21f4001c0051ee2001403480030b8222fc00c8919207220543d588c3123900669db91470c12000c00285c1117e1a84030805f25ce101c4989039052a206c90987e50c56006430c892f253e3c444964019815a0274159805f00b6003400c81df1b55101e001861f0c2e24a4964892e83cf182c6da406990a60016002854303cd0016002805f00b64be47cd800d003201a44bd800503ce0f1c4be80ad013a017c02d82b325f102be28582e4800b079c002805f00b6003400c80af1b560b742fe906303bd02be000806100b6003400c838106f61b6c203840f09ca0f1c26c874500a202bc055806100be016c00b896505ca47642af868b0e421b9c4818d9488cb151c1bf4407815a02742038665088a23348c182b286ff0d04937434f86823d7a0f3c0050a01043e08781791c6905b615e81e7069e0bd2092c37b0dd100167d29047024a02b404e82b3000a000436d85390a7e05b418b88db1136211c46488c10c260d1c36284af1c8505b600085790711049600280ad013a0acc092805f00b64be2092c001062e237c44d86090c36189446b92b511a10016002816d10d640e440a881b0df613d443481250a8a0dfc2a084950afd0dfe00080af015a005c006801906fa15e437493710dd6042436d868b0ca22494172861903bd04963de885709ea21542568001024a0dfc42c85390db61824232857f06fa1ba49b886eb0d1220a2232c06100be017402d847d0cbe357c0b8437f800214bc28881351f3a04dc42541258f7a1eac2b785530db6216430486c50a5e0e545808510800b00142a284f5024a1a8481c881510261eac156855306fe24e4954894886ff044427884b3095a24ea092c54512aa3aec4a2400582da13d400286a12072205440b87ab024a254424a89390d2a00040558017001a042429b8103255213a44a484ab0cfa14e429193a90afe1b6c09f88a906fa469c12a91d8824b0444000806100be017402d8ee102e2080c1008ee91db60e0416e8ed5024a161a002c16d12aa044427a894500be017400b800d06fe001408483e18206399a1bfc4f5128a017402d8017001a04240818d8e800b13d44a2805d040608041bf800505ba040c734437f800202b404e805d07020acc2878eff04b23b6a0b6c05d09ea17741bf816d10b625521bfc017001a15d4420416da07213d41f9805d10b6207439888150f561584030805d12721194081816d07c23bb4177837e82db043c778816d02590f862b08017001a0f840848ea686ff00044c3887906fe254a232c06100be017402d8edf1f6637547da810f024e0f8623283e08bbb0ba402f805d10d221ac42b9039102a1e542ee8d5910b9177627a885500021774357918110ca23c4425860b0f870d046c5479590d621a481c88150aea1e5434a80010aa617748e5885910ca23c4425860b1fdd1e5602f813910c51d1612c81de8e470ebc2c18e3b1e1e1c8a381c4ad100917064a780008af70b1c970412b832a0dda03cc53b23b9001602f805d1db2080476e40019b5a016c04e80ad114a0014157805f000236ac16e930500f2049449e400580f204ac45280ab22ea00142bd85c11d3a017402d93ce8b830b74000457b80be016c268cf4b1b9608047a94005800a065403c412b8256188c03c88a5000a017c02d84d10cde15ec0ca893c825701e44528001015a02ac04e805f00b60adc6d582dd260a04940d1893c824b017402d8125025636ba2dfc93d02a616aa268c079114a0014055809d00be016c02881ab033624f203cc8a5015a027402f805b001a006426880790f4636ac31481de80f316fc42b85c100a201e42a386db0a7a21622e0c85309f616fe00088a5063e0b14268886110d60014429805f00ba3364358884b062a1b1c19e834910ae1a7c35b881f0f1241b41b88843051e0a6c43482f10c4614ac746860d10ca18e42e044d18002214c4528005015a02ac04e806100be017442b84d10a8a1c0c43585bf1b3a0c6427c836b1ab21d1442182af05264c2a3a2c2c7002e003408491da8e07215c0028001114a017c02e805b0d6a40fc18f881f058a3364358878910960c5419e834906e241b4147884303b636aa268c4d110ae0014028807910d640fc40e854d8f9a4cb2268c853002e003427a81090002214c27d886b000a215c34f86b7103e1e24452831f058a017c02e93a11086228483644b18c5a4982036c7450e0601b21f0c3950a9a)) (q (ReplayFast.packedGroup 6 0x2ac64c81011896031c365867d1f322e7c81c881510361eac3a784cf01fe078c66082c723b2476c0e48b33250e2aa20f1c0ff018e1b240f18ffe873302ac02f83990aa613f21ccc4390d5e0e6221cc2270d86333c0808c4b00be331c864881d0f9a10e42a28553265a32ea21cc0ab032213f402f80c70a721ba437586890d1614842fd8334844f02ac11384fc8733064437442fd80020bf482e802886df14e42a9868d0d0e14842fb8112844f017c29c8553018e47ac36d8191234e17cc37540ab80be121c1b782270bfa1b0c66086c3141a017c25d853b06de139c1d58101018e19cc364867b23b207242d387d910361adc66784f724e23e342338ca5173e04840d380aa844f031c02f84bb1b6614ec1b784e7044e0e648df85530a0a1aa421c42278002470c09e8226890f4bbc063445d88ea1a4a1b7c05f018e4bbc02f836f09ee031c29d8f8d0d5236cc25d82c70d26041408081a7018e1b0c08e8475141a32942338d5502222e7c1b0831926410dbe07f805f0976040422e8505236a04d424386cb0d861b24366836e890f017c29d86db0aa647ac2f881910dd5117602f845d237d11d6000901488cf4eec65d445d8aa6141221cc2c707350dbe6258ccf141a065439d419183220d36056805e8673191c4b34191818e0d841a481010d8619fc3668c4b173e33346528aa905360dc43c1876b1b422832089c5530dc9017e36286c31962017c65986170322044c655810118861b2c1a687830f960ce4147866b08fa10e41a4836f0ad21d6221cc34d0f061b140898cab0202310c366819906e50d3600086c50d8632c402f8cb30c2e064449180c70cfe19cc40b876b0d6e32d4852906106920d845518caf21562e5a19cc6c50d8632c402f8cb30c2e064408981011886031c366837106920ad69b587590d161a1c19b92970bfd017e36281011886064402f86c50d8632c4063828f052e2cac30e82210db644ac21c860280bf1b140c8805f214a0d247e88545022632ac0808c430d9a0dc414fc54d0f0d017e362805f196908960cc8da880bf19cc35b881f0f121b140808c431242247c36386c90d9a08946578aa305360dc41bc8d8100be0ba40f5827d1aed089632981910d8a040462186c31962031c4b38b2b052e0ac46c041918d8a040462186c31962031c31586470c7232bc6598225196a06441b0845c844b1b143618225196106460c886c50d8632c431c8cb30c96044c65581011886031c14f809f02fe061419c822116560ad414b81991ac90ce619c80c6853f044c95641918d8a1b0c6588639196618ac6ce84751969044e36286c31962044c3548cb503220896315863908ea32ca0c8c1130d161b143618cb1018e06441b182250669064600086c50d8632c406381130d0e46bc595810118861aa465a86b1172e1abc65785611242247c49186730d92143c25386eb0ab202dc05c8191052e142c23a87ed04f20d34318905a8323000428786c51246129c3758559016e02e408986af07de1b0c6588687195e1ac45cb85610202310c490891f1966185c2169195053e1d4c9168aa303d635e46b88d611ade35cc233819104f2121a253c0010a1e1b143618cb1018e044c34391af1656040462186a9196a248c33986cd06920d9428580b71966129c30b85150cd5143e36286c31962031c0898687235e2cac0808c430d5232d405185570dd60d242858cb3055e18ea285c6730d9a4aea089c6c50d8632c4063850b0226155c8ae450b86c609de32586e6813b02746d441138d8a143c65a8277022511765cb8aa3080f1b2433d829b0baa3c5a13bc6c50d8632c43238caf04820c645cb8aa32286142a089c0010d8a148c659850f196a248c7e890a50ab202dc05c86c5018e0d845cb8349193e040462184070d8a04046218921123e1b0c33f86730d921b341b887830f0a1dac37d82f705ea196c32f811304ee117438e8aa30fea07ac31a452380021b140808c430d8632c449180c70cfe19cc36686390c2e4dac8308aa306920d841b28caf172e02dc0f5829f05ea0a3c8af450f80021b140808c430d8632c449180c70ce61b342878cb30c72185c9b5834906ca02dc14f8515851e1be2287c0010d8a040462186c31962248c06386730d9a1adc40f878908ea18ac37286e703160d2405b8371051e0a5c5958093225511d633986c50202310c3649213080f0a6c55141018002031c36186730d921b141ac91f10202101c2a985590aae32c423a8cb50a1e1b9c9b5862b0c9632cc05b921303421e2a287c101080e154c36280c70d161ac435792e1172e32bc3a98aa30a1707ac6bb44f1a4261adc147881d070e1f340c6856688eb000423a80c6880f000406384750a090d4e000847482eb185c4b44101818e0d646ce86cb0d8a05d408080f7192232d402d8103140d05d606383591b3a141207bd1810d123e7409e813b0a72148407b8e1c8203031c1ac86eb10021b0c362853f0db617cc65891bf01ef18846a140c78d8e1b0c5fe86c517ee02b630d90b0815704446aa409d8f0a1bec93040698d5e4dc437283490c560c9c34185ec80c3191c463405f82d6484c3f6827908ba031c1a9405d8c4a4192028c62120c9005e2a98c44801b13ac802400781ba436a001c0f7023900060008003063a090400140058b123912001c003112e20fc00380ff000a01442e088712072) (q (ReplayFast.packedGroup 6 0x471407f81530eae0b922abc345068e2c4a213c6150c222cd2146c553239d064e0c9828d0a0613fc00086a90ab6154c44386e90c42126c7ee8d930cdd086e00086210c72384c2128dc1084e1534798821b21d642a4303454d8c4218e42128dc11ba608b4343854b850a4daa213c001016a028c0598426882f46f4089428d8326140c20b828d09fd152623e902e851b0a3464d8c3f192a184428181930d52154c91b86e90c560d245018195263a392c5934523a5b22a82146c1930a060a3420bc41709fd14460e68ea8882f221c20b428d851a13fa1c9c5830d464362146c28d0a060d040c9853d0aa648dc31583930a2231345078ca70a6e065408191fb0f5e1ecc3f4873f02ba04d42928411084a3c746664517884a1492288c50303260a341c993a30a6e144228ac20f0ee9144630886a90aa61ba41a4834100be14446208a050a2706541ce45118d52154c3748349246e18ac256805f21ba11f43a6818d073a390c4f743938682017c6618ca314160e4c217450ba046149215cc5530a7a10941b791cf0a4a3d8c34482b90dd113c637d8387051e44721d8c611076113769e9834b029a0dca269c41111b9119e31590f0832324ac0f181908873000435793811b210e4e2a9853d0c163304212836f239e14947b1868907261ba2146c19306620a340c9843911ca13fc20bc0010a7a1aa42a98d9d0cf20d7c6c8920b2046105a21ccbfb17fe2fcc5ef83450c22017c5fa89db085f12b4721428d83260a34198c62121610a366008bf317f6064c5ff8611051a0cc45b6835b113e1d242a285530c562fe45fa85330d3e13c2198d31d015a2bfc21c8bfc851b2f7c5fd8bff0c2230045f981932746017c1988b6d051a2fe429983451ecd0a3600086b111ca154c08986e9263a18ac146834906d22bfc72592cd031a1d32198c61117e61a8435b881500be0cae1a28d8a8327064c27f42a98d161a3c164936b20ea10b20c7c0011b9a0aa431086390cd61b6c24f848f085e4cc40c785fe865308c46d882850dcd064e7d28192847b005483942118b2a4ca20c9d3a30a06064c1088bf31936325400086110682246c64886a900be0c740f1938b17260d2411e8b270652324c953924e86530af402f85411042323c64c84b309a508f6000831d12361aa49c5834903c62e4c1a0805f0c52119c36d42118326140c1088001141e2ffc659823d166a0cfc49986a9063a13749c58ba10692129a11ec629208a144a108d3a30a06064c0a8832b01be1aa426e80710652000418e86a909ba01c49c5834900be0d041088b2b172e281c15e83311962186c41090450a5632ac0818197101a203c41393ad0fb243ec39e86810b4a0c9c11e81628663083c19387730fae0cc479a42118d521374297821089a71a9c2c2820f2051129e09b92a9090f474c1aa432980020c74354938b06921374656834117360af409b832921f61ea49548a0a8657037c5fb8aff068e276c257805f1c8508d615d82de84230d04257805f1c860cac4e341518c52411427f414b8a8e05441ca90bd0f52052c95b415182a24e343fb41938a06064c64d8c3f192a18445f9834119224e8c11a8b270a62084461f42358682017c31486db0a5615044078827192604dc87d873d258e4f4c07f92711725064e28193a30326129a108c05f2545064e1a084d3032632b46598c4316560a5c308805f0a6e49cc31590a5069239c40ca8a06822b045479a41938682017c257852f0a1608d46268b350c2a08445d082bd0696494c66681371ebe4f4c2a287731cf233242c1819284230c6429784af00be08449d64235846a184429784af0682017c195c511101d08d6308852f095e0d0402f880d101e209c3ec86fb21f61ec409b926f0a8a3f446ce862b0692196c194832b0d06169411a848715d5142e297834100be330c6238b2f01be4a8a269c3410c5241142698cad1966310c65586110332142a287c34b1f7d142e2858aa289a718a482284d30a1e144e65e93eb141d143e25786290db614ac1a0805f0c22203c2878511a1f604dc937926b06a9143e25786290db614ac822834100be209c3d8848716fe2e6453481990a170a6c9c444d3996e4fac50544a797f62fdc5ff8bdf0c2214bc02f83450f9e1e0425392a315fd129e1a28629208a2fe40cc8e7b14fd121e458927088cf14ac92744518d62137221cd2c914fd07a637d861103d2196a209c29b154d0ec602f8db48733017c7b3434d8e8207341498115822a1f72198c1cd1545084607f90c283271a943f7418f8d0e4daa0b0c4af0a5e040c26983b1026e16141ca90a70f5e1ea43d98193031e1f643f487bb21f61cfc2d285130a2205840e684130a8a1e84108806883c700043588450832340e45cd410180464a52063c0c70662470a063c61b084a1b8c30140aba39e1a34113405f818e017c0f186a9015604048528d9d234e1c2c28b82f10665040636686c302020d346258349032232ec0f1819906e61e1c3e6839927be3f421ccc0c70d860d340c88cbb06c22e7c1a480ab0202312c33f86730d9a18fc6638199216a07ac55441918156017c29c9144815702ac0f1805f032236742a984fe844f14f42128f63072614920f1c6c3044e02ac02f839903c6331c357863f022613f20f1c6c3044e333c0808c4b00be19cc0f185450aa632ec8cb87cb2659078e3618227199e) (ReplayFast.packedGroup 6 0x21c46688a0f26d22e82438c87d01c6104c41f86970a7e184443885310ede271c503906306961d3443f847d254920fe4ed876f832a3da2209c87d198a330c2098c4683271dbc18c81930a09200602f8cc51986311c65b86bd033214d440e881f1cb636d20c9c76f0d6221f4430805f0326311c6268c4f0d2e109e3088f670d7a14c440d8c430df61d34089847d244d064e071853f0d6221f441f88970326418c21341938d2e14fc358889b0a62064c5088a070d7a154c25d828d022620548df8a0d0c564fba0c9c19503260d2437486e70aa618ac659809d20c62caa0c9c19511aa200465a811320c618ac0c948a1897646d244dc05f1b6a1f3c5088ca90f0206541b983490dd215142a98cb509660dfa44bc69700be2ffc60089db1ece4d8c450834927e520fe6628cc30827328c505869f032a104c7a0476f90c2038c3b784f7107e18dc44b89ef188a4bac0cb8ed4912f1a5c43e88970c222ffc6538cbd141e210c5d0489790fa226c44b88a9069614d45048ca1032a04447b683011da9225e44b805f138e2e640ca8f5a913721f402f89db17f2226c8aa8f5a8edf1dbc28248a98a6a2e6244dc53517f11dbe071854320c621f4430889b0d2e21fc21388710ede2f7c6278b830a62205462187eb0aa60ae48df8c4b0822083c2f7476f90fa21c42a1906310fe22c42a988a1114a0af41a588a9052e20841a5805f0ede0dc410787811fde32c2458c5430afe11f4458885d0db522c645088a5057a0d2c95288a999a2329c7c38a0e914b14c45cb48a18a622fda438c05f101636d43b58c01142232a45d18871275d226e43e8bfb198a311c50593691735225e1a5805f0f9e1e041b99059043e0a6c98a488389ce02bc25f84bd03b2074c014487980be21e243fc87d15fe2c4c59b8aeb26d226ca43ec34506822f7a43ccbdf1fde310a430c861034d21c66008c4f06962e8a430c86101c621a42ba914f10c621ac438905f10f21ba49b8868b0d62194415c887d218e43dc171487d80be07ec97c8aa715562ab45518a6914a62a3c3088531220d21e6071914f10e215d4435886102fa1b7c1b582c521860b7c26d8107208521860718869034e453c2ba886b10e221842ab862b031a0d2440080df0326313c6208b130d3e484c14a8a8e90e34edc071486b8dd605f412d486989ee069a376c6af0c8e1bb2432cffd1caa400c8008ef3001a3fe2431c0a30166068a430c8ef0dd10d6e1ad929b0e3921762a9874d086246fa42cc55910af194437548558ab21ba2429cfd1269a4ec48df484b86ce4d12423d259275d20fe5fd8c47196e20fc5cd8ca31416210e1a5819b12964eba420c0bd0d6d20fe5fd833d188d20de06782b69053000c18a48058d1a1a449f84801989a2354668419391aa392c59b40e38326038c1a985028fef4ddc17247f582823d1c9b791d88fdf0d648cc91808a37146c6a1852081ef154c07b47ed9f4249ac7df415f99722a945048b2d032a41aa071c15f09fd000600080e28f2300043c8430380020c0a3bfc0010efd036e00080da8f2b00049c5478b80023d3a3c2c0011f8d1dd600091108ee700047fb43d980020f623abc0012201093e000824e8e9300048e047458002364239fc0011d011cf60008e328e77000474147218002487220ac00108291c7600093308e33000499c46f9800246da168c00105a11b3600092cc8d97000498042cf80020b3a245c0010915197e00091de87b700041ed43b980020ee231dc001241118d600092188c0f00046c945fb800243aa2fbc001231d17ce0009122854b000415245d58002415a05bc001016d15a6000904080530004014455b800240ca291c00120750e663f08f1682bf3e949d1815f193632541cc8c930a6a184461f855b14050e660af8c9b192a30fc0c993a30732280c64d86110ab614ac29886db1922186c91b9063193218ac2918b268ab70d1402f87cf0f0217045504399987e327430883990a5614c436d8c910c36154c8318c991f322c9c5c982970d421ed49098705192d0e661a283988a670b1c354836123dd057e0c993a30a06057c6238c4d0ab631144f78197020614cc308805f0ad2155c7218827089e12ac257873d0a8a310c0ae853d1f9d15a64f7819702061844314931d151e310c1ca87af0f661eac3ec86fb0e661f2486585451fa218ac32d81e90266312c1028339244631222adc15f188e27bc29b8103208e2c4c822861b1882312c8fd87af0fb23cd40e68a8e82bf156c29b850303264e8c2ea8cc3197a087c50782c70be618242138569263a0884659815f0f664aa22f9c103068a0b1c354805f1bde3e8472181350a8a12ac257833b1fa21a4c659931d111d17562ea86110ab614dc0c993a300be0d143e787810be628244cc81991cf517ce1a2805f032a040c955813527da1c2a2eec2c706ca398c6ce45d58ab614dc0c98cb714160b1c2ea81030c12037c305931d198232b4110839502be1eca2adc1930ab6283c6538103032a14dc1a291fb0f661ccc39f815d026a04b48b481111741156e2ee81932746150483185790a6e184402f86d70ec21f3c3c082c70be626cc50282971b5212b42ad45f38c22017c3e78781104e1ec40ca81031b5247ec59445dd94164d242eac34500be362c3c08aa70b830a6c2c3c345032a0de22bcd0630aad15be18f92fc8ad318343088ccc8ab7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fa23a9cb1f067e2faa382c547068a3e8232ec5fb0cdd19661a28341068e2bf2320c027002a077a213c6c7084d08b611686028bc712ec29d88848b3b156c3494579915e42222abc4db0d25152625d86928927124c25280b68a67010c988451583021c2a233c10708cd144633380a30f45141e32084d387d2176a23dc0ed02890ae636382b888cf041401442cd859a0cdc0c08314884f1b0c618431181d60c4220ecc331a1602f469043b181da04221aac621278d0ae619f865c856b151c4674217838608ba079cf9906c214cc079870a833b409c3a04193869614520c8c55f105d057e2a182f081c718e430b82b4802f005c87f80e281bf160c7a640bd826e466a02fc1372561005e00b8ed703221b5405e8cd10a6a32f4283805e817b14140c8852b002e1b6c071819d05d21b540af80df06da064c05e80f7097646d42a98135237e1044420881510361dc43f587e50df60ae49b886eb0c5617c478e911d0cb22ff466380c9057a0cb42c18fff1e2e085a15cc52b06be47d491784e6817b064429882e9017a14ac36d815f20c6186c5958cb1209e2a8a0cec191002e038c0ce85351152249c0f1419d8a62067444f81e30aa6248a0cec52b0db6229407b84bb236a154c8df885d245e45f4048405f941e33440718ca70a7e24cc0af80df002e078c5d08111057206745ff82bd00be2cd455586b7039a2054409904b0faa1d9c666874105f21074664405f99a224cc00b81e317421b6c0af80df0d2e038c02f861d199a2aac2c2904b0d6e2054409881d0faa1c9c3b387310b4612ac17c83ab09ce080407f812e833b038c6538a0f1266005c0f18ba1022215ec07b819d0e1606f455591ff0fea3b840f5809f0ab210e466442b9994e0d241ac8bff275e1da43b88355026a04dc4508cb2832724dc00b81e305720ec40718c01032632a45088ba302222ab421393710dd6332c8a181eb1e5a461477044278ab2154c0c481431d890ec600b893701c632a450881e317460444163908701ee067455691ff0fea2cdc14a80b1013e0acc77442b9926e005c0f18ba301c632a4508834906b230040c9884706a9064e09a8137114232d20c8c19303220ae466841938322064a15cc933002e017c0f180df1e422e820c9c01701c60d1c1a08b3505722ffa0c8c1910326284421383b11801109e0c980df02be1a5c02f81910dae1d8400b80e30af6083455682b90a222cda1d8c0df00be057c34b880d0fb21b5c3a883b1166e2ab40e682950e824a341038ccb199e10760f08e108763037c0af869700be203c3b38017126e078c5d1841d0692203437d8aad0762332c3579371268a1b9c315847b0c8e196c667828f251a39fc1c381c9041a05fc2fb825c883b4ebc65443b1857a1d9c35281eb05f20444654419382be0ec40c8c341068e005c071819118020ae459b419182be0d1c06f801701c606441ac91f1058e15ec38581930d5e4dc4373896106661a4c7ae858124820f620c9c01706b247c40f1870b23fe15ec06f80e30ea6064c15c89b314a62cc40f58ee102222ca215cc19d0a09087e70186e6833b0d64385857b0a7e1b6c07b825104aa0e1c0bd91d8832708345ce8aeb0b3a08845cf419186820d1c07193b715fd057e00b80e31256330c662815f0a6a14c465b8cad0976154c14691bf0cf23304208843910ea32fa0afccc519861a54495801701c6017c06f8191102a205c3f587f327522fec5978359058e15ec7ae820d04420874660855b240a32fc35786e70bc61a4a06fc76f01c5023e3238d0e802f038c06f8c47189a005c27b8c4113de31140cb853502be184434b805f011e15142a38fd11b3a310c31580ab237e134c625415fa76e155a00bcc4d0a0a313c35e88150fd6184402f856118821a7c0af8e8d0a62310c25d8017237e473c2088c4b10ea3c743828c4882bf14fc2bc40df81c6064c06f82b90ede13dc34b805f068a057c10f87ed1979057e1a286a900be109c4938a09033a14ac2989063195612ec16392ef015a1a4c91d813d07b2057a0cec1950c220d1434b805f0f9e0e743c083491b5242946ce8b2d0c56067465d92791cfd0ae6282834501be038c02f853f057233446538507141e40fc0ca8815103e1fac3c48373069246cc74685311966154c25d828d237e1bac2338ccc8573064c06f82b90a62038c400841d0d7a284465a8b37032a154c25d828d013a333c315862d118e332a20ec3451036207c37d8789083a06340ca8a07136615243a6441d81c636a41b98b2b0692154c25d841d236a0a347cc93710dd619448ff8aeb229e0a2c6e1483f832a36a2400c53f20c50ae630880e30a7e0d1434b805f1ece1f3c5088781032a36a48318b3681bf064c0718cc3057221a440093b701bd200607184f7196e282c0ca8ca3068a017c3f68d670bba0c640908d5317350ae615c834510010ae666283451986038c29f8ca314161a7c0ca8f41052e418c59741938326090415c476f8c12451a213c1990a6a184434b844f24d60e72209c69f10890ae6282819310c20ae435884130d2e21f402f876f189a109c627476f85721ac4209887d107e21c43b78a0e90e31a5c308889b0a621dbc5088a070d7a1d34089881b08fa4ed215cc0e308261a5c4388c4d17be313c5bf92eb1706184415e88151c6a1fac43c83490aa60ae437591bf08ce312a438c87d107e) (ReplayFast.packedGroup 6 0x18343b185c50d6a0c7c3509221039241f432c8f2112b2211490a88d996520f3c96e4845a072207c3c488130ece1a841a592fb05320dc40ff93148ec7171430686a10d861ad418f86b7102a1f543f58f35114e07241d5907d0cb2170c3b188451c3e10442f78d8b01d108f63a6823c908b1a8435b88150faa3cd435a831f039241f4422488180a2126c70f803b205624fc1fa83f71bcd211635086b7102a1f5445383ab1e6a1b0c30686590b861d8c3f58db50a622c6403c85e3020e104478e862b0c42014424d91310cd51d8e58d81cd152d171635086b5063e1adc40a87d51e6a072498182df20fa0b24988804302be44fa2e1c5351b690f7e98e8a0886a3066c97d4253820614dc02d8d8a8427183c3058b2281d32f841078b14801740e44098767102a1dc43508695057a06b48508213270e3664074800a836321144fb4121a5e60fdc6f540f5823e04848ff881901ea008c058933e81931ddc77940578d6e206c3f285890c5a171402b86fb04a61ed40648fd90c160f7c4098767244206c43b18351275d0e461c885c290031b0c3ea8f350c1a072483e8a55101614d427a89f68c67183c8a543df8b1218cc1ef85c28f17236494e880107c91dd6446877526ae1a3c7ae45bb9bb6189c99188810b760f4c3c54b31979e2f2c5e6800517652cbe7c58e0118e50f6e31483da879f1a441e745558a721552421c33d10850d6e1ac835a965b0cf49f146c98ce61b223b9c01f0ee50cbe345832e9657184478c405189360142594c53d1e75020634a8080964f1b1c93746ff8d4a1bfa585c5351ce92c0629e939c8a5301642944aff867a4da257bc67126c1093e041824e95e71b0c73f4375867a0dd2342c6970d091b2636493648ee7004c3b94aad8a7a4e0a3bacddb0ee91c868f88720800b1a8c0024aab97b218443058bcc95530d2493f4aa7a78218347c58e011d212a9687a8ef295473fe47fe83f520012a86025913e8f3b0d043ce4777a1ea1ddc08f4a8f868e0d045864a53868a294a52ac34514a929fe1a389b094d30d1c574410d8b0a0432530c34116d529561a089d894a70d045f14a0598ee316460b8c64821b12b408682428b3b0d141a38b208a9f0d141a08bec88ab18a404a804b04ca1154147854e89bf1a4416c8a04865f1a4419791b4889730846da43db8a863bfc225902b0ef90f26357859c876f0f241db888d12161b2c26f83da925b14d44964a118d9a15fa507c3c10a09132634a8585213a132437a47c78f8e316a2cec3d90b39283629a8ce88b53072416e90fd0b51282e35785530a060b1c419853f25de15247cf83d8941314dc2988ba4940f1a44502d2c5079d280e2988bbe835f0af49c384b7035d27be25d8553278a46d24edc53118d9272640f878910361bec14b926524c1271e2988c1c8c6b14d457943cf8592119c1e782d086671abc8d3870b26e20ccc373436386ca0d8c31a49b399ae044450c498786ca398c9b84309861231424c0c5530e9a25d69ed86e892e7069c36193c11ad525be9e9814d1ee525a61a08347149d259e1a0834716111d1e7e586928de3318c8fd8c568b170e5468044b586820d1c58741ef8a6a28c20d7c7670222368417c81af04ea07bc3a386f10b1612d437a49638a6e285a4aac6af0605254e0eb87f692771abc49d4951857a3e4a1d0c0270742148a4a7ca55052e2a424a5c1dd079525264b08692928b29546d48a909277193c2ec493986b24dc249bc535178915a69a0838689231244251871d087215649a2856888db11b423786e492671abc91e49318a6e14d4675492f8d3e1a845dc492d978e31e426e8c2c92570f1c9224925858e2492494c6910d1623cc9fb4927983a151c60a49258bf6093499249238b12366a490c6890e8914668e590f30a3243a23a9c75306860cf458547438e86382c7028f0c923f0af46cd491d8d8e1b0c54448bb8c3e125c71383c3273e208c12b859126e51e8e45d87a292373a3446dc69d11b5246634782c905960ee479249158c42125c2a183c1178211541cf915092230d1c1a08b0a85ab0b548ce490b87920edc16849078a6e2722482c5371701240e29b8535174d15560cf855491ff23fc57a860d15ed23fe3078615179923ee16388fb20f923f613f866c91f7468c19a48f9a676404c63e470985be0b849b787088a0f066473841bf86ba124c336837b054a06fc28347f785921fda478d25f0a4523be1f4855e91cb2cfc59e860f19dd237e29a853719c9237629b85351565236e34f86a11769235e0ee81d70b620002468c5311a410cbe2a9832f0dd123361df82c908cd2326464833d06862c3a464cb23067e2fba462c625216123061a3834514a10d5e058835725d922fe29c8d9480d3154c03448bb867a0d0c58448b1841e4282457c3d90bb122a600088a58a7e1412420c5af1081228636386c3161911e623c91390dc90b36358836122ca419c166489f8b1a257c1cb9178913729f409b8a94910b1ac410f88850dcd225e36386c317d92216145831490ff189c7d648018b22200243ec0b1013e0aca42ac48b10aa103a43cd03114c121c6431857e90d314e42aa478b88ce1e2a2aac5550afd2186115827b1bed217623c866690ab0e7c2264847832a0664519484189b21a4a400c59308cd0f8e1f1936701b64d6a24fc49f091e02da3f6c6b106d221523d1cb1d067e)) (q (ReplayFast.packedGroup 6 0x1d7440b86c30d6a0c7c34a80c909ea171494f80730b1a04c480382952752196c315815502ce15d44634155868e056c0ab824b1d460724272920082631a845898067162e0444097813102aa055c8c345c58d8621ec52893a90a6218941e6878b152a075c03c84671dfe3e12064c2b10d421adc40a81a701923f7c7b4829509bb065c58d445588aa0794005445588aa065435a831f0993069c7b4445580a20f6c81a86a10d6e207439888150ee21b0c1098b230b8631e43e38a9d0d6a0c7c27a8c4d00ce319c088812f026203fc0a392fd12a22fba1edc00b0d6a0c7c22a86b507b511560ed93a1154225f21edcddb0767076c9d0897d119a0b7a1c7c2df00960b441df913e846b044452b41ef85262d22039c2b1163e015e14a8fde80730a5458b400b80a21a8435b88170d861a540f7800b00ae00e49e189f912c64e9a01cc6a10d6e207c3c488150d8601cc01c860b0b820cac55a40738d421adc40a87ab18ae040c29b86f080af002c0f780510d421adc40f878910361bec3f2807300ae4f0c51f89a3068a0a6c94f83710cb61bf451d405780e614fc35086b7103e1e2401c85c10d421adc40f8789032a36a48318a5c80731a8435b881f0f122b640ca910f071d002e0f780510d421adc40a87d50d861ad418f860d1e6a072401c800b00ae41f452a8f210a5608d41d988b1039a0cac4da42358656286a02bc6b7102a1f5479a81c90c1a1b0c4f889ff0a6e0f6c746400b80721a8435b88150faa3cd40e4860d03de014440f87890d6a0c7c02b907d00160f6c8c3823505361c4c1bc837108fa06341a5874d246508d629586a10d6e207c3c488150d860ecc0ca832b1289002e35086b7102a1f5479a81c920fa183436190371e4208d4005405780721a8435b88150faa3cd40e4860d03de1b0c35a831f00ae41f40d781cd07b6461c29583b30a6e2c521d9c6b507664c0a1edd07d0d6a196498185410767115489f41af94fa1f0c548405780721a8435b881500a21eac62d88c318cd00e635086b7102a1f5479a81c90c1a07bc028881f0f12206c37d87e50d861ad418f803900ae06bc83e8a55230e0ecc14d929f0cb60dc4315834906961b9c35789e687671a8435b881f0f1220543b884dd132906be35086b7103e1e2440a877120fa0d144f584dd1e41015e29f86a10d6e20543ea88a707563cd440b86b5063e1a544cb8851039a26c44008883002e22e41ed403983de1a8435b88150faa14fc79a81c9103e1e2435a831f076600e483e85c10d421adc40f878915fe06546d49063149d00e635086b7102a1f5445383ab1e6a07242c286b5063e1a5483e8039039a015c9c384ab09ea1bbc04840578a7e1ad418f88e315fa2f8c264888280731a8435b88150faa229c79a80390fd646842c288130d861a5443b8a9314fa015c0d744c982222a921d9c1ef0d421adc40a87d5114e0eac79a81c90c1a01443b886c30d6a0c7c1d9907d206e3c8426481cd208e25bc58744c995fe2a2a1d9c53f0d6a0c7c54e891318ce07340888b23154a220a1c7d0712089002e35086b7102a1f5445386950d861614393838f1e6a00e43f591a110261d9c2648c0d2766002a039c9f915321ad418f8c6309ea044400b8ef300ce01cc6f541ef80a21a8435b88150faa205c36186b5063e1a541d993c30b8a1e3479a81ef274d1e360e4907d14aa3c84422853513c5171636189f903623cd49258a5487671ad418f8051034e0ecc2e286b5063e1a8435b88150faa3cd40e4907d0c1a1c3440f87890d86170435086b7103e1e2440a8771206e24b479043b38d6a0c7c0d385c50d6a0c7c35086b7102a1f54361860d1e6a072483e83b324b63a3432c93030fee18a489f8043096f098c7b7826487671ad418f870d0d421adc40a87d51e6a07240e781cb0fd646844538585096e0ecc98186ef802e22e48e344b78d6a0c7c3ea8f35039241f430686c30d2a1f3c6358db311b10ece1f984c7039241f435086b710261d9c40a86c30d2a0b7c15d8d990e4e0e3c1d9878d14a612dc37747a5868a170a386c1a7262a3da2035c61f23ee0aba028c05100d6079459944898cb20abe4a982c720fa4bf459f911481931b0c34a8a970c662942035c6b5063e0144299861f0ca60fcc59e892b0ac2128441290011fea437c989930d0192427c15780d51ed202e40678deb1caa04a4035870d0f4a1222495c6b5063e1a8435b88150d86069c7b4892b032a06644dd8a150c1e0caa495d3150d6a0c7c49591270e4a04e44234b3d8d6a0c7c02885330c3e2cf4412930d11752cf602886b5063e14cc35086c3167a2db453f89b10c1e06c25b6c6b5063e069c7b486a10d6e20540cb937f163631543078252967f07741d84b3da24e2452299cddb03b64e844be907d05be23342994b37877e0b4259acf49051e07fc12f81bd1ea12cce35a85049163265445889908217042c0c48e9305ed01467d280508a674c0c3fb8533227d1d8e1a2936280a301443b14b198c464bf4720850092b343440de91a6910314e417847638d6a0c7c0d385c5965e3da211ec133222e031424240518d421b0c35a831f0c1a17143b19039213a488440a83ab03921fac83e86591e4222044ac862100a2126c70f84111e3a18ac33590df019e48347398097047a1baa4acc84524d1220635a831f0d4242741d5895909ea220400b49598d86) (ReplayFast.packedGroup 6 0x322463b847f0c221a5c63b853518964f044fe81a70ada2c2c3e48bed11320b1c62c83910b3a25cc0d4439193fa312c7ae8a9b00ea356a1c7c8750c5a0e421c6c53119c10de610e81d587ca4a741e685430c4a4c6c7c180450002075404b80a301a210ac849432b8a623042184c36127e90bde358811285a714c462942af8a6e3142139c5370a62337a129cdb30a62256a125c531158908f62f78bd3071a118c3c7421d941e01e210acaf71d19084e14586e6836314dc50641af83ae00020a6c14d035905b6043808324cd059e043808304c5058e34a86b7102a161436187270576090a0afc1370359056e29e897a82af16344aa4155a3423c742f78273042904c698d80af07a61b2a08cc19925f5043e2988d188217317c18440ed8aa6231a074c3cd00f1039e361863281930b4c10e807386764c947a3406b879e0b82034c53119fd01460ed83c70ee9002e005805113a62e3435a831f032a0a9c264405180161ad418f86a10d6e207c3c4805113fa269c03489bf052641b41a4834b13d241f44ac88fb234e1c2c13d91ff115501a6005805113fa269c35086b7103e1e2440a8771068a01a44f4834b035a4bec1b8813727820a6c5158881148d01a600580510d6a0c7c0348a190a6e4bf407f8fe1144101a600580510d6a0c7c43386a10d6e20543ea82c720fa4bf47ae81c903b6074c0828a3d00d214fc8d991fd0792290a034c6b5063e41f40e4800b00a2076c51e86c913fa0d140398a352786170a028c6a10d6e207c3c4800b00a201a43b1834b00d6039c7e98b0c80d701a43b183490d6a0c7c83e89590e1647fc4a34069801601a45f682bd00a22c8454d86a10d6e204c3b386b5063e4ba417c82f703c207ac1a48c830eda1abc08582b119120a54455406980162a6c028859d0d421adc40a8b210e721ad418f82c720fa4bf484480ff026a47fc03480c900d60ac464492e9052a3b92064d3c118ee14d40ae40698016014435086b7102a1ad418f92fd20fa01240e488130ece1f5463e88f9088216948d3868306924ba417b40518d421adc40f87890016014403480e701d203247d28db681d32bfc2e08c3881cf2bfc54440c98d6a0c7c005862323ee4f042644073863e2c62034c6b5063e002c02892fd01fe41f44ac90470d421adc40f8789103a1cc49e081a70e1a4a240998f5104060bbc1bb40518d421adc40a87ab00161ad418f8051112e153c5f68069121e1ad403983b318f901ce35086b710261d9c54d816d057a01cc64486110b86411c63b40738d421adc486890f12122a6c40e87cd0e62194c31191f7278231dc29a8e5d0ada043c22d823d01fe281c170405180161a8435b88150f560144034cc5911863192028c00b0d421adc40a86b5063e41f40ed8c7d03b2074c0e492fd058e243c3ea810500a2322491183c9190501463118e4080171b0c0058051138a264c35e8815103e1d743c48069135a0d0c3078293221e425c6da89d1120e056c12581c90f1501a60058051138a1af440f8789102e264c361869500d22754305829b0e2611f41a293a70b860de429889cf031a1d344e64069801601444e286b5063e0d14034853313a101a631186c30c1a36d42e1890723ee273a028c00b00a2039c1a286bd103e1e2403480c91fa6170457c406981ce1af440f87890016014435a831f01d201a47e9800b00a2039c35a831f01d201a435e881d0e6206540398aed0f5a2bba039c89d0a860f343c581dd03ae000423380ff0b2204cc444806715d501a630f86bd102a0d143618a4d0c1e01a48fb807281d31af440f878911fe03a47e983450d8636d47d2863481d31af440a83450d8603a2073c05100161b0c35a8a6715d229a430785c3170e039c5c78db5052a1ed44828531171613d45c286af141627ba073c00b00a229a43618a6715d2183c2e18b87212e2e246da861f23ee2412064c6bd103e1e2440d86fb14f2293414b926109620dc43158aa914e9014635a831f00a2076c9d0897d1bb60e3a028c05100160d140738aab208e0322074c0730d8636d44398a730b0a4b0c29881c914de41f416f8b29079d032635e881f0f121ad418f81a7032a0de431480c881cf002c02883450d7a207439888150f561ce411986c302be0f7c6da860d175206549b181030f5a4a24099816301ce046438787c481931b0c6da8069126e1bdc59a4073865629aa034c5c314e1014600586c30d6a0c7c34a88bd00a22e3c35e860b102a1f54034907d05be29845b58db502ee2e1459483cf120901a60e481db1e6a2e22028c623208a002c35a831f0a662e2430686c3170e170c58c8a6080171b0c35a831f0d2a1a8435b881f102e1e24028800b00d20f6c15880730192182c1a293a70b8603a414d837106f20d240a6815b02ae3cdc7268ea323fe03b48698043115604248fa89590f1503a60f289a0819326a44e082931fbd01ce35086b710361bec3f288170d861a544cb89ff042626c453f929f052a4ea40d889fb0cb614c4357862b022627d2034c00b00a2115403483db03ca1ad418f82b10c161b0c9c986a10d6e207c3c493151b521e9452d406988aa182c00580510d421adc40d87e5102a1fac3b886c30d6a0c7c1ed80c9026212241579187035e4a7c03982530a622f84074806918a504c6350925b0912461a064c2b10c161a8435b881d0e62206c37d87e5102a))) (q (q (ReplayFast.packedGroup 6 0x1a3c1fd417188b612c429f825902e20b044bd868085830964258805d1f5e0b7c0b8868f0d160b043ca835d0566033c1fdc5b70a3d05c62e3857d0d9501ae10781371d71017612c805d08b612c429f806b12f61322035c05d0962116c035896b002d01ae1fd85c702e1017612c845b00ba1394808806b058320cc038405d8dba116c258853f05820964364805d0a3f1134815851e8dbb0964258857d07121b2e1c280dd04fe0aca364c25722051a0e89789c316a62bec5888b5b00be2d2a1d4c46b08620ea2264c04d09ca45ea12cc259208e1cdc28244b19dae141212cc45b0d9212c40ed91f704b20e2434192e50afa132400b46c984821412332c10505b60f221f1c3e31e4512c6332862908b647dc2584683871215f434042c18582139a258c1d309611a061fd80168963116c28291ed0d560e0c0d2907f02fa17dc13084b124c5199622d82590bca47dc28245158602145206cc0d9261d0a1e14382288c67191c4b64631a212481c1c345ef809609b22f4c68b0e110f8e6e683e28b8f199477f42159a9a085467c45c5951e112a10ac5370429170667d8c3b1ebe34aa277d03d09dd16ae1b680f48b47009400a81088b3b03fc16c87468b231e744054557a2e60d1c4d741a5814202c40d2454f868226ba28fc77d002d1436126925487bb069405882b2864345bc83d937882e315f41c441258a3e3cd200cc45b1dae141400c817106420494192888d062e047c24e848d07ba15cc21c43dd87de067c2be857307ba4c649de8386824b0c9429f82dd09ce15f42b9868911060492192c31710660c92092c49d091a0492275c68d0d1223c2092c12506b60e1a23bc4e50a650f761bd9340833f26ac5618a7b033e04447824041927a01042d5419f95860f7456f417188b63b5c282853f00320eec18b81710efa0e0405782d907f21df4815853f033e15fc23b86af26f10c4e898844c833f067c189844c87f314fc89b922b0afe0df4375438185ba139c9a886890d1a0fb41f59179016a1dea0b8c17125ca0e5c135d38107d505c629f86db09ca05c41df83d30b6214ca0b8c4e5062e05c417291d9064a137a0b8c2d702e2411c02684d92282077a0b8c53f0776411c18b8725009a139426c853f0db6077c9b78441089248bc83b811f0af636549bd81710afe1b74135838107f239840208f7e8703372c0208d8c84d7408480c85e91fad05c61be83810aea05cc777846102e2014c7838239203a13ac5a541719bea05c46de850d1a09014e1fc8fe71f823ab472f8f05201209ac1018052877722e49b6932b015d0066282853f0db60eec2be8389070a037413f80188777146426483bb07f740046f583fb1ff10eee972839707d645c405a84e505c2430c4944179927e05e471c8de680d713941dd806a8a670c5c36591d90649146645c936d05cd023605a80a320fe0232264cdeb20020fe47fe44b19066129e1638489a5fa11fc2ab432b982a2c0c195823689032ddc5739215046d11fe34785970b32119c1704463a26e48ac7e8445b9dae140a22ac11115850f7e0888bd0871720641bcc1890dd10d3e5358111155d0be61d78fa9115909e61078b42838330d45e8834f1a4506be0408cf3181e2eb467185850d4e4b4446741a98bc20704867869105bd05e678f83f51bc504c631686fe81eb06a4028813081870a0432840519dae115418b8ae317b60f7c27a81af01ea292469e8d1500a22d9c1a380c301fe0de2061c1970a6a0444096872b0e521ccc39c82ad0fa2057484c90cb026a030c69540f59a9a2b8c6a48bdb03d6292469e81971a2a1a9c088898b131235144bc8179025a03fc2318c3b0af603d40de8ee082f3160c0f581970a6a1cac39787290e661f543f287670fa247f45958f170b8e0be417990cb0ada073c0e5838b04f218c415f8179090243820d7ced7062e2f6c4c6845b078e252c862924d0db20b740d7445b8d5e292469e81971a2a04446a68d4508b604b407f846318760b1c1ac857b130e0ccc8ec87ef04aa361a231ca491a7a14d468a805f043a34aa22dc5350e561ccc9f387d1187624cc86543df9a2a1a9c524811119f6140408188c31d761ebc3d487b30a8a1f943b38733025a06341ef8d4903d60be417986830692388478b43df931a124449c93710e9a30ec1a483de88ab3b5c4c6845509ea078c3bb8a491a2a2f6c0888d571a7a065c29a85190ede30ec3f9805f0e5634ac09680ff0439115676b8d15149233ec22a810311862f6c3d487b302221d9c399812d031a0e141a493af239630ea22ac98d03c50ff629b86c706824eb2098c1a91dae292466783fd15c6019c18b8bdb131a140c09885050a7e3454088845509be418c172936d26de047c6d741319492333c5718067062e2f6c4c685050a7e47dc68a811108aa235c0984455a1ea22e46d743fd931a078c68a8a4917b61ddc42d43e580964a64012810887bf0d042538d2a87b7462439e43cd92fa076c55082e687671a6440687d9075e168c3408fec87230c742f241a9991606a427c83b3278227f462c8103140a1ecc399839102590ece27d81a983520ecc29b84f718b10ece0d484f713fa31640818c4b1536019c63291fb0f661ccc09783919c2e4ba20d4cc4b191231dc23f81a918fa2a6c63b8535278227f42b680670f961cb43cc911707fa03fc08183ab18b201e40ea41a99896) (ReplayFast.packedGroup 6 0x10a423344778abe18ba143c475050e1a4c013906e850f11d401488e9050d094e5ae847704a63ffc298895c89731adc91088150faa47f4692852f19e911de25c87a308ee36d225cc4b90cea19cc34e87530ad112e635b9243102a1f5446487a324461d4a169c2d30d790d4629b8c5685a719641a882d308c227241c6c5370719118629b853116710d4640b880b0d8a1b1c2308be513922c12146d3f50fda154c17b853906ce464c28542258c8e1abc03093750dcd04665d5828d0cb208942d886b71d1a20543b1877501be04643c742258cb21af46da88150ec61dd4112428d8d8a1b1c0bb84b9183d053646d8d830cb21a5435b88150f7a05345d587cf0ec61dd406f822502322efc4a68bb2829b1dc432c800b0d2a05343e787630eea08943c781ad835a1d1c81642259612184c619414da4d2496c0a6890282ef1b1c3628461160a2f941128c1a81bf34cc3098b5480d3196446d806906a21e3414689da80d3236c35b881f0f12204c3b388150f0a19640348c6b01be36d43628be480d301a46da86c50d8e11844f08b0516be306a034c695242a14d40bb8069144e4ecc5de428d8d6e207c3c488150ee20a343c889e5186620fc5844791a2e60e240ca92fb0f1f2bd43098bce851b271c501814d829a4bea06fc8db0d2a1b1c96d8b8f18de321463382bd0966037a113c55306de0a34113912886a30e243b1878f0c2630cc6998351179d1e3e5848b5506a22bd23c6d1ab0f124f543c6478587121d8c308846b0c2a066c3c2478d93ca2fa46198c2716be2c223bac61126aa1dd43c2cb0f25f62be22d8c69d0d422f2c339869d0d424b6c5ea42fd8aa614e42d882fc8eef26e41ca89b482bb06540ae4775833211aa1dfc53513750e261c483be8ec71d8c309861518fd1d8e591861116391d7658889c310862d2a3a7ca4117a230d44218d0c8e8f083409a9384838b01cc0e28745a22a1cbc7a347378af62802397c0b104564c92394cc8b25722c92150c33d0f9e1b5c3c0877905411c9e1a192728e1f012c207442f9a8a351c5208cf31a1a32043058345085d02be48580ae881743bc205935e8e1b04a477c46ff89ca0f92377cd471d1232022bcc297266914862bc8a4a87773bfc2b984310a41082e1dd8b690c222d82029c20b00a6367a365c6ef0d9511ae30a861116b10fbe89b846b10e20fba1c4c3890c2226f21e9c3d3166d1bf661a820f16c11bde8b7907b251d1bc64278ece8ddf0cfc1a18bf08dbb33f401b8d168d972c4419e8b2484f333ec13c8c0e8d9320347ca8fed0fb22252023c59b008e108a340c72b025d170e29b853119c50b4e29b82d28b7f186c143d161050e17fa2d8c5391f3d16a634b8699142d15ee0cb819518f515e65ee81111a2d127616382d1008e12722b4c6971f2114ce1a28a7e8a3f47fc41583368a333cd49118d48899342049d6446da5be058a20dc79108da106c22644bd98422d740208d1b24422342214c4290bc507060e08cf289631b143638c24893b1a3c21182d088ef1b143638c1c88c31b143638c2288b711541a38b6888ab35349468d4687ab0f54020444999fa292c69690a718790fde35b8e8d102a1f541fb443f99fa2f746968f5f1879108e211916087f318245ae932708e90fde4b3922312210f5646f922103610efe1c489c08777184c30a8d468753345c5258bdd187a34fc02f8d2c8713184c30a8a3e8703246c25a8a8f10ea24421abcfeb1f8607fc7d1405d92d2017218bc62d124501060208e8c858304a4770423987523612105cdff27a106d62df930482e700941ea405d94b6170c531400588b6017418e8005114a0eea0b8c30101f9001622d90ff0009014e41e8dae80832a3c910896680330d5c2bc40139356115453d400585820014020801908b601741608027002611da00cc00505820064020c1d7002d006602e802300260c943c28016800b116c160838903ae05c42a183ab00ba0c740db81b503a60b740e483170046047c164850509b20e048dc90770c1210fc21a844900321a6c35b881510361f543a787e50b5200141df8b310af636540a2805325ca0a3c0204053840e082c0f5806714750106020837d0aea3f8c0b98eef05de11840338053047226f21dfc4d9228100168a0800482e30e2416081d702e10e2622d805d0582009c009853309ca116c02e831d0a0a46e41608013064a009c29982c907120fe42be8573093a123438e85688713136c8a042c187120b041df804d03be18a41c043bf88b60174160832509ca0ed626f82e487530ed41008742800b206c3f288150faa001478c88a715b9001656a8ad9157a001456b43898582116c02e83bf07a60c9423385330b620e066bd845a85830174192845b05822234206801700ba0c7422d832505820e041fb809108ce0e2428283f90752127424685730d0e1d121fcc05d08b60fe43be440da4ba041c3c243fb8afa1df2177cdaf05de37621c0c05d063a0b0422d8325111a141429f8381015d0fde34884bd08ce0b921c4ce4108b50e0608382d907910b0602e831d08b60c9416e88a903ba05c212cc40d04b2367c6c681531b9509661fb879682e3017416e845b063a141429f84e70d120c5c1c08325002e1df424e848d269e1d1200cc36d003203d202ec51900ba39bc22d405d80ba0b9c22d84e50962017416f8171071215f412c82e721ca)) (q (ReplayFast.packedGroup 6 0x5d4333930d21be037490685b08d13187c37988ba86fb0df461d463d95922b4c56185470afd0df61be8bda8beb0df461d457f95922ae453d93d915190df6695837d1a9115562508a6289672b8c55c8a7b151a083c34c8800872712c46388c81153e2c945c88c8718d22fc464684b30d2e07341c9443f9a5a10fc8f18d3e82a7054c3af44a195f62d8c588837d16a511965718adf14c62a34759875a821712c46388c5d18d22fc463d810b0d3211921f0cce3175a33dc55c8c0f06fb04dc596405f80be0b82072c2952425017e072805f063e00141f085f50a02154c29c84a10afe15540d0837d0df21baa2fac0e500be0c7c17283e1107e4dbc28081138aa646ec089863d027e3b0c33c89212369044e34485530bea17c408986eb1cfa0d7c09f46898a72154c45f850b0d120d7c374483f918a017a2f3c1a5070d0f8618f8005078201e2072c0850106026c05280e503460c7c2f3405f80be20fc1f047538f5230d43dd8752909b2b245e18d27184a2d4c69581eb041e3eaa41fcfa50a01123e30f86f3091e22ea1f0c05f0a02017c170831f06da0b9439281c903ca4dbc08f8145237212e407a83e10a4330f469685210df704dc76243e198420c5c1f092d10a331bec95481030f5e0bec3ec85188df702046078bad19ee336c1c98cf28973236c5ae84b8862f29144f689d7145e0c5c4e1463d816202cc1af885887c30f8467143a991b61adc40d86fb0fca20543d58c210b8a18f4746879d12224a7c31683a9135a4aa457843e195922f0c6938d0503d604441f044bd9a06230c67043a98cb60a5431e405fa1fe39bc170831f000a13d417281c90ede4e441fb937d225e1a0c1d48051107e4a345208d23186a343402f8bd087ef308446d86b7097a20541fb87d51a363cd4087c535021d212605880b306be215a422cac9158629ec02f8a8c907f2b4c69c8c2f10730a543ad481f8962341c68e84b3179234e46178d350d4a0af441c4747a2e62c1a31ec96912361b143638a848c0b49d4914448f83ae163c247400183ae077400083c70a09084e0058279229a1a64109448f891e10b431e922886cb0d9499743b38766005a1bacd4716c2181469a8c81186a2f440cc829706e91b2e5e4909b17751126357881f0427170c3da86cb104e1ec410987b50b861d1c22443f198760a9c52483f11a550ede6d98079076e141241ec6af24fe4dd42ec421d897608746d9914108cd08961128e10903f4b5c4c043d987b20a7206fc46b01bd206630987268fbf1b1436389e08f8f25e43068e148f0b14dc67d470b8a6a2d6a2bcc2c70e163d1c0598e6310ad115695e880b08aa1f5c28c8c351a822d846a282970eb50bee6a3860505f509e66078bad18ba2d0c67e82790af103ee61e8b6901f634fc80f8d4c8ebb12c490884c88097012c021935e8937168c9bb849a803718843ae801a83fb0b240fe8a068eeb4af404087b5246a303c5d68c5d04f220023aed07308563f7405a864310d507f60fe87c682bf12c440686d70fb21de40af47539a4634344a68d348a0f14dc60741ad8102082c32c880d0fb206b46408c87244632320d6c0810416196440687d90ea61b5c3bc81ad0a0e47f46a54507a4462f5c5b18d3906960a5c28341ad97a206b437e4753986e30d49118c3c8d0b12c46a58d17187a33f46a38bdd0ea612b4342415f8ea6057c9698c808ea730f407d8bdd271e34b20e0cc81103207020afc81f23fa30d45e8815f1a450c5e15e8137062d121e2e1865915f62c445928b4316962d4c1a5908b026e121a224cc8d149606542244213907a084a090cffd1ff20484551474f8f6a184c34c880f0fbe00dc6888c1911d63452339c75d1649152e3d6854b0ce51d1e32c87590ea61d1a39bc3c10416196427a874f04ee1a5c39b8aad0f321dd4394d0ed0e511dd63da875d0eea065404e85351a7a18b469c47378cb212c489786830f9e1e143e48c690e6e31ec8518c70907b28040818c5c90574d3432846738c7219cc9b548259a1a33cc60b8d34903f30dc69393e917ad0e4e15e8392903330d41a58bd08dfb32046a28c3517a2494c5b046058dfa35122ffc6050bfe192c9144801868a39dc407432390920c8c42647efa6ee1d123acc6cb073a1d6407d47c7a4924a6c47b832311c11f160c4882e8f872e5449a8e0e8d0b0af43bc8684842731a48fd8c5c83fb07f49cb82128ebb2bec3ae8b5a8aeb15d44ba43df87be34323dfc1a70d2e2cbc6b442fb9a8a33cc6918d41072a0bec90247b58d8e1b0c61d4729991a32043948c868237458c08d47ada0a2435c37347a581421e8e1b5821e8f3327b452589c313ae28049598a488f23029c054886d122e22dc4c6898f0ca23d523a7c74f19011e3e617834b17911dd63ba87479d121d1c1ce478d9a6a348c6868a410f7e2f4213bcc3d149632345ee8d17108634fa114c22920ea09da3c2ce890eeb1d4c3ac4763a0ea223c3734753832a1d4a3acc6d7073a1e246d48b1106962bea3a7c74f1a6910fe07d843e8237046c374437986020de20c2c14303060614374475393da0d2c4eb4747832a270a33ac0ef005119ce8a486e48c5f35b47478dc5024e3b220f3c8a1077e27040f389be8973308402084b904e5126e2cf8ec0891f18e424d848f0c5e10b4343936b1eee1b92317d22920ea02c42d8c55f0eb1162e8fd858a8853) (q (ReplayFast.packedGroup 6 0x15c25786f5255228f42c48a3a80af040c51440478096003434880470016016c034853d1652149c1e784b3010248d402b4069801a1a443458dd70096011c02d806921fe0372034c00b059208bc348872900d214f45948527079e0e04259406980160dd434b87290f6a4af432c912f109a15540af881f104e07343e08a8d129a2b0a02dcfa5001a0cbc0238213001a0cbc025804700160e4c15882c9045e1a443458dd7063e016c07f82db1b2e43d43bb83f080b71a2c2ba81fc808f1964025800d05921a3c34582a9008e16fc0448425079e08a438b80810c5646e45d581190962082c1c986850e4e155202bc2870359012e00682cb05921a2c025800500e224641dc805705ae07742ea879506ba0d7c0f288c5093a11dc05180970835015e00682cb00960014164807107721a3c2db404b801a015c0e482d705b607740f2805b0016017c3ac804a80bf03a40ea405ba25a127202bc6250d1e16d2025c0fb08c9003602f80ff001a012c02b800505be0724024806921fe4514198852b0c0a123c040936f0c82077c26281bb20ee10b434d8c2100b64df495e80ef022616147c841139a2a2f6c69e8cfb1a9230ec69584ad0b6103be3a9882480b7016c47286b7102a1eac0e38395169d01a6006811300d21c2202dc05b07a901a6089805f001a015c16f800507e6012c07f88c50c0a01a40778bab26fa056c8a68c2109921b745a18cf70eb633ea077c8db0d2a30845d586b7102a206c40b87ab0fca03bc7468591096a2444547839523f60532077cb51072a1c1a034c8c505be01242c7819f00d203ba0adcae514c61d3c55c414d8b120e3a02dc6c70d86016c6054113801a015c16f8071000a012c02f808d02264e441e0864101b2086424c840e8227204488640d9811a1c741c183dd070901a630c896d0dbe0e0c06c838480af012c034805702b602040a68113246a06b42a684b3050f0d3437e41ad8102320454f8bf118ba1b1c0d6414d82b6015c32c804b001a053416f415b80ae01a4025815b050d0a2600587b516861a64287428785120a1c8a684b30702321c5928c8d0eb6322a1c0d23504f21a6431e43258c3217340fc428980160a1e2c786190bfd015e034804b001a017c87f80568243069c98a80131d95044e2a6800a80af0ac40898121041609dc33980570ccd04862f184250015044e6d98105165217543c54069809601a414380dd050e01a432c804b00be03fc144800b09660c94089860f02410c960058bdb0bea322a144c58f273e13f2143d0ff00d1067e312912d008e0a1c2ea928482431d741f0810a80d301a4025850080d3012c9c8850500d21cda025c1e5001a1c2438281e5001a017c144819f024214e42a98e230212140c310804a824314e427a84e507de048400b428983ca003414486410e1247dc0cf86170035067e00681e50e1213d40f282b100be0a2400686410e4a43d400b88b907da4be40cf91b900150a2600682de82271284592400d82260a240064317884e36d217dcd870a010a2687f850084fb1e346918137186907460e889aa838f30845d589670b16335447292ca82631d1c2b38e8d0e8e065c2ab400d8226140402f875f02260b7418f800d165202b420c8ec304322d74858827d000a0c9407f83c10bc6119c20884310876103c031881122b60e1c1a490d7048a071c450858100ba0d5c1448b6900a22bec5b1813116210a2645086bd103a1cc41c083bf0c6a04bc09981110aca2d1a006c50108f60c7c13e800505ba43d426381071cde1dbc1e08289001a1a0c290837d00a20c5c0e8829505f50746897884515a5003646d8c2108f60fcc35e83f7102a1f543f581d1047a36ac98c8357039a00ec4089069080a01bc051855f00190a268e8837b018621f4940423d92ce043c6da41d1984225a402e8e8d242a346c087824b041e229c0e8852d047909f613e81fb0512179a1bec3df148103e67a58edb02523742006c0f903fe3b847238fbd1f8200347e240dd81ba0df217dc1cd1f2d044e7d2805f0ebe0c7c002832506da43d407f811308f646e427a93770102126c0fc822f0d3612f417d80f50a4221342c292d10eee14643c7cafb16c62c449c387e1253d146696883171842073428c47778026298c546820f1dc512f604084b918422d7435e881510261eac25e86fb039a1e3a37dcc2116ba14c41d48ad915c22adc0868ac0897b11843bb83a90df612f23c7c96704e63a32298c5310a6e2ac2089c5530a72388c08946fb872a2d021efcd23186a0f7c37d475f83ca4e442804419a3ea1064424475b852a18b432d87fb0ffa1fac3f188eb253e2df2382c4f500090d3600587b5257a0d34287437d8102002c3da8775096648d437e837d035b1c14592414d810207240a6820b246a057c6c181ac8eb31a2427e40fb8eb230f45ee8cfd057a1a6407d47598eb22c946438bf11072322a3acd23505620a6c6be863c88cb1194572457f8afe2a7a382cb91190e31a45f882bd0d4a160c8058740869b0a4c1a681991c5e41ac61b434d985e0d3469e450f8cb22bec5888b250a1e2d6a259c00b123a2b8c54f8a63246a183c259466795a62b6c54f8a8d1d664ee231ec00b0f6a45343ac898503321e3c9a145ff884a17fc38f45b18b060ad21bec00b225e19642aa863d039a4a341be434d9a720d3469a417583321c1206ec6210c72) (ReplayFast.packedGroup 6 0x14248810d004e008c35787ad0716061400985ab03ca01046ef85c327024d149b885450ab202dc0d08387019e0354035814f013242541d5844c813310ac04c86410b4623cc11c414f835e336a035ccf317a2343475d8a408027298c5718a8d002601ac564410d8aa61d340d08438804f003401180410d5e07940a788c70dce15141a480270a622824139846124660af471a92c90a6e26ca013c02316ba3084020802712ce1e744b48a8f021a1a5433b869f0d422ebc1bf8b70821b1a5435b904f102a204c3d5810d168a4aa44db40278046009a0a7c02303ca2d7402b8071001a4e04020862b0c9e053c0138967096a056c0afc6e30cf20d6a0add38126e2156405b86bd034213c440d414f8a622824230838d0d420392013cb5d0895008e02b8041001a140435786470dce01842ca8071000a4e0438c85530046009c1f386311e05015e020800d0d5e196402b876d0c7e152c94d87150e7e002c0a78775246a3f54040800b0dfa4af43da83b2829f1db4465818b06d609fc357854b0e2a002c94d873f0692151431f86590aa607042bf814f201e377c2e1801702b6057c0e682931e6a04543ed8c19181e1ec471d415f96860ebc243415ba11a31720a7c5c1054d015e020800d00ae056c0af84b3029e0e04646414f896645343da92350cb20a2413c8381052a1a645c88bf118d2322c36b82bd041e12b43b08779065a09240a783fc82ef151c59340238b2a1abc9d2822904460ffc01184c482b70894005414d8c26184452e41318cb236d48d5878902ed015e02080570019039e3da82951d12039a090cb69187a35346468d2d041e04dc1498f2e81cf2fc464580e718e1015e112800b229a09e434c84488083003402b88cb0eda18fc94d818b008200141ae84930cda0dec1528ebf08fe0fa478140418082015c006876d25361cfc465818b0d5e4dd41b580b504fe04c42af90e7063e06246cb81208263015c00686af1196154c0c2853f0eda062c1b5827f016a02849ba929b0e7e18fc020831f071613d44028077026225fc320936f20ee1dfc960802882632a345648013026e3af202bc04100ae1ed49be800d229a04c40a6836d000a01c40d6819f04fa44bc0e8868301ea16140e68568829b04c402b804105620c7c0d382770ce61e640a682950af63d620a6cad314f62a345618843153d04c6382800d0d5e015c02087ad13de061408c82b1063e0e2c2908fdf02620a5458841318a423f7c14d8b2519160a547e441198562298c5718a8d1d662b24073c20f026e3cba02bc00d0d5e053402b4041801a1abc08c800b000a01c4020876d0c7e0d7c1ae84930cda0dec152847f07d206a2020c00d02b60464005800500e206b435780e7033e071c31586e50dce15141a4835f0abe0fa409881bb0d6e20743e6804083771a7c5d88e5d139501060dd8b5d03fa0102098c6a10016071c31581bb16ba01c435b8815102620743ea87670f9a010415e82f503c217842c0868f0b32165c2d28467221501060dd8b5d242a308402081cd0261071e0dd8b5d038e07540fe869f176224bc5d78aef176e0b0c296820f15e507f634a86b7102a1fcc31a904f1a3507565bd848116f1071e35081bb16ba1adc40a8813055a071c0ea85350d4245ca0eac7eb0d421a540ea8d1b0b0a413c78e93870a122d320eac2b90e8d071e90a86a118422d7474680410b8a12d40e6832b135e1d1c84c8b0483772d74213823c833f1abc87383b70bc6041c21082d10439039e006815b0232002c0028071035a2d7434a86af12d22474073862b0dca1b9c2a28349033e06ec538900d132506ee34a86a11e420af435b88150ee20c9c0dd820f0a6a296a0ddca5f22962b3a073c00d02b60464005800500e206b45ae8969123a06ec0738a4d14ee29e45388535046d039e006815b0232002c0028071035a2d744b4891d03761a543508f210d6e20543f580e7038e2ca41e7821c838f346c12585850bda14b41078a5881cf293c54380e7151106ee5658413157906b64a583c7218a493436c800103ae199208cc00d02b61abc02bc5950c8e250c08c815f000a1b94373835f00ae157c1f484731f1e3c0a02bc0570a91067e5438e5d1329057e112800c82b70534382800a829b165432380610e0a20f208cc61913060844862902a80a316142c48ad4801b0144006850082270c7c1e6400da08e003207dc1f90e4a3a5a077c58505220e62025c623000a42cc02584a5236215c4375404b80960012074c4b101022eac6128c19186a30bc6078c3d0a8e18440a5875d089e051c7e640dd895e4bda06ccbab180a300c6068c070d8a3dac30892ca817b2eac6048c27183a305425689271f0213a40a3919a815f0d2c9a1408d83b61c7a034cbbd16ea2f1c362834125b501469db800c80970d741af84932165011e05e8d30801b003402380710096016c280868b21fe0f3c26f80d91652028404f805080b739bc280405785921a2c873853b085202ba028c08d08ed012e023800500960034348868b1bae0b2419784f523723e941178057109a4b441658145023e14841be82c9045e020400280510b0a1ddc28c8afb16c61a943c740578096011c7d290450c1246e4002800d09ea020419782bb0972236c61086bd102a204c3d586fb00ae073423083a916ca2d040868b4880af236c610827300ae0ea467840578b16))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c8258b21191203960728a9a81d32d746da40898c824e04006884b0fda1a3435882c509b213d49b69379002e45e43be911f001e1b32001c001003218cc77e80e88003017c001850109ae1364000801b9106020c04491828003017c001850109ae12ec28280bd0392003480886590002006c61089150f7e043c394912f08a9043e5ae8131021e412c68d401b80be000c28084d71041000694e80008007411c006812300063e941464003824602f40f2936f0c820034358805f0d1a1fb400181c90032404416284c50036136427a82b1110a3d0c9b68017208a0d9c1fd877d08621b3412987908247017c0f280bd0c824dbc0fb8820822f0d9c18a410d8076048a02fc117001a043428087ed0a06017c16286b10d26411c24a81370b2a45049c082e526de077c09f8045236a0e9c2264137a08e003435882c505ca46e43208068824742141304117821a1404281805f001a1ac482383c5208602f2089c09f23c904360488a0f00be00343589119017a038683b804d276e077a02fc00d058a1ac4349858f01c2017c28040e1801a0b1435886930b1e1c6c070828d0d1203a602f850281c3003405e82c50d621a4c2d685af2232140c8ed840b001a0b1405e86b10d2616b407085af2232140c0ee87ed0286164c38d82e106023bfc07e86f7081d038635881170dd10066006801922d20d8435880e112c21ba2070c00d058a00641b086b12186145418a82cd0ba21b9a00cc00d058a0b940db86b106520034162801905ca06dc0ec808701c2156c071d0470a0103860438019001a0b1417281d90d621a4c23a85f901c20dbc280853b01c5038600690c30d620b1407040e3801a0b1400c82e504aa47dc28283c109cd0386373818502e1006600686b1058a0064166836122d2060418a82ed01bb16544a486ec803320ec00686b1058a006434680bd036e48a483a80b1105102f6006901126050066358869303861d8a009cdc300260bbc6f6401384020b02006c00d0026006402dd047276e140200cc359058e4b8400c90ff1f4a0cc407192750fde468c8ec4019858e001400c80bd23b2016c28040bd80320b1c97081b70a0207948dc80f701a900661ac8333058e421c9708005106639bc27a83c10a86006408380bd016204ec2bc40bd86b23d1c28d851d017a0e1c13d85f3062502f68728811034a215200cc00507820b1c8ec80190121016e1ac908701ee3d1c0bd80b1013e398c1c386eb056618e427a87ee8027016c98e801280e71d541318093056d016e02d800d058e02f403940d996ce2c945b480c98d864d0a05ec05b001a004c1b282c7255e4bbc25d90e726de11043578123066a1b846c391bf1c7e10c421a843b073e024416e873510c901ce18f870880b7004c00682c7106603640ed81dd00b6422409e85d50a7a189421083bd08a5016e00680d903ba075c009883305fa186417d402381c2008a028c24516ce2c9436180e10179011e5318ab915ca011c54f4013801a0374009805b0c52032482280e90a01004e009800d058e037403981bd00b618a411090450016472489792af03920b7485b824d00a24be42808543141e4f2202dc013001a0b1c06e807300b603540db92ae80b7003418f8f888027003406e8013058e01cc95781b70e8a079402d410b8c9a134a028cae300a22a7c56d83450c1a15a2074c2c710663d7408283c881bb15bc00640d9a55e003206ac2c7222a1cbc3fa40bd9afe4162057c2c706764c943fa40999aee36041018d5080e31df4207801680d70cdc7fd86e880d341dc8bb40618c96192405b405783a6076416b830280971abc46386e70bae062c47740478d323a22020c1c30651009e1bd821e80470a5459240138226076c2dd400d801a004c01188cb0eda18fc178818b004e0dac83c804a804f188c151828504c2110c335402380464c74009402380ae009c009800d008201a41a0800d0026009c02b804100d2377c0118e8b010209f402387c700c216140358d2d17ba345c69f86a7056901ae6ef804700c21614258912f0d5e18a4035880d03d218ac3728545164d01ae6828bc3057a4152030cd151a5605dc69e40478d5e187432393dd00c21b9c239835f0abd008e0068013004e015c02080691bbe12c4897843f1d16020413e8611101e042c01187bb008e02bc09b86ca80d33a2c0744047959202bc5e1402780264c7400680131d16015c02080271756011c497806900e20d040354071808e01a44978c21175601ac35b8e8d102a18343de8d3b1a522534689406b981a11b461c4069883a34ca023cc21008e01ac6108bab0d2a01c403483410da62dbc5b9814b16e101c635086b7102a20743d587bd0f9a0d043508bab01b203742678163020627a2035c6d317561a540358bc5177e2ea40a58bb280d71a841a080bc808f2eac02386110895011e18b860b1a3e34240238c30804f0034013801280af411c0094041a76e004a013c5950c3a191c30081bd1c21004e0068057000a01c400988cb0eda18fc0c581be80472b4c56181771591004e00980410a01004e00686af00ae008c3d68071000a0104248838b021a061401381e5002616ac04c8071021a02046ef85c3229a4df406a88c70a8a01ac0a7858502b6289451789ed13ae1a9c467415b8206133c3d787d91e6a073445a8b5302c22c4206ad38102bd0266006805700e2) (ReplayFast.packedGroup 6 0x118c08241a989fe001418f86bf05b222e40d2cf430209068629b899a829f1a5c34c8ab4820b005c3be85730aee3f442378821028501e6002831f0d7e056c08282dd26da0b5c03c8f4309ee001400b81a10efa031c0558e6f029d0416002831f09ee1afc0ad810500f247640d0c01708c606843be80770142027c1b592ac834312a499e882e820b001418f84f70d7e056c16c90f5020e136c2718105053a1b6c22e8dd71e8622e400281a7002e1df423e84a908624edc71f8dab262a1bc40d087a3105e178c8c841a1a62a230407f80ab038a48ec10f8853026a0d242a281a1134237744cb41a182c643040cfca7102222aea0c6c27f214906064c88997254a26a20bdc0a1013e1e8a0bbc29b03dd05d69de9143214905c60d3805282c7299c0888a9282c313940f284fe82bf22e49b6932b24b9056e0ad81e509fe17f416e81050819056e002831f0d52079427f83d309ca2104172414fa67a11dc2378fd0829749b4034414982920a4c85c414994ba0a5c56c41459352264414b899681e71ab416290c301e6075c8b3410f858a1ab407a90c3020a043c8b3414390563f4209dc7c30f2e0fd409bc1491e3605247158e8682631b140ba41258c26491c93b412390f2184c3058a5e82430ef41e882ce81eb0b1407a90c301e6074c8b3411d90062a2a08cc99905f2269a08bc535022d03ae34b80ea822f14dc59d40f5858a03d4171936f021f405c8669239061e02c408e40f5a6ee03ce07990250622405a079c30f061a4d7489940f18d8e1b0c4f440eb8d9219ec33e8e070b4d03a61a3854e81cf051c84d40e5883e08b206cc61d074a462a030c61b04423e9c04a809301b2020c32f8721264a0d8c030841f0c05020631c821b1ba61a34343808126d5038e36382a081bb03cc00040d98b36108a063c5dd000102f61a9800081574a4c00040a98d8a052a04ec7f5028502261a08b26810f20cc4924081818e02aa039c0cf049d006e007801a80c718e44b6405f844210da02ec27f056d016e35a800080a31724038401b814a021c04d80a70152234c834801a809716549d24047810e006a010c7490605006e041802080333d847a981ff1e95003623a809b056e485a000c00d0d620b1400082cd06c245a48b28181062a07cc0f880dd00b608aa000c0190a023e940004019a1fe0006000800d0d620064028801b0092042413680f10b1a038c821401b80a20064000800d0d620b147d7801b03e6011c6dd804b0c5201ca025c0190a02006c0288001003200343f691f500961fb40f993770b461ac417b8887236a154428185cb0ba606cc366870e8097000400687ed23ea0b14358801900a2011c02e8b5d003636ec7d785a320de174493f834900950176312805c808f168c2ca8b011d81006e0068faf00a2000400c93770d620b14708801b008e18a43aa8263012a024c08482b701d6045a023c0190a02014400682c500021fb489986b1062a0d2482286250c1247d42a0884b00324ddc708801b1f5e012c4438553142200343f685410d6200647d782c5000201447089377003647d482286090c4a44cc18a83490096154c2858411236a12ac17b862b0cb203fc0c6805f0f6a011c3c28507085e3c743f8878906e60ff462e4047801a0b14000801900a2384407f8faf208a182431286b10fda44cc18a834926ee006c8fa804b05ee18ac2a085530a1610440c6805f0f6a020402380d90dde073407a405f8cb21af446a8815112e1fac0748351055e3c7434f8b2101ca0852025c08105620b4c2e1804b023101762c685ef0b71014600680010032014428086b1058a0a3482286250935014600c861b208a140200dd2630462006c18a404b8242039c06c4019a76e0062011c1950332022a00dc0b12265006600684510562000408381050d620b1426d86930032006c2ca91410e36480c1e4821703be41ec041809b014a36cc834855f0dca1744010c2451b5621ba00dc019001a0b14358800109b61a4c27284e3020e0414011904307f2012c02f80510036007c010859e80a30034358821708a20ac432c800101fe0b14031803b0eca37ec141824501422214450805d060a0d241ab80890e160142044c8a10cb236d435e81e7103a1cc409981950aca2c6a00dc00d0002136c1628105020e006435884e309ca1a4c02585050d62006c08e888506ce122c42a840f012e028c947405f8d62041c8219166809711d430d93268047003416286b10002136c3498107020a4a743a44019801a0b14358800109b61a4c27284510562041c08284f5117200642ca91410e360f243d68b5d0642077c00b80830cc2091443788b311461c4c45b4019800213d445c8105001a1fb408e84e508a21ac41628f431cde0794442801706ce1df42b9848d0ca2096a000c00d00324594000401b8d6202c41b4821e8007007401084c48003017c001850109ae136400d805f0d1a000400185050a0212ec0258efd00324e940069011056212fc0a281a7017a0724087912f0232116c0118f391d4a051c7b0404b8c7e012a001d047000200343f680bd0392017c34680192022000c320936f03ee022428184c5092a3d8c17b93f50aa61d34315863f0692142c0c68411013903d631f862b013b048c3da809d0f0a0494217409d96ba020402380d90dde04946a6809d01e9048e5ae865911aa225c07482af06a2)) (q (ReplayFast.packedGroup 6 0x2852095cce50c2a1a5c0db8343022a1b5c30a8ab3039a0a4c1a187890ec2091c10691a7142a0d2409541b78d8a1b0c66e80ad19d106be0d78ab30cfe06045d38343036e42941a48cd3220a1e0c3b58da1142906de3618ce90c56191c2038ce6835f04541a186130ca60db411982b1052e28540d38587032a1e046b187ce8303385c00040f581ea339c31f8fd481eb16f43548a1519a6090470b8ba706f205d42e782ea81c731542d085bd022a2acc0d78c070d8e0cf40718ceb03021d9c6d28ba701ea0002071c0e3000106c6316829b0bbd06be2de82c718aa0004354919f272a07ec5d38a15034e173c0d6c1951ea5038e62a834518aa4e545d386970b421aa450a80e312ee4f2a071c623022a06b40718c06835b0bc408a82c723b201ac1a4806119d21b0c28941a9863a3eda0d2d28302e905468bf8b570c2634ea06ac1fb0d5e23ca013cf9b1bfa05441408026806300c43a580d4833b13e4000419380b626aa0c3c1991429060634b8611101d05fe3548fd122921b9a06cc0010d52187473c83070c8e0ce473686e701b2130c070863a82ef0a540e6819c822f08fc3a041158a56045470688de822b23745d58001263a045c0e6939b12620a5436886d5235a186c0d881151e6a49a493e80bd24b5048631286ad11223bf42c683d102421a4c18185cd259d03d6356831901e905466fe81511b5505ce74f8d9f04023a82052c0a5277d05be3098e8924f641220b0c03b1b55056e16e805282b31a3434780fc80bf189c2c7805f2695054603b80c2829f00040a5c13b02930c64004413b8482000208dc60f03250466004824081b30c642ca86b3218605bc06c9395009219d2082c14918fe2a6414a8b1c81af09a40ff81ec814b065c0ca8c78812b1aa40c480d71b39013e00086a923b20b9c172831d0d1e0b2c164811b0232029435d81050bb224ec326811f012a04ec41a804f00a6033c2fb413ba3b20b9c00086a905ca1aec08f8095063a20bc17380010d520b94165811b019e014a08fc40500110256172868f00021aa48ec82e7063a0b2435d81050bb218fc49d82cb0236046405280090b7a0f2c27c84fb080216a47dd804f0a6a02542de8fbb14aa08940789113071236ac4cb93151eb504166ae8046814f0d0c86a40a585920b2c18e82d120f6026c05280a7034641a420a836b0209046600483e70d75042618c91d6820f21742074101868e0492070c0a1013e0daa06bc1870f89035622b84828197035c065844c806b20b43c98711226a073401a4097820241da048c091012e26c2067c17d02fe3672007c0b1001d025e14d82931381024614a829313fd007e8b784788037475450f4015a41e09fc007c09f056d0026002831f00361aac004801f0d1a163400a80e1001e001418f801b0012007c346858d0122005200fc2d70d561c0400f84eb0ef602d49bc401580120b5c002831f00361aac90d84ff00120b5c002831f00361aac00a938126f1005627f800905ae4db4002831f001e006c35580170efa04242b9934d26e2005498b80c70d99005600b877d1dfe15cc002882f088a060c12c40098012001418f800f00361aac17286910d1e1aec00a83971dee45e405a88f2802b1a440484009801e006c00a80090d760b9200ac005003613fc06a86bb019e003c8ec80d5059613fc348801b000a0c7c35d902b117e047c16481070d56046409d815105624e0411283eb184200540a58097014224a40fa862b1b56053c29880531352265c40c8990823b2b1c54e811d156d052e15884ff089a11f42b993710692481c6d58053030104ee8ec80050eda18fc465937527ed04668ec84ff000a15d2084c8630afa4de43be41078d56497444f877303ea0a2c05a8ef71da5033e41a8ef702b21504438403982ee00e4633405d896e097c067805c81ab003c1724047a14a4dd47e8401f8d260e848bc401d86c6469a007c8b905ba001418f80d5003e003c00e80a7021207d42718f0b008d035687a82dd05b2001418f801b0d5604ec06a888d020e0f6206ac6ff117203fc35580050fee168c27f80170296056c0b091250afa15cc2bb8eff0a46182434985810b2a411c1dd80d50232481c9b841198cb230846d585db0a6218ac0d28173133604644d14173832a4dc41a48172834b299c53e8a9b14a2226c48f4173829e1bc41ce816282c3168c45c826b0ef9056e002807707d61df46f48efe829713fc2d186ff11720d5400285c70efa0fac8b880b50a2104ee16e8161249901de05a8806803701dc0528833000a029c1b5801d023e003c03a801f03f2026c0d18105000a0c7c03b8833003e07e4007807502760b742718f0b003504ee04d80a50346029c1b5801d023e003c084810580a60c8a03cc6630e7901de03c90ff00ed01e627f8fa500ef056c002831f00ee041402682d700f21afc89d4079820a0b5c03b804d02b6001418f813b03a6156c03c413b800a0c7c02686a909b2410a082c15b020a01dc9958005063e1bfc1da877303f205cc08f813b00a6052c6d58151056104ee8ec813b034d05ce00881728297266c0d0899d134a268c39189a882771aa42ba410582b6005a03cc6bf09c20e6c0a5407782b6001418f86bf00f213fc03b936d05ae069203bc07902b606a48ec8105050600ec03b800900ea027c0698011027e04ec00b410582b601e4002831f09fe) (ReplayFast.packedGroup 6 0x265a046c1e52722266c34c81150326268404680ed134e1b0c07d8997262a040e1a28f5a81db4f8427f408d81da182c30989a7011a264207dd39103260c7436084ff0d0e16ca076c0ed032503de18c810e81db385c00b802d0231038e27c814a802f016c57280ed153a038c53c89a90d52005c0d38ad1033203dc560800907164afa07bc0ed153a005c56889a90336038c53c8ac1022203dc55b80f99186040c7ed40f780b613e457240ed80b63b5c57240e380b6385c57240178002005c07b40d98b1a3a12054c52f0151035e1a2815c802f005c06b800101ba26a427b811c81af035c27d800481af016c57240d3863213ec004406d834e004a017c02f00da035a068c6e30316483c334402d805a389a064c6c7022a001c34c8d8b22a61e6a059c61b211e0344449408f9dd237840938ea480cf02440a2405d800201745f38a8707220c74614831b16ea03ec09c405d950e0db40c08067184e016c02e8c2e80cf06045ba8a8706da016c61780671852304c0f586a9048205d41bc82eb13c50176047805d01a5023e31088ed25062dd4543805b185e304c4f181110c42023c614895703d60254770408f950e2dd41c8831d1852255c09c405d80ce309c5f3834500b9019e5f380b3185a0a6c4f18e8b05623bf45fc815f00ce378202ec001185a2f9c14d805d0192278c5ba84f918262fe40888067012a369c9718ee480bb2f9c616829b0c221a5c476811524fa023c2d281cd160e036402e80f10046456202ec8ed185a18442d281cd160e036431481c9009e1aac5ba8be701c6078487a9377034e06546e1832900b9023e30886970cf6161482c808f1855038e5f3829b0c2216940e4804f26ee069c0ca8f6122123d4a069cc2d17ce0a6c5ba86110d2e30a44f1817701a62c1c08a931d1836065406dc6c5068a4562069cb75185207ac0ba8fb7019313e400440b391da1cfa016c3c31dfa125c0164017800202cc076864f0aa64dc49c086af110e13dc27d80c9016e038c06d80d3065e4de407b8121002e03e41f2831902f103e605986af01da4e042a984f709f6221c32780c9016e4dc407180db065e03dc090801726f2034c18c8109243605e207bc4fb0231038e05980c9110e03b432786cd0e990326059855326e214e40c18525019e130443440b38166038c00080b3027613ec29c85530e9a03dc0a18d9d01f2032436d85f10a160c2400440f98306145a07bc5530a7211a4237841681c7154c7ee40b3910e154c05980011d6236743038354816702cc2a980e28167154c05980a30002089c0a140b382fa02cc0d140c98aa63f4400040b3910e154c05980c90e32038a064c0f701921d3207bc0b3208e154c1ad80e39b3a0002064c4a3000902ce059855301ee14e4285920b0001029e9d591f91e3101d674f8f4b028e3c9a039c22b234a3792031c2411355017e76d82051dd100b68f390850c3e3c9494883a3020d004e6b48f5a800f000470b8ba70026173c0038001063a06ea009c0010722001e4a080631676001c67586232506339c0098ce500c62cec07181c900e9004e0318b3b03b6001c67580631676188c5d38f330b9e255c62a8a15034e06b2003cba718aa001c672834500c62cec3138ab30536004c0ed8f3319ce0dc49f28783180e1f8c02f929f19d1004e0318b3b00020d241a58c070d523adc0ed82c700d60b92003cab318aa0a6c5d380631676000408a86970c2208ec603800706921aa4373862b2352469c32d8ce9041a3cf2003c0631676045462a8ba715660a6c30886970476301c00381c900ea0ce40644007822a31545d38ab30536184434b823b180e0b1c329802d00ee018c59d894105ca456c28f8a15101203e4053800702560eac00980731f4e33a41a28fb8802737b43868f6c800f01dc0078eeb000e09fc009412b80c62cec2078cd302223be40398fa72105029e62a8ab31926019c0ca8dca805b018c59d811518aa2e9c559829b0c221a5c11d8c07014e00b4064c0c919d1029e0e480a718aa06040318b3b022a076c672812b1c2233a41a2928c8257434408dd3450ef5029e053818100eb31545d38ab30e4a173c67380631676076c0ec8ce500ea046c675829b204e488a08dc0f5000101d65598a15192601d40338dd8814f04ac0008ba70e4a173c0d44063822a018c62a80a719d6184c0d781b7017a301c363833f023633b4746869d1e26339a0ddc0fb1f6d06de0318c55036e0cfc0df41b7814e33ac309806318aa04540db81bb10161b1c0dfc0bd180d06ee0318c55174e06bc34a869719da33941c883250b9e35d20dbc06318aa2e9c40b903919da0e4418e85cf01f606a20d7c0a719d6184c08a8ce90d860d1c08d8ced035e3c845d341af80c63154095c94103c5046e0318ed718a9029e000806318aa03d40024063835e06045d3812b180e0d2c08a86c70236339434b8063014d06be0318181174e04ac603834b0d8e04546768695014f029c559411b83022e9c0958c0706961b1c1a18115247e046c6758e89266a0dc4338820d041e1e0c674876b0c320c1c2e78298823706045d3812b180e0af41a1894112ee1cfc39d8ce919ce18ac2c4811a80c7184c675860f19d21854672812b030248fc5d38c07266a0834031412b800206bc6758181174e0db4119894115660a4c095861f0d52191494181fb0b9e3ec484f8f53032a))) (q (q (ReplayFast.packedGroup 6 0x1e242d383770c220292036c00301be000c01b805906da0ac401e80dd034e01b2024c0ab01ba00f40fd803706da000c11082b101be069c024805900db015c69b88472541016614d829316b1015e01b836d034e000c15880011ec2029401281cd00b101260d382b1178a34bc5978105217500f606e804b06da069c03d868d00021aa406e806d011602ac01b836d000600f4158856b00ae09b49bb804903ea01f202bc68d1066031c16380010d524bf4027805709dd00f634680010d52037403680ab018e00f4027877b09d60e842ec917111ce1014029403d84da4ddc024803d03ea36aa03dc0dd006e02ac1b680d5027601ec16e81a700fa456c011c023003101f61b681a70046134203dc0dd00021aa41b6808b027601e41c5807d00f610140b8407d8f3e05c203dc0ab01ba0354000836d01161aa416386930276013c063883300f2042c05b838b0b2e01ec35c815905aa3dec065407386da01ca03dc40f21f2014a03cc0dd001101ce0528b2f09da4f02036c833058e13e4004848880c70d14031406986da069c3618d3b27820a6c6b24063898e045434c836d20b201041ce403786da000c00086a9002e018c566818114e201a408a80070d320904036858d1d16195452d803702462b3c1a1901b04761b0c3d8805d02de16740e4804e80db01a4003818100c62b34001801700b62b2c308804b159e1b0c1a28e43095a2aea034c18114e2018c566888b00021aa427c8abb001201a4253805c80d3016c1b6833d06964ecc3b58783262a0dca031c0010b7a018c538831901e603da031c36d262a069c02d82e900021aa41c5819f1da9003602b813d001901663a087dd0ea2081c0f58b87068649f2026c0cf08e101060528295004900de92b8a5a805b16a450b89f11426184406d402b834e005c0528dbe8007000c8a24025805600b200dc6a90321000e001800102761aa407d87f70036034c4bb831900c61b64039814f006e14f40128822806f006c01b8331015d006e0008977000604ec18c86a900c6188c1788167017a190c02685fb018e006c13184b70082135c3fb401b8c460004001816725060bc44bb80370d52006c27180430fee168c2cf826c80370004178800312ee04ec31181670d52018c18c8037250602f402684470076190c2fd80c7012a033c03c862b034a14ac06982e505760154268805301e205cc02c81490036103c1eb8b2f0d461a5c2c1819d00621c0c26587a680b327ec7d2884680ab014c02d404d8c4619bc2218264806f000c713814e805b26c40cc89ba8057065426e4025a1be483c956400b801628ca001c13b00020c6400480010d5204ec01291450a7a10cc21e80630c4241140d391470812016402682d707360eac16e81c90632194c1f98977104600b42008fd50de63fd41c580972212143431f805503be01ec03482330556021c2558003016e06140b2807d00da00dc015874304de3d5a03ec977022a2cbc9e08aa70b0a169c3ed87b1099a03d40cb8030806f00dc06280bf1b1100de6e480bb1c7900ae24280371b9200ac71e406d80da115c418406d9ef2117c7be4037890a1e8471e4025806e009402cc2571046053a01bc0010d52018c08481a6804b000409d83190d52018c01b8085029e0094252805900da124c37c80ab0e7602f49b7813e80db060c2ae8d9c804b00dc0a7833100021aa44bb8185018e0504012806d0de64dca036c61f0c46027202cc08500021aa40c28645018e127a01bc03702760b5c06380010d52191418c8833067606e4004800112ee124c430808d05e100de09d82d700020c643548063029e00dc00f84030c7e1db447e817e806f0004354806302760c640a7809507e60b743298037050600fc03f908525223a64336862320a602e4070807d02d204dc3cb87431c12016422c8275090900de47a814e8063061c4f84005829e000400284fb00b900164ef8001000a038c4ee4005800a02044f5806d13d2182c07885350d32362c40787c9006e1eec02d80a713c200c498e89ae8063001404089eb00da27a4305853501e2202c3eb8001020200c4315862d13ca0bfc4f340a781ce428a002c08113d601b44f4860b0d9e03a452a800513be06744ee80a9263a2782036c00100da3b5c52a406d829e01b49f089e480db0004120808113d6184405687df014e14d42b0836d033201b2040c0d113b2066452a8561034e000404089e901e214d407289e50c1a004a072c689029d034676b80008103000431085610d52020431c936b1fa20d240c5854501a2063c1ae80e50abd03464ec8a5503320a7c1b940a7863a2762018c26700b5002e4fb89cf03d6002c51c8a3510be28c49e68107137600c40d88a36806307ac2de81751f6e162431180bd0c56029c78b80ef0fc21f9c14786630fd61d441048fc3006217aa05ec6230d52429437280d1017a0bc2083c293039a045a05ec0ab214a1aa4372818b0012023636c84930de61972033c1db2729018e18e86c080b700040a7805b020e068405e808d13461a5c031899712ee13ec4d389a1262a1b0c3068f5a80c70c7436083e30bd1016e00086b500b60c74031404b9c2206f4025405b811a268c00b805b262a069c4cb89a10c22041c0d080bd0d2e2674098899f263a019c158830a80b7016c4d5810989f6053a083c19d029d03ee0ce8148817b0d041a28995017a) (ReplayFast.packedGroup 6 0x3a64051809f210a0c7401d82d703021aa400d802b22563f447a280ca80130034000813b063a069c00483ab0092072407d81150006016c00a82b1071214cc49e8b2f01d600c200ac05b000204ec18e81a701f600241d5804905ba072408a80070006418c98e8447002a007c01187ab036a003c95683490039008e84580331439007e08a803114360a6c016401d8f9200740528a23214628b200ec781068a441200ac5a913fe27e44f989f113ea184405480ea8013005498e8008801b000409d831d034e1aa416e81810716014a004c00102760c740d3801503b2074c0c082d7029e1aa4006801f0096100c1f383e900920b740e4838b01f6001c00190830126020c12b90b7005200740c2815901fa1764255862b00a6069c02d85a92786001449e807323aa00244fa4015801a0054000813b00060c74158804905ba069c0da800102760c740d381810d520e2c02a4015800204ec0c082d70d52007c025800326de0c74158804905ba07241c580fb01060114457862b034e01540d38b5d022a014c49e80730b5202444fe8533014a1b0c3ff400d802a000409d831d029e103c00681810d520e2c16e8054802b00540a7840f000204ec18e8003001a0ac402482dd036a01149184015800204ec18e814f081e003402482dd03021aa41c5800300a6016c3149063088606d40b6873d001e1d5a006c0cf21f1002e0d380548013151c04440078002385c0688001000e05d400586a913ee2a5c5c38c7503d631841c582ea800f002400580010722022c639800d027603ec7088115000e31dc00a81c91e6a1f6c3d888c318c1005600083911c2231dc54b8b8718e6013c07f82d921ea318408884ad1dc23b6c12182010d0100360008241037a07840008391152e2e1c6398697120203ec0248115000e013c07f82d921ea012c63b86c30b0a318408886a7095a47ec76d8ee3212a090c3d787a9039e07340e583ad0e561da43db87e90dea04b409782f309e60af415f80c102d609c429481548013003400085e50302002477e800d81a20604006800b000600040ba8c79152e2e1c63a81eb00c63ec492b8b1a801b000c00080150302003200ac3911d290036005800300021aa40ba813b063a0ac40ed8c7505622a5c63c89710e3e1e7c63b862d004d002e001800106da002c0068023056201dc03381db002a0364852871f0185008e0c0800d0016017419e803706da000c0008095004605d401e824100c6016402b8dab05ba18bc7dd93e5139d015e00080030d521e7c8ab805724ba07740bd906880af000c00086a900de1e943b2403d86da069a011c36d0002002c04a800d00ba00dc354808b0bca03ec08a8007007a257c011811f019e06ac6d5882f01360b5c0eb81dd02ae044a01ec00105fe193c00186551d1605442c6833d0d8e1dec06a85b709561fe2011c0010bca1aa44af811f02b636aa006c00b00ba0cf4363836d00060004354813b063203ec04a811500460724006803d02b6047c01f9069013e028c00d805709d64c74821405780020db409d83190046002c04a800300ba1b1c19e80fb022a0724006803d02b600fc83480a3013e006c050879f0d5202cc3d1404980020c64871811b02e900f6001836d00160174363833d000204ec07d81150046072400682dd0632025401b80cf101211c40d580a101c21dec7f1834b178e0a6c047400d801a3eea015c11320d1008e000813b0632008c0ba803706da00ac01e804d0016011c00c80fb00ba0cf40018b2f014a184414d80c8808f000c000856b002a0a04852403d80020c640ba800b006e0db400186a91b5620241588077001e005441790a50186192c9368837263e08e2015c00102760c64004813b05b2008c00086a9003e0c640ba80fb006e1fdc75a85a30056167c2f781b3081e0f6c6d5402b86da069c09d80010632008c0ba80fb0016017419e8037000600ac6d584d1051e2cbc0528611019100ae1b681a7000204ec18c802302ea00dc001803b22b600649a38847165e016423580568047000409d8319006e0db4027802b009a456c01e8022805704ec000831901f6002c1b6802b00fa00da01ec001063203ec005836d0057011c32787f703e900365188a370b0618442b4400b8002090401e8001001a000c1b6800b00ee02ac02480c70d524c7423b400b806e00ac14d8049015600f4000800d01ba07ec1b68063001601a402681951ec101a605580dd03f636ac16e808f01ba18dc000402b809202ac06e803d03f60db4001806900da34cc43f81db007600aa036c003006e02ac06e803d03f6000469b8bc703d601a47d8800d1a7628dc354821f06920db4036804d014a3d4a036cdab1c6e376416e8f351d421f4c093876705e501a601e80031a6e00dc06e8bc703d628dc0068001015607ec1b6880900ee15ac0a181891dc23d4c0948dd880c721fc0ed81608093000407d8007015600f400186a9001a087c1a4803706da0ac40a8806900c50036006861922ae1b6c27080ec801b02ac06e803d03f600dc1b68003001a2f146998d2f03d60a6c7d88809165e3d4a006c2c700920cec41980ab06da000c00086a900da01840ec800d00020124036806101f6001c1b681c924da14ac30e810d234e0d24163833b007a20cc05580c700061aa481e86930b0201e4245801f00e20eac22392ff22561ebc3d9828f0fb2)) (q (ReplayFast.packedGroup 5 0x409d80fb063a0604003800f034e00343fb8197003213440ba801b83ea481c9a240198012000409d831d030200ec00a825d037a002a006c00102760c740d3800f001a00240c0814f000e000c15880190562006c0cb8f60803700e414a811115d1006600086a907163b6c774805f03fe36bc77082830f3e00ec20281751e0e3c0470c8f050b7a00d2009c79f249a015a007c00d000204ec07d831d03022a440b18a93262a03e2006c00900020604354813b071603ec08a831d000e000c0cd800d001e0ac400c81a71182004c7ad8d551aca0a5c11a8a4c8033053438f812280271a644a78d62801f000409d831d034e00340048001030204ec07d8115000e003c0ba81bd0032013c12e801305b2010c1d8833a801f0034003819b001200040c0813b029e0fcc07d8115001e004c8ec806101fe006c5578abf0d321b0c30581028037066c000801b0ace428c2a28d9d0692007460b87b30f121ccc1bb8133025a04447a9802f1e95007698e8ab080371f243e587ab0e5a305c1a7812c8027066c000801b00261f243e587d10f561ee43c4834506e60d246ce8545003a0d2c53688c314d500765328a83215e2a02009c0010ada195c6b583450025006e0cd8f60801f001c0048001027603ec08a831d0302000c03b800f003a4c7400d401d80020c740018077051e066c35480ab00c2007410f8143069215141bb80650acd00768ec80ff00020c7400180ab1dd60b1c00a828f03361aa4745801d04a21b6c035834906ee1e043c187870f561cb43e6812d0ace0d3c2a284d50b3a3f441d5868d00a100768ec80ff058e0a3c19a833b069204d41bb87810e72035a00ac00300390036003819b0012000409d80fb063a0604001800d002a4a8400c84d1003b011c055856a803300040ba804f26ee442200ac009000204ec18e81810006033c2388809035636ac06681bd04b9003614d80070336000409d831d00060ac40d38f60801736ac026801880130034000813b063a000c00481db056201240d3800b002e029449e400b800204ec18e81a7001a000c00481db0562012416e81810d520e2c07d8007002a24f4005401583b60ac416e81c9022a4c54020802523aa184c6b693050a6600c434c84ad002a455c9e086c302a6203200ac115075602647f6400d801207740eb813b00920b5c16e800103021aa40a7838b063a000c3cf840520d2455c4af809b0142027c05187a308ee0b54010400982760b5c00081810d52053c07d831d00120a0c3cf8405007e3a64050809f01460034320936f208613ac26280b30006000435487a302862584844400da63a00243cf814f080a000409d803f0506) (q (ReplayFast.packedGroup 3 0x45418e81810006003c00c80150016475401884ad000a03fc00880910a6600943098d81275900460c0800102760c7400c8015007600242b1400580220034000813b063a03ec0048181001e016c00c8015001600c434c803b022a47640028a5502fe1b1c31581250ac60092008c00d000204ec18e80fb00120604007805b0032005400581a7014202c405a934d01561d94834855f00260044597813f00ea073498e802480330604000813b01f60024007800d00b636ac00c828103190066000813b063a001c0d3800d00b600240c080fb001e000c6d582b11dd60adc4b2931d0225003e0008175009e4ddc00d400d8012) (ReplayFast.packedGroup 1 0x204240018005002e0024000813b01f60c740c081a7001e0294268801500150016006805b000e0024000813b01f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31539 : (runProg 6 (evenMask 217) (s31539,get4 s31539 0) p31539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h102 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31539 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z973,(R Z4836 u76 76),Z973,Z973⟩,⟨(R u108 Z1846 108),Z5530,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2767 u125 125),Z6887,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4152 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5105 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2050,Z5641,Z2050,Z2050⟩,⟨(R u57 Z2945 57),Z7060,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u14 Z451 14),Z4441,(R u14 Z451 14),(R u14 Z451 14)⟩,⟨Z1373,Z5225,Z1373,Z1373⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5790 u107 107),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3341,(R (R Z7270 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),Z4700,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,Z5433,Z1649,Z1649⟩,⟨Z2507,(R (R Z6527 u52 52) u116 116),Z2507,Z2507⟩,⟨Z3615,(R (R Z7486 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R (R Z7832 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z1058,(R (R Z4872 u76 76) u107 107),Z1058,Z1058⟩,⟨(R u102 Z1902 102),Z5562,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6921,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4202,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R Z5128 u84 84),Z1210,Z1210⟩,⟨Z2073,(R Z5673 u107 107),Z2073,Z2073⟩,⟨(R u57 Z3022 57),(R (R Z7105 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4483,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1447,Z5243,Z1447,Z1447⟩,⟨(R Z2342 u125 125),Z5825,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3424,Z7309,Z3424,Z3424⟩⟩,⟨⟨Z804,(R (R Z4761 u76 76) u84 84),Z804,Z804⟩,⟨(R u65 Z1700 65),Z5451,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z6748,Z2560,Z2560⟩,⟨Z3689,(R (R Z7550 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3980 u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1086,(R Z4892 u76 76),Z1086,Z1086⟩,⟨(R u102 Z1963 102),(R Z5589 u107 107),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2857,Z6950,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z339 7),Z4330,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),(R (R Z5162 u84 84) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z5694,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7180,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),Z4564,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5274,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5855,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3471,Z7378,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z853 65),(R Z4781 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1749 102),Z5484,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2632,Z6780,Z2632,Z2632⟩,⟨Z3739,(R (R Z7616 u52 52) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5070 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5618 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2907,(R (R Z7029 u52 52) u116 116),Z2907,Z2907⟩⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5187 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2173 108),Z5765,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3256 127),(R (R Z7225 u52 52) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u14 Z677 14),Z4644,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u127 Z1592 127),Z5301,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2454,Z6299,Z2454,Z2454⟩,⟨Z3534,(R (R Z7442 u52 52) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z917,(R Z4818 u76 76),Z917,Z917⟩,⟨Z1787,Z5511,Z1787,Z1787⟩,⟨Z2665,(R (R Z6837 u52 52) u116 116),Z2665,Z2665⟩,⟨Z3786,Z7698,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R (R Z7780 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4842 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1857,Z5545,Z1857,Z1857⟩,⟨Z2772,Z6892,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5111 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u38 38),Z5647,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2956 121),Z7068,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4453,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1381,Z5229,Z1381,Z1381⟩,⟨Z2300,(R Z5803 u107 107),Z2300,Z2300⟩,⟨Z3355,(R (R Z7292 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4713,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5437,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3619,(R (R Z7499 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R Z4877 u76 76),Z1070,Z1070⟩,⟨Z1914,Z5567,Z1914,Z1914⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6925,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4218 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,(R Z5134 u84 84),Z1223,Z1223⟩,⟨Z2081,(R Z5678 u107 107),Z2081,Z2081⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7145,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z551,Z4490,Z551,Z551⟩,⟨Z1470,(R Z5249 u107 107),Z1470,Z1470⟩,⟨(R Z2347 u125 125),Z5832,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3432,Z7320,Z3432,Z3432⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4765 u76 76) u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1706,Z5467,Z1706,Z1706⟩,⟨(R Z2586 u52 52),Z6756,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3707,Z7567,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1100,(R Z4899 u76 76),Z1100,Z1100⟩,⟨(R u102 Z1969 102),Z5593,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2865 127),Z6976,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4338,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5170 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2141,Z5699,Z2141,Z2141⟩,⟨(R u62 Z3181 62),Z7191,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4590 u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1553,(R Z5282 u107 107),Z1553,Z1553⟩,⟨Z2406,Z5864,Z2406,Z2406⟩,⟨Z3501,(R Z7401 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z864,(R Z4803 u76 76),Z864,Z864⟩,⟨Z1753,Z5492,Z1753,Z1753⟩,⟨Z2651,Z6788,Z2651,Z2651⟩,⟨Z3759,(R Z7633 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,(R Z4038 u76 76),Z162,Z162⟩,⟨(R u7 Z1135 7),(R Z5090 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z5623 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7042,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4392,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1341,Z5209,Z1341,Z1341⟩,⟨Z2204,Z5770,Z2204,Z2204⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7246 u52 52) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4658,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),Z5310,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2478 u64 64),(R (R Z6341 u52 52) u116 116),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3574,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z924,(R Z4822 u76 76),Z924,Z924⟩,⟨Z1797,Z5515,Z1797,Z1797⟩,⟨Z2735,(R Z6845 u28 28),Z2735,Z2735⟩,⟨Z3801,Z7724,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7810 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z1038,(R Z4847 u76 76),Z1038,Z1038⟩,⟨Z1871,(R Z5551 u107 107),Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z6901,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4172 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1189,(R Z5117 u84 84),Z1189,Z1189⟩,⟨Z2061,Z5664,Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z7072 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,Z4458,Z503,Z503⟩,⟨Z1391,Z5233,Z1391,Z1391⟩,⟨Z2318,(R Z5809 u107 107),Z2318,Z2318⟩,⟨Z3373,Z7296,Z3373,Z3373⟩⟩,⟨⟨(R u14 Z761 14),(R (R Z4751 u76 76) u84 84),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u1 Z1672 1),Z5441,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6732,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,(R Z7512 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R Z4883 u76 76),Z1075,Z1075⟩,⟨(R u102 Z1953 102),Z5573,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2831,Z6934,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),Z4240,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R Z5149 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2091 57),Z5683,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7170 u52 52) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4502,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1487,Z5253,Z1487,Z1487⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5839,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3437,(R Z7333 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z817 1),(R Z4771 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,(R Z5474 u107 107),Z1732,Z1732⟩,⟨Z2605,Z6764,Z2605,Z2605⟩,⟨Z3713,(R (R Z7586 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,(R Z4000 u76 76),Z88,Z88⟩,⟨Z1106,(R Z5060 u84 84),Z1106,Z1106⟩,⟨(R u102 Z1974 102),(R Z5608 u107 107),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2874,Z6987,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z364 71),Z4346,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5175 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2160 u44 44),Z5705,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3191 62),Z7195,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4610 u107 107),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1565,Z5289,Z1565,Z1565⟩,⟨Z2429,(R (R Z6023 u52 52) u116 116),Z2429,Z2429⟩,⟨Z3515,(R Z7413 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z883,(R Z4807 u76 76),Z883,Z883⟩,⟨(R u102 Z1757 102),Z5497,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2657,(R (R Z6804 u52 52) u116 116),Z2657,Z2657⟩,⟨Z3764,(R Z7647 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4130 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R Z5095 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z5630,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2933 57),Z7048,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1361,Z5214,Z1361,Z1361⟩,⟨(R Z2212 u44 44),Z5776,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3319,(R Z7254 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4668,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5422 u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2484,Z6423,Z2484,Z2484⟩,⟨Z3591,Z7463,Z3591,Z3591⟩⟩,⟨⟨Z958,(R Z4828 u76 76),Z958,Z958⟩,⟨(R Z1817 u107 107),Z5519,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2748,(R (R Z6861 u52 52) u116 116),Z2748,Z2748⟩,⟨Z3809,(R Z7734 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R (R Z7821 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z1049,(R Z4864 u76 76),Z1049,Z1049⟩,⟨(R Z1894 u38 38),(R Z5557 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2803 126),(R (R Z6915 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4184 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1199,(R Z5121 u84 84),Z1199,Z1199⟩,⟨(R u102 Z2069 102),Z5668,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7076,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨(R u90 Z1424 90),Z5239,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2332,Z5817,Z2332,Z2332⟩,⟨Z3385,Z7300,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4756 u76 76) u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6740,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3654,(R Z7523 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z4887 u76 76),Z1079,Z1079⟩,⟨(R u102 Z1959 102),Z5581,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2853 127),Z6939,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨(R Z1234 u84 84),(R Z5155 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2105,Z5688,Z2105,Z2105⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7176,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z625,(R Z4554 u107 107),Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z5269,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z5845,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3452,(R (R Z7351 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z845 65),(R Z4776 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R Z5478 u107 107),Z1741,Z1741⟩,⟨(R Z2611 u122 122),(R Z6769 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3719,(R (R Z7603 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5065 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z5613,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7007 u52 52) u116 116),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4356,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1317 90),(R Z5180 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2164 108),(R Z5758 u107 107),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3207 126),Z7204,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u14 Z666 14),Z4624,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u127 Z1583 127),Z5295,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2437 127),(R Z6195 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3522,(R Z7434 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u90 Z907 90),(R Z4813 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1770,Z5503,Z1770,Z1770⟩,⟨(R Z2661 u116 116),(R (R Z6816 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3780,(R (R Z7680 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z194,(R Z4138 u84 84),Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z5099 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z5635,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z7055,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4422,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),Z5219,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2282 108),Z5783,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3333,(R (R Z7263 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z725 7),Z4682,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5427,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u108 Z2493 108),Z6447,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3596,Z7469,Z3596,Z3596⟩⟩,⟨⟨(R Z967 u84 84),(R Z4832 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1825,Z5525,Z1825,Z1825⟩,⟨Z2758,(R (R Z6876 u52 52) u116 116),Z2758,Z2758⟩,⟨Z3826,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z976,(R Z4839 u76 76),Z976,Z976⟩,⟨(R u108 Z1849 108),(R Z5542 u107 107),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2769 u125 125),Z6888,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4154 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u38 38),Z5643,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2946 57),Z7061,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4442,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1375,(R Z5226 u107 107),Z1375,Z1375⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z5793 u107 107),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5434 u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R (R (R Z6563 u28 28) u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,Z7489,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7834,(R u65 Z31 65)⟩,⟨Z1062,(R (R Z4873 u76 76) u107 107),Z1062,Z1062⟩,⟨(R u102 Z1903 102),Z5563,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2813 126),(R Z6922 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4204,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R Z5130 u84 84),Z1212,Z1212⟩,⟨Z2074,(R Z5674 u107 107),Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z7118 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4484,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1461,Z5244,Z1461,Z1461⟩,⟨(R Z2344 u125 125),Z5826,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3425,(R Z7310 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4762 u76 76) u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1701 65),Z5452,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2581 u52 52),Z6749,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3691,(R (R Z7559 u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3982 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1087,(R Z4894 u76 76),Z1087,Z1087⟩,⟨(R u102 Z1965 102),Z5590,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2859 127),(R (R Z6957 u52 52) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4332,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R (R Z5163 u84 84) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z5695,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7185,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z649 u78 78),Z4576,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u62 Z1515 62),Z5275,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5857,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3472,Z7398,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R Z4782 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1750 102),Z5486,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2634 u52 52),Z6781,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3753,(R (R Z7625 u52 52) u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u76 76),Z141,Z141⟩,⟨(R Z1127 u94 94),(R Z5071 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5619 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2914,Z7037,Z2914,Z2914⟩⟩,⟨⟨(R u1 Z389 1),Z4372,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5188 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2175 108),Z5766,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3257 127),(R (R Z7236 u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u14 Z678 14),Z4650,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u127 Z1594 127),Z5305,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,Z6305,Z2463,Z2463⟩,⟨Z3545,Z7443,Z3545,Z3545⟩⟩,⟨⟨Z918,(R Z4819 u76 76),Z918,Z918⟩,⟨Z1788,(R Z5512 u107 107),Z1788,Z1788⟩,⟨Z2719,(R Z6840 u28 28),Z2719,Z2719⟩,⟨Z3787,(R (R Z7703 u52 52) u116 116),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3839,Z7800,(R u1 Z18 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4843 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 Z1859 108),Z5547,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u62 Z2774 62),Z6894,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z247,(R Z4164 u84 84),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5112 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2057 102),Z5648,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2957 121),Z7069,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4454,Z493,Z493⟩,⟨Z1388,Z5230,Z1388,Z1388⟩,⟨Z2302,(R Z5804 u107 107),Z2302,Z2302⟩,⟨Z3357,Z7293,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),Z4715,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5438,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),Z6719,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3620,Z7501,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z4879 u76 76),Z1072,Z1072⟩,⟨Z1923,Z5568,Z1923,Z1923⟩,⟨Z2825,Z6927,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z327 71),(R Z4220 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R Z5135 u84 84),Z1224,Z1224⟩,⟨Z2083,Z5680,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R (R Z7150 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z4492,Z557,Z557⟩,⟨Z1471,Z5250,Z1471,Z1471⟩,⟨Z2348,Z5833,Z2348,Z2348⟩,⟨Z3433,(R Z7322 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4766 u76 76) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨Z2592,Z6757,Z2592,Z2592⟩,⟨Z3708,(R (R Z7576 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z4901 u76 76),Z1102,Z1102⟩,⟨(R u102 Z1971 102),Z5594,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u127 Z2866 127),(R (R Z6980 u52 52) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4340,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5172 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R u62 Z3182 62),(R Z7192 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4592 u107 107),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1554,(R Z5283 u107 107),Z1554,Z1554⟩,⟨Z2408,Z5866,Z2408,Z2408⟩,⟨Z3505,(R (R Z7409 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z868,(R (R Z4804 u76 76) u107 107),Z868,Z868⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨Z2652,(R (R Z6791 u52 52) u116 116),Z2652,Z2652⟩,⟨Z3760,Z7636,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R Z4042 u76 76),Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5092 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z5625,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2928 u128 128),(R Z7043 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4394,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,Z5210,Z1353,Z1353⟩,⟨Z2207,Z5771,Z2207,Z2207⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7249 u28 28),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4660,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,Z5418,Z1600,Z1600⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z6343 u52 52) u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3575,(R Z7452 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z926,(R Z4823 u76 76),Z926,Z926⟩,⟨(R Z1813 u107 107),Z5516,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2740,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2740,Z2740⟩,⟨Z3803,(R (R Z7725 u52 52) u116 116),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7815 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z1041,(R Z4860 u76 76),Z1041,Z1041⟩,⟨Z1885,(R Z5552 u107 107),Z1885,Z1885⟩,⟨(R u62 Z2787 62),Z6902,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4176 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1193,(R (R Z5118 u84 84) u107 107),Z1193,Z1193⟩,⟨Z2062,Z5665,Z2062,Z2062⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7073,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z512,Z4460,Z512,Z512⟩,⟨Z1392,Z5235,Z1392,Z1392⟩,⟨Z2320,(R Z5811 u107 107),Z2320,Z2320⟩,⟨Z3375,(R Z7297 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u14 Z769 14),(R (R Z4753 u76 76) u84 84),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨(R u1 Z1674 1),Z5444,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),Z6733,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7513,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z4884 u76 76),Z1076,Z1076⟩,⟨(R u102 Z1955 102),Z5574,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2837,(R Z6936 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z331 71),Z4244,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R Z5150 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2095 57),Z5684,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7173,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4504,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1490,Z5254,Z1490,Z1490⟩,⟨(R u62 Z2360 62),Z5840,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,Z7334,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z823 1),(R Z4772 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u38 38),(R Z5475 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6765,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3715,(R Z7590 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5061 u84 84),Z1108,Z1108⟩,⟨(R u102 Z1975 102),Z5609,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2878,(R (R Z6990 u52 52) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4348,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5176 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,(R Z5754 u107 107),Z2161,Z2161⟩,⟨(R u62 Z3192 62),Z7197,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4612 u107 107),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1579 u63 63),Z5290,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2430 127),Z6173,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,(R (R Z7421 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u90 Z895 90),(R Z4809 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1758,Z5499,Z1758,Z1758⟩,⟨Z2658,Z6806,Z2658,Z2658⟩,⟨Z3775,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4132 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5096 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z5632,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),(R (R Z7051 u52 52) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),Z5215,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2213 u44 44),Z5777,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4676,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5423,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u108 Z2485 108),Z6431,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3593,Z7465,Z3593,Z3593⟩⟩,⟨⟨Z961,(R (R Z4829 u76 76) u107 107),Z961,Z961⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨Z2749,(R (R Z6867 u52 52) u116 116),Z2749,Z2749⟩,⟨Z3818,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3862,Z7824,(R u65 Z27 65)⟩,⟨Z1053,(R Z4865 u76 76),Z1053,Z1053⟩,⟨(R u102 Z1898 102),Z5559,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6918,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4194,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,(R Z5123 u84 84),Z1200,Z1200⟩,⟨(R u102 Z2070 102),Z5669,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3018,Z7077,Z3018,Z3018⟩⟩,⟨⟨(R Z540 u76 76),Z4476,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨Z2334,Z5819,Z2334,Z2334⟩,⟨Z3386,Z7302,Z3386,Z3386⟩⟩,⟨⟨Z777,(R (R Z4758 u76 76) u84 84),Z777,Z777⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6741,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3661,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3939 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1081,(R Z4889 u76 76),Z1081,Z1081⟩,⟨(R u102 Z1960 102),Z5582,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2854,Z6940,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z335 7),Z4318,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5158 u84 84) u107 107),Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z5689,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7177,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z641,Z4558,Z641,Z641⟩,⟨(R (R Z1498 u94 94) u125 125),Z5270,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z5847,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3454,Z7367,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),(R Z4777 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1743 102),(R Z5479 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6770,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3733,Z7609,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4020 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1121,(R Z5066 u84 84),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z5614,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7014 u52 52) u116 116),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4358,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1322 90),(R Z5181 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2166 108),(R Z5759 u107 107),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z7213 u52 52) u116 116),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z667 14),Z4628,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u127 Z1586 127),Z5296,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2441 127),Z6245,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3527,Z7437,Z3527,Z3527⟩⟩,⟨⟨(R u90 Z908 90),(R Z4814 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1771,Z5504,Z1771,Z1771⟩,⟨(R Z2662 u116 116),Z6818,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3782,(R Z7688 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4140 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5100 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),Z7056,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4430,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),Z5220,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2285 108),Z5784,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3335,Z7265,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z733 71),Z4684,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z5428,Z1637,Z1637⟩,⟨Z2495,(R Z6455 u28 28),Z2495,Z2495⟩,⟨Z3610,(R (R Z7472 u52 52) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z968 u84 84),(R Z4833 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨Z2761,(R (R Z6881 u52 52) u116 116),Z2761,Z2761⟩,⟨Z3827,(R Z7749 u28 28),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z982,(R (R Z4840 u76 76) u107 107),Z982,Z982⟩,⟨(R u108 Z1853 108),Z5543,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2770 u125 125),Z6889,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4156 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5107 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u38 38),Z5644,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z2948 57),Z7062,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4446,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1376,Z5227,Z1376,Z1376⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),(R Z5794 u107 107),(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3352,(R (R Z7276 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4710,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5435,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,(R Z7491 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R (R Z7846 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z1064,(R (R Z4874 u76 76) u107 107),Z1064,Z1064⟩,⟨(R u102 Z1905 102),Z5564,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6923,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R Z5131 u84 84),Z1217,Z1217⟩,⟨Z2075,(R Z5676 u107 107),Z2075,Z2075⟩,⟨(R u57 Z3033 57),(R (R Z7126 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z547,Z4486,Z547,Z547⟩,⟨Z1464,Z5245,Z1464,Z1464⟩,⟨(R Z2345 u125 125),Z5828,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3427,Z7311,Z3427,Z3427⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4763 u76 76) u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2582 u52 52),Z6753,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3696,(R (R Z7564 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z4896 u76 76),Z1088,Z1088⟩,⟨(R u102 Z1966 102),Z5591,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2860 127),Z6959,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4334 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5165 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2131 u107 107),Z5696,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7186 u52 52) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z650 u78 78),Z4582,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5277 u107 107),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨Z2401,Z5858,Z2401,Z2401⟩,⟨Z3498,Z7399,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z856 65),(R Z4800 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1751 102),Z5488,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2635 u52 52),Z6782,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3756,(R (R Z7630 u52 52) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z160,(R Z4034 u76 76),Z160,Z160⟩,⟨(R Z1128 u94 94),(R Z5088 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),(R Z5621 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2920,Z7038,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z398 1),Z4376,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5190 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 Z2177 108),Z5768,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7238 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z705,Z4652,Z705,Z705⟩,⟨(R u127 Z1595 127),Z5307,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2469,Z6307,Z2469,Z2469⟩,⟨Z3546,(R Z7446 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z919,(R Z4820 u76 76),Z919,Z919⟩,⟨Z1791,Z5513,Z1791,Z1791⟩,⟨Z2725,(R Z6841 u28 28),Z2725,Z2725⟩,⟨Z3789,Z7713,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R (R Z7801 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z1023,(R Z4845 u76 76),Z1023,Z1023⟩,⟨(R u108 Z1862 108),Z5548,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u62 Z2777 62),Z6895,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4168 u84 84),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u71 Z1175 71),(R Z5113 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2058 102),Z5650,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2961 121),Z7070,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z496,Z4455,Z496,Z496⟩,⟨Z1389,Z5231,Z1389,Z1389⟩,⟨Z2310,(R Z5805 u107 107),Z2310,Z2310⟩,⟨Z3359,Z7294,Z3359,Z3359⟩⟩,⟨⟨Z758,Z4716,Z758,Z758⟩,⟨(R u1 Z1666 1),Z5439,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R (R Z6729 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7503,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1073,(R Z4880 u76 76),Z1073,Z1073⟩,⟨(R u102 Z1951 102),Z5569,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2826,Z6932,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),Z4224,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R Z5136 u84 84),Z1228,Z1228⟩,⟨(R u57 Z2086 57),Z5681,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R (R Z7156 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4494,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1472,Z5251,Z1472,Z1472⟩,⟨(R u62 Z2351 62),Z5835,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3434,(R (R Z7330 u52 52) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4769 u76 76),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1720,Z5471,Z1720,Z1720⟩,⟨Z2593,Z6759,Z2593,Z2593⟩,⟨Z3710,(R Z7578 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5058 u84 84),Z1103,Z1103⟩,⟨(R u102 Z1972 102),Z5595,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u127 Z2868 127),(R Z6982 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4342,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R Z5173 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2157 u44 44),Z5702,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3183 62),Z7193,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4594 u107 107),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1559,Z5285,Z1559,Z1559⟩,⟨Z2423,Z5869,Z2423,Z2423⟩,⟨Z3509,Z7411,Z3509,Z3509⟩⟩,⟨⟨Z877,(R Z4805 u76 76),Z877,Z877⟩,⟨(R u102 Z1755 102),Z5495,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2655,Z6794,Z2655,Z2655⟩,⟨Z3762,(R (R Z7641 u52 52) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,(R Z4044 u76 76),Z164,Z164⟩,⟨(R u7 Z1139 7),(R (R Z5093 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z5626,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7046,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4396,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5212,Z1355,Z1355⟩,⟨Z2209,Z5772,Z2209,Z2209⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7250 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4662,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨(R (R Z2480 u44 44) u64 64),Z6407,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3579,(R (R Z7459 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z938,(R Z4824 u76 76),Z938,Z938⟩,⟨(R Z1815 u107 107),Z5517,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2741,(R (R Z6854 u52 52) u116 116),Z2741,Z2741⟩,⟨Z3805,(R (R Z7730 u52 52) u116 116),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z7818,(R u65 Z23 65)⟩,⟨Z1044,(R Z4861 u76 76),Z1044,Z1044⟩,⟨Z1888,(R Z5553 u107 107),Z1888,Z1888⟩,⟨(R u62 Z2790 62),Z6909,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4180 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1195,(R Z5119 u84 84),Z1195,Z1195⟩,⟨(R u102 Z2067 102),Z5666,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7074,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z514,Z4462,Z514,Z514⟩,⟨Z1393,Z5237,Z1393,Z1393⟩,⟨Z2323,(R Z5812 u107 107),Z2323,Z2323⟩,⟨Z3382,Z7298,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4754 u76 76) u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u1 Z1675 1),(R Z5445 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2544 121),Z6737,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7514,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3895 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z4885 u76 76),Z1077,Z1077⟩,⟨(R u102 Z1956 102),Z5575,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2851 u63 63),Z6937,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4245,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R Z5151 u84 84),Z1232,Z1232⟩,⟨(R u57 Z2097 57),Z5685,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z7174,Z3071,Z3071⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R (R Z1495 u94 94) u125 125),Z5255,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5841,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3446,(R (R Z7341 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z840 65),(R Z4774 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u38 38),(R Z5476 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6766,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3716,(R Z7594 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,(R Z5063 u84 84),Z1109,Z1109⟩,⟨(R u102 Z1976 102),Z5610,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2888,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),Z4352,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5178 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2162 u44 44),(R Z5755 u107 107),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3193 62),(R (R Z7200 u52 52) u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4614 u107 107),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1581,Z5292,Z1581,Z1581⟩,⟨Z2431,Z6175,Z2431,Z2431⟩,⟨Z3519,Z7423,Z3519,Z3519⟩⟩,⟨⟨Z897,(R Z4810 u76 76),Z897,Z897⟩,⟨Z1762,Z5500,Z1762,Z1762⟩,⟨Z2659,(R Z6808 u28 28),Z2659,Z2659⟩,⟨Z3776,Z7668,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4136 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5097 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z5633,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z7053,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4412,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5216,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2279 108),Z5779,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3327,Z7258,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z722 7),Z4678,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1630 u64 64),Z5424,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u108 Z2487 108),(R (R Z6441 u52 52) u116 116),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3594,(R (R Z7466 u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R Z964 u84 84),(R Z4830 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1819,(R Z5523 u107 107),Z1819,Z1819⟩,⟨Z2755,(R (R Z6872 u52 52) u116 116),Z2755,Z2755⟩,⟨Z3823,(R Z7741 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R (R Z7825 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z1054,(R (R Z4868 u76 76) u107 107),Z1054,Z1054⟩,⟨(R u102 Z1899 102),Z5560,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u126 Z2807 126),Z6919,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4196,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1201,(R Z5124 u84 84),Z1201,Z1201⟩,⟨(R u102 Z2071 102),Z5670,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3020 57),(R (R Z7080 u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4478 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u90 Z1433 90),Z5241,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2336,Z5821,Z2336,Z2336⟩,⟨Z3390,Z7307,Z3390,Z3390⟩⟩,⟨⟨Z783,(R (R (R Z4759 u76 76) u84 84) u107 107),Z783,Z783⟩,⟨(R u65 Z1695 65),Z5449,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6743,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3663,(R (R Z7537 u52 52) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3947,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R Z4890 u76 76),Z1082,Z1082⟩,⟨(R u102 Z1961 102),Z5584,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2855,Z6941,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z336 7),Z4320,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5159 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2117 121),Z5690,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7178 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z644,Z4560,Z644,Z644⟩,⟨(R u62 Z1504 62),Z5271,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5848,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3456,Z7370,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R Z4778 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1744 102),Z5481,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2613,(R (R Z6777 u52 52) u116 116),Z2613,Z2613⟩,⟨Z3735,(R (R Z7610 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5067 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z5615,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7017,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4360,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1328 90),(R Z5183 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2167,Z5761,Z2167,Z2167⟩,⟨(R u127 Z3254 127),Z7216,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u14 Z675 14),Z4632,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u127 Z1588 127),Z5299,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2443 127),(R Z6255 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3528,Z7438,Z3528,Z3528⟩⟩,⟨⟨(R u90 Z910 90),(R Z4816 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1773,Z5506,Z1773,Z1773⟩,⟨(R Z2663 u116 116),(R (R Z6827 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3783,(R Z7690 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5102 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5639,Z2030,Z2030⟩,⟨(R u57 Z2943 57),(R Z7058 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z436,(R Z4434 u107 107),Z436,Z436⟩,⟨Z1369,Z5222,Z1369,Z1369⟩,⟨(R u108 (R Z2289 u107 107) 108),Z5786,(R u108 (R Z2289 u107 107) 108),(R u108 (R Z2289 u107 107) 108)⟩,⟨Z3337,Z7267,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),Z4688,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5429,Z1638,Z1638⟩,⟨(R u108 Z2498 108),(R Z6493 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3613,Z7474,Z3613,Z3613⟩⟩,⟨⟨Z969,(R Z4834 u76 76),Z969,Z969⟩,⟨(R (R Z1844 u44 44) u52 52),Z5528,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2764,(R (R Z6883 u52 52) u116 116),Z2764,Z2764⟩,⟨Z3828,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z7777,(R u1 Z15 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4841 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 Z1855 108),Z5544,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2771 u125 125),(R Z6891 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5108 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u38 38),Z5645,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2955 121),Z7063,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4450,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1378,Z5228,Z1378,Z1378⟩,⟨Z2295,(R Z5800 u107 107),Z2295,Z2295⟩,⟨Z3353,(R (R Z7285 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4712,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5436,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z6715,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3618,Z7494,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R Z4876 u76 76),Z1067,Z1067⟩,⟨Z1911,Z5566,Z1911,Z1911⟩,⟨(R u126 Z2816 126),Z6924,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4216,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R Z5132 u84 84),Z1222,Z1222⟩,⟨Z2076,(R Z5677 u107 107),Z2076,Z2076⟩,⟨(R u57 Z3034 57),(R Z7134 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z548,Z4488,Z548,Z548⟩,⟨Z1469,Z5248,Z1469,Z1469⟩,⟨(R Z2346 u125 125),Z5830,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3428,(R (R Z7318 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4764 u76 76) u84 84),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2585,(R Z6754 u28 28),Z2585,Z2585⟩,⟨Z3706,(R (R Z7566 u52 52) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R Z4898 u76 76),Z1098,Z1098⟩,⟨(R u102 Z1968 102),Z5592,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2862 127),(R (R Z6969 u52 52) u116 116),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4336 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5169 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2136,Z5698,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7189,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z653 14),Z4584,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5278 u107 107),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2402,Z5860,Z2402,Z2402⟩,⟨Z3500,Z7400,Z3500,Z3500⟩⟩,⟨⟨Z859,(R Z4801 u76 76),Z859,Z859⟩,⟨Z1752,Z5491,Z1752,Z1752⟩,⟨(R Z2637 u52 52),(R Z6783 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3757,(R (R Z7632 u52 52) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z161,(R Z4036 u76 76),Z161,Z161⟩,⟨(R u7 Z1132 7),(R Z5089 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z5622 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7040,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z402 1),Z4384,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5208,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5769,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7243,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4654,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),Z5308,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6309 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3572,(R Z7450 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z922,(R Z4821 u76 76),Z922,Z922⟩,⟨Z1794,Z5514,Z1794,Z1794⟩,⟨Z2726,(R Z6843 u28 28),Z2726,Z2726⟩,⟨Z3792,(R (R Z7716 u52 52) u116 116),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7809,(R u65 Z20 65)⟩,⟨Z1032,(R Z4846 u76 76),Z1032,Z1032⟩,⟨(R Z1867 u116 116),Z5549,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u62 Z2781 62),(R (R Z6899 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u14 Z264 14),(R Z4170 u84 84),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1182,(R Z5115 u84 84),Z1182,Z1182⟩,⟨(R u102 Z2059 102),(R Z5663 u107 107),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2962 121),Z7071,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z499,Z4456,Z499,Z499⟩,⟨Z1390,Z5232,Z1390,Z1390⟩,⟨Z2316,(R Z5808 u107 107),Z2316,Z2316⟩,⟨Z3372,Z7295,Z3372,Z3372⟩⟩,⟨⟨(R u14 Z759 14),Z4724,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u1 Z1668 1),Z5440,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2538 121),Z6731,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3635,(R (R Z7510 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1074,(R Z4881 u76 76),Z1074,Z1074⟩,⟨(R u102 Z1952 102),Z5570,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2829,Z6933,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z329 71),Z4226,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z5148 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2089 57),Z5682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7165 u52 52) u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4498,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1485,Z5252,Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z5838,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3436,Z7332,Z3436,Z3436⟩⟩,⟨⟨(R u1 Z814 1),(R Z4770 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,(R Z5473 u107 107),Z1726,Z1726⟩,⟨Z2596,(R (R Z6762 u52 52) u116 116),Z2596,Z2596⟩,⟨Z3712,Z7581,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z87,(R Z3998 u76 76),Z87,Z87⟩,⟨Z1105,(R Z5059 u84 84),Z1105,Z1105⟩,⟨(R u102 Z1973 102),Z5596,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u127 Z2869 127),Z6983,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4344,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5174 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2159 u44 44),Z5703,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3190 62),Z7194,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4608 u107 107),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1564,Z5288,Z1564,Z1564⟩,⟨(R Z2426 u63 63),(R (R Z6021 u52 52) u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3512,Z7412,Z3512,Z3512⟩⟩,⟨⟨Z880,(R Z4806 u76 76),Z880,Z880⟩,⟨(R u102 Z1756 102),Z5496,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2656,(R Z6796 u28 28),Z2656,Z2656⟩,⟨Z3763,(R Z7646 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4124 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5094 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z5629,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7047,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4400,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5213 u107 107),Z1358,Z1358⟩,⟨(R Z2210 u44 44),Z5775,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3317,(R Z7252 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5421,Z1614,Z1614⟩,⟨(R u108 Z2481 108),Z6415,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3589,Z7461,Z3589,Z3589⟩⟩,⟨⟨Z940,(R Z4826 u76 76),Z940,Z940⟩,⟨(R Z1816 u107 107),Z5518,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2744,Z6860,Z2744,Z2744⟩,⟨Z3806,(R (R Z7732 u52 52) u116 116),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,Z7820,(R u65 Z25 65)⟩,⟨Z1046,(R Z4862 u76 76),Z1046,Z1046⟩,⟨(R Z1893 u38 38),(R Z5556 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 Z2800 126),Z6912,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4182 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1197,(R Z5120 u84 84),Z1197,Z1197⟩,⟨(R u102 Z2068 102),Z5667,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7075,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z515,Z4464,Z515,Z515⟩,⟨(R u90 Z1421 90),(R Z5238 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2325,(R Z5814 u107 107),Z2325,Z2325⟩,⟨Z3384,Z7299,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4755 u76 76) u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u65 Z1689 65),Z5446,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),(R Z6738 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R (R Z7520 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3903 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1078,(R Z4886 u76 76),Z1078,Z1078⟩,⟨(R u102 Z1957 102),Z5579,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2852,Z6938,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z333 71),Z4248,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R Z5154 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2099 57),Z5687,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7175,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4508,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5256,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5844,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3451,(R Z7343 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4775 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,(R Z5477 u107 107),Z1740,Z1740⟩,⟨(R (R Z2610 u116 116) u122 122),Z6767,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3718,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5064 u84 84) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z5611,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2894,Z7004,Z2894,Z2894⟩⟩,⟨⟨(R u71 Z367 71),Z4354,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1316 90),(R Z5179 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2163 108),(R Z5757 u107 107),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7203,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4616 u107 107),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1582,Z5294,Z1582,Z1582⟩,⟨(R u127 Z2435 127),(R Z6193 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3521,(R (R Z7432 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u90 Z899 90),(R Z4811 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R Z2660 u116 116),Z6811,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3778,(R (R Z7671 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4137 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5098 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z5634,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z7054,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4416,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),Z5218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2280 108),Z5781,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3328,Z7262,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),Z4680,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5425,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u108 Z2491 108),(R (R Z6443 u52 52) u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3595,Z7468,Z3595,Z3595⟩⟩,⟨⟨(R Z966 u84 84),(R Z4831 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1822,Z5524,Z1822,Z1822⟩,⟨Z2757,Z6875,Z2757,Z2757⟩,⟨Z3825,(R Z7743 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R (R Z7830 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z1056,(R (R Z4869 u76 76) u107 107),Z1056,Z1056⟩,⟨(R u102 Z1900 102),Z5561,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u126 Z2809 126),Z6920,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4200,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5125 u84 84),Z1203,Z1203⟩,⟨(R u102 Z2072 102),(R Z5672 u107 107),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z3021 57),(R (R Z7093 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4481,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5242,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2339,Z5824,Z2339,Z2339⟩,⟨Z3422,Z7308,Z3422,Z3422⟩⟩,⟨⟨Z794,(R (R Z4760 u76 76) u84 84),Z794,Z794⟩,⟨(R u65 Z1698 65),Z5450,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,(R (R Z6746 u52 52) u116 116),Z2556,Z2556⟩,⟨Z3665,Z7547,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3978 u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1084,(R Z4891 u76 76),Z1084,Z1084⟩,⟨(R u102 Z1962 102),Z5588,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2856 127),Z6947,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R (R Z5161 u84 84) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),Z5693,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3107 108),Z7179,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z646 u78 78),Z4562,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u62 Z1509 62),Z5273,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2386 126),Z5850,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3458,(R (R Z7375 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),(R Z4780 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,Z5482,Z1746,Z1746⟩,⟨Z2625,Z6779,Z2625,Z2625⟩,⟨Z3737,Z7613,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4024 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5069 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5617 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7020 u52 52) u116 116),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z386,Z4362,Z386,Z386⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5185 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2171,Z5762,Z2171,Z2171⟩,⟨(R u127 Z3255 127),(R Z7217 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u14 Z676 14),Z4636,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u127 Z1589 127),Z5300,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2449 u107 107),Z6281,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3531,Z7441,Z3531,Z3531⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4817 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1782,Z5509,Z1782,Z1782⟩,⟨(R Z2664 u116 116),(R Z6829 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3784,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4150 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5103 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2047,Z5640,Z2047,Z2047⟩,⟨(R u57 Z2944 57),Z7059,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z440,Z4438,Z440,Z440⟩,⟨Z1372,Z5223,Z1372,Z1372⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),(R Z5789 u107 107),(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3339,Z7269,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),Z4696,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,Z5431,Z1640,Z1640⟩,⟨(R Z2504 u128 128),(R (R Z6525 u52 52) u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3614,(R (R Z7481 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z971,(R Z4835 u76 76),Z971,Z971⟩,⟨Z1845,Z5529,Z1845,Z1845⟩,⟨(R Z2766 u125 125),Z6884,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3829,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31539 ok31539)
