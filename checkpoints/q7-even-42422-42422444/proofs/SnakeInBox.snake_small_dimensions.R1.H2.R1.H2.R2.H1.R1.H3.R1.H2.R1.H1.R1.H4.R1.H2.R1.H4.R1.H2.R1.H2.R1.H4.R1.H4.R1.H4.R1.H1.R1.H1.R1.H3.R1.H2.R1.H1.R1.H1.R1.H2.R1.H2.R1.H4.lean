import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29741 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981868287690473483) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369609413) (lf 16443015204) (lf 15369609413) (lf 15369609413)) (lf 15638257893)) (node (node (lf 80999653353768227677749252) (lf 1026943867054456843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452195) (lf 7527109351664846848054) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 127552744914956) (lf 7449747535) (lf 7449747535)) (lf 206716307161192)) (node (node (lf 12013756563) (lf 864774699795087384) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 9150566947541339553850) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603545) (lf 111061412429856) (lf 48934106603545) (lf 48934106603545)) (lf 3293467)) (node (node (lf 156132597514252) (lf 954868679756480540) (lf 156132597514252) (lf 156132597514252)) (node (lf 35738356244535) (lf 117661971955796) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287299617) (lf 114361960628286) (lf 53332287299617) (lf 53332287299617)) (lf 3244369))) (node (node (node (lf 1335435) (lf 12080734260) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 9150404814656219037748) (lf 15369347237) (lf 15369347237)) (node (lf 15503909059) (lf 6493929528659879837704) (lf 15503909059) (lf 15503909059)) (lf 827469)) (node (node (lf 647179) (lf 954846689523630104) (lf 647179) (lf 647179)) (node (lf 97318390292621) (lf 8265060179407863906358) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 765694405930991638) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1720444884563640414)) (node (node (lf 47832447000599) (lf 8412679151501408124952) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 8486421113790339317824) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224209946) (lf 7453232293481722200100) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260711)) (node (node (lf 14966595743) (lf 1026937269984591900) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309471) (lf 119861129461846) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564843680) (lf 127557308317776) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 102263910547514) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 9150449850652492824628) (lf 12282355879) (lf 12282355879)) (node (lf 12175202411205714526218) (lf 792708307113869320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007251)) (node (node (lf 1187857) (lf 9150359763266782461976) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 123157516910646) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 87971265249306) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 963870386419851410) (lf 1026904286380720152) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 111061815083046) (lf 15101305045) (lf 15101305045)) (lf 3391797)) (node (node (lf 53328528744465) (lf 136347898544156) (lf 53328528744465) (lf 53328528744465)) (node (lf 141300197744801) (lf 9150593986731289870426) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778806341) (lf 1071967769371279434) (lf 6778806341) (lf 6778806341)) (lf 3228009))) (node (node (node (lf 10268778629) (lf 1026937269984591883) (lf 10268778629) (lf 10268778629)) (node (lf 127555161342116) (lf 8412697181293080428596) (lf 127555161342116) (lf 127555161342116)) (node (lf 5167996941) (lf 7453160222693544607756) (lf 5167996941) (lf 5167996941)) (lf 8121147479)) (node (node (lf 11879456905) (lf 9150404799263056248856) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 9150449853951027707962) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 855768597501820954) (lf 14295916741) (lf 14295916741)) (lf 3244303)) (node (node (lf 50031738724379) (lf 12080021532) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 8412697194487219961932) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195735) (lf 855777393594843178) (lf 123710025195735) (lf 123710025195735)) (lf 3309887)) (node (node (lf 1008911880453079192) (lf 105564659515436) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1728707) (lf 136354877866086) (lf 1728707) (lf 1728707)) (lf 13208400242012188368994) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 125353654517788) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 9150593961442522431532) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1103496269726875696) (lf 15369543813) (lf 15369543813)) (lf 16712016101)) (node (node (lf 112711552868493) (lf 15301640203) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 8412553067204515938358) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 8781559983183671934988) (lf 14027448523) (lf 14027448523)) (lf 1153058410315284712)) (node (node (lf 14295670931) (lf 112160387203096) (lf 14295670931) (lf 14295670931)) (node (lf 3959873587) (lf 9150593969139103825978) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 127554087092256) (lf 66526963769429) (lf 66526963769429)) (lf 3490077)) (node (node (lf 2214846487) (lf 12885426204) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 981901275455766612) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401054597152) (lf 111063828348996) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391829))) (node (node (node (lf 1597603) (lf 12214255627) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 7822257255745224917044) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613961) (lf 7453178234893030866952) (lf 1613961) (lf 1613961)) (lf 69826438291535)) (node (node (lf 81605370723245044590002182) (lf 10200776728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 8265096208204882935862) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256791060496) (lf 104463671476246) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 17249018081)) (node (node (lf 84023517546408279781031942) (lf 963853891597418520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058227) (lf 8265096213702441074752) (lf 12685058227) (lf 12685058227)) (node (lf 121510733373595) (lf 122056797306916) (lf 121510733373595) (lf 121510733373595)) (lf 3195179)) (node (node (lf 12819095703) (lf 14630469660) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 123159664394326) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 127558247841886) (lf 15504023779) (lf 15504023779)) (lf 3162463))) (node (node (node (lf 1351813) (lf 1008911876090232839) (lf 1351813) (lf 1351813)) (node (lf 1035927981531652258) (lf 8265060178308352278580) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980291) (lf 114358336749576) (lf 13758980291) (lf 13758980291)) (lf 2023603)) (node (node (lf 5435957261) (lf 7527082313574408159256) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1026920779055136822) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 91269800181786) (lf 14295916691) (lf 14295916691)) (lf 3227913)) (node (node (lf 48929945346057) (lf 1116976278928293912) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161190) (lf 126456722931776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690034775) (lf 127554489745446) (lf 53332690034775) (lf 53332690034775)) (lf 3359031)) (node (node (lf 87046200935750735069642768) (lf 8412526040109193527340) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231151792) (lf 136354072559706) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731139018789) (lf 1044957166320730200) (lf 57731139018789) (lf 57731139018789)) (lf 3285391))) (node (node (node (lf 1187977) (lf 981902372551442443) (lf 1187977) (lf 1187977)) (node (lf 127555161325704) (lf 981883683269722164) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912724082829) (lf 8559982881516640485388) (lf 114912724082829) (lf 114912724082829)) (lf 8523800631)) (node (node (lf 14027202705) (lf 8043618169236979400728) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227842879504) (lf 8412634134196832010298) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232775721043) (lf 909811793030365210) (lf 52232775721043) (lf 52232775721043)) (lf 3162391)) (node (node (lf 102815008776339) (lf 864791188308672540) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221098) (lf 9150593979034708475980) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610245099727) (lf 111062486171696) (lf 122610245099727) (lf 122610245099727)) (lf 3440961)) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 16442785800) (lf 1613893) (lf 1613893)) (lf 16040911075) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 11543085067) (lf 548883) (lf 548883)) (node (lf 10773348927598900822020) (lf 126455380754476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670172895966150788) (lf 16443375696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040878283)) (node (node (lf 7527046280383705464964) (lf 15436177510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 7822284278442500816950) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 693636811892932630) (lf 1695947) (lf 1695947)) (lf 2105589)) (node (node (lf 14295670917) (lf 8265096191712208519192) (lf 14295670917) (lf 14295670917)) (node (lf 12148170899) (lf 1026922978078392378) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438565912) (lf 855771896036704288) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3244321)) (node (node (lf 4228112411) (lf 963882476215304220) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 9150593983432754987092) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025113761) (lf 130855037943876) (lf 123710025113761) (lf 123710025113761)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 864793387331960843) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 15638077637) (lf 7453205256490795139080) (lf 15638077637) (lf 15638077637)) (lf 16040911023)) (node (node (lf 1695889) (lf 6862963498122637312024) (lf 1695889) (lf 1695889)) (node (lf 846773498580123788) (lf 8412679167994082541622) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101206733) (lf 122055857782806) (lf 15101206733) (lf 15101206733)) (lf 3187075)) (node (node (lf 118208171548823) (lf 9150566928849641881624) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 999920078253867210) (lf 909817290588504100) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326251)) (node (node (lf 1318945) (lf 1117015860944044060) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 126458199326806) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892579) (lf 882809986475393086) (lf 1892579) (lf 1892579)) (lf 3342687))) (node (node (node (lf 188423) (lf 12885426187) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 8043735278220454035508) (lf 11879637129) (lf 11879637129)) (node (lf 14698504387) (lf 7453340364479616499720) (lf 14698504387) (lf 14698504387)) (lf 1108019663920054450)) (node (node (lf 3288604689) (lf 98966247473176) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 12214845494) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 792718202718519322) (lf 14698569923) (lf 14698569923)) (lf 3178765)) (node (node (lf 1261056276323049480) (lf 819754091852234780) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 9076653868811560468630) (lf 7896161338824648720460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690001999) (lf 909818390100131878) (lf 53332690001999) (lf 53332690001999)) (lf 3359035)) (node (node (lf 123705863954585) (lf 8264961094718503436332) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620096835744) (lf 1026943868799320160) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 128108474179749) (lf 3359091))) (node (node (node (lf 352267) (lf 1117010364661170262) (lf 352267) (lf 352267)) (node (lf 10994520702001000833034) (lf 8486529193584326639668) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 990906280989769924) (lf 7453277316283856453644) (lf 990906280989769924) (lf 990906280989769924)) (lf 16712130775)) (node (node (lf 5570224147) (lf 7527136356769936703512) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 8412670162993851039802) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856248672278) (lf 7453223284083444187168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293463)) (node (node (lf 837756402512576650) (lf 1116992771199516700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559227) (lf 1026932873683042380) (lf 12953559227) (lf 12953559227)) (node (lf 1008928926708973726) (lf 7453340386469849055280) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195205)) (node (node (lf 11476967587) (lf 7896161321232462676012) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565911115702276) (lf 1103503963892465676) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040911015) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 981883680853491723) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 7527091336166825705524) (lf 99517413499043) (lf 99517413499043)) (node (lf 1761487) (lf 16443621486) (lf 1761487) (lf 1761487)) (lf 15973761226)) (node (node (lf 385041) (lf 774702701744455704) (lf 385041) (lf 385041)) (node (lf 3288702989) (lf 8412580088802280210486) (lf 3288702989) (lf 3288702989)) (node (lf 1958095) (lf 738672808166719510) (lf 1958095) (lf 1958095)) (lf 2007229)) (node (node (lf 954862087250788484) (lf 9150539907251877609496) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12550824099) (lf 1116994970625966138) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 8560226086891635212320) (lf 1794139) (lf 1794139)) (lf 3309861)) (node (node (lf 6375858207) (lf 1117004865827602460) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 136353669906516) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564942032) (lf 127556905664586) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227993))) (node (node (node (lf 4630814725) (lf 12483387450) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 7822284277342989189172) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557309071496) (lf 7453232278088559411208) (lf 127557309071496) (lf 127557309071496)) (lf 679987)) (node (node (lf 1433759) (lf 8043555118842196099096) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 119858981978166) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 909809594007109654) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3318163)) (node (node (lf 819742003801809042) (lf 123155503644696) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11437512784544503578646) (lf 9150566950839874437184) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 96768163708966) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260721)) (node (node (lf 53328528777241) (lf 15435874332) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421873) (lf 14362329174) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859747) (lf 8191291221909447508030) (lf 1859747) (lf 1859747)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 1008918473160097803) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815461) (lf 954862085505450036) (lf 15637815461) (lf 15637815461)) (node (lf 5436448843) (lf 909801897425715208) (lf 5436448843) (lf 5436448843)) (lf 2007221)) (node (node (lf 10805715085) (lf 7084369463003828371480) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 7896071256936496496698) (lf 16040452267) (lf 16040452267)) (node (lf 186922882998354) (lf 10335485978) (lf 186922882998354) (lf 186922882998354)) (lf 3293453)) (node (node (lf 10805780617) (lf 954862082686615580) (lf 10805780617) (lf 10805780617)) (node (lf 1414164371814629402) (lf 954875279644983372) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451407) (lf 111062083518506) (lf 69825364451407) (lf 69825364451407)) (lf 3522875)) (node (node (lf 123708011454617) (lf 102266124582956) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 1117015861346893920) (lf 13624713411) (lf 13624713411)) (lf 1099004218327990436) (lf 3539315))) (node (node (node (lf 1400971) (lf 14630469639) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989720716) (lf 111060070252556) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577650871)) (node (node (lf 1728659) (lf 8265006119719660945432) (lf 1728659) (lf 1728659)) (node (lf 106114751766673) (lf 117660227125306) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650839) (lf 7674593220167616217120) (lf 16577650839) (lf 16577650839)) (lf 3162395)) (node (node (lf 8043618172539877081226) (lf 954865381221548060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559213) (lf 13691240524) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 936845485422542896) (lf 1843297) (lf 1843297)) (lf 3195211)) (node (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 16442982432) (lf 117111747289283) (lf 117111747289283)) (lf 66527500755045) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 10200743947) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 13758931077) (lf 16443031590) (lf 13758931077) (lf 13758931077)) (lf 15638257893)) (node (node (lf 81000833945388945089052676) (lf 15033171979) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 7822257256844736544822) (lf 12550791339) (lf 12550791339)) (node (lf 6375989323) (lf 7453340366678639755276) (lf 6375989323) (lf 6375989323)) (lf 206716307161176)) (node (node (lf 14161240211) (lf 7822338305145354944536) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 981886981804605498) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 114359947362336) (lf 66526963769431) (lf 66526963769431)) (lf 3375389)) (node (node (lf 156132798865420) (lf 963875879145439260) (lf 156132798865420) (lf 156132798865420)) (node (lf 35738356244527) (lf 9150548947436481200212) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 12751405118) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260753))) (node (node (node (lf 1597579) (lf 98964502642699) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 819754096684089396) (lf 12148056197) (lf 12148056197)) (node (lf 126458200178882) (lf 82472499068936) (lf 126458200178882) (lf 126458200178882)) (lf 827437)) (node (node (lf 385055) (lf 963853888912588824) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 8412634131997808754742) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010252525584) (lf 8560054944608236683286) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1720444884563640382)) (node (node (lf 84022336846697872777953286) (lf 8486466127796380549144) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 20669964338) (lf 112163071557696) (lf 20669964338) (lf 20669964338)) (node (lf 1558295504352788506) (lf 792723700276658212) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309863)) (node (node (lf 10671579287) (lf 14227767324) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 9150566962934502342742) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1153045214430625952) (lf 14898937944) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440987))) (node (node (node (lf 1155205) (lf 918839886428602432) (lf 1155205) (lf 1155205)) (node (lf 15503581351) (lf 864790092957876276) (lf 15503581351) (lf 15503581351)) (node (lf 120410416455883) (lf 8781442887394336833544) (lf 120410416455883) (lf 120410416455883)) (lf 2007219)) (node (node (lf 1140957193) (lf 774702707247513624) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1008906380545622070) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 7453205266386399789082) (lf 14430150867) (lf 14430150867)) (lf 3383707)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1008911878103760960) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 114360350015526) (lf 15101305037) (lf 15101305037)) (lf 3424565)) (node (node (lf 53330676293657) (lf 7822230229749414133804) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 125358956118106) (lf 106115557105825) (lf 106115557105825)) (node (lf 6778806309) (lf 1044949469739286608) (lf 6778806309) (lf 6778806309)) (lf 3309929))) (node (node (node (lf 1122437) (lf 14227767307) (lf 1122437) (lf 1122437)) (node (lf 1044931881714614408) (lf 8486484157588052852788) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388872717) (lf 675616915825278988) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 14026940553) (lf 819738703521300504) (lf 14026940553) (lf 14026940553)) (node (lf 35737416622125) (lf 864793391492759610) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804037) (lf 7453367395972985421850) (lf 14832804037) (lf 14832804037)) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 1116991671687872540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 119860458373196) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195679) (lf 909820589123387434) (lf 123710025195679) (lf 123710025195679)) (lf 3350935)) (node (node (lf 1008911880453079184) (lf 9150449846254446313516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1859779) (lf 15436071014) (lf 1859779) (lf 1859779)) (lf 13208400238713586335782) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 229387) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 125355869110316) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 16443228222) (lf 125908377247941) (lf 125908377247941)) (lf 16712016101)) (node (node (lf 112711552835717) (lf 15301959780) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 102266795671606) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712335) (lf 936825694213242892) (lf 1712335) (lf 1712335)) (lf 140754200477940)) (node (node (lf 12147957893) (lf 9150503878454858579992) (lf 12147957893) (lf 12147957893)) (node (lf 12282405043) (lf 1008908579568877626) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332377) (lf 130852622024736) (lf 53332287332377) (lf 53332287332377)) (lf 3522845)) (node (node (lf 4228128799) (lf 1116998268757737500) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 8412724220483030745172) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025212113) (lf 114362363281476) (lf 123710025212113) (lf 123710025212113)) (lf 3424597))) (node (node (node (lf 873787397950750852) (lf 12214951990) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 125906229502117) (lf 8043618184630142189620) (lf 125906229502117) (lf 125906229502117)) (node (lf 1908945) (lf 693629115311538184) (lf 1908945) (lf 1908945)) (lf 69826438291503)) (node (node (lf 1187979) (lf 1116976278524887064) (lf 1187979) (lf 1187979)) (node (lf 103915460010125) (lf 8412670160794827784246) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448525) (lf 111060741341206) (lf 14027448525) (lf 14027448525)) (lf 17249018049)) (node (node (lf 100615582834835) (lf 8265123213309972791320) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170917) (lf 116561118134336) (lf 12148170917) (lf 12148170917)) (node (lf 122610245066907) (lf 127554355527716) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 14966579351) (lf 119855223881756) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 9150593984532266614870) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876195) (lf 130856782774366) (lf 1876195) (lf 1876195)) (lf 3244383))) (node (node (node (lf 1613957) (lf 1008911876090232843) (lf 1613957) (lf 1613957)) (node (lf 11879637157) (lf 112162266251316) (lf 11879637157) (lf 11879637157)) (node (lf 14698520779) (lf 9127526408) (lf 14698520779) (lf 14698520779)) (lf 1859795)) (node (node (lf 2214731785) (lf 8043591147639215128600) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 7453232287984164061210) (lf 14698602707) (lf 14698602707)) (lf 3260681)) (node (node (lf 48930482233353) (lf 918828887084204060) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161174) (lf 136352327729216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690034767) (lf 130853024677926) (lf 53332690034767) (lf 53332690034767)) (lf 3408183)) (node (node (lf 87046201075363972919820304) (lf 98967589650476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1153027620231151776) (lf 14630764634) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 6778560549) (lf 3309935))) (node (node (node (lf 1253513) (lf 1008923973604081750) (lf 1253513) (lf 1253513)) (node (lf 1400875) (lf 8412724202890844700724) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 8191075021639542636556) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679)) (node (node (lf 7674638256168252833928) (lf 8412553050711841521688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 112162668904506) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 8560199061995336056858) (lf 52232775720983) (lf 52232775720983)) (lf 3211543)) (node (node (lf 120407194820755) (lf 918834384642424860) (lf 120407194820755) (lf 120407194820755)) (node (lf 855787295844221082) (lf 1008918475173527628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099679) (lf 114361021104176) (lf 122610245099679) (lf 122610245099679)) (lf 3506497)) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 134699301928968) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526567) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 837768496066019380) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 136350985551916) (lf 11611185315) (lf 11611185315)) (node (lf 1695939) (lf 2007128) (lf 1695939) (lf 1695939)) (lf 16040878251)) (node (node (lf 918828891648401546) (lf 16643981323) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3020251149) (lf 7896071254737473241142) (lf 3020251149) (lf 3020251149)) (node (lf 14966972619) (lf 87970996813846) (lf 14966972619) (lf 14966972619)) (lf 2105565)) (node (node (lf 98966248243332) (lf 8412670144302153367576) (lf 98966248243332) (lf 98966248243332)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (node (lf 12691900403601495457816) (lf 8191210140623480274976) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3277089)) (node (node (lf 6375596059) (lf 1008918473160097820) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 125358553464916) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345490593) (lf 114362765934666) (lf 141302345490593) (lf 141302345490593)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 981886979388424203) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 9150422829054728552500) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027366537) (lf 8191075019440519381000) (lf 14027366537) (lf 14027366537)) (lf 131407076245678)) (node (node (lf 1302667) (lf 7527046284777389129752) (lf 1302667) (lf 1302667)) (node (lf 846771849111306380) (lf 117659958689846) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027432081) (lf 127553416003606) (lf 14027432081) (lf 14027432081)) (lf 3195139)) (node (node (lf 118209782161559) (lf 981868290106933272) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 963875881829974080) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253867162) (lf 999889283538681892) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178801)) (node (node (lf 35736342749213) (lf 123153758814236) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028272) (lf 9150621006130030886998) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 909831584239665214) (lf 15504007363) (lf 15504007363)) (lf 3408225))) (node (node (node (lf 319495) (lf 105561572507659) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 8265096207105371308084) (lf 15637815463) (lf 15637815463)) (node (lf 8043708269824413548682) (lf 855758701897170952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2040053)) (node (node (lf 5436088337) (lf 9150395792063801491480) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 1116992771602710582) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 104463939911706) (lf 14698569875) (lf 14698569875)) (lf 3195149)) (node (node (lf 10805780631) (lf 837768490630152220) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 8265096220299510841420) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8191264187117543702566) (lf 69825498701911) (lf 69825498701911)) (lf 3391803)) (node (node (lf 123708011454623) (lf 100067101294636) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (lf 1099005867797004484) (lf 3391859))) (node (node (node (lf 614411) (lf 117656200593419) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 125356405981236) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 936861435992506508) (lf 792710506137124876) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712130743)) (node (node (lf 1237139) (lf 7822284261949826400280) (lf 1237139) (lf 1237139)) (node (lf 12953460911) (lf 116560715481146) (lf 12953460911) (lf 12953460911)) (node (lf 14967038163) (lf 8191093047033168429088) (lf 14967038163) (lf 14967038163)) (lf 3326231)) (node (node (lf 981871590588432522) (lf 100064014286876) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685107381) (lf 126457528238156) (lf 12685107381) (lf 12685107381)) (node (lf 1008928926708908190) (lf 882802289893998640) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973)) (node (node (lf 12013838499) (lf 8265096202707324796972) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 16442900502) (lf 13758931139) (lf 13758931139)) (lf 16577781927) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 1026919677798285323) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 8043600170231632674868) (lf 125905692565667) (lf 125905692565667)) (node (lf 1892559) (lf 1103503968455868496) (lf 1892559) (lf 1892559)) (lf 15973761194)) (node (node (lf 647185) (lf 810731499300290584) (lf 647185) (lf 647185)) (node (lf 3020201997) (lf 105565330604086) (lf 3020201997) (lf 3020201997)) (node (lf 16040845519) (lf 91269531746326) (lf 16040845519) (lf 16040845519)) (lf 1810621)) (node (node (lf 116560313335940) (lf 954846692342661144) (lf 116560313335940) (lf 116560313335940)) (node (lf 12550824083) (lf 7822338327135587500096) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 1044923081460219936) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 10805829787) (lf 112158642372636) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 14228111444) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976714698912) (lf 130855440597066) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277145))) (node (node (node (lf 9463472261) (lf 1116994971498381370) (lf 9463472261) (lf 9463472261)) (node (lf 11745419427) (lf 8043645206227906461748) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 7453250292487068925960) (lf 1663051) (lf 1663051)) (lf 1666396739890462770)) (node (node (lf 1695903) (lf 8264916047727113371672) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 9150566945342316298294) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8191264178321450680342) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 963857191877664914) (lf 9150593950447406153752) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11437512780695877238806) (lf 981890280339488832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305051) (lf 7453277330577507614758) (lf 15101305051) (lf 15101305051)) (lf 3309873)) (node (node (lf 35736342732817) (lf 126452293746716) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421857) (lf 1117010363788755030) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 999903577189843006) (lf 1876069) (lf 1876069)) (lf 3539297))) (node (node (node (lf 1188959098322862084) (lf 13690830859) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637717129) (lf 8412679166894570913844) (lf 15637717129) (lf 15637717129)) (node (lf 44535388921869) (lf 8191264170624869285896) (lf 44535388921869) (lf 44535388921869)) (lf 2023543)) (node (node (lf 11879456909) (lf 7822239225953552613400) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 8265006138411358617658) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 122056126218266) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326221)) (node (node (lf 87971199107208) (lf 981883680853491740) (lf 87971199107208) (lf 87971199107208)) (node (lf 1414164371814563866) (lf 8265105227498765598796) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105784551419033653416149022) (lf 122057199960106) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211583)) (node (node (lf 123708011454609) (lf 837764097147093036) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (lf 1099005867796758692) (lf 3252619))) (node (node (node (lf 1663115) (lf 14630469643) (lf 1663115) (lf 1663115)) (node (lf 11611234467) (lf 12080627764) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 114358605185036) (lf 1695823) (lf 1695823)) (lf 1117028512710705334)) (node (node (lf 10403111059) (lf 8412580072309605793816) (lf 10403111059) (lf 10403111059)) (node (lf 12953460881) (lf 963872583295090746) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951382) (lf 8191102054232423186464) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195163)) (node (node (lf 18143888236557) (lf 12482723868) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 1117004866230616140) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 999895880608448560) (lf 53332690018385) (lf 53332690018385)) (lf 3244363)) (node (node (lf 15235080355) (lf 954857687458938924) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 1103496268653133856) (lf 125907840311491) (lf 125907840311491)) (lf 197919140266084) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 105557411463179) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 8412724198492798189612) (lf 29140078338083) (lf 29140078338083)) (node (lf 15369674949) (lf 16443064362) (lf 15369674949) (lf 15369674949)) (lf 16712016103)) (node (node (lf 81000834017446539126980612) (lf 1117015862219309152) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 7896044233139708969014) (lf 12550758563) (lf 12550758563)) (node (lf 7449731147) (lf 855760900920426508) (lf 7449731147) (lf 7449731147)) (lf 206716307046488)) (node (node (lf 12147957907) (lf 8265060162915189489688) (lf 12147957907) (lf 12147957907)) (node (lf 3557187619) (lf 8412724206189379584058) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348761) (lf 10738139168) (lf 53332287348761) (lf 53332287348761)) (lf 3391773)) (node (node (lf 1302559) (lf 981890277923356700) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 119860995244116) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315872) (lf 122058542137406) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342673))) (node (node (node (lf 1335443) (lf 98965375664180) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 7084387492795500675124) (lf 15369412773) (lf 15369412773)) (node (lf 1712325) (lf 7453160220494521352200) (lf 1712325) (lf 1712325)) (lf 630829)) (node (node (lf 647199) (lf 1008889885857382424) (lf 647199) (lf 647199)) (node (lf 103915460059277) (lf 112162400469046) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502292496) (lf 7453277321781414592534) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1720444884563509310)) (node (node (lf 84023517438318590189256710) (lf 117657945423896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 9150503900445091135552) (lf 169328347856932) (lf 169328347856932)) (node (lf 12765570287405265141786) (lf 111061680865316) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326247)) (node (node (lf 12819095707) (lf 116556688949276) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327662) (lf 981902374967394390) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1859683) (lf 15570108504) (lf 1859683) (lf 1859683)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 954868683447631936) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 7896125296833490157620) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 104462731952136) (lf 13893214411) (lf 13893214411)) (lf 2023651)) (node (node (lf 2214731789) (lf 6862999526919656341528) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 720660608680460314) (lf 14698586323) (lf 14698586323)) (lf 3178761)) (node (node (lf 18143619768329) (lf 136349643374616) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 125357211287616) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 11140792358) (lf 14832804045) (lf 14832804045)) (lf 3506485)) (node (node (lf 53330676293649) (lf 7896017206044386557996) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197630113) (lf 1026940570264436826) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047258181) (lf 1071971067906162768) (lf 7047258181) (lf 7047258181)) (lf 3342697))) (node (node (node (lf 10268844169) (lf 1117009265149542484) (lf 10268844169) (lf 10268844169)) (node (lf 127554490237064) (lf 119858847760436) (lf 127554490237064) (lf 127554490237064)) (node (lf 5436448781) (lf 7453178237092054122508) (lf 5436448781) (lf 5436448781)) (lf 8523800679)) (node (node (lf 11879587985) (lf 7084387477402337886232) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 7822338323837052616762) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098999269653364932) (lf 8191237158922709663770) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 98964502642716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 8412724216084984234060) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 999892582073565226) (lf 123710025162959) (lf 123710025162959)) (lf 3375425)) (node (node (lf 1008911880453030032) (lf 864785694911365164) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 14161633475) (lf 1117019159881777254) (lf 14161633475) (lf 14161633475)) (lf 16040927463) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 8455946251) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 9150611975841031946284) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 16443277380) (lf 125907840311429) (lf 125907840311429)) (lf 1908965)) (node (node (lf 774698310208405636) (lf 15435874311) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 9150422830154240180278) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 8781587004781436207116) (lf 14966989007) (lf 14966989007)) (lf 136905708437736)) (node (node (lf 14295441541) (lf 918817895323631640) (lf 14295441541) (lf 14295441541)) (node (lf 12550840499) (lf 125356808634426) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 7453340377673756033056) (lf 66526426865689) (lf 66526426865689)) (lf 3178785)) (node (node (lf 6375612447) (lf 105561572507676) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705591) (lf 8486511196778003169364) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 122058944790596) (lf 123710025212065) (lf 123710025212065)) (lf 3490133))) (node (node (node (lf 1089541) (lf 100064014286859) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 8264979113515059462196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712265) (lf 8559982879317617229832) (lf 1712265) (lf 1712265)) (lf 1648378493358686254)) (node (node (lf 1302673) (lf 83571339657240) (lf 1302673) (lf 1302673)) (node (lf 846773498580123812) (lf 116560447045686) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573325) (lf 114359276273686) (lf 123709085573325) (lf 123709085573325)) (lf 17248821441)) (node (node (lf 118207768879251) (lf 8412697165899917639704) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058213) (lf 9150539929242110165056) (lf 12685058213) (lf 12685058213)) (node (lf 122610245001371) (lf 7453340379872779288612) (lf 122610245001371) (lf 122610245001371)) (lf 3260715)) (node (node (lf 14966841503) (lf 1026943867054456860) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 125358687682646) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 130857453863016) (lf 15369789635) (lf 15369789635)) (lf 3277151))) (node (node (node (lf 13221798021) (lf 1026926274868150283) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 9150503893848021368884) (lf 11208532105) (lf 11208532105)) (node (lf 13893198019) (lf 122054918258696) (lf 13893198019) (lf 13893198019)) (lf 1859763)) (node (node (lf 3288473609) (lf 8264952076524132401176) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1035927978309894198) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 7453250302382673575962) (lf 14430134467) (lf 14430134467)) (lf 3293449)) (node (node (lf 1261056276323049494) (lf 1008900880973791260) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1107986125593821334) (lf 12885934144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701915) (lf 7453340380972290916390) (lf 69825498701915) (lf 69825498701915)) (lf 3424567)) (node (node (lf 87046201075363972919787536) (lf 6863008545114027376684) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602264933595480224) (lf 1117012562812010586) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13134550210374361710628) (lf 3342703))) (node (node (node (lf 106507) (lf 1026938369496236043) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 123157382692916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 91268860657676) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575)) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430800) (lf 9150503897146556252218) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12618104422856315822162) (lf 936833390794637338) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3227927)) (node (node (lf 120409073901723) (lf 1026920777309929500) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844155546) (lf 125358016593996) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1008928926708973774) (lf 11811881008) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522881)) (node (node (lf 3422871587) (lf 9150503889449974857772) (lf 3422871587) (lf 3422871587)) (node (lf 11953868503918561476612) (lf 1103503963624030216) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16577847527) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790088797028363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 11543756844) (lf 12148056227) (lf 12148056227)) (node (lf 1761475) (lf 16443490398) (lf 1761475) (lf 1761475)) (lf 16040681643)) (node (node (lf 918828891447050372) (lf 16644137080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941055082509) (lf 8043645207327418089526) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 7453205264187376533526) (lf 16040714443) (lf 16040714443)) (lf 2105533)) (node (node (lf 116558434287748) (lf 8486457120597125791768) (lf 116558434287748) (lf 116558434287748)) (node (lf 12282388643) (lf 136351925076026) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498008) (lf 8560145022098342395936) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3326241)) (node (node (lf 4228112407) (lf 1026932871938015260) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 1026937271729553492) (lf 106115691405495) (lf 106115691405495)) (node (lf 123709890896033) (lf 13556711498) (lf 123709890896033) (lf 123709890896033)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 12482723847) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 837768495193604148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15637979273) (lf 7453223270889304653832) (lf 15637979273) (lf 15637979273)) (lf 974931)) (node (node (lf 1433739) (lf 7822194189957278826520) (lf 1433739) (lf 1433739)) (node (lf 846773498580074636) (lf 9150548930943806783542) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085556881) (lf 855766398478565398) (lf 123709085556881) (lf 123709085556881)) (lf 3227907)) (node (node (lf 118209782145171) (lf 8412724187497681911832) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579116744491030) (lf 8412697187890150195264) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253801626) (lf 93469628776486) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211569)) (node (node (lf 53328528793629) (lf 15301640220) (lf 53328528793629) (lf 53328528793629)) (node (lf 175926223028256) (lf 1035945570495938646) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 8560199081786545356862) (lf 15504007331) (lf 15504007331)) (lf 3440993))) (node (node (node (lf 1122313) (lf 954875276826345483) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 8412670159695316156468) (lf 15637733513) (lf 15637733513)) (node (lf 1679437) (lf 8781505937789120135176) (lf 1679437) (lf 1679437)) (lf 2007269)) (node (node (lf 5436219409) (lf 810731504266543128) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 7527136375461634375738) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 111061009776666) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 10268893321) (lf 864790088797028380) (lf 10268893321) (lf 10268893321)) (node (lf 34638576050203) (lf 116561923440716) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 7453277332776530870314) (lf 52232909938767) (lf 52232909938767)) (lf 3440955)) (node (node (lf 106113677861009) (lf 819749698637578284) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033730115) (lf 136354475212896) (lf 5033730115) (lf 5033730115)) (lf 1099005867797004452) (lf 3424627))) (node (node (node (lf 1155211) (lf 1026940568519524363) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 1026919679543509044) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989769868) (lf 104463000387596) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577781975)) (node (node (lf 1269907) (lf 7896071238244798824472) (lf 1269907) (lf 1269907)) (node (lf 12953460909) (lf 9150539925943575281722) (lf 12953460909) (lf 12953460909)) (node (lf 16577716439) (lf 91270202834976) (lf 16577716439) (lf 16577716439)) (lf 3424537)) (node (node (lf 981886983952621706) (lf 864793387331960860) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685107373) (lf 1035940072937799756) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926440472734) (lf 909823887658270768) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342661)) (node (node (lf 15235063971) (lf 8412670155297269645356) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 1103492969715548186) (lf 14295802051) (lf 14295802051)) (lf 9076870068535266394278) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 12080021511) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 8412535051706494795828) (lf 12148121765) (lf 12148121765)) (node (lf 1892567) (lf 134705073340504) (lf 1892567) (lf 1892567)) (lf 15973564586)) (node (node (lf 253963) (lf 864774695634042904) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 9150449851752004452406) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 7453232285785140805654) (lf 1712209) (lf 1712209)) (lf 140753864720572)) (node (node (lf 116560313385092) (lf 8043744270026546003992) (lf 116560313385092) (lf 116560313385092)) (node (lf 6863008549520194945170) (lf 8265060184905422045248) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558297154224275530) (lf 8560289137286418513952) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559)) (node (node (lf 10805829783) (lf 981901273039798300) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 1117009264277127252) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564941984) (lf 13959364688) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3342681))) (node (node (node (lf 1122437) (lf 102263037575175) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 8265006135112823734324) (lf 12282290339) (lf 12282290339)) (node (lf 50032947060803) (lf 7010555456314998652936) (lf 50032947060803) (lf 50032947060803)) (lf 2023669)) (node (node (lf 1695919) (lf 8412490000317058220056) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 981884782781349942) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 8781559988681230073878) (lf 5839167571) (lf 5839167571)) (lf 3449251)) (node (node (lf 963870386017198226) (lf 1008889887871205400) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11437512784544503480342) (lf 8412724209487914467392) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853205) (lf 104464745218086) (lf 14832853205) (lf 14832853205)) (lf 3326257)) (node (node (lf 53328528777233) (lf 16643981340) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691323553) (lf 8412724223781565628506) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258211) (lf 1044939574134636606) (lf 7047258211) (lf 7047258211)) (lf 3391845))) (node (node (node (lf 1188963496369373188) (lf 963886877818667092) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15637815433) (lf 117659824472116) (lf 15637815433) (lf 15637815433)) (node (lf 5167996997) (lf 8781559980984648679432) (lf 5167996997) (lf 5167996997)) (lf 8523817079)) (node (node (lf 14026940557) (lf 8264961083723387158552) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 8412580091001303466042) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647172) (lf 127553684439066) (lf 186922681647172) (lf 186922681647172)) (lf 3162383)) (node (node (lf 1269787) (lf 1008905279020367900) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 117661435084876) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424664121374) (lf 127554758180906) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244351)) (node (node (lf 864779649745617040) (lf 7527136367765052981292) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (lf 1892455) (lf 3375481))) (node (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 1116991672091082804) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 9395961868) (lf 5436465227) (lf 5436465227)) (lf 2039929)) (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 8412697184591615311930) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348821) (lf 7453277327278972731424) (lf 53332287348821) (lf 53332287348821)) (lf 3244315)) (node (node (lf 156132798865434) (lf 1116994970222805020) (lf 156132798865434) (lf 156132798865434)) (node (lf 864795044787683500) (lf 8265105231896812109908) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 53332690018337) (lf 107764890763326) (lf 53332690018337) (lf 53332690018337)) (lf 3178833)) (node (node (lf 12013887651) (lf 8265105209906579554348) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 134700912541728) (lf 125908377182403) (lf 125908377182403)) (lf 197920146923622) (lf 837753102903230488))))) (node (node (node (node (node (lf 286725) (lf 112159514787868) (lf 286725) (lf 286725)) (node (lf 29140078338053) (lf 123156845821996) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295801989) (lf 16443113520) (lf 14295801989) (lf 14295801989)) (lf 1908967)) (node (node (lf 95117487743109) (lf 15301640199) (lf 95117487743109) (lf 95117487743109)) (node (lf 6862972516324592599178) (lf 8264979114614571089974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 7674755338759085572108) (lf 7449862223) (lf 7449862223)) (lf 1153058410315284712)) (node (node (lf 14295441555) (lf 8412634115505134338072) (lf 14295441555) (lf 14295441555)) (node (lf 3557187603) (lf 123157785346106) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882073) (lf 122056528871456) (lf 66526426882073) (lf 66526426882073)) (lf 3440925)) (node (node (lf 2214846491) (lf 1026926274868150300) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 9150566961834990714964) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 127556100358206) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375445))) (node (node (node (lf 1597587) (lf 837769590141796363) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 7527109350565335220276) (lf 15369281669) (lf 15369281669)) (node (lf 1908933) (lf 675614716802023432) (lf 1908933) (lf 1908933)) (lf 1957999)) (node (node (lf 647215) (lf 1026904284635299864) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 918834387998048310) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791076880) (lf 792716003695263766) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1720444884026638398)) (node (node (lf 84023517546408279848181766) (lf 9150548914451132366872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 20669964324) (lf 8043735284817523802176) (lf 20669964324) (lf 20669964324)) (node (lf 122610379350171) (lf 11006574628) (lf 122610379350171) (lf 122610379350171)) (lf 3162411)) (node (node (lf 14966579355) (lf 14362001436) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327646) (lf 8412724221582542372950) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6913040483) (lf 15972810840) (lf 6913040483) (lf 6913040483)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 981890277923356683) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 8043699249423435006004) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 111059801817096) (lf 120410282221763) (lf 120410282221763)) (lf 2023635)) (node (node (lf 3288473613) (lf 7084360455804573614104) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 7453223280784909303834) (lf 14295916739) (lf 14295916739)) (lf 3211529)) (node (node (lf 48930482233367) (lf 10201579544) (lf 48930482233367) (lf 48930482233367)) (node (lf 855784546461073558) (lf 1026926276613275712) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826911) (lf 122056931524646) (lf 1826911) (lf 1826911)) (lf 3522869)) (node (node (lf 87045020344130017658339344) (lf 8043591158634331406380) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 869299194305052832) (lf 126458467762266) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258149) (lf 8560289163674697580624) (lf 7047258149) (lf 7047258149)) (lf 3244399))) (node (node (node (lf 10268844169) (lf 116556688949259) (lf 10268844169) (lf 10268844169)) (node (lf 127555161342088) (lf 9150566944242804670516) (lf 127555161342088) (lf 127555161342088)) (node (lf 114912724082885) (lf 693631314334793740) (lf 114912724082885) (lf 114912724082885)) (lf 8523800663)) (node (node (lf 14027071633) (lf 7527109335172172431384) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 8265060181606887161914) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1761367) (lf 7674755346455666966554) (lf 1761367) (lf 1761367)) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 837769590141796380) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 123158993305676) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025162911) (lf 1044928579018358826) (lf 123710025162911) (lf 123710025162911)) (lf 3408193)) (node (node (lf 2617548835) (lf 8043699245025388494892) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 16644030584) (lf 15235375299) (lf 15235375299)) (lf 15638257831) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 11543085063) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 1026915281496997932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 16443326538) (lf 125908377182341) (lf 125908377182341)) (lf 2040041)) (node (node (lf 918813498284261508) (lf 15435874315) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288703019) (lf 7527136373262611120182) (lf 3288703019) (lf 3288703019)) (node (lf 16040730831) (lf 7453178242589612261398) (lf 16040730831) (lf 16040730831)) (lf 140754200461544)) (node (node (lf 14295670937) (lf 7896161310237346398232) (lf 14295670937) (lf 14295670937)) (node (lf 12148170915) (lf 9150611983537613340730) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 7674701306558673305632) (lf 66526963769369) (lf 66526963769369)) (lf 3211553)) (node (node (lf 2080595991) (lf 954875276826345500) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672815) (lf 123159530176596) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345490641) (lf 127556503011396) (lf 141302345490641) (lf 141302345490641)) (lf 3539285))) (node (node (node (lf 872488965) (lf 100064887291958) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 8412553066105004310580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1908873) (lf 87970057289736) (lf 1908873) (lf 1908873)) (lf 16040911055)) (node (node (lf 1433745) (lf 6715389545532692463640) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 954863185017077814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206735) (lf 10067050518) (lf 15101206735) (lf 15101206735)) (lf 141303889002688)) (node (node (lf 100615985504407) (lf 119856968712216) (lf 100615985504407) (lf 100615985504407)) (node (lf 1098981675319574692) (lf 954868682575216704) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 120410684874907) (lf 855774095059959844) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 8191210140627843104918) (lf 15033171996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 1026938371241181270) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 7453367415764194721854) (lf 15369789603) (lf 15369789603)) (lf 3318163))) (node (node (node (lf 73735) (lf 1026926277485690944) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 918833288486420532) (lf 15637733541) (lf 15637733541)) (node (lf 14698537163) (lf 127552476479496) (lf 14698537163) (lf 14698537163)) (lf 1728691)) (node (node (lf 5435957257) (lf 8412526029114077249560) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 7453277323980437848090) (lf 14430134419) (lf 14430134419)) (lf 3326217)) (node (node (lf 10330573015638421454856) (lf 11543085084) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1107989974220062870) (lf 1116998269160849472) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332690034719) (lf 7674755353052736733222) (lf 53332690034719) (lf 53332690034719)) (lf 3522871)) (node (node (lf 106113677910169) (lf 7084369473998944649260) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231053472) (lf 125359358771296) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 125909316706469) (lf 3482023))) (node (node (node (lf 221195) (lf 14362001419) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 1008905281033994292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301325) (lf 7453232280287582666764) (lf 121510062301325) (lf 121510062301325)) (lf 16712130791)) (node (node (lf 1812127763) (lf 837753102030815256) (lf 1812127763) (lf 1812127763)) (node (lf 1369129474381414416) (lf 918836587021303866) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 103367511432038939215151126) (lf 1044919782925336602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277079)) (node (node (lf 120409073868947) (lf 12214255644) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 9150611993433217990732) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 8265145767599913156766) (lf 122057602613296) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3547567)) (node (node (lf 11208532131) (lf 918828890439909420) (lf 11208532131) (lf 11208532131)) (node (lf 11953940561512599404548) (lf 16442818572) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 135805726941351) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 864790093830291508) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 7084369478396991160372) (lf 15369281699) (lf 15369281699)) (node (lf 1892547) (lf 16443572328) (lf 1892547) (lf 1892547)) (lf 15235375275)) (node (node (lf 253969) (lf 1032203) (lf 253969) (lf 253969)) (node (lf 3288703013) (lf 8265006136212335362102) (lf 3288703013) (lf 3288703013)) (node (lf 1827023) (lf 720658409657204758) (lf 1827023) (lf 1827023)) (lf 2007261)) (node (node (lf 116560313385106) (lf 116558433779736) (lf 116560313385106) (lf 116560313385106)) (node (lf 12282388627) (lf 12483280954) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987481624) (lf 8191264183819008819232) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3227941)) (node (node (lf 6375596055) (lf 13690830876) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 126458065109076) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345375905) (lf 122059347443786) (lf 141302345375905) (lf 141302345375905)) (lf 3178841))) (node (node (node (lf 4630618117) (lf 12482723851) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 7527136372163099492404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638077577) (lf 91268592222216) (lf 15638077577) (lf 15638077577)) (lf 974899)) (node (node (lf 1695883) (lf 7895981166252251250712) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 963870384271835190) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 8560145016600784257046) (lf 15101206673) (lf 15101206673)) (lf 3260675)) (node (node (lf 118209782210711) (lf 8486511163792654336024) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437512784544503578662) (lf 119859653066816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990912328639266970) (lf 7453250308979743342630) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244337)) (node (node (lf 35736342732825) (lf 125352782102556) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926222913568) (lf 136353804124246) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859779) (lf 936853182003937342) (lf 1859779) (lf 1859779)) (lf 3490145))) (node (node (node (lf 9739988966106397196292) (lf 981896874993221643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 116560312827956) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 7674755336560062316552) (lf 44535388921925) (lf 44535388921925)) (lf 2007253)) (node (node (lf 9731940489) (lf 6863008534118911098904) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 7822284280641524072506) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522516036) (lf 114359544709146) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3260685)) (node (node (lf 88520954929289) (lf 918833285130780700) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629418) (lf 9150539935839179931724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 792726998811541546) (lf 69825364451415) (lf 69825364451415)) (lf 3506491)) (node (node (lf 123705863905425) (lf 7084387488397454164012) (lf 123705863905425) (lf 123705863905425)) (node (lf 1614019) (lf 15033417824) (lf 1614019) (lf 1614019)) (lf 9003056068993060733092) (lf 3506547))) (node (node (node (lf 1269899) (lf 1026940571136852058) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 126455917625396) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 107761535320076) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577781943)) (node (node (lf 1466515) (lf 8043645190834743672856) (lf 1466515) (lf 1466515)) (node (lf 11879686289) (lf 954865384040333370) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 7453232291282698944544) (lf 14967038103) (lf 14967038103)) (lf 3490073)) (node (node (lf 981886983751221386) (lf 918836583665713180) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953559221) (lf 136353133035596) (lf 12953559221) (lf 12953559221)) (node (lf 1004422578034032798) (lf 8191264192615101841456) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3162443)) (node (node (lf 11476983971) (lf 116559775957036) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 1103503964831989786) (lf 15369543875) (lf 15369543875)) (lf 1908841) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 12080021515) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 100067638165556) (lf 11611185285) (lf 11611185285)) (node (lf 14430101699) (lf 7453115184498247565320) (lf 14430101699) (lf 14430101699)) (lf 15168258218)) (node (node (lf 385035) (lf 918817891967795224) (lf 385035) (lf 385035)) (node (lf 103915728511147) (lf 864791192469504054) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412365) (lf 7453250300183650320406) (lf 53331750412365) (lf 53331750412365)) (lf 69826438225983)) (node (node (lf 1237015) (lf 8265105198911463276568) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 8412634137495366893632) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 91270471270436) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943)) (node (node (lf 12819112095) (lf 1008922871206674460) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 8412697199984778100822) (lf 105015911309487) (lf 105015911309487)) (node (lf 9445746397716005126304) (lf 122059750096976) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 102263037575179) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 105565196386356) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 7453277314084833198088) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007267)) (node (node (lf 927837191354318986) (lf 94568200896536) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449485359) (lf 8412724203990356328502) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 936831191771381782) (lf 6107603027) (lf 6107603027)) (lf 3514795)) (node (node (lf 963870386419859607) (lf 125354526933016) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015642841255) (lf 123158187999296) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853197) (lf 107763280150566) (lf 14832853197) (lf 14832853197)) (lf 3375413)) (node (node (lf 53330676293661) (lf 1032220) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197744817) (lf 123159932829786) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139264549) (lf 936859779073704010) (lf 57731139264549) (lf 57731139264549)) (lf 3457383))) (node (node (node (lf 1188963496839159814) (lf 1008922874092453972) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 96768164659336) (lf 8265123228703135580212) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 936823495189987336) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 10805715081) (lf 100065759117336) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 105565599039546) (lf 16040583343) (lf 16040583343)) (node (lf 186922882998340) (lf 7453340374375221149722) (lf 186922882998340) (lf 186922882998340)) (lf 3211535)) (node (node (lf 50029859676187) (lf 1026919677798285340) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399583387) (lf 9150548943038434689100) (lf 103916399583387) (lf 103916399583387)) (node (lf 105785658228184424395685918) (lf 7453340383171314171946) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277119)) (node (node (lf 1008894837821472912) (lf 8265006130714777223212) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1663171) (lf 15301853284) (lf 1663171) (lf 1663171)) (lf 61029942616103) (lf 3408249))) (node (node (node (lf 42334217805837) (lf 119855223881739) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 7084387493895012302902) (lf 102816082649251) (lf 102816082649251)) (node (lf 6376005711) (lf 122055186694156) (lf 6376005711) (lf 6376005711)) (lf 1693419988264484952)) (node (node (lf 14161207443) (lf 9150449835259330035736) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 119859250413626) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 104464342564896) (lf 66526426882133) (lf 66526426882133)) (lf 3277083)) (node (node (lf 1279039888305635340) (lf 102263037575196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 8412679184486756958292) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 111063425695806) (lf 53332689952801) (lf 53332689952801)) (lf 3211601)) (node (node (lf 15235113123) (lf 117659287601196) (lf 15235113123) (lf 15235113123)) (node (lf 14295867589) (lf 1103503965234642976) (lf 14295867589) (lf 14295867589)) (lf 197920146923620) (lf 864774695634010119))))))
set_option maxRecDepth 524288 in
private def p29741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3b043cf8d261a6c1e443c7879e1a541e34f6d9a823dae1998caa8df31fac37c4f6980da031c14a803501013d9e07a802a9ecb067405f4eab9d5609ca7b1c38d153508d602982349ec3035423f80a88dc71b8c0544e9b81d23a6a7afc0e91e913b0e76180849ebb259c1c589749eb70bcc05f4f5981c20bc475f4f5786663a5a7aac2f7017d3d4e16f8eea9ea307742ce4f4f85823a5a3bcc7ed0ef13d3603c82cd017d3d2e07281de9e93123405f4f4789ee0d3239dc0a90e7604921a1c3430759017e02f8edf9dbe07327a2c273001e058a7a1c02f01093d063be84a28dcf1b9c0544f3f8d3e0e4a36ec0a90dba1fac362805a9e7b013c0a281249e773b743c04f39851e09c279bc6dd01513a6674c82349e4f3c9c05447d38fde1f4c31d4f2b809e3caa79ac35507213cce76e87369d273a4c02f4f3181963cbe027805e9e5b139c2bc856c9e5700c402b4f29828a032c15d872285db0ec41764ea18afe129a391c04f1d761ebc3918233001e001c7504ebb809e1b343788eba9e4f1b8c3afc7c90ebd3a960548ea503993c9675a86fc9e471ebc39747738fb61dca761cec301513c8636f80a89beb02a42538df50db93c7e78083b69e3b3b7c0e34f1b9dba1b5278cc0ef024509b61aa826c9e2f13042a4851e9e2b15245e84f1385a20ea2788c07104d93c3e1c383b29e1b1fd43a9c7ef0ea53c2e3e4872c9e131e143b186da9e0f1cbc3d786d89e0b01d406d82a71d453c0e0ec85a29e031f843b446bb8d761e1277fc4bf0a1a3a2235fc6bf0f193bf671985849df719743404ef98fea1e863f787a08fc31f8c3f046e58dca02a23cac7950f721fe23c4c7ef0f11388618183228e4f1c9c71082e69d9707ac732cecb1d2d1d461d98e650ea13bde73883209deb199c2a986a49de70c0c1904ef19dda0f42777c309071a0d62776c0d91d651fc63f987f11ce93bae24780be9dd3035c75f4e91815a02cc7484ed986063b62773c26f1d5702a475587289dcb1fac3934ee3828a015a770c7db0e3d3b7e3888edd8fb61b2276dc05101521cec0944ed98642394c1ac4ed78fe61d4276ac0bb07593b4e1908ed19ce21a02767c26f1d6f1ca475b82e89d9b39cc34046d38fda1b4a399c07100a607ac3998ecb84de1c74764c7ed0e513b1e02987329d8b01d406e808c9d871b743f586d09d83031c14a82e89d7f01d401d808c8d7702a435d86e68dc31b840544ebd8d720ba2399c1eb04691ac605486dd0d621ccc1744ebb80ae00140914eb98da63ade3f687349d6b1f6c376473b8dda1f6c37046b98d721cea759c0751d211ba63f586e89d3b015c749c0a91d261b1238dce9d0e353ac60c781229d5f0b6c1a64ead8fd61c6a755c7ed0dbd3aa61de83a89d4f1c340e44ea59d261c32751c04501191c8607981388ddf1bbc3e487209d43048c02b8e9f8dd23a763f586c49d37122c05f4e998e4602a435c86e482eb01dc0ba4e9783d608ca74ac2e701521ccc749c7eb0db93a46021808c9d1f02b4746c0af075905e603b81789bc7125c2bb43a78cba378a1d2c3a701720e923a7c65707fe151427246c18d821d3a729ce530ea11a2e32b868a9d1707e40fd86509d131364743c78d0d061afe35f87e69d0b397c361c6c30fe13a0e032815a9d0306e42c24e7f86b218e428f4e7d88ca161a73dc133069939e60b0817c9cef1e3418186bf0e8a0c8a73ac65d0d4939ce1918e718fbe1d063f787408d7b1f8435e876907651b0e36187dd0d0539be17083b29cdb1afc3db85849cd718e41914e698cba1a0a733c1f50055399636187649cc71e2c26c4e61897e147a72fc6690d4939760e183b49cb70ed419c8e598eca1d263f987489caf06fc1da47438e860ed435e87689cab1fc4729c7f30e7d394618083229c9f194c34547d58faa18ea726c7070f171f8c3c54e4b8f3e1fcc3814e4981ce0f4237bc6bf0ded391e3d287b90ead1e1e3c38e458fe61e7a721c79f0fe61f72720c6bd0e9a0ce23c8c7f30f2138fe3838e3d8fc61d0a71dc2d7050d38e629f844b08e138de33f8e358b0638ce3f087e30f69174e32a85d29c6312f426b4e2f8d261a6c2a081e103be067c1e44e2d865603dc0894df187be37c2715c65906ee0cba714c1531c4f03cc0894e2596da388e5bb85f916e51a3e354868e9c431fac3994e1f86ea0dba70ec0ad016215ca70dc497035613dc2b74e1986f21a7270bc0b10176077a70ac7c90ddd384e1b9830d065d384605b802a83eb07cc0fa86509c1f037c0ce815703b938362a184749c17191432584fa9c131234703c1a10add3816355868e9c0719bc34647a98fd61ea2700c1531bff03cc08a41e58a8611e20f0c1e5015a07824f1c9e306ea2b826fec6530d1d37ee05c81e29bf30f0c6fbc0e505f937d63f5877c8433041410c802a9be70b4c3194df180f61244229458f8b2e165434e458b8b1e162c34e4def8cb208942ed4571834207740ef86ad0b1a1a72233c07b07b2119a2b6c571017615b2233c4670912114a6f6c6630a1e1a0a6f5c1f7050d1ef63f787bc9bd3150c34e4de78c9e191c122834c9bcb12bc25b80be9bc71a046f0c6a31bbf1f746eec7f30fe1376e33085070d05376608181729baf375c5c784ff1751375e28185091701375633186829ba7131c264802a9ba30c241c083569b9f07dc16a82489b9b15246e5c4c10a39) (ReplayFast.packedGroup 6 0x1bee16f86328d931b2437d47db8fb6333c0638c78999f1f6c6808ccf188d33de2c881e299bf122c2114ccf8152067c06a80c10076056404781df0962364a666cd990bbe1fbc6cd47db9a821f6c61c4ccb83521c8261cc1eb18f20a3461c4c3581f21d3a3edcd011a821f6c61a4cc38efa1282652c04501b20aac0464c3581b2327c144828b186a011404647db8fb6350464fc1eb18730ae461c4c9d806a07a40408f0704dd323e038828b03d21bea638c0e703bd31be15c81e918733adc13743dd87ba0f6c32847f38902128a3f7c2df07551fb60cf81dc8fd71d2439f47e38e2e1caa3ecc14518711d6e1398ec90eb50d3e09d8679069102a66a080a906620d3c6a080a906621f646ac47db85123ba23ecccd503d60aec61d871d1d9209cc1aa8d7e869f35c46678d5505860d540f582730e563b841194347868e19241a745558332155202fc04f00bd1bee15c86fa8ab30b0c2ac47d780da3b0a3eac0531d310866085821884db01c413647cf819e12823e6c47f1d410bb615e82ec8f97062479e47c980da3d0a399c2c10e65016e027805a80bb013c02e4059809e01620b1c06f02c508ce0298232810b01b4042426f80e209ba0b2c06f02c9059e0378166810301b4040444180e6110211bc053046d04a60288128824b0144092412780a2049a091c051024510fe039843e810701b4041427380e209ca343c6530d0d1f063f187d48e9b1f8c3a646f58fc61bd2382c7ef0e091ee63ed87c08f331f6c3cc47178fb61c5a3bbc7eb1e6d1dbe3f587768edb1dbc3b647598ede1d623a3c76f0e8d1c2e3b7870a8f6f1ee43db47a58f721e923c6c7b90f191c263dc87088f7f1f3c3df46b78fe61ada3b1c7630f991f163b187c48f631d8c3d8479d8ec61e723c2c7630f091dd63b187748f5f1ebc3e547c38f5e1f0a38cc7af0e311eb63e487ac8f371f243cd47138f921c4a359c7ed0d651dc63f687708c771f6431d47d18fae18ea35bc7d10c75005635b80148d671acc00a40578196013c02b4c3f86aa064416183909877014c7a74c3981de0144758468b8ce21a2a3cfc0791c751a3e329868e8e6b194c701472f809238b2394c6531c09114e03d8452812b01d404a409180ea02422eac6550ba90a1e03c82868e4f01e46f5408f80ea023a046c0750119024e03a80928bb719542ed45d78caa175a2ecc6550bb1139632b84e4865f196419746898ca61a22346c6530d191c8e03b8dd882e701dc0b9417180ee05c20bbc07702ed1c7e32c8e12815302a46bf46fb8e4e09ba376c14b0391015e78e8056815335a40548d5880bf160402f46df8b6e00aa175c6af0d3902a60548d4119aa07ac03882bd06aa09cc39487ed0e6a340414782ea815302a436cc153033a1c82343c6710d0d1566038835504e61cbc3d786d90ab2001404042eb857a034417546c9875e07722acc07103220d5461d816284e301c4389870f0f921fb439686fb1e8902a605482711afd0e4e1448eec84e309c46678d3b1aaa3294037819106aa03bc02982c703d60ccc13982390e561ca439787db0fda1ebc376875b0e021bfc0948f350726058c0a183af036e155c67e8d7701be06840ee42718ab209c46ac82bd00e207ac3648c8f18c20d5413987290fda1cd414680c705d11b2619981eb00e2014c15e86c918ca0a3473246c9866607ac0388053057a0d546af4271857a34dc6658c9d18de01c40c8835500a203bc063828d04e21ca439787ed0f5e1b7c39a870102c605ec67b80df02b20b9c1d781dd0342354c7b086c88ab315646ac8cd503d601c402982bd06aa09cc39587db0e3e3d5c65546ff8322014c1998f188ab3332c2ac80d50d9310b46a746b58b2238222accd3706aa035c15e8ebf187e0a2475b42eb87620baa054c0a91afd08e60378f72815308e43918d3b1a6e30e46658c9d057a01c41aa804f019a0644077855902ce058c28c80a919ee05141d886b51aa61b2439587290fb61fb4376870f1e7a3cb40e646c9819a013c03882bd04e6001c02b86c90fb61cdc17646b581de01c437f8f388153013c03882bd00fa06c406c8c3f0e561f6c37680a90d6a0494260851d0f3e1fcc381818281531ca43f686df0e561f6c37680a8987f01c403a827304e207a41448ea31a411bfe39587290fb61fb437686df1a9a04922acc0cd009e0d5403882bd0dfa1bfc3ed87c90d921cb41398271000e0a247768ee319ed15562aa8edb025215643788761072515562ab85551e4e0e4a391c2391eda0b1c02987231852333c6668c8f00e207ac0ca8f291d2e330c38f87db0e563bb4144826e8e470b1c029806f1d9e064416387231aa908e666f8f6d047102a6066804f057a02a42aa86b5024908e666f8ecb19be01bc0c882391a7634dc61c8c9d18de0af41aa804f051a09c439587db0dda3c6435ac1491aa108e60c8806f00a60b1c64f8c3f1aaa3294638835503d603bc061802f04e61cac39487db0fda1ad4376871f0dbe0054094823901520f4c27385dd08f6108a64fc2c700a601bc64f8ecf86aa07ac6afc2730e561f6c38f8e96993f0b1c0c887238e46327a6a6c5550151337e6a68d7119be357c6288c83057601bc0f580cd051a3b3a765cccb199e31946668053058e01b41468eca9ee7059c61dcf0b04e51c8e61d80cd0e4605246b14f718ae615d47b7c4cb0a6d3c2e78586fe8ec3)) (q (ReplayFast.packedGroup 6 0xf0e1e180e51dda010c153808f1d32151432b846e98770ef40ee423981de08e22acc0b903b908361068559188d309627b813a8ab310b466a80a9012235040a182570ab20b0463c8d011a4a05ec64e455981c200f412b8559011e3a642a2855587fe11c2106cd41058207ac0488143015203941068273185230fc2aa81dc8e3b0b4417e4555858207ac0298071030a067c0ce81a118a2309462d835501de0ccc11cc555047109ce6a08091028602a4219843704ae0b0438e86c918ca331c6718ceb006a0a44139420d815203946a082c103d6014c0488143187630a462b820d03ba30fe1de8c510eb70d543ad8c3e987735041608091028602a412b825d18762fd46638ceb0132319401a82910fc617242148ce2987702a404881431a821b2612e825701ca1c7462e86c90582320c6968db5006a0a443f185c9085236ba38ec03d04ae156474c865701311b261de87ec841b06140cf81a118a2083462d43a387c60f84328420d88fe01c416183551d550266070803d04ae156477682f51d320784047858f07fe150c23840919ab2083404880c318f2083404880cb0132350405486c91a020b441de819f1dda0e8c1538d250d8a00c402e46c9841a02440658d41013234040f58eed051209bc3958ee118760cc436c8f6d1afd11be1e283c30d3902460488cd484e717243f14091841a35040548c610122311c75380c104e5025e26184e48123311c02181eb013203042ac8097035203cc0aa813b04ae04e4198834118760cbc38e81191d92130c137874f0121025e0608099199a025c68080d308de364a2acc2a91dd111be021846f1d6e01d475082d103d632ac6cb80ef0ab23ad436481249d6f0ee41df8c0f0d393a9e63c80c51a01156639585589a4334040698d92999b067c1de81eb1dd20a24137872b1dc2097461d8ec706623332630cc61041a311c68080d3085a364a630cd4118c2311a68bc71b04650a4e185832e841b35646a080a90526083265dc497084532262408c88852732ec1494d0d88fe1dda149c1eb05823484137829318f132ee1608cbb0d8a07ac772826f051233c606d8eb2997b06a405f4cbb9e563c146924c9580b230c678d8082983f1b3c3c284a68ffb06ac09c475f85a60bf2138ce59076508366a080a9041a335413880e1188d09c61388c468ab309bc14482fc84e3156413846ff8dd23a9a2acc2730582156437f472d8b56174a2acc17b1a0109ce0cf83bd02b20772138c2730ab209cc63c81a905a201d405f8271030e064c24b8d1684e306a416882c103d6014c138455998f2156416882c103d601c40298eb304e20a2405d81ad04de1ccc3958ec90bba3ad4790872d1976121c6f98cbc8e5b03bc0928d970d9313ac6ca4559830e063c64a427384e60ef47074273833e0b4465582c103d6014c0c78c7904e301c403a8ee9017e0a2423d8ee6841b350416081eb00e2014c054820d01c2036c07280e9185231446188c1f1dc6315c1aa817b04e21b241398eb70392001476486d11e42127c041420d99aa35040f580a90ffa1cb4106875f18a20a4c2ac475f85821bfe64e82571a49083616081eb02f630c4686803d06aa09cc3958eb50e2e1bfc64a80f302aa095c0898cf1063e00d4148820c8e5b0b040f58c6118a20d54139872b0e5a3ad43af86ff187e30940ce815303b931866bf8c5d858207ac1aa82730e561cb4770875f18ba30fc7074c5d9eda30ea3fec0a91a820b040f5807100a63b3c3fe8ee318c2314460f835500ea09cc3958ec91d6a3c8437f847b184a02fc0d58c5b090e3a5c62e4c6198f23b8c16081eb00e2014c774828904de3b247908d7f00ea11ec05f81eb05823ba4144826f0e563b8401d808f1e0a318423682c104ba34946cc8d890b9200e43f14c6198c206ac6cb847f1b2531867b58c3a8ffb3b3c6a082c103d601c402987fd18a2307c1aa819100ea09cc3958ec91d6a3c8437f847b1eca30923fecd41058207ac038805301523c2c6418355032209cc3958ec91d6a3c8437f847b18c206740ab8e0f017e1ff41e1836c9e170b040f58ee9051209bc3958eb505ea383c6bf86ff19553b3e6a080a9188e10b416982c103d6014c7ac8ecf190d3b8e0c881871a193b3e0388c8319120d540c884811d553b2e061802f00b130fe1d78c3f06621b647b64ec389021dda75fc5450d393ade1aa82c30df23b9475b800f04e53ade1aa819102c53ac61d5831306dd3a8e1cc80be9d430b440d68f5e8fc707a413787e3041d3a6608a811d01ee0cba74bc6331ccb16c430f4d6989861d3a054c0a91ad138ee07981409c5b06a47a94e138da61c3a054c0a91ab13826017817b00ad381624d86fa9c0710ac1334deb8b56187a64fcf2f1e761282147c14b1b2902a60548d4101a20a3c64f4c9d852232726ecc30306ad366e23180829aef0c843a08767076535c62c081c89abf049470a80149aab02bc05683a89aa70aac34e446f81ba11bc0474d518eee3d026a7c025045d34de186831b022530e60d687ee8fb70f5c211409185120242054c0a90fb635040668c38874707ac7568ee5046609cc1988353074502a60548d008d93058c785827281531f6c0668d4103d601c4054819f01b234dc0a18eed05121b226a6c1f5045d34ee76e805a9a6f03340f582b91dda0a241378d218e563b747974cfd819a1fca667c6b70e7d) (ReplayFast.packedGroup 6 0x1b0e36186a09e4714b40b9473b8312034439d4f119e223c8c7d350698a7e11d2833c67906a1419614a8084a0c7156c3d886f28d771aec252506183ce08ca82fc6610d051f560df858883d707ac3ea505d8fe23bea82dc2950d61416633190579da239427edcfdb1c4141563a08e50a0a71d041934e9d805e3a72828c65d0d41413e2258618a09b0e1c73a4fa3831e3e8a825c7431c4141260198059208f0fbc3b886c69fe319cc7f84d77860235da667cccf06413cce79982e8a08b0dfc1a850438c1e1a32611cc4b028e308a820c1451a0d40fe1c58e5f207b0ecc81dc76d0ff540e63a083229e4f08ac793832ea06f19e41d14e5b831e064472d50358c96193c1005033862640c61ba836aa05f079c16482349a77128469d8780a05b1dcc3bd434385b60d0a815c46b20530f642295027857e031c3704f3f83320b2c79f5025831e03bc094502380a2065c372502181b2023280fc4cd07cf0f9c328501d81560f64025802aa037054c09d50198a5a37c280bc53f0886168280ac40f00921762809c1c3202332ac342500f8c221942806cde50b31402e073859c9c97392c3ab4f5786e23d5a725c7a50a3d05fe725817ea0130dc434e50078986401633c86509c331ab470c4cdf99be10e2801c67909f53f4631a86371fa140060cf8f7e9fff197433f4ffd889611da300c5a90c013fee015810703b93fe62a6851c9fef0fdc204802a9feb0e2c1da4e6580f601e47324ff38cde3fc635586889fdf01d403c822b0565180630085d29c13061c7044fed8fba376a7f5c1d907a13fa625885a29fcf01ac0ad4fdf80f601d47ef47d18fa21e3426b4fe58c4e1a8a7f1c7df0e8238827f0c50d1fb93f7e25884749fbb0c8c7edc7470fd21a0a7ecc38d074d3f5e3ef87411de53f5625f84d89f9701ec03b853d1f953f4e25e850109b13f4626c8fcf86461e3e3a3878e9f9b01d403c82b09f97131429b4fc980ea01e41594fc586f63f127e3c69b0d261b641e54fc5843a0aca360c6630d81390672087f68d830ce434186c10fd13aae32c8eaa9f871e343f38dd49f83007c00b86590cae046a7dfc54d0a3d3ef605b80b500f601e474b861c9e3700bc02c8f1b0f913eee331830906461fac19c4fb98cc60c241c08e5a9f6f1afc26c4e4f8ce2393a7dac7c10fed3ece34d83d09f63130c7d7c42709c93eb63a0829b064d3eae0fe81ff0ca13ea62a487b38f421ecc2c24fa780e20ae43724fa581d212e27d1c0ef0e753e860a481269f3f06941b281709f3b19943514f9b81ca067c05f4f9981ca3e5e0d080be9f2b0b3414e8f9383e20a1a7c8c0271eea374c08a4f8f97ba3e363118a128fe31fc43ee4f8b899a13d41f186509f1310540154ef99efe02fc03b836e991b32ac6ea4c899df2147a19ec5150f3a1b3a19ac3350c6e0cf2643cc89191a12146434f87805e116c0414c8988fa3222398c7630e613e16354869c82c7063c07781629f073cec2514f819e3602027bfc07905ae02fa7bec36307493dee16883aa8e77014439d4f79809a00aa7bbc1e905223c427bac5b31ee719dc32842f985f20de404482b09edb0ae40f4828b04dd3dae0d180fb02813d863398e4e9eb338f43b44f57872a0c4c1b44e85871a3a127a9c49b1be53d3e25e84fd09b13d0e25e8f429e9316147a2c7b70ff13d0e27e8ef509b21e2c3fb4f41843a0cba79ec54109c93ce632e8efe9e6f132c299411d81ea05c208bc11d0032045a79ac4010ba53cb6262874e9e570b5c1d54f29898a1392793c64d0bb13c862a685849e3b112c11c4f19861a0dba292c5570a493c2e25e878909ad3b9e1c3835a9dc719e41a54ecf8aa6140c2c24ec78d5a166275bc30107160ce2755c3770d393a9e20585d89d4316e40154e898eaa398e71e8e209c2719e4099834a9b6b09f470f4daf89fe3a226bfc5ab0c31356629f844b0a6134b633c813309f5349620285d29a4315342904d0180d610e267bc4bf1cc61e8a675c2d707511ed63d987b50f121f8426c86350d05339e0e1858899ab33541914ce38b5e16b40154cd58c6e1a0a666c4c50a61331e1ba869c99573c041da4c9d9dae1c0a641c27d0c3531be2d585d498cb09f41b44c6186060d7262ec2f50791316e037806d037e05fa62bcf170f4631563f0868298a312fc2914c4780ea036405f4c438a7e14da61fc047011d30f60738cf697eb2fd461e82cb188530a60d080e71e9130962d8861897eb0afc15e8c548d9300ec04745a18ad2132c298459b834603ec0b8452b8a561c8a1e1c5a10d26166a153c0811c260722147c101061a05c2139c7290d1e078a091c1950666048a11cc4cb0a761584298420d81ea066c0b84103819200dc2318084815305c40ba81030a6102661458c6e8123356404880a9041a026406580cf018634046c9814318f20f0c776804305520a9c0f08e990cae163a04cc099085a311a04cc0991a42083204cc20d0122050c054823917ea30a404c827318ca03246734239815202446a081430d92311a106c239041a0a3c04847ed8062016a36fc5b90dbd1d6e0798c24851f0a3c68045e9804e03dc07c842308df17a42f686508473335405480e51a8202440a1846f0fda02a40488d4108de1d6c0c2819d034235fc16081eb00a601c41aa8f6d1b2e08e4655475b81ca1d6a237c2c103d60ef4237475b82860772237c75b1afd))) (q (q (ReplayFast.packedGroup 6 0x3d825d9c6651765473617e825ea39702bc05683aa89df199c27751c9959a19fa755c6ad1d55471e0908caea38b151c84f51c3a3560cba8e0c38b076546fe065805aa37b284c1048a78a37712c46804ab58cce19a455a51b9a0761a8a8dbc7790efd322633385570982322435051b5816215da8d9c4b5095a02fa5d3c9350a0e2e9a822c5030a1e24825bfc50316fd279e31089e6948f188452349ef8c4227ba7c0c6750ca216ce2d98f8089df1e446ee84c10aae13bc352811f208946c63338121213e46be3ca84eea35b35a451b50cf8cba433a62acef518aa1fda4f8c5030a1227c262bc50318ad46ae10a8223005546a633c8e7aa34f39147304f1185723c428d2c0d5057e1ac28d1c50d09fe247a8d0c6e30f5a156a667c301199d467e33384c10aae3224352519d8aae2d6a7a4cf490d491ece28287b31b99466e2a685531741466684f8e55220524762a685531239465e7ac8322a20312ac88051958a9216128c9c3a30845464627d84970ae5463e05885749bc337843414c578cc2315a8c6cfa501d202f417e518b8c121a1a2ebc60d044a175a266c4cd0ca13cae1b78f2b06d5160e24e85470b05462628690e8a30f0c0419c506783860eda71ace350d053dce09990668b5319542d48f729f7f12fc7df5185844e176a8c1c2311b930c0433183368887123422184709b87124c2ba4d1b9b86346c2bf8dc8a30345ec1b44acd8cba198c32f8acca2ff16bc10b85d89b730dac1b6807922f5344e03b807906d915be058856e9a1f343c6dc85811a25343e2be857b1a1d45f66888db70afe36ea8bdc319063600aa8bcc3690c2619428bbc60d0ba545d617f91738cba3f728b8c655063216bc3284e6b9cd6147a81ed03d0d453fce2ab90508c0b18147f9516f8c0a1cd28b6c29722053ca629e8f28a2d7154c7405115a22a0c9a8b4c1bf0b09459e0dc817ca14b42940be4b9f8a9a2e7a8b2c1b7226516d633b85b50ca1458e2ab854d1755453e189914f01ea0dba8b0c313200d457e2ab8ba6a2bb19341b4515b9dfa1a0a8acc5af042e17525bac65d0cbe2dd28abc6750ca14556189839f06d11af635e86809aef0e2c6bb5139848a44e28a9c1bf226545462848abea29f0c4c1b7912502e53ac60b98eb106d93f3e7e784dea29b154c350514b8ce60d22737c37f1cdd452625e855309d9451e33b834ca28b14bc32851438412447e88f8dd4a2833f3c7e9512b8cbe44aa1f3c3e507cd44fe27f8509174d44f689a8bd0a2770dc4189839506d544e633b9090a26f011404751358a1243a67e890e8a2670e2c87251319ce219fa897c2690d920ad2896c4d302de14ca895c5f90d0144a673584dca24f0fac7184eb182e63ac2892c31307420da2891ce1f22430da40d28172a23f0c0477b511d9c420c8c1808a88a23706fc0db8934a1970de48655119a1be1a0a88bc705030544567388684a17342e44c3511381760eaa888c6350d49443e03d84e507b23d9a5cfc553173d315632e8c54a21b03d4089510b841a1672884c3811919441e1c58c8ca20b06941d4510386020c92880c4b3017d3e163298f84a1ff13340154f1f9e3e1a0a87ec66907161a8a854d0a91bb143ee7298dd8a1f3388487bce711df5430e86187f6a1eb3944879ce550d4543c62008600a1df0fa42e950ed869643ae0d180fb02e543a634190a78fbe1d043c490a6a1cf18e426c50e58e86394286eccf721b9438e1d0834aa1c3099c14e8264a1bf414c3ef50dd897e3fe286dc02b063643662678650a1af153482e50d581aa35426d7c4bd1b5d434e28484de9c7738ec0ad4e339c661a12868cc611ca63bca867c7f10d0543361c38af8a1970bd415a50c989621662301c6030ba936be3308dae9ce70c047398dd4a18f1034862c22d0bb1430e3f08efaa183066c05f50bf9c7a394285ec2210bb542ee11085d4a17306e447d50b7837e05f285ac60d0bb542ce07a811aa16306fc5a5490f8a06243a857c19b03c542b617b82b4a1570e3477790a99e1a1a8a5fecbfd0af616045ff50a79cd61362852c7e10e0d307632e866314452ff65fe857f183934ee0678d3aa027143c8094e858cd23a12153c0c5054d017e067805e8dff032c37f50a3899634b2813c06d204d1bb606586ec8bd312642f45065806a41927fec53f1ff9401e32b90069b3703246cd4f9b85a23e6a292c4c10a4909b6161826c8f9b034c3e642ed81a20bb221fc47d087d41de0d39076a143069c7914fdf8a863f7a80dc19d20350d0e0d48342a13f0e2c72f4c3d834230f23e4c0c30f914236186908c9fdf0dec7f7509d8d52393a295c1a70a551c9e16a8726a1370114117509980de01c463050978936425616c80bea1271afc6ed509186260d22847c60f0e5142361b98368a117193c1a65089861a0dcc1b55087893642160d68572a107012408d4be58cd619843338be4a10324fc48483eb122d3d1e33c8f468fb300bc3ec4de389e6378a364c0d70d9141fe01e80f302aa045283ec4c50a6541ee0d3811c9f0316d4015443f87aa115c21f47d981863e0402c46ff831e051437f87d8a0f300e42e483eea0ef124c29685729e4f0dec79350758b6e112430c501f803a407c1858112a0e707bc124507184fa0ab26fac2bd01aa37d2837c04701192e4628085050a0e2e42836c1df1c320772835c6d50e2e083a7d3c4bf09ad) (ReplayFast.packedGroup 6 0x24748fb893ca61719dc1a853098b62186a7a5c19b1e9545e61b3852b22f14c1e8f5802aa60b195c1a4834d0352483c803813aa607310c83d8530a603010c04a52ff81be077a97ec5450816139286cd0d90055465e24d91968d1319cc3445237834e48da97dc4cb07c94be629f8530860b0c1419141cb8afe072a371c04f019a0ae437152f7898a4b1a936c65724d94bd62a690509c6f19842a48e36a35f199c8d786a4a5e712f43338ef50aa613f48d752f18a7605ca816c3d5088240b41f752ef898634b2976c54125d7012c2724357871a0c241ab5145a28a0dba974c0f501f214ca8fdc64723f5411e01983d508be411c973c0c300b51d466e883810ea14b961228260a5c740ec7fa500ba0161662866cb31219a2ee2835c035052a41ac8324c4186ee0f4239cc7130e71308e611814b028a32ba610cc21029605146534c219842051c62052e1804a044a96fc02f01014b760778124a5b747ac08952d981de059296bcfab050d4b56249852d20514b4e0d2836501514b4628c8172a59f0c241ac52cd939638844ec52cb834e05c2964c1ab027d45f633990429ae3034c6b84d0f9a1e45f2914c0fb2451389e01e8e26a05f00f408c47c589220f7c21147258bbe40bc39287c50bf523d62a988a391ea070c0df88a291eb23d40dc8982936726cc5a18901037226324d9d2c9136606dc49e52c9838606fc456433b80a2014c19d45e38bf2178a963c44b18854b16079813ca5870dc4751908d1e9a0f22960c13302b54afe1a4834d04ce0e6c17d8cbc9e670334799805aa57b0b7483952bb88fa128a95cc50f22314ade026822ea56b1aa434352b38ce21a32958c64d0ba9090e12180be98ab140c62a52af820a00aa7dacfb50d492826327864909f527e695788bb0a1222d2460c9f91412142c46052af8a1e14344f952ad8a8a11e2955c1cf25530e741e352a786ee0a4a952c2f520e1180e2d58602a5470ddc1128292a5431144298529f85ae0eb294ec04d244949ae27f926b1cd1484633492109c8319a47208e5ea5370354251401587aa00e400a4ea9833e3aa236ec04f0db91cf606a82e909461e1439e529988ae41e216ac07905aa02fa64ac45f192907fe14381ff0c314a5e2be818d0dd90f0607d90a087770f041dd869ca52b03742448469011e007422952938c1a31ba948c60d251f16ac85d528d8b56186a93dd27b0ecd41f629e907ca51735141998d828f1f38843c78f4ea513151c2c24e6d9c4239b43a247e38cc23f6a2e1c5c30fc54a1e2d88c82a50b199c7208ef4a0ab41543fa52839caa3882940d09f24ff40ec90d5041870249da658ccb12082313293ec43b0c3149ee3a99276a4f3058478b527786060d6293ac50f1fb949ce31386c2a4e30574777526f8a8a13928adc50922b549b629e869c9f6f3edc33f526b9e161f7a632c37518c949a6641827d22b9499e2a190c8a0e30dd48385065818e4192920c53b2481406e079901a9f2300a47c84e5b830e396a932c03300b13e8e0378fa2807f00fc733526388c206027a0c37b1e8149862e991591fed497e1bd869c80cb019405f525d9cf238fe71f8e20995732ac3404e4d897e13647268e78a32f0b4c7cc4fffa32e486a3f8c7f11ffd496e2a68e5ea4b301d403d8476a4af01dc03d8536a4ab04d41a650d99bc24362929c12b069949460998d2d0c9e3b8a2d6c5ad07fa174a927c64d0c8a0d2a926c23d0401492e1a6834b04820ea25d9c65d176517be2f78650a49312fc26e52478a8e167246bc38711ad49160d683a8826304c40ad51638b5e086c2ea4ba3a2c62e8c5e0521da43a2d3a5f2c3132351133633c84cc976b2f945da50f3870e43cc77952438a1e2d4a920c5611e6d48fe2a386a4a47b15842ce523b8c6e1a9291cc28b1bb1364603b807906dd35f66be8d8d0d3e3642912c07b244948de0d6836a939b0e2c1c389cca46b0e1c1ac52339bc24012918c381144540162659004a45f3dc429a522d859a0b4c30d522b859a0a1a914c1a30275366e01b8d9aa44f068c07d8138a44b0f640155223824a002c3bb43e587ca114a910c34d069206a409d47438e860c828dac0ad2369487e313861a97672f945d94dc39b8614da75bc6691d6d487658c838115a5486e1c383b4a4330c2c8025217888e11c21a7c34f068d48566c18da30d3e369a909c0ef0e75484688187eb1d6d481633b8de10ca147ce8f99204a41f0d3407fc0ff0ca1436633c90d8a41b1754326832ea4170c3c188802a9bc30c546f052098356056a6f0c3170055359e32e8de099df359c6de835519dd1b0e32e86c2a40f18d426b520595c20e3454e52039b02160467f4ba38aa62e8a1adc3870d4a3c341ad52018cf2133c18b8650a3ff151c86151fd82660d1a3eccc4b0fb231f28fdc64f06912a161c3838b150947c687e91f10d4535b66c18d6d076234128fcc38706ad24ae1c088ee923b24744958557123d47de49989298a9224a28facad7071a2a428f9c38b23e30e1c54651ef967215345a051ed8e9a1fda8f5c0f701f2194255ac65d156947a618b8348a3cf06842ba51e5833e0ea28f1cef3070e43ea8f0cfd71df52ed632f8bb4a187430c8284ea3872e3a8a8efc1331fcd47762838916a3b72e644a28501176d476633a85f4a3af19748eac6611771474e32e866315a147462fc8a76a39f191c2724f618d52)) (q (ReplayFast.packedGroup 6 0x39a29f6d3910be94fae281905ea7d30e1c77a53e78dbe187a9f2c2fb07a13ede25e86611f6d4f8e0c481c88cd7169c335863aa7c313142259302a72f16ac9cc90b51ffa011415193969bdf18346f753df8d560ddc1e54ed38bf2197c7694f89a00604d47c453dd9cea39fe3fa87530f4239fa9edc17102ee069c2984441890a11029ecc01b004a04522acc0af0ab14f5e06c8092a40f481c34153d58d5a40229e9c0df20014f462448452a79f08f48d450ff81f243fa741c1d51d054f36120839b23f9448e1ba827d2676448a9e5c0d92793010c0474e7b83c23412030c675048a39ec8fe813317ca193c321864d09f6355424b81ad084202fc90282d100c24f1e024825e95272a145494a018c4a1884500502b8c3e0acc24a902aa78b2e8c5ec53c380d64f063038268a77f00a414382d920e94ef62dc9398a77709f41ba82b2a7730e5489d80fb069549860db931aa30b49848ac8ce31fee461272ad1031caa43f2871c12f0626438a9dbc69308f14ed602492a6a7670c2c709531f8d2a1a6c98f53b1861646a27cbc65d17952e461bd821d05252e0e0eb83c296fb009c00e8112926f2e445c1850d0a1e2df248ac93712292eae03d84931f2d1ece2a487b297072e445c18baa83cb12c40f24b839722142c5c153af96c618845e153ad8a922ee28d1cbbf23362f2a488c371079505e648893a90cf23b8c27d8313062e069c0bc491192220d2c33b87c492230c4c18b8176921f251448791a31221243e284890e9207240c482850912154eae70b8574a753191c327834aa2971aac7f8914b04a60f220f5c2c103d547ce61191f2a74f130c97e53a58a7e497e32c925ea747191469253a19caa397a19cc33909d6397a9cfc3e924d54e760d68574a73709f430f53998896187a9cbc08d01ba38e29cac69308e23b1423b5393833624aa9c8c64d0c8a0d229c7c47f03321dda495c0f502e5235e46b892b07160e344724d0d81a63432792c633092a187a2afc57f0abd1c6e0198f248a4f149c0b947198e321b3211bc23700621c6a775c0e91dd53a7e74f8124a71b0924211833109ce40922f7c333046517ae2f585eea7173cec39853898af611fc9af4eeb85a63baa9c3c0cb270b052c02c47cd8d9e1e143e64e9f9d3e3cba9c1c0cf0db94e062f8937f8932108a9bec1a902814dee0728f64a6f311f4220c3d508814cce16e9332a5330f5494c40ff81fa03fa38dc71b00b54dde2d892048ddf004400981250dde08d2911c7810efa3ad4911537581c202fa9b9c18b057a1dda9b8c07105861b827bcc3dd1ef14dbe0d5813aa43b00c4792400f801e08ca792c0cf00b51cc606a84a684df0b1413787310c5907ae03881ea8e670a2c3994e8989ee3daa56ece8924ed058e8128f2502c5228645088a50a1222aa4f7c32f00920452459c8b3117a189448349e58c4627ba459c6230c4222ca4ebc50d0a1e2e2a4e6c9cd13ae188c4edcac9168e0e0458849d78c4627564e78a99071a2b724e7c38b070e2a224e6c9cd139e275c1c689e4939b27344ea838113b524ae46b892b120141ce839826891af235c47151f39a0a30bc0a48c929c3f47cc90e4adb9baa2b2254bca97071a2b6a2f1c5a70bc527e61ba8e1e93db18844f648c193f223029b6cde11dc54dae09b9002a6d3051409340159c2a00529b3c0d101313b263758ec904d94d9602684109e37030c78d53638086046a9b0c04b02354aee22b92baa6bf033c2538f3b00b14d761618d50a6b705b48444e1f9c3e06941b448d983a2167246bc8d711b12a1e1c3838b150d48be2b9922f017d4d660808170913f229c310889e96672abc57b8381165d2bee57d8ab707022cca9abc1bf1cf14d562619156999f10942e9488b8cc6333a435d0c51115217e12282668c070894301485d90ba13fc284886a90bb2174281885ea69b01fc0c14891897a13fc26c488b9cca222c448934c9f8b01d403c8fc4a6a715142059258a6a3101404b48918bf22242971d2e3213d4d369a68894a45f02dc059807b00ee48ba9a6c0b7004617dc9a692b308454d3e03a80790d2a0aca9a6c66f0bee1a329a5c3711b21391e7238522a69333fc0a28ca89fff0c0c7ff53478ce61a329a2c07900ee0c4c70f5343816a02ac17e534180f601e430f533f82f6072262ec37918b94cf603c807706ea0db278cc07900ee0dcc78c52cb804e134462192cb0a610a861ba82a105a20dbc0d280be9b730dd46dc8279230136e6015816f1b714cee2d5802704fa0c6c6418deb1c3e12540b78452a18b01e403d8dea881f103c862533984fa0dd483893378566036c04751b9870e46e490d4307860e0c8a93dc38724f6486a99ac4950df54cce24c8f64a66317e44a1532fa3a229ca996c19f1dc5302606780cd181107b60f381ed064108de0f38236a657198c7689102a65309f47ab53278c7a19042b5813709f54c4e34b8691262602fa992c4f7092e15d260dcbcf17fb18845b34bfb97fa2fec2be8581183511b62368c3ea647092412f5265819e4992990c6970d224c7e0e8931d8ace167298dc66319554c662e39198a62f18f432081a1033a13ea989c56520192e3632a93110a1a4c4c49f4915971a143c48a49378a12143449b5313a62217e498953158a12143449c53138a1a250a988c6550cae4c3e5c985f9172d4c3634b869123ef12dc0eb85a2923b) (ReplayFast.packedGroup 6 0x286634d8695149623c4536490d86f6287c1bc837506f626dc207865b121a1a5450c8a83226a462c5464a1986f20dd41bd89b7081e196c486869514322abc89a918b15a528661bc8a9b06f20dd41bd89b7121a2864265838706060c8c39f8ed706b205749634a19954e2a3c50c896b160a2a02486c69b0d2a24345538a8f14322a0455085610b3a06c47ff490d8d361a5456088f18ac2432232dc9b706f60dd41bc869b0cb523a64cd8a4f15de2a9c180838106461cfc3a08ed70ece41041da815d037e49045b548e7a13e50cc3fa8a490ea649c492046a7836248f232dc65b169a2de456884cb1e3a4b1c5eb89bf162e29ec0ae81bf208232740be465b8996196c56f8b2315360e349638d5902ba151c7778f0d1cbd196e26586a70a8e3cdc298815d0b3613ec705865b0cea19c4474838b11ce1cfc47848e79bba3b5c35188e70c4e413c57548e9958e2a2c50f8acb28862b3a353c6a70fea1d043a988e911e3112c47846f19d7a1bc2478caa51ca2292a474c4cb0a6e08e40ae88e714622a2c4bd9153160d239e587913c8d4f427c5528a8b070e1a94353844b0cca189c6128aca9193022c089440f86ea103c265869b2606112c207406580ca097a207c3750d361a548858097080e0fd45bd8687081e26dc1bd83791192514c4db84cb0d36495c1bd837506f21a6457688e711d22bbc4bb8ad515ce454c73e8a8091d326dc473837911d22c7c4ca8b711ffe06fc5b248e99c421cfc6ee89b709961a6c92b83790d3216e413d92330c362c9431385c716f2197435190f3071a2a3a473c37b06ea0de45278957146e289c524865d037e46e42dc827b243d232628c92dd25d203d42a38aed15d2239c5278a371192289a473c90d0cba23a44738e2106061cfc6ee904d163a49d447848e791ce143c57348e9921a197447491191fb6171c4bb8e3315cd24364868b6b13662bbc2878e6c9193292478088c895d3241c58f8ae916e23c045b24faf853e09a25bdc69b09963eba592c30321f23b343318aa695db29344cc8aed164a2da45828b7a881f1a6c79483fd081e514c213916292170b1c1618d34881f1a6c1bd92dd25d216ac27a840e91d323c448688e92816242a207c37b0d32103c96d545585e20bdc91754538996495ca0e54518996495c2d59232a89f24e447e81bf115142c65ea90b113795136941904c936f4a444db540b870e433a89eceef143d43d65398b9321d22f72582c1bf1ffd276e89e8b9493ab27544ed49b78d2a0dec31089b7160a15845398b93179e44d47278bdc960b26dc310845509961a6c92b837b06ea3cdc298859b1c16282427d90030922502c32d8b050c4e2c345398bdf21ea2b1a582c3750b36382c0ae837b06f21a6c34a861b04ee51348068b04a89b05740cd859d160b2c144da8b4514e62f3c5ef81bf24f526de34a869b06ea442c26584e50c42512ca268547136d513634d837906ea0dec34a910b179e3cdc974811d041a4b748518425034a2754687510ba4821584885544b8c422f7a587c38724ed26de310837b06ea0de44db8bcf136a0dec1bc8b45161e29ca73ec5b924652c3e1ba81bf1ffe2c324dbc621168e2c444db8bd114ea06fc71087450e121edc73e8182960b28bc5788b05226a2c3a9bec0fd26f943d61c690f4a7b74f6c29b54498982155c2764ab78cc6197455b466d956a19b4569544797462f32a0ec107021a00aa99fc187267d4ee62a0941c9e03070c7805369862e4ee22f7c2c70bdd4d560c49368a29b199c8a652cb8cae4d52223c4472595178e32f85e28dc701c437152ed819a3cba94dc48125352e0e25b8b829c4f055471351778b5645da973c02f25cd3aa61688ea8976b19f45da4ccd8a7a33327c8c4c325d911b606e846c8047008c7c8501f8cf2407a907c317241d469624091a480bf052c02f52178a7e485a90cc65924312ed632e8bb4a88b150c7f444438a7e110a2dac3150b69510e2fc90f8a12b186430f8499212941ce83982669ccf0124733533f818a4cfaa20c2cf1f314b76089811700963ca2091c18f25b9003e75a8ee1001e048a96fc28d25bd40de03c81f101e60124015879f03520d8439090370275416e03b81a31bc9149e063905a877f069c07a852687730ee41df869ca117191c845543f8a8612c4200847084e709cc71d4e338a1e38cc7404f01a4363c049f7543d8e9a0cda7a2cf4522d150ee3a992ce9dfb3bf482f54398c0e10e2a1bc7db08714eae0d093aaa86b189c8615433837e4b8aa18c53d232150be305868ca85b40ec352542b81e604ea8c2c60d230950a61fa84e4a84f100485ec60d217950961108ea79d4e192c97e5423836e486aa10c543198d507e2a08598a38f141c8e3541d8986501479e5093a1262242a0dc2dd04cd50660db8ddb282f3c0490d541582c20e1c9ee5413979605844df5411979a05844e05349a692311274ec06d009e030c74e540f869e04e2a06c10b255d502e329867125f61942a04c44b2606134c08a804b00863ff2a03c61f0c320b643195203a406360aa02c4250b31500e1428200a803151c69653ff99ea326c0a28c36a7fb097c9fdc2db04914fe60b081b7070239e464e92ce9cb3396419b53f78626384a9fac1d527c94bde2658d5891d323a497b88e6a7e74e649f8c64b258d4ae632e92b8829f0144027814ea7df143c7344fd79fae)))) (q (q (q (ReplayFast.packedGroup 6 0x7c07980f502523244569805102be3e442cc85a319da159c2b285591ff6311c1d48f990182037c6338ce119a230ac15e8195005e05343098ce882530de4144837b04c6058c34385590d2a1a6c0948f91022603cc56985990aca159c623837507521bfc0128b7d003e3fec06f8f9900de03dc0af84c30af2129423786bb0c2735a481444a58182139c21d84a51d2e18cc30992ca894b10ec37f806f094a322c6318c73190a321c0288df4894b1acc0538bf5107a116c3e486db0f0a129241ecdb7057a35e235dcd7518b237046df804f23491ace37f86bb08fa1aca37fc191031e32d2359ccbf18be37140c784850d6511be34c846f0c651aee03786b318be309c22d80510d751ace037804f005e1b840a68eb5197e36dc6bc902507163a52343c15f0d361a5421ec4250b45058e1bd811682530dec34d8695025229320afc4c31e7904a634d86950252168c1bd89ba829b119423e87d68253058c13183750d2a1a6434d837b0dfe159c83680d90d0e2c0c2a381b111de20940af80c10b22139c08b84c31e7a3e4408980ed087a060c35987450e8e1bdc3f48151029a00bc0948dd512ce2c62094c4e702523854365805a8d670dd41938203084e31bc6b48b110c422bba21ec82502be20f441f87070e0638f437a8e4506460c14728832702a2053431c812900621474375843b0d66383421e8aee904b05f438387031c7a39147354687822e06c42618f3d060649742138687179a3e5c7ee46ff82c6098c273837b06ea0de434d86990dfe151c2b3856502ea290c534882511aa28d441181b71c9a058452c8cc51f2215642c8906d022638a47cc83a919da030407693f91cf232446688ce10e060af41c28e451db611f429046ff82c6098c1bd837506f21a6c34a8a490b3a119c0d8819d033e28247058a4314d228d4726816114b233848038a4082c70dec1ba837902c625944a989550dfe42744b146ff8d361a545574467a0163d420b1c26306ea1a544d58ad50a8e058c1bf8467219e393c4be44678d2a2b541ba82631356151c233940b0d2a393c4de44678d361a5456a856706f20dd413181631aaa07742d183a905be33ac4c284c31e7a119c30e416386ea098c56a856702ea151c34a869b06f20dec4d588a90af22b942d1811709863cf47c884330226007c07980f702c6388439f87470e82377476b87e90ece39a437f898b12cf109c95a46ff870e427c587921b18a61bfc65a416389ce25d44b38d11198a058c64b496792ce314c0a28cb492cf0ec41c58c2112ce3d7c33c82cf06a12b961ba82630d2a0de41bd89ab022e130c79e81b10d2a109c343897b06063ffc8b9898a95ab1a5434d837b149b16644ddcad3022d26164c28a4d1301058e1c58162935726ac4bf8303149a26942618f3d084e1a1c4e08fdd0cbe10744dd4ad38986109479e4aaf921a502c540c1b1248d293e1da87670ed21d043f08cd4949b39dc7ea489d930a26044c58f391139292634d86990d2a402c2ce819b20d929069188a34946f28947778a16936f121c15f818d03761ac24c7ce3d131d266e7458f72933348ec91a498f9c422902300c381259d17561c3838112e516a60df921a8ad31934925440f836e3ffa131c5d522fa29242b0854706ea103c4db837b06f2098c2b485a915da10745ba898f0c022c6c2848b1c8c0317dc34087dd1bba18048268a80931f2b942848ae68c03289c8268a4e8b532bb42fb8a4d0c0216a458d8ae5131e06fc5574601963a266457345a98bee44d4526456984c629242b585610a8e0dd42ea840f136e132c34d925706f60de434c856922c616a43008415026619e4a28924b00924ac2300c60112062bb44bbc50d248518064bb8aed16ea1a0c3ef87e70e821edc4cd8ad51c4228da2d4c6010b520c5c7fb499b933245a4573499995a6502c540456984c629242b48561081e0de44cc8c3d0972038c27b837b02b6045a4ccca4909ee1054524856b06ea175433c84cb0d36495c1bc8999043e378492549998d3629242b0856b0ad25154131899908721b240348ae893331a6c52485610ad615a4a2a841504c6103c208804700823ebc1574263949215ac2b4856106ea175434d869915ee112c14f8999133611c48348429054a0aac044861d04c60b74917499b8baa132c34d9257149215a42b5844b053e26642129101085a266a4ccc44b13312c965ea850b1731266e7fe82410556098a4ccc69b084e10ac238429f853e37cc30e497792ee255c4cd8999160b0c0c8b94af7899616c4963935920092ba61578277245d2b4e513940b149d2abe4868a8196d644d45ac4a4d946e289c5278a4d070e1fc2524c5d509960dd434d8f370b36400a486d4171cd123c67a2909e91d338fc0be48e78b561a9e30590ba8cb72bdc89a8b188bab26dc1bd837506f21a6c34a890d0baa2b7c32d88e9144e25dc8a991330d4e2b9a32dc6950d3623c45838b1712f6454c51845d5921a196c1ba83790d3626dc1bd88e7169a29241c68a370baa151c9d08e2091cf0dd434d890d11ce196c1c085d50a8e2abc2b08a8117ad2abe941909e95031a6c1ba865b121a0e0447385d50a8e2a04546d055213d2a064df8a19837e43922eacf3702ba166c76c8e0b0406176421385d491cf24341c0869b136e0dec50c8a49149e255c47381bf0a8e3fd479b876702ba50ea524d4270cb5) (ReplayFast.packedGroup 6 0x13ec2a387c1104a51344a2883b9ffe06dc4de4825870e2094469883991361aec465482592c2204e1c381b70fb2299c93f8e748fb30e1c0b08e790e06377476b89988f8329ec0af869b0d2a38843a287090f8222b44998e79036210f23e0ce21137e1d1438481b70e7339e45e5472b8d2a393a0aac375107205522b4c027003a046a192caeb0c422c320aac69b0d2a05542b381370b3a058e504932c82ab055433c837b06ea0de40b18f9116fa044c6f080f32495058e0b1815586f60dd41bc931f026615a419282db062e282437f856502a91bfe960803d023515a634d869503ae168c07192c085b7384c8d482db07510c9609986791f22057c2b482a5a00e0f5c6f041578c422c8a094c12902be055c34a869b06f20dd413184250b4606c456f8e210e8a0a944c4429f9f2e3b320abc37b06f228fa094c37b022e098c094869b0d2a1674933832502ae107414f46b38c62309214fc6950d3616642ce84af2016098c1928df11f7a3d9413b829f0c3a4ccc70144838856333a192c6950d3616642578e0b083a0aae6f8940682530054131837b06ea0de434a82890a8e04a415588f7164e1434161ce4f16710aae34a82ab15ae28e44c081610606209419181b10e7e1d14a228e450e122c6c931852085571a54155898d1c9e2272155c695055623942868e4f13c50aae25f82c282530de45a6837904c62cdc37f86951c9e151c1bc83250c7212fc596898102c24f741bf86b30a4210ec1bc88450d2a0aac7278b2d0dfe159c094854709060d743ac87fb20a2189c30e82771bc9120e21d856504d618742418e968d670dec1bc8a390d2a393c59686ff0252098c2a387a70f4a1d643fc8c6120a209ac313861d084a4a540f28df0864b1bfc1bd83790a8e2624161ca3f02c20c92155c26306ea151c1bd83790556427416145c382c212fc19242c386ea0dec1bc82890dfe26242e18a9505862a422e1c38d0b862cb435d8b268b8719a41c682c31476415435243258a3e398c3d142c3897e058428f87a30f4e38f438587591dde28dc6309277153a0c0c0c082c30cba0c943e080350b850aae54f898d15c6290c59d8b2f097e058428f90bf0f4504a62a3826306f60dd41bc869b0d2a168c0d886b30d2a0de4094869b0b4606c41318289055642744f1898b16722a740b0817d193a3bba155c3790362098c37f898906f20dec2a38f6305551bfe1ba837915bd0aae1558a3b0d7705849ee46b3931a2b8c5218b3b0d0f058441245d58116100c0f244838c3e187432682dd1ee50aae7108745054b1c2473c8b368253159c34d86950b4615940eb8154812302d40998f9102be0f5c1524015855604a498f86950d3600542cc85a30aca075c048837906ea098c0ba848302a912969d482db2115120e09981d71f22057c1eb82a9075202fc03c886b084e33ba155c129012204cc34a8e4f0cf21a6c00a85a303ae16642b2931f06f60dd41bc81551f22057c1eb82a9075202fc1a58813107645d442042a9816a0a966f084a482ab0de41ba837b02aa3aa41d48ceb05b646a418b936321060aba0aac13306f61a6492791fd24020b5408d93632106005ca2082ae812304a400a837504c60dec1bc8289213a1a5498f83a50d36168c0d885990a8e05d4048815514fe289473989e282ab2a2c9718a351ce62c62048c1b1012205541c08c8d19c24a04a0841558122055455e897302c233620aad40b070e25c455d816119c102460488a9f153a2c1450b409199b2360c0a6838d02c22cea01dc14d1eb900561ba826302524c7c0ba8cd90d2a04a434d80150b3a00ec09986d8807700ec09486950d36005446c900b02aa050c2bc826309ce0dec016809105e2122c05f8187802e007c08d40919af635d41528ca6807704a434a869b002a23642ce900b02ba15e4131837506f200ec1548187091600b480083a905b60242154c1330749061e65784e70286063c09186f30f62061c6d142a58326120a01dc1290d361a5400a859d028615e413184e706f20a2401d9295054a0aac15481910baa1a1c35d86b31aca120c65046bb9a663264241c51b0906418c09146b38286139c0f4826d0e563ad40918cae8d0f358c6988cb903d23b2409145d589ce055c6ca82bd0322312c02780cd1b4611be037851b09064682154cdbb1b6635840c9851b0906156c3d587ad1d6a1b8c0918c531c1e32d201dc03b1b05061e28d84830ab500ee09486950d3600542ce814309ce31f406392510076061c36c8cae830f0af47d184831b4504b6109821f005500ee00a82631b2a00b634a92671be100560168c7d025205542c88d050aca159c2bc826306f60dd41bc828900ea4a5415282ab055211b406e846f007602fc9b182b7030e050c273802701da04b407b84a5074a35b42ea8ca700a200522eac0d105ce1ce40e6446f82b604b49b1401580de355c6918d751ae6329c0f48015024505362ea814d131900b62c88155025215e40a184e7005a11ba252c6791d5e4db2016c37b02860a240968d0502f6061c153802d02350556094814306ea1a5414493b902be41ec2c8846d094a055466c8d0518fa05ec3ec44a58d2a4ee483d8cd902be11b42528c7c8c2702d41d444a58d2a4ee42c881430af2139c237ccaf02463ad4388933f1a0905361c689688253098c1bd837506f21a6c34a828902c63e440898b7d004a)) (q (ReplayFast.packedGroup 6 0x71401680090a122bca004c37521d225e40df8008832307141ba802d06f244d456b40c7a8525072004c009076e3c7c3b38637207100261ba80c70012446432e8b16801306fc52782bd0b8e0b14341863706461d1438487b702fa060c62d91690b12064423f84650a4e002483542c58fbe1f9c38287410f6e060c182858908ca41aa063c1bf149e0af41ba82890d0a44543ef87e70e0a1edc0be818322d216240c88035018e11fc23288350fad071634d83751ad24d44586837502ab1884575402d802a098c1bd837506f21a6c0e2802d145a28945158155145235a49a88a270c4228ba0aac1bf0a121ed40aa402d86f6005453682c5038a098c1bd83790cfa00b451d81bf06ba0e142a387c114d10e1626192ef14360e047dc931b076a047c2fb876909f61f8433a93a314c644ac530435d838a098c1bd8379005a28ec0df80150d0e2434534402d858a071400a826306f60de40b0802d037e0d741c28a390a123f543c38e60870b0de41bd8015038a0b14131802d06ba06fc40b869b0d32130c272838506fe153c50b838d1485153e08684c30cf20a941eb864d133650721c2c37906f6071435d8a4286bb06fc1c2402d82c239e438387030e161c243c58e450f761dac2e1802d14720d741c2c54d14850d76290858708b246b2016c1610b520ed41db8381070a0e0c016854706b900b601692ef14450d76290858700e6116423e80d5103a3542162c1c5002a098c1bd837906ea0b1446288cb119a231c0b090b70e121dac2d488d4858b0b140e2801504c60dec1bc835d147a297c0db8e790e121dac90d8a6e86bb0714131837b06f2053c51d8f0114d1053e0dc850f02c239e438387030e161f8437a8e451dae1eec341814f02a23a042c486350c6e033c2a7854b0a460d641ae807308b24d722e1c5091fa9159604b81fb821a0fd4152941d1bc207ec8d441c5802a0dec34d895d038a14244ac8d6926a215920e2c37b002a25741ba895306f2255427382890de225441c083091baa323436087df0fd2070c0e287530eda374496783b30572170a378c6f106f60dd44a9837912aa24344b246f186f600544ae837912aa06c40e191df11351a1e52f850914a100b652c8387005a1aea2b3cde1005616e4803456592be18844ab435586ba15941aa85208acb10ec1358dea86ab153459742c586ea0dec51841559e4228d2094c54d0d7500b6529854d14a1008624a8452802b0554094802d07020c2434a869b06ea0054010909d04c6139c1bd83550aca0c8c39f87411bba1d2476b87671ba24b3c84c94110cd23ffc8f8909f1d6e3c3c24382c5028e484a2b2ca7d14ce258c0b08eef0eae1d6438487fb0d0e2a0484f435582aa04a401683810612098c34a869b002a4274273837b0512198c0b1835514f615943a992cf0ace06c490d91b90f823ee43b48547023e1d342cc8e0b066e107424185df23a229c22b3c86b07020c24273859d0b46151c2b38de50f8240fc72082b701a2051c2e1c6f10245159634d86950ece1fd41da8a8120990d56331838126361a040d887df0fba16743a98ddd0a8e4b3c826896502c229a20b1c66307020c247dd83230e7e1d043a48ed70ece372496783b507660aec72d80ef028e03443788124805b05541ba86950d3604a41bd802d02be50142a38354805b04a40aa86950d360dd41bd909d06f200842e1826302c6045c98f85650a8e402c2ce81b10db24c6c705886b005a42522b2c1290aca05522e1cb19146644cc72881b10e7e16746ee91c48acb0dec1ba8355962e2a3451841638cc60e2c5208b3316060c0425f8e511d9a1cfc3a285f70d6e1e342d285bd09ba43bc4ea415582520dec010837506f2098c84e815506ea2a2a0aac6950d36058c1c383550a8e1594a268971157605840aa8b0e8acb286c4a886bb14410d5634a869b0b3a06c41c38fff1436254451081611cf219743818ddd1c8a3b5c35183591dce189c31c826b0a460b6e21d861c82c72af44b98a23105e05841818e210e7e1d147228ed70e120d64630817d030209ac0d881b70b3a235c2a3851f0a4212fc21d846116662a9c7c8815f020e187c1fc8ea082ab1d5c3ac87a50ff6444428f40918ace4daa010c155002a15e413184e706ea0de434d869502c6050c98f813302ea0b6c26a815f27720f5c2b285c31f6210942d18d69085202440eb851127920ea405f83470f2e1e6c010807910d61ba4365835518d23b2c6164355a71a32dc1aa8ca28b87058c16d815f07ae041c7c884c306ea4c7c1bc86990b6a00ac05a83a9048a47f216dc37906ea058c98f837b05b60dec13181550dfe06c42e189be8dff0de41ba8163263e0dec39c82db8dfe0c5c16d473982aa04a439c86951c9e151c131837b03621f061c38fff076a1d9c3b287051bba39d4343473986ea058c98f813306f2282416d468794ce39e44b145c394f60c0c19187450e121ce20b1c15502520054131837b06f21a6c34a872b0f821f640b185470b8622b44d2850d1381170e34389331236170c46a4687836e1a1c2868bcd24ba29f2343ca590d0e2e223ecc15502520dec1bc8263002a1cac3e0869b0d2a1f642a381638b3a119c09b81628fb30e1c41287d91072143440989588fb3299c4b188d3036e1f62412d44d104a2464455893102c212fc7258b0e904b513441d47c18cf2130c7c8811301e6) (ReplayFast.packedGroup 6 0x49d449f8a6f0aca4bbc349853d092e15cc1ce8c5c94df2c345d685031fb529a65318bcf0cfa1abc5868b4517be26d41c3812918aa2f0c5d6800924d9299e972920f0259298e5318bcf17be2e4c50585091cd218943ef87e716da1e243db84d90b86434c25d8bc307d2153a531cbcf1722294a52fc9b5058a35a49f089aa858b19f45868a7314160c0c31282c494b318945054a53972644d453949ab961a2eb44d58bc284330dec1858219065d293e1ba9268949b0c34715821504461964524c5b1148343fc8ab41db83b64f9251ec0f5022928e62249394946b11449cd4a3384064a92517cea3230128b631382031ca928a61c6925b0a9a058473f4a27833e3a340ef4a2383b20f1a26ec56109b928862868fda93e3155c26089f0941b0e346ee8ed7141a397a50bc121250928362a392cf02ba41f2504c38d02c227f62e38ed893e7150470c49f19f6a16fc8cc49ed8d5a3faa4f5d2410ac2166c26e41eb871a0c2432e85271baa44243ef87dd0fd23a140c687530e921db42438357066e3c3c06881ea93c7150c92f49c18c5e18c405f49bb8c5e124461249ab82c2315a0bfc17f0a450abe62382ae934b0b84838499d89863e024cdc2f11ea926660578dfa931f067409f498d931a263c22d845718ed263e6c4846318f1263663d8d9308be362a4c2c2d328352606130937504c925fe17d8f5a8d7f3d3c35f93ea92fb076c2d14979a4520d2a4bac30d1e8125ce0ae8db492e306dc82540a9815214d23e8c5bd0b8a1f424b5c16103f5259e135861a92cb19341898c390c35258e13e915d2735257e4ae8365258d257622593990c3a16c470249599ab2192c29f844b27324b4c29a49578f2e4a840154955820a470a4a9c07526c600ac6e9895187f249ba49bd3cb022630d408b493386ca05d2136c035052207a40408f0704d903fe07f813a926308ac906491b86ee246635681d90795243e2a18eaa921b140c71b48f781de23da47dc51908a523de28c816491df1ac43128d5091cb089494948d586024502469c5031df9233620091769197032c0668f1e91934a2c65748c7880a45da462c5071cd122b6142836e913f1314391489d8ca20d9c96b489b941618945b6484f8f3e186a422c6190c3e0b6496b48438ce250ba420c65522e2436a41fc4e11ccd20f618b8e12907727c44fe84ff13e520e622d87c8906b01dc860482f8d2a1672412cd1d0b02371a40bc0090569204e0b0919e901302cc78c83a8900f0dd41b447d98cc22ada3ebc47d08b612847848084899b133486c47c1926e243a3ddc6510f2f134c268802a8f17120425345998b4606842cc47878b561acca034739a736125464140eb83ae03aa207c945162a2d2c53c840f17cd1cae6eb8bd5176e13f45cc46ff979e2eb42a98bde8deb29ec89a8b9a8de316e413d861a8d83052474f468b9b9e186a343c37504fa0ac232dc4ff23b918d606a92ba8b5301e484b436389d6048a0a6c1a506c64d6201dc03b029a25fa2c3d15f17a1160e2db85b92839153e71c85831ab1152e32b8ebe8a4f37546ef90fc8a17142c68c857b1a35148601e93068a1715f468d44dd899613ea230c4c509a6045222ec48121a90d561d28d80858b27ac5258b7716da2dcc1048ed28587192432685f4854b11d4837847084c7098c5b786251419098e31189ec838b188c31089ea82af09ec2dc924c829f132408940398992232200ac23d04c900263958009137a005400482630e560b0c1aa837500722c245e081611c421cfc3a28ed70e12055a01cc2630e5600245e4872b00120dd401c8161162900e61aa814f09aa0b0c0df800904c61cac1ba817d0e0e1c0c71e878b1c8a07147df865b00723bca0e2ce211601053e16181bf0012098c3958375038a2e1c57a816106ea002439582c315ea053c1aa41c5838a0b0c00482630e560d540df82a505890c1672c83b48587098c1bc80090d2a0b0c004837916961a541bc83050d162caa182c6951c9e0c121c2c16124ba38842be91a70e7d0c16004801504c60dec1bc828913c6262c0b083051cc2263c3d1435d83720d721aac6951c9e0d521aec50b1c990d6651d895502c228921aac37b001229e2182d1ef169d0b167ff8bcc854b38fc9ab41fb9ca2394c3004039897e398462884dd0a9611742e580392059055e58790b717b1053e93d8b9c805b44c47104009805a002413184e706f61a6c14482c5029e38843a287b7054a055c1829351012e35a420384c306aa0d640fd8113113e009428781c325123e221acc8090c42201a1aac96b0c4225b2182ce210e8a1c249ab869b26a235a49d74157805a00240a78e210e8a1c241628263060a4d5c0ab4305805a0b1489a89a2854b38843a387e902c637520abd1351c421d043b3899d0b522e220a7c2c5005a0de41829135165600b40048e210e8e1fa439f8ed704c60de4181869b0d32025c2038d6902ae0d541528987166a213c0a7816111f60d641bf854e854b18848958843164216c415241579c421d14384873f1c8a0c0c1bc86631fba055c4c38b35163e058473c81810afa1184290435595321884547430584c60de4162802d00121a6c9a891351c421cfc76b8e4506062c9c4c0816106a90b1600a8379167e00b40048e210e7e3b5c00a8263135e0b140b08bbe858b2c3c5eb4191a0ca3ae4760400986ea0054583819106ea))) (q (q (ReplayFast.packedGroup 6 0x29ea52cc6610f2b171c88c46bf85a61afc5d48b8f212624e235fc417048a0b4c12387d10cee21ac35f892503721e540da8a8115f2475c7ed8a5c8f2b091c73d46bf882e091416982470cee21ac2fb8a59036a2a0435f8a7b0f2a295a35fc6610d7e3f6c5794a5985a6296455e8a8d951e2a3255eca572126234252cc31f022d20fe189839521da44ea169c67710d617dc122841700d6232c42f826505a646ac096856505fa03a452c8657107e340252cca59175236bc5c74a5994b22e0489a8a5c94b3005412285f7058a008a3cac4bd0aa6140c33b87949443171471847d18bee09144df89af058a269a3cac4ed0c9a4e441a6837f023e4bca276c65d0cee17d431384ed0f2a41422b3c4bd0fa1136e5c08a5d124a288457c44618b92136a123c2471752141c49c42478a1e140c49241298c46253a011c6231429005633e886b0252005433c8023136a2f7c35d8abd0a82130c6b480971f2238941fa8de10ace2d142308113004a04d49b48f8909ba0d2c5868547048d159e4da8de1127e06dc2b380f5021229cc7ff8b0d1b6a296255ec93f17b6197c56a8abc848f091c5e14ad5972624fc77f8bc3022e4f642b084cb276a3e2255ec9b51726143433e8b4521ea06dc5c88f1f1a0a282c776829918f91aee2fb813300d64b040ec81d703a21aec120834717ca3c4c13346bb90d6106405f4461821229c2123c37f0d75008e20e801597be2eb400a893f0a0e008c4da886b048e2d142308bc31fda19843c8944888c324fc283866121262e4c55e8a7325ba3f6c07a8ad6848f141c3308ddb212606dca0c87dd0fd22e4c58687910eda0ed41bf824728922f0a123c67d10d63cb47948e2500960fd46dc8a58802b04a40118015152226d45ef8a23168a2f0c5d68557282a2c34035886b0bee36bc5c98abb0c8e191479e83f5283a08f41338265245a084c17e4015825219f40358bad10d617dc29d8015048e2e4c27f90f512ea1184a068a0b0c4a2db422884b1118b0fcc2384247804619f4035886b0bee3cb47948e2507ea507411e82650426296200ac12900460054323853b175a36bc5c981070f8a4f6a00acbad1b5e008c035886b0bee2e4c98884c51e52043408383f50056399c00a402397be2b545d6824710d624fc28389b500462f0c2608557118a1f7c3d0851f02ba058456bd13b1619008e33b802314e6294c8748b92804719dc32c830b276a008c1228a8095ab091c49f8b45136a06dc5d68ddb0fd21db41da837f17be506489c8b0c95a70424015424795a604a435681d912222c342fb8247175a26d44358bdf03b21ab4a228aaf16da2f0c2ab86bb0c4a0dfc505837907952b4e37f8128957b042479483f514e1288e43585f703b201ac0ad812f1446379468083c31976104c3ed4a2387360bcc5114abb80d621ac2fb90e31576090411e8de5153e340255dc26721220b841bf83b3207639d255bc2fb078d24461ca8910955f14ec2d1859d0ac63792123c39b048e0b4c1e342c38c4e0b0a2b2c677048a232c43585f7082e1594035864b0c7e2a56733826486a30c4c55783508dff1bfc54a4aafa45240c2553c55709820d241a6837f023e46ba54fc3f528392a76122867713570c2c1a489ab06992a5620b82450cee21ac2fb806b1196217c132812d05a60bf4548d1b517050b4e33b82d294a7195c96e85b123d526ae0d4942a8dff105c122867710d617dc03582650dfe232c8d5908285a70b4416993ec91970c5c92946ff8cae13140838e668d873bcc7ac8f0e858b19dc62a82c50c4e0dfc9f6462f8cae01246a6456580d618ba0dec245068e19dc1a491e90bee21ac20b841d1bc204ec03180b9015a217c132812d05f904a60948bce836b0e5489c4129936a04a4189886b15222f6c32f856506e62e44529913b01ea06d44d589ee836b197c5298bdf136a282c3128395110e222433e810f11964ecc37f81b5037a1cac3618e350c5618a46a84a53936a282c5a281bf119624fc2878f1f0d061f7c14c91169197043c5c986ff22b515964da812915222f6c1898565072a44ec0ae8bdf119624fc0dc90a527dd232e5ef88871112050c0358e130dfe2eb42818efd058a312c0da81bd0c5618a47494565825226d45488bdb0cbe21ac5a281bf0aca24fc0f0850f1a0915964da8a53110e22240a1806b0aca06fc78f868318961f9c3f488cb1e5e1edc3b686c50b1245a472b82bd271d15962818bad0cf2159409984c321c650c2548c24522720dfc1ca8b4517be395c62a8769175a1f845f293ef127d2a3e1b98659062621ac33b8245069a03cc1d191c2951b105c122867710d617dc1858349069a06a4789826101e646aa540c30b14e229be079834c94c7483c910462f90d617dc33b824510be17d417982fb0c5e298c534c39d017d1bfe5ef85470a9a1bfc8518bc294c721ac2fb8267068e0bec09780be94bf3a0c05f4461847a085413242c58aa6140c361412994c629a45e7812910d62f7c4da865d08c226ac162854514bd26ae5ef92a7276a043c10a8109127e374c36f93ef0a1e48643f386ff0f6e3a02230c5b108c229cc20e8a6e88c319dc4da865706164ed408792cb0ca211844d54129961a2d145ef89b514160e1c094862517863cb45b64a71a3564a9a534ca63179e29a45c88a7094ff1d3c7124a7d825a4b92538c86b161a2f7c539865d0606) (ReplayFast.packedGroup 6 0x6ba2fac5f5084a473a590cdd3018e044a58fcfd511222e922c3cb9f0b0d2b16331865f15892a26779910315112c766e782ac9637235c6c14a21a3e6288258cc439082e1042554c5f91241159e89f8566922b23742868aa8922724542fc8912961f2e54286894086b30d6451b491393ae244a584c40707ea482a540c1d3150128be1b88a2e92630dec49849c993920ab2582cb97226a2f4a581c0d905612c0631288be95ef504c58b4aa1861e13b24cec657133928163128aa0926b24d45024af58cba1a8a577cfa714c905ae3cb816b18852bb629d925e95d3198c1808fe095cf00545634ae5a26a2e4a564ce7315912b8e2d985f495af02c417e4ad5a3d6045223ac08908e90f6e6e984e4802b00542fb872d080a0f6a2edcf3d0bb6131c569c4c9153d2af63128a4a9577143488c43db802a17dc39685ab21760f6c4fb84010c4a2d521edc0150bee16ac85d872d07b62af400a85f70e5a16ac85d840115764e7c3964abd942a10043128b78957727fc3128b5c954f36bc5dc43db87b6005248bd315171e143c48b43db8cf2195443585f70b5631bc3968a7f2176456454f929d1ef20f6c1898844953f089c10b802a953b0e6c1a34a0fa202283a547c0af017a12e2546cfa51c9212e2540c5630b3d296604b853d14b213ea53fc6550b56480253ec50909fe2d6a533c86b0bee299a3dac7b51d01299e7fb8ce30ba516b620285ac94b306b48c84a53825e0e841a34a458642291431289c494470e740978346944324746d14a0f8f8a11ca4e4d137056116b62fb85ad10d627224fac54724e5110e22185749393174c2d7941c935702c405d81e2934739a43f4876d0fbe1d4c1c38fd724723c3a483ca0f0c4a2dc245ec8a7120e01fc45e497d953e3ca2477c50f0d061fa43b687e70f6e070c74085891e3e0ed423f80d503320af447749358c4a2d92489c9350a12244a4b9c53b0d3923f603e82b0915327244fa91351409161e2c38bbc8fa3406c1a341ff83fe18723cac4c50a7a1e4e9ed80f50a6d1bfea15834c8def02b48c746bb8cae374c902462f880e00f421c45bf9e161fd22b3cb7f171515961cf83a1017d147e1a4834d073e32f2278d2eb221d13b60888ad289b7151416984e507f25072169c4c728390b162ba81a70a6d082e65e815a837b0c0c1018ef682a313143174015802a05440de820b0bf219f416985f90d76250c8c482c4841706f400a81510bf219f410582d3972e35a4169420b8bf22f4c89a82c4837b10740a8c0150bf206f48eb820b1762054451182c50bf2250c28386ad1fb644645898209072a31745084151802a17e410582c5002a082c2fc8b491762136c4a18ddb0fd21db43f386f70a0e475c0a889b889b7005410585f916922ec433e81bd09b62e5c08791d109e22c4c2768bc717c6155c55d86470c4229fa278c5f91762475c33e84ed178e13042df87f50d7e2f8a276cf2d05a5136e10580150bf22ec427f87d088c312f427f905f0b7e1f7a161cde512fa02fa105c0150416296410582c3002a21ac2308677048a105c54088d10a0e475c2fb84db14a629942768a7a89b721ac33b8245082e2a042fb8a570ace0bfc1a4834d13760e6c65e8069257d118626d85070586082c23082450cee13c44d58a530a3e376c5328a310fba0c4c510451f947e506453d44f18586082c1228677157a196418584ef86920d340d485b101fd136e161820b002a23445c88623117d0b0e0de85650dfd082e00a81bd23ae0c7c10581b50586159426d86570a82188c70c89fe858700548eb82c30a0e1e521a8c0f502ed0b0e1a8820b036a118418f8677002a475c2fb88ed09de196c529892f098205842df8947048a322416184f089df0d4400a820b036a23b4181831f048a19dc8eb85f70ace245c529892f128e13b62608677154e155c32684ec86a31594105c461063e091433b81bd002a13bc59886ff124a06dc105850d1702294c5d0925d15f2188c4ff835106fe0ed43b385c720a513be00a81bd0dfe0c7c33b91d709de196c2838a5311fa24bc45488ed128e0c4c260855709e21e84311851f12e622fa278c557098209143c987f50d4a0dfc985811f09e122a6260801523ae16fc3fa89470d7f155c82644ef802a082e8eb879482a306dc88c8f1f076a05441058209057a3cca230c2450cee21ac27789a708c2258420b8a8088c31afc23085071151118618f86bf09de06d433b801523ae25ec23089a314a626a426085bf0fbe39a44df46bf8aca13be4d380150d7e22a46ed87dd09de2a744b044ef9152141c33082450cee0c7c23089a314a63f6c4d4897b062613bc4df4a2189de29ea2dfc74106063bcc2df87d288c312f4330905f0fbe1e2423091188fa3417c3ef878914411afe37f81bd802a17e40de8bd317621984281879505890b4e3108e22858b47445c88623142106f616982470fa219dc4358245082e0b145d48661037a06d45408b071fb629b20dec939167e376c0db87e90eda0ed41bf81bc858b005416982c5124a1afc52cca5d1722188c4ff46bf8b8e4ae45dc42c58fa21afc32b8417048a005416982470cee21ac2fb866114b206d45408a6703720b1453d85531e92188c1bf89cb23d20bd453e42c58cc23f6c1628b1694cf21ac33b82450bee188c45f85b105ea299a52cc7d1002a0b4c1238a59151a23440dc8efd0aa6)) (q (ReplayFast.packedGroup 6 0x29346c98115194203d41b7908911320b5c8478ddf0bee359403484191df1377e6ef8f8e964b2c944a24ddf922e03d48e487df0f12226c96391910c8a1064a03843b115e188c6edcb931faa2f0a6e3cb770c422f726e2c3eb1731364e6a88fbd042a1054276484f844a226a3decd51042a3ef41bb8729196a1a4c3de821d044a0cac650841d109e317c6bdcd51044a087444d4b19922e2512427ccb50d2636244278d651dd210b42148a20909f1a4c58c85731c16109c215889b1b261bec4274b199d22226c213842b08f1288623c889a916318cc16d47bd89da0fd404b47299aa20bec12c82571f7a08546e291ab09da03cc07c80f50f7a22c484483bd1d46124424b85390e5228820a2cc4f1a1205146594a218f822882458c7bd1b8a22c43028d7b084522c66a88f950f7a3ef46e291ab01ea03e410e8225042a088c27682fb04b2095c32c85e911622c643e28cbb0a712c6620d8c5f09722c625bacc5f113522c63e082da8f7b35447de8dc5235603d410e822501e60bec1798257083202fc44c88b1034215ac3de48b19aa23ef46e291ab01ea0bcc17d8419017e22647ca841d01e6382c686489b838a226a44cc39921110b6e16d88b08f7b47cc44c47b58c462f722e6c5cd16e62e745ba87b5261d17368e487f10fbe1ef43c485cd09be2e526e2cd511f7a0cac1118659004e0454610908f082a105c1f1c3e30cf619425d1cba3278a511c2a48bba9aa338ac6e28377254e3ef46a880630c9e1c7c65a8e990d262c242724dc59c5619247de8d5105ea1964326830f0a42105c38f82f31b170a1c6864d519c564a9c1878d8b04d2097c3038d509b731ecc5e44d8b9b72099495382f31b161c7c715830f05ea0a1c32688b98be2186a458c8b11133370444c48b19b7e22be50a8a0713ee43745014899915e226445888bb117228a44614dc18c4624fa6dfc623136a2f3c5868b9306ba2f0a6dcc2f50e3e38ac18782f3050e181c3268d0c9b6f2b34340441f883e02fa6d9c4491bd536567328a48996f0ddc65b4d93878e3bb423c4d9184960f1a6c5ce2b04ca0c3c1244d899c2e329c1e34d51a7f635441244d7b994e385c9ef426d82f609b26bcd029280d0eb6953871f075935d69c990889ae73e4c30f4d6584ce32fc83993fb0d5a3542676cf9519d9358e89d83951ac348a41a346ff848a1bfa6abcf051de1354638c83c69a67151423b4d319752368a691c07b08922f32689cea31a2534766a28149193534669c186dd018631ea689c79f0c3d3436792861a99df0b641434ced99d237cc79285b71c2133a630d861d00f61b7a671c3770d560f42638c58f18e132de715830f196d03160628ea48523347c63682911a6933865c483ca99ab4ed451e913a99a3009c00e81148e3302bc05c81de84231c641084ccf8cb23c6418687ba998b19dc1a446ff861619dc1a4839d061619dc37f4cbf84ce4fec1e44cb98196073265bd3fd079132d61e88a270791076e35681da995f3bb49f2808c95430ddc610926f07f2042455091c2975332bc5d48bd70aae468a657d19b275a468a653c0bd1da9328e07384b899430cbc0248dfe9933183c34744dd8cf204cc26e45db8c1a10142ed4941a36a0f0a283cbaf0a0e250264ac4b119292ca64da8161178523ce479850f0a1a2ca225aceed011a12d42d14c97865e1a5408581e52042511264acd010c0e32463e28470955745445554c8b898649ba5e0caf309fe2be25a9cb9509fe2eba5a8c2250e3d10265a9850316a109e61ba8d9104f25072115c22b1fde0dec793832f07ee10249054931844a01ac3068bc104d224c49a142d3a6a6102c97e917f05a5321e1ba827885df1b3435c82ee84f30c6413c836f13f224aa479c8f30a1223e22ecc21b0bb1321672889ca98f310549054c77859e092259ec989038626ba453c8a7223642e459e4c4b8186312a48ac60d122925561868954950314ec5404a4d9e3229323c5c0d50f1519b6330866c98e714ec8854c6981864b7a2afc47f0abd072e06981ca92fb3f2c4be4933834a24ca4b1c37512c5111e29f844698cf0d049be43398cce0ce21b2c36522f1318e815861a98c3009c80f4c5f8a7e50224f7c30b13dd3166028922288bb0afc22e42a180ea0a82629cf192585312e01b8c94988b14fc9f04c4381a24dca61ec18d1a19157e0c6855e987314fc98141cb831a072a61ad33d1b71261e6899180914f261c45381c3135930b60258e98985702248564c279e820444327895124152cce5fa8f3c95072ccc8fa838b150e3c045414809816a20225e6d20b179930861bb864f0992131c8e14bf587ea13b2166c23f04c2099410082cd00d20bf25ecc05504c92e9e8228ba6979b4abc01291c2922b12c448a4bc1820a46125decbdf0bf22f8a5d2c06b17112e7e5a285f916912e76998893e97172ab428688de92ab0dcc4aa4b899c7606a40ad4b8785ea08749e14b7f8d5a3c0a492c6ad03b2511232dc65b1702143449249158802340246dc9150a12143c46d4b7b958214245564b75979e17e45e94b73937217e44da4b71802a2b1c2fc8aca96df0de417a89ec960b2c148e84b6b972613fc5d64b5b86023f3a5acca6d0a12295a5a7c6610cc62ac259dcaf316660e1c8fa4b3981e6056a59ac30115152cbe654814918892cb600a8aac8fdf06943f74b2787fe11e20d7c3a503c2) (q (ReplayFast.packedGroup 6 0x113613482f7016e1c7c1d286af10f2235c21c841d091612e43e093a5089921e605b81e123e61074962431187323a6419793d9185a2284031864d0bae02dc303860f06221c7c1d288d7149a2c6469785cb1b610c462fb871f074a0cbc18881e123e61ff421588791b06343c592850d11b623cc930899e90f3387c43c850d150529361d281e116a121e6357803b13aa387c5418acd23921f7c3c48fd510f24e945264879977e21ec43c88ef166d228603180430c9a175c05b871f074a19240f088a104d209941678249083a4b148f9904311ae1f046978db11a2236f42e488a691431c7c05b83a50c92193c0f086070c1e308439091f311ae360c3e088c12322317c03fc8a1120601fc63a47f18fe2238a620c3a5139a4d22610c0b9015a0f9a5e2c95d07852cce6e98b32970f192c9a08dd296a3229c67f4901a19e238e48089b3191a238a3d9c8a70b0e2ebc5e287b317a10e661cc8223044a087410a8fbd087b13b46e9895111350e6605b832f0c9e0c3c5c383990a823cf459980ab01664d3c0ee843c87330cbc5c383991f8a2c221ccc32f0c9e2e1c05b871f02222d4496283990e9e1b24610830f1e520d442b681af1f8a44bc27682f108264dd2610c25d05690e660f083a51f7a47cc58488d71e520e625c4c93b037e23fa5c3c32f0c9a2e1c3068d24970f193c3a7889a96a33ef463c4b1d859e0bf255bc30d147a3caa550c9090c4224fa538c9d5149b18845528b79071a2baa51cc5431f09253e3108aa492373e54133459f8aee167a488d44f1a2122c65d48d848a9702f456b4377861a482c9df837687f30fe451c854a910b16dc6c548719ada232454d486591ae113242ec0b9015a0bf23cfc1731e551bfe9138ccb06d51aae1d281e111ae513c68a444d8ada24746dd43e785fa4c8a1d6c72704bd0e662b6891d1b090e5e228879486bb0d746df8dc086bb22fc4a789d913ee281c1ae8a0286ef19343dd920a816f0ddc1cb80b7123601ac0ec815b124a2dbc4f682f30352213c1d64397816e042c03583e71e32255401480270b6e0e5c1ca8f5722760a0c1cc845126b611340ea8413106911367ab8283072a244455b8693017e186424d895687334e4c875815a872f0f9c78c80b712aa16dc014810b211e1aac1cb8ccf082e19ea1cbc0b70d560f9c5a8871f1e3225544ba810b00d60ddc37f8b8907320e5c0ea8ea3089a1e7c44d47bd96ce14245aa479f87e622c237fc30d06d63dac9c9815a8d570f9c05b8f19082a25522f9cb5112ea226a2e6cf1517890f9e05b837707ce041414982151132043c08585cd0d5600ac03c80b510d61bfc6d286070be51bfe42e8865110a13f443846ab8b9a0ddc1f38293042a2e4405b806b0d561bfc393879f0f7a099a37fc3e70b6e4a8c5c887bb11351aae2db841705e63e5468645f385b64d022e6c0b706ee0f9c0828293042a0c2c5c8810b0cb24ecc9e6879f083a1bfa1f3c0b702160ddc7de8bcd0b6e00a4526821d07ce4fd453883c9194e0f7c68943e7949a2a84195821d016e042c1bb8fbd179a01ac32c86ab14e217341f385f30cf529c620b8a70954302dc08583771f7a10545e64a71804e00a41798cec949b02dc0358377149a0bd45c38b1d04bd29367de8e2b0c92193c05b810b06ee2f342db865907be211205bc0b7149a0874487884e949b02dc35686591c56193c324864d061e3ef45998ad500c629c417a8a4c94e30ddc14993c1196d293605b871f1f7a1964715864d0c9e0c3c599864915aa018c179922b1a1a181c13285f126112576258889a8f7b096412787298fa20f1a37fc2db0c0b4d0426642db8b6e33a47088632816f354410e82db016e335410a83770656328439487bd0f3e0e6c44c87c10dfe0894302895d069a1914686495d9aa2093c6d247bd8dfe33546a8821d249e0d1c1dfc7270482343205bc2db1aa2088c10a8109016e3c6489d839514e230841fa87bd09ca0efc7c448998c1e3fc205bc2db0e521bfc6bd874f1542131c05b84228f7b04246a8832b06ee1ef453883f509ca1a4c1e783cb04961f423dec0ab0166077c6c8834e8f77112430f472985b635441958223044a087410a83770cf2364c650834b073a0ddc4f7802705520a1c2678679200646444ae889a8c0b00547c745cd8b6e186430f82d91ae50f8e6e1853285b71ca47de8d510656085411183770cb21ef41f1811501f203d43028cb50cf60b6c3dd8d6506de185c29b85390d264eac62042db8f7a18146a8832b0e52088c1f1811501ea32d433d82251f7a08741bb865905b60dbc56a86171f1e196433d8ad50b4a045407a8a4d072e0dfc44c87c1040632fc1f48ba90b9932fe1bb889b11634e548808d5708e50b6e3de83e30c0a354419587290446045407a8cb51b121f046a88215044a0874458879f0df60b6a458cd891aa208943e0821d078e1c647c988b0996b354410a83770d56338c30783c9196a32fc70b93d306dd18166a8822307c6045407a87bd0e520cac1bb86590c0a3594844889901ea0dbc16b85b11a6247aa6b2cd89196a1a4c97493ab273a0f1a698c5f300d2106c77c460587c61ef43028d308be7181c2f982669a6315b43e08d3087c71ef47de8d510656085432c8c2109da359484783e29acb3ef46a88215082e13b2526cd75078d1ef63948fbd1aa20cac10a8225043a088c1bb90ff0f7a) (ReplayFast.packedGroup 6 0x246c132407f82d20dec6f7807f012a226c34a81e5194a511204ac07f02d237bc1bd8225012909262cc81dd0b4502560b48329012a01fc6f7837b06e61a6c34a80b70cb2092433d82ab05b6041408588b10b721d7c8c942dba7b206bc4ae85a2855705a4194809500fe0dec1b9869b016e04440848f3d1e5222c432584c70ebe501c1f3884f08a509260b48329012a01fc1bd83730d361a5405b815f22160924082810b192e22c42dc875f055509269ec81af05b610ac2d142259dd2092204ac16900fe16c4732860706f60dcc05b865906520cb41668095044a018c0358069022a0bf445780f90bd60982112c5b10c0e099439388b8812b0444599407f816e05a46f78373074a0dec21b89cd00fe0254035844c812b089403f843702d20cb41bd83730d3602dc04a8105021622c401485b9116902560f093d9258a1f041d68c2123e62194325811d07c501fe0b4837b1bde1a6c03f8ee9085a288203fc0b702d20dcc1bd8def044a10dc4e6832d074a025400d810b00860eb461081e10c96191439091f32322360c62f807e812b10dc0b4832d065208946f7837b06e61a6c05b8659012a041445885b90ebe501c1f38ce9109e1c9c14092fb04be37e432884f902b502564e683a503c24f6408a83ad184203cc07c86451c1646448f9854718be0c4404a807f80fe230221bc169065a08946f780b706e60dec34d80970222139432584c7170e22d403482fd086e22bc9c08260886f3ba444d843708f122d63af8422916302d41d648af85fa186c3938260914316e405a422582d20cb4194860706f60dcc34d80b70cb239942d882cd07b62284035806920fe078417e806314821f0411242fda45a0bf2450c43904d221749168e9a87b704441ed488da41238ea43cc68b04bd213e30d8727109e097a1f3c61107ce21c630a8f25047608022cfc6510ebe19ec6398d788ab302e42ac859e875b0f9c6c5861b245a0eb2432c3a510c9213e9168cf105fa03a423c40b5816a1b7a3afc0bd0162343417e81f704bd0f9e2f6875f07ce0b7412f4225874a35b458d83a51b06387c11291c71535211605e91128827105c209479fa77e1eea2f9cb0b16860e0456145ed815e02c431945d7930a18cc56b9072844b089457d43e18cd21a8ca1e87f6844b2a4c1c68a8515b105a632c81690216089478c897512aa175c2f983d7272a37a41128f1902d225542eb9075044a3c640b48955061a196424c83e1246e3e2c2ba43e1844a3c640b4895507c217cc2eb92f9016e05a41128f1912aa19641868027074617b424c879f017218ca3f8c67f0fbe1e2458f8b9a8be7175c0b4810b1a45175e2f9822582d208947a0864d02163f145e685d708270f7c20994068baf05a41128fc50216105c5e64399a66e0ab210ec10b1a463f7c10e8bcd042a16dc1874377a61e2e62197c60700d64f0c58e826485b709a463b8264843b0cbc085864f0c92193410e422586ee05a41128223042a348c18785b70b624abc08280b580f202d416d4377909e0892187c61f19de1862112c32f061e1934324864f02d2042c0828659043a226c85a92251089087632c8d23108905a605b839902d20874186871f044628f455b836b246e1c7c0cf830d1e8208945e2422b8c4627dc5018f39142908760b4839906ee08741158c2d1d32010c0f28aa102d20e641bb821d185a3a6402181e500c63d0411580b7074a175c9628a710cdd175e3268649083a1064a0389eb1be10dde2eb822506ee1aae6e088be86ef175c11280b7073205a44e683a50446089444d8fdf06ee32843378ee90d551ece5de8be68d5710a40f2466f965e360a2ebc399065e193461685d71d32010c0b4824983ca226a0d7c5591bee097c1348607049105a61cc81af044605a433787f1061a28f41b58225043a183c959837f1b821aac461466f8cde05a40d78223044a087405b83990fe20c3455b92370c1e4acc05d8115016e410c6fe86450d26501c896843b03c221c445387b31a0d21c6438862313ee14044ff48718c46501c21d88ae8fe305a40d78399016e089410e83a50c1e4acc4e68b750ada22c2337c169035e088c1cc866f0cb216c456a46ab916a22ec7a188b6889b1f046c143119202238447f8949115623c449d4169835e088c112821d073202dc188844d156e04540b48e9110e21aac58c87f11b491aae3558917164921c6226830d035e088c1cc8115016e2adc0b4821d1d223c6410a81e10cb229243e08871289e3412438c7c10d551bfe0dc81b716811aae0f08d0518fa33640bd8b3c889b0c440d78225016e113437f86ab0fe32e744a246ff816e0e6422688d7074a078420e87c1122111360d7821d016e0c4411286ff089a0e944e68d87149a3e3456685f916e62e7c4478bd3111a23ba226c1af049a095c05b83a5044607841cc844d083a1f0443846ff816e06bc11181e1073247cc226cca11f7a03cc63c813c862306bc1118225043a0e6405b85f704b6093c188830d156e1bfc08a816901f20dac1bf844d163224e47c788e30fe2153444d92c7125d11360f091f286230c441d2844d11be0cac65088c8889b3704460431183c20cac6508c40835f02dc1cc832f0e3e4f646168e990c9a175c021806311420c44134826505e20bdc124844d25664b144dd82b31e9a06bc62f8aa1074a07845389348835f4b141a8856d035d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x501c2f6879f891e0a923c9cb630c4a280a39ec43b0e791d7e4e58e5113a51cf63138d7e84ff09fc517467b8d5a25ca302c5f718dd16ce29d85328b4714148b5458ba20211e22b7cf8f05b619ec2848b928acf0c2c80385b909d90fce056856e84eb30d41f98274899b1f149bf861c88e72d5431289f6887b274c3128aa487f30cb4a0f43db9bca168a1cbc39716d10e8e3108b54872f13f45af435d8bee1cb2149c29314250d3e25893d0816b451c079922080ff01fc8be80b4869b09f418742759e32423461a935b04ea440490b40b580fe2e4405a88e51f1d0cb624b9436859b37145bb42ab8d3620ba149c62516ed02d605a8b9100fd0a0601590ff01e613ea124c1e1045747cc5504223a672010c9dd40b591ca02d210ecb01121108566b0836a82232794483410ba20a49142994109805611449f340b78c46252a05ac07f0616042c1d1807f021602d408481110616228480340b5816a088c10a80b7043a01fc0858109087a02cc40493410276493a100c43509c902d603f82930d36042c08481110e3e087418580b711424d0412480b5045608f498282010c8e13946bc80bb19d60d3a115c111021222849a08bf507b502d603f810b0e3e0444084829311424d0434d8695016a02dc10e830b098a4f6c1558871047a33a4140822b048d0aae7e5839709d90876087810b80fe042c05b82450cee19642d8920f06160d248a381a91012087420b91aa843b0c2c1a480b70e3e3c4c166410b816a01fc185865902163c641b9871f042a088c10e82ab0cb619e430290ff0dbe04d48a7889b20063b8c1a684190c2e4214126858b1c1a3bb48f986aa855708740858f190e3e08541118797147a4b1c44d421d82163c641b9871f044625542db889b1a4641d4a0385ed091e02341f98472821702dc03f80b50216196c18593d919a208741ae82ab022a0ca444d42ab803e006407c81351f123b8c1549244843b2dd4085c07f061602dc32c810b05560854082821d2766181440486de843b0aac19680b5043a1332155c07f021602d405b8293020a16cc45083f91b1608f415584cd8cf6159a1fcc241245a01ac12f42ab80d60aac8e6421d843a226a166c34d20fe097a05ac07f061602d416683a38cee09142d8810f26090b3605a82cd0e3e08541fc42cd80fe02d4084811111424d0444d8249821e0c2c3cf84ed047a4c14323874e8457131479e8249155e37dc12f40b5816a01fc00a889b0d561a143ef8789059a0dcc4f780f901ea4b1c11542cd80fe005405a86ab0d0a1f7c3c4889b18be08ae1158dda816b01fc1858659059a3c644aa80b50cee0e8a05ac07f02160b3438f82151e3225541b980150616196405a85b7099a2ed433f87dd1bba1fc444d8d2320ea501c31385ed091e1a840468e0d175102d608582cd020a1c7c10a83731e321e5c44d80b51a46356482786bf8936501a26cc49d1c710e0e7628470859b01fc085830b016e0b3433b8245198a451c46581a9101235544e0860715c50b3605b807f002a1a143ee87e91bba1db4166889b075617cc22a85b309b2087434a838317862eb435f8bde8b67042c1858659276208f4302810501690b3603f8015016e1a143f4876d0fbe1e242d982cd11360eac2f9821d0d2a0e0c5c9889117590e0e44d8023243606c4a2242cd80fe16cc00a80b70d0a226c22a853f075617cc22582cd070516ce05b93b32762132c12092451a591546094862302c2280a26cc7df0f420b345e78bc3136a49e45d643838fbe1e243c984bb09b22e4a166c7e90eda1f9c3db82cd0b6604a43119169202216241db89ff0aa20e0c39e46ff8c46274a33dc2cd0c46180e28489f68be72c3431189d8889b18042268dd08bd7229c2d983aa87f3226c1b98f1902220fe427645d7836e05f22d9c129037e0b322cfc147076915ce2f98a87152d1566310862313d11136135815d27e5104637f8411038626c221bca0116c10dbe310862313b90c3e1b7830f1255104647f86ff13150f9e1ff92ac875b405c2259406875727843118b44865f188c2fc8a108653012c02181e486230da41d5830f86d206941b742258c4627da0d7c65b23b505a614a8a12812b2e24455407f82d206bc04a82ab00d6089405b807f06e60dec194832d0096041445888a10ebe501c17e887110f102560b4832d016e05a41b9837b044a06bc035810f126201fc194804b020a27341d288b1114200a43af8095280e104421888710896186c393828104be21746fb85731a1e0b6e5e782cd8c46281a155c69b0d2a47da112c169065a02dc0d781690c0e01ac03f837b06e60cbc132823f0e4e02ac0258105203a16cc30f41af82d20cb447282ab016e05a434a869b00fe0894124837b009633449ec8411035e3fa2155c169065a01fc20383ff055602dc0b486950d3608941248c9906f60dcc32c832902121384450859f11610aae0b4832d05550926034843304910aae0b48225055601fc30185b11cca181c1bd83730d361a5405b86590652012c66893d9022a365420880f90962317c18784450ab20a1c30d85eb04c221744c042ab80fe05a41bd83f51cca16c45848bf5042a0aaa112c1690d2a089416680b702d20dcc1d2837b11ca27346c188c1122e1ed2166c07f02d20dec1ff840511350aae30380b7059a13b203fc07f02d21a54112c60f1bf902562eb861b0e4e) (ReplayFast.packedGroup 6 0x2a2201c08b08063ff2415d2f511923fe2285c44b2736258c325850a8ebf09f4632873905f23a8a318c07f0c61110e22584c51ad20ffc66692c7034e110a318c82b0c621d7c77d87dd1bba1f7c3a088f11ca225845328a6d14524bd492d88e1146120ae48486310ebe0c9437f8efb0fba377455c882b12de2b0497a854d1c66189c46f90750de25072484c6310ebe3bec3ef87890e822424728887994ca295c2e18a6c8c630c9477d87dd1bba1974225863110f233342a386a521860dfc3138a4f188921e6318875f12120c942258efb0fbe1e243a0890f0c96132c9cd87bd1bae21e4518490f9df61f746ee87df0ea619749638d5902ba151c77786a521860dfc3138a4f160e28c489a8af29213287c5568b7b0cfd23c677d87df0e82188c642475f864a1d7c477c8ed121e2dbc08b48cfa09e356431391fe8f7b3bec3ef87531fb20d5c31389668ebf0c9448786318c463bec3ef87410ebd0c962dd832487a309f4943863106210c9603f832503b6188407882030cfa233c7118b67154a447c28183d0864b076c31080f1040619f4467886b11de388c55289971646447c18091030f7a1cfc5aa854100920c946e980c716f245944844325804a07cc4ce8b5d064a2de2477c1db0c422a940e288ed16de2d545748aa0919f076c07882032656253a461c0491a9e044a45cc3031669058e21d8ff881e34a4c078816316d90c961c5833882c701fc461929301e20c9445c8b0d02c60054078929314ea2ebc18186611d9922e632e8325002a1a0494988b91fc6076a45cd29301e22c32192c07f06490ce66ee874906710c964779293119e058c45c929301e22f7c94980f1139e2b1c0ed8325175a23c4594919f178523c6506873f223923be94980f102c619f45b590f482c701fc0b148eb8ff643f20b1d29301e2233c31281db02c6005444d8bdf044643e4586416389ce03c49498ac71ce6058c44d82230649233e016929301e22d121bec00906f903c603f80f091874a4c45c40f192024a4c07888b98446226a44fcc651cde41c2432c3270b9644a2078c0f1002a3bec3ef87410c42230a199c5191be103c603f86210666292c0168b23154a265c42d890106020e2c8b285c70b7a447c72a8d77233248443a1888b09d60afc24380f10e751ef66d783d1883a2d72199c62100fe253c33186810fbe1fa43a0876d12024a4c44d802d129e2c8c8e089a511850aae5358e51157d00b601685f707a20cca016c02d05564a4c5ef45079f5a060a155c33305ea01fc94981db20e223ba016c50706660bd4432850f005a4f0c44f402d805a0aac19982f50a0e219428188b900d6097c3108379055a2d7413d8dcf12fa1ef245cc50710ca143c44fd293154121960168bfc8f7b4aac45c450792021974283929311360bd48388fdb0649141e03f88da85574a4c15585f7096f226c1e8c37905ea44ba157ca1522862b42155c2ab005a4a4c3de88f0855701fc94981db91b629ca016d2931292141c1558015254e1ab4949833306f20bd462e81db07a20dfc1ca839b073a219415784af08322ed425b941f0a8e41740168a74896f4a4c15583330d5a31741ca8507002a4a9c25b88eb113d141e28388ed0665141e15592a70a0e236a432c60725c9141e9498aa10c4246245aa402d8a0e00b458842ab80fe4a4c4a8929312920aaa1f5c1d90d5a01ac43242ab85564a4c49b865b07d6254c4678a5b14aa28747e18fd287d724dc155865b07d6254e73990e916590fae52e8a5714960fac9358a7a85574a4c4a482ab252629cc49f8b9315d22b1a155c2ab252624dc46d841d0cfa38945ce8b7106ee0fac2868b5a926f4a4c49b895191da226a4a5c7410c461d7a49bd293126e25265b7889a855f40041574937a3a601fc949889b0d020bd43ef90710e821e244488949126e295c28688d0929329cc7288ac6926f21e446d42ab80fe07640358b3902b6046c00b82ab09ee2232155c1d900d6056c35683c31706167415584af1f8e27b41798cbc86674a4c44d40b3803202ca007c333001d24c63568a808cdb139c33647bb8b6e1eea48dc4c712a10d962618a5886bf0d7c1b244618cc21182488c07f1a9911be021895282d7064c23740b3816605aa483c36112c9232e02189368f0f232c4ab450b92be256205ec0bd0f0d0b1e2a3850a801f0b1c00742a181b60a82480c62116f123fe3a98dd891e74e6c39c84528f7b18843de867f16a923c65728bce91df3bec3ef87411c420c92475d0f911d6462457848ed8cae27ca472d2370ae9238e32e8aff15e63bfc47648e186fe189c52748db8c42292a44fd2a714e512de53a8015172a44d433f8bd1161e227c5a940eb896e019c07548cb80ee01ec29a4437886e188c4f347e397622c4c3f18a768faf03243eb48c98c4e49f2461caeb1c42292a45fc23d280522ee03f8116842b19e410a489f83b2477a1e6c5410d5a0dc41ca913b079a074c44f92eb221922e626186790266464245bd1e926de0d1a45ac1ab20f922c65e58fa7173522be57f8fa715e522ae5778a56914f2af44e5467f9fa2429c33f4435886a2ce49b048919d9a415c1818a8a90f3394419190e7155921c652b8fd514c92196670888d0d36167242ec16114c9213e225904f0a7e4e6ca03849b017602a2417c37504fa318a023d339008e4eea404cb790c4a28523f8c44b209e)) (q (ReplayFast.packedGroup 6 0xf3c11e85bd04d2090470b8c4703be039c5938899049e23c60788dc691d7406c1e3426381e2098a2ecc015074d03366b780cd1ade356c6478d28894b0de41de84a48b5f16bc2ec44a5960627221cccf2d12fa131400d81f507310ea625283a88f3f19e43cf45778a8250746e983fd09c912b62588543283e1664256857691c715041ed48df8f8a333245fd177252629fc1fb8a9e916b0efc54e8d8a916316ac686403b99ee00ea457c91b1d4e2b4c97e489f8b56413a304c609268d22462489094911f0c4c4bc836a911716dc51a834c816b19dc05a42b59f523c5a03ec88b1de6080c15a82ad00fa09ac0c18c9d1bb1222e39f87451dae1c246ec818304d623f23cfc31724a907fe05884450f3e07fa442c313072a0dc48a546f58dea0e7405d8f8d05ea4aa40d8819d249e501c21d8bd5128a36e45db46f5873a01fc33b824523d21bd4089445388a61fe43db8bd5128a2f9c5db85a31379114e5d1888b17cd00a61ce80bb017201fc319802905ea4aa40ce924f0c322df42294029817602e431981ff08a600a4442488b97661a920abc31502ad217e17a8f8e90bb10c4666481da4520f8a256c0b1088a12b415247e38652053a3dec64b0c9e298a37fd229116a171a37bc60f25651bd6303824500c6012413245bf8b7e453235fc31318c91ace09781d102b5171e29e85c68cb740d427243999f560e62318c3750699055e1098156870715141c18d328c2735648279399258e1bdc0d385a88c03181c42f45c7898a0f8a2e2c245228d102653e84088b7b01241174551862a4f3a2a7c0b1084512d618988be88eb074c9544061848a04cc8fe8be51bce0244309806087530ea49d44461872a4242226c025062a08f4910414f829e1d3a223cdd3018d00e62a0807f1ad20ffc3a781e5192a00e2221cf3b1e5d10c635f861886b31124015433b989e3c6c640432f8996153a066c0d5019a3122157c4451d4504b633e8977120502a621884e4807705847df402380fe008c2dd80a9007617e443583250cfa474c15783590886111c180832f06ea09f415087bb0406440c39f8749067611343d9812d06360f42226c28906020e2c6bb92111caa46643a181890c4e0afc24380d1250e223c358432f865e188c501841d13fe16f42e385c4888f02a4011803b10d60c948e8862303d6272a221c0230b7602a401d886b064a2dc431181eb13a50d66157802300760c94225850b1e5a110c1ac84470cb62e6c78e8aa6888f0cbc612862720aa43f2221c3250076142c37f42af804600ec2fc886b01520c945a4862313c207ae1ba827d05420f443dd844280770abc23a8663004602a4192803b088e16c422685510c020e040f5941313f907ae1c089710bf217dc50481eb125e10745d084610a062e1425a8bbe8c032bfc20e85bd0b8e2be42e2c4c1111515462d8904f2732189c13585c50aa237422e2cb170716359c20e8f2d1781113656f8b4d14120e3459b904f2732189c13590a8888f02a41578475004617e419285bb173e2c4c223844d0aa342fc3aa44758046154450f403b855e008c2a883010cc616ec054832500762dcc4df897b131216c423a89a9083a27c44d34475889a11d482745518b7617dc054832512de2dc454d8ad115160e1c4b888df083a2acc2308c55165a2b0425ac3ff23750abe19280a90046287c4b082af23a228fc5188a7b14ca0e040b0919f083a2972157c44b23a228fc1578a7b184a11d63ac862711d5110e18d812c86b3188c28589ca855f28fc518844d10ba1802011c0a9064a0abc1ac847508864cac10182a10045110e05482af06b211d433180a90d021f743a483010676188c3f4876d1bba0c949958203054204a44f0881108850a861ba827d20e24eec3dd8075011645ec4c38845054111d64b08a7b0cc61a043f4876d0fba37744708289147e207c40e8443a13e470487e89b71fe90d6656880a9055e287c54d8efb0fbe1fa43a0876d0dfe0c8c19382ff0406227a157c2af20b20abc54590f915a10abe0548325183a1a043ef8753143e0abc1ac8a310c0221744b042af9486289451b82af0f7a05749f84359889a28c2157c359148502ce13e8310815301fc8e983250c6202a415780b3088635a42b68ba907fe17146c644478bf247445f18acb178e2c4c50489b881670c9431880a910d60abc25a85b10166111c13e875f0f760c6c8bd808b025a4eea223c4b5088e10746eb44478d061f7c2e285c70f1222c44558fd7115d02ce2d8853f0a16100c22584470d6630949cc827b005602cc4e0910108e912d62fc8b04855f23b4492811681530c9405484b51ad215445eb8a7b1772140c1574551815218c419284b5088635a42b68ba910d615441b886f5048e246c3a7941d0c9e0c3e142830e8deb39a43ef86230b8e1d044e5910313a515461ff85bb06a217142f9855119c912d632d8631096a375c20e832e8cb71bd45eb44b59cd2252c3ef40a9864a18c42fb85430d5a02a425883ff03ca18bc25a40a98152008c192854327aa2494318894b0fbe39a432d841d171902a601183250c6212c449285430bf202a4471894b0fbe1fd47348b8b1d8e0e3491f40a98a863c74225865b0fc602a44fa8c248c6301fc478863114f622444848ad0912318c44488a7a921328cc9954891a3a62242478c6310045238631189ca91931dbc66140a99262) (ReplayFast.packedGroup 6 0x13c68f90651ed20a5422f817b05ce350466481b301ea409c85084871a8d0ad639093fe854b005482e425b8406181211dd22d139108e62f68df3139104260b78108842f040418e42158a0a0ad20fcce1f004627520dac2dd02fb373c6864179847607e4188401b80364b820bac015004505a60118ac6828b14642b6412ba52216ac862807f012622fc94991850052085c18b812b0b8a22d2032c97f00c9024e1898371072a4d2c03f8093005a24640148679047220fa016c313012606d403f8f5705060a14994913b072a05a41e383cf028a05d401681791afe16f20bcc02d002a0f1c9eb819b036201fc31380a90bda18cc2d481df08f6050c7098bb50d021f746ee817902fa36046b58c7b1b42066415e825b1d3a31220bec2150d021f7c382815d02fa202210ac98d256e17446cc845b190105f60be89930aa626420bccd9f1b2e31fc350845b16f105d61ca8169078e4ca41e78145110a0a4a0a2c09306264d2c0da8f5705064ca40ba86190c8a051441f8c2920d203641524175815217b41524169910a4ca489d839502d205e4149817521d60d1c129824b18de3e3a0bcd329110a05a404981b51ea635fc7c7416982d20dc4189934b02f248dc24b897e82f3005489d83951b52096412980f1068e05d4875416985f6024c189934b072a05a412582152722294c84a41698a8e4ca489d839502d2066c7a5814302f20054078845502ea43ac0b983470032094c12890211a56320414d833a82eb024c0da817482f30c4c1ca913b1e96384c2a38093036a4ca44428ba3052605d629f8145067d05a62a382fb01260dc40da8f5705064ca41ca888507961a4c0a2861901520a940168292828b192c3228531107d024e0da8f57265244ec1ca888506a60ebc30b861502f21a4c356907708c2024c1e28169028a024c189934b22760e541e441458662094c1288c6f1f1e00540788dad1b0e342462787f103323cfc06590eb0ec2051475d8cb282d30cc46c28dab1a52341c0c582cb07221d7476e8ee120c2351c1288c4d006246fa049c46122760c4c9a581790d5a41dc03f8f5705064ca41ca8885078e05d4771802903aa20d4222844f012600b45d18d291ade05a463f4461862606d41ca8461078e05d477187c482eb05e435686930d223d5c30b8313050644ec87590050a5e113c0ba81d510691186189934b22760e5412583c9842a0d1c52990eb089e25fa0bcc39506e20f2c89d83c906264d2c0cd897f089e43ac0bc4215872a0dc4189821508c111d614b83b688a743ec71043d18b56431c32a83750a1609f4641939b1b66261c8bd93351b6a1d7c4fc83d10e464dda226c221008f16ac13e90b5105e4e6402343378cd20cdc8f68e5e87f3182c34743cda4fe4fa21dfc7890e8221921ddc1b924b90ee63a38e20872f0e5c5ab437981b244da1a8cba3004607fe0ff8587175d0d162ac893483e307c403f822e867f14fc42787f084db36d4326939a817b37ac05e8f9283eb13d427981f484cb09348db843e84ab1f7c3ee87a11bba20aa126c47d08ae1f3a100c03300b249940658cf883ff161c2e641d3927a23741c588f882eb067440e40b596fa044c6f08a6e8153123c31940298052231c08b4029822e02a435686570a8200a41a192eb022603cc1a3839b073a37941618497283d00a6014806304aa09340a784b6805302a412085410cae1ab4014839d0776238a014c24504822df435680b504a6337c20383ff022603d41fc8de503a62abc89d8028816b1ab462e8245048211d41e6942b0e4e1332054c1170152018c0ba8417048a378405a41758cae02a4034889904ca05d41288e2707720d1a0bac1750152226403482650cae0d0c1008729073a0dfc6b1811d0b8e15b42298015175236a20bac0a90cae018c11e824104aa09346e98175067e0d143288069073a02fc1ca889904ca07fc1bc82ad225e185c2aa41ff83fe098a0bac175078d09962a2826505ea095c13142659c5e0332054c0a90cee09143008607089a0bd42de82648153045c13680a905e60bec17a88990cae0d0c1a8839d1d66230c478854507fe162a1a8c34728561bfc07988990dea044c024874f005909b605482f51132094c125826d0f8236946938015237a2f72136c0a904da44ec1ca8371111e48a4322839522760d4405d816d02f2501a1a8c97f1256113c42e426d8152092c12982f50e4e0bcc17d82f511323acc136839d077e3e3a136c2fb05ea3acc44c82f302ea1ef413686ff099909b637a8351002a361c6848c4f1aba34ac6408cdd019609b23dec2f3285613369278d0c877f00b41ff8a0e82eb2df470b84228153045c44c80a904ce17dc1df8395073a04742e381748687191c3de417586fe05d4229856d1752336c82e8af68153045c3e880cd077e0e541a18345067e08f41ce839b11320ebc5be811d0b8e02a413485bd099a0a8c47580151a12313c66e81451c123202475c56d174632c44a240a9823a171c32b83af049e02a41bc90cb055a010c6e986510c2e23c42aad1010aa902a63938d0d0c9602a43a79300819b1a4c7d940a9815215b459380cd01e22e8a3e8c3bf068a0cfc32b8e1723250efe1e387d1022e0efc05d8b7d08451bd637a8bdc877f0efc1bc8241078e23ac32b8e1718e250da475c24f2196385c62343bf91d6493c1e388fd033644ec1df48fd878e))) (q (q (ReplayFast.packedGroup 6 0xa241468d1f1a6a07cc0268911050e45ec1fe830d0ad1065605580b1015e3e6469c80ad188e31b406f8c370006192432780811a8603046018463032a3c6c14482951a3e03dc0248e6712220f4c2dd9048832b02b406f8c37000a000c32686491806040e0a180ff1a3903ae28c819481d30e2468e405f80061934324864f015e300c144828d01d1001600180811a86139c0028d3f00be03ac61b92650d8a1b3c374876f0f0a13dc6a28c9b02463324080810319ea0bee9c985190a5a065621f8d408207160412690a11a8103ae02f80051a7e139c00180811a8602b407080d701be34e46368cf500da118c27b8d4519361604028818908ba352c01e80eb0daa3ad43cc81230a22332426a828f216503ae00186490102350c6018d9b020605ec1468cc91a6a0d7c83d405f80be037c67a84f7014b35140a38c9a80bf30dc27b8d1c800b139c0408d43000a029c052847d1a8213dc6a28c9b085230dc68e80030c9a192432780c1016202b405780ab180630dc02f8cf5188e3e646368d39005e1b0479980ef05120a3466480e9913a34d202fcc3700821b1437487cb024603b407440419e6230da002cd4500be000c0208c37000a052c68e8cf506821b62020c003015601041eb917b1bc23a3a002c05f186e001407540c580fe046a002c0c519ea001470a86cb1e6100160628cf50312139c00180811a8603049aa87cb02460cc40028cc91efa0ebc17d40c589ce000c05880ad015e311c6368ecb0d8a1ba40628c9b0246053466440c580060d0407e87fd03aa472a02fc0b1015e02ac69e805f18da031467a80df1f3234e415e831d032a03aa1c4c143244e0c4c106431d986e00bc03680c10db9031669e81b1063a30dc07083c71a8a0c7461b80e11a720ec415e818b00be31b40408d430b0203140a380eb89ee326a062c06d018a212407587fe863b062c02f8c6d00da139c00180811a860304027802f1a8a16040a582fb270e1b1436586e90eee1c4c4858389267e3e846648c9b06ce166a02fc0811a86035c06d80d9186e34e467a83b10316017c6a242fb8b02052c76f9386800702046a1800305f60c74601848108fa352c6a084f309ea403a18ec2cb18da35142308c3701b233d40a580811a8616049af800505f6139c1658c6d01b233d42308c371a8a000c06084f71936062436042fb85f634fc6a28461186e0b2c63680d919ea052c06d8d3900060f5c65d85dd084e352497686cd0f8617ec0ba85fc85f735142308c37059631b406c8cf5029602046a1858101b634e400183e904021b2c36787130f0a1e2c1268d4b1a820f7c17d80a519720ebc1d88d3d23963d1c65d85e508710b2e1e280ab0162000c05782cb19ea3e6469c8461186e02046a184831d963c6c367828d0f0a34d467e8d4b0c2a0c74242c47d1a81120e001846108cb30dc05681430eb634721e2c08108ca350a165c461186e00bc6a280030102350c2c0938702961b1c36586cf0da61c4c3c2933f1992120c69f82cb08aa116c1e242cb8102350c06080ad0106128423e82ca8907118461b8d45005e4e1c36787850d8e1b4c0408d430b02000c0568d9b049a0b2a230cd45000602046a180c1015a035c06f8c6d19ea16042148d3f08c611840bd8cc901f624ac6a0851908fa232421f446181ae31b40408d43085234fc2318d4501be33d42c080c11b361b6c3c284a8879333241e2d2d51a810e4606d8266800702046a18d4700060cfe2bd8d44863b02046a180c11f064b9a071c02f1dba0cfa001cd4700060c746a0839118da036c07143919a8e000c18e8d41072230dc07080e39a720afc15c80e31a950e460408d4308fe0f1469c80e507210f1617d878107833b7497343918102350c23f80c1183e0e421cac17b19910e461c88cf4863b02046a1847f00b21e043bf8edd0ef20c7469c80db01ca03846368cf5186e0e46017833fa70e351218ec0811a860af415c8d3d1a6a0c74636833f1a7e4b9c1a3c429186d0cfe21f85190a3624cc664431d9a6a02046a18c0301ae036461b92ed243a050c9ff8d1f054640da02cc0811a860304250845b18da036c3988d38800702046a18d4708fe016c63680d701b6036469c82fb186e33d40408d430182037402787810efa3b7461e800300b10bee04087311a85016e0408d431a8e11fc060806d00b6326c02881970eee1b9c3be87b10942115422d8d411be214642ad82e789d6351202dc0811a86351c23f80c1016202bc05582e719ea037c9bd8c371a7200bc9c5805a85cf01b40408d431a8e11fc17d82e718790bee0408d4301821b143be84a108c634fc6a28429186e00bc9c242e7809e01a461b42cb9a8203ee0bd8cc901ea3c8a074d0a11991039e78d828d01c7185469a40818102352c07180e904ce17942f640dd82963512040cd4501d234e415f80e3186e013c06e8c6d005e01b40738cf501824e1c36280811a8e121c0c687768103030407480e301ba31b40738cf5084a34fc61b802f270e0b2c36386d3029634e407d8cc902f6312c63480811a8234d414480490c2e120c0f840fb8d8e1b4c36284251a7e03a469c82bf01c630dc02780dd18da00bc03680e719ea03041738c430eee34f40c48c9b01f60bec22f83c11a810bee042828d1f3e34d2173c0ad015e02ac2428d41203214b48d98e1c85971b3435c86c70da63b7469c82bf186e) (ReplayFast.packedGroup 6 0x165401e805780fe00fa00bc0031a86050c219803519ea00f403f8017007d013616c8d34807f045c08980f909c9005e03f86930d36078470b8117029e2a32001c003002700d467a814300fe232a001c013000634fc68e83468027004c0a1803519ea067409d801f027e000403f802903b9004e01a8cf5033a050c390879f006a33d40ce8013000634fc0a180010096077408983bd0616503a009c0031a7e10a40018d3f00fe00d467a8c3704be01347148d1c800731b42318037002600fc001805700f635041ea83ed00fe135400f80170286046202bcc3708c6032401a8cf500823e0c38d4003802630dc6368775000500fe0098c371a7231b41e084630daa1dec3c087c925360a346a58d350c2a4de46a04013807a10bc6368463006e03246a4803f04ae347c2e480131a961fcc3c087730f720fc42ff850d1a89004e6a4803f18da095c68f85c908c600dc02b87170ee641e494c80131a82083c30a829080af118c01b80c90daa0a6c0424041890211fc6a591971a8d00fe03f8c6d1a72098423180c9006a33d40a18001007e18d425484a31a8215e423f8d470e322eaa01fc463006e03243c0877f0ee61b4c0428289051a34d408b81f109aa16ec1f84035814a037461b8143007a03cc003c07f0225001622d84a080071b3c9734001815602b40018649000a0b2c63680d70002050c15a830b008602d2000c2cb18da035c61b80011a8e001467a80811a861f347984005800a00046a393931992064c001800703e602b405780b1188e31b403680df186e00bc0728d390102350c0008d4708fe4b9c68c86c7057a0afc15c86d31a7a352c69a8361050e185414488391a81001e05680af0162311c636806d01be30dc01780e51a7202046a180011a8e11fc68f92e71a320a5436382bf05721b4c6a58d35107218546a040058a3200140038cc9006a31b40bd8cf501be03949e380030a32001c07b800120fa031201ac0010006193c28c800720fa14e405580f700864d8c228920a800f02046a180011a8e11fc00180ad020205340b88d3d06ce0c4c0cc8d35000e31b406b80db01b230dc69c8cf50dc615fc1d887131972050c15a40078006053469e8101015a05c41b38d350002351c0cc80811a8611fc06080071a7203940708cf5186e013c0719370800f000c08080ad02e20d9c69a8071029a34f448580011a8e06640408d430182001c61b80df19ea15fc01a83b1039a050c01e8d36800f02046a180011a8e11fc0179382800b02046a180011a8e0cfc0028c6d0002001c051805a800f02046a180011a8e11fc0028c6d000e33d406f8c3701ca34e401f80030ab6139c0208c9b18ce34f415e831c807f0f043d540078102350c0008d4708fe000c06080ad0afe063401f8d3d000e326c020855b0f621c540e481471a89010600082e71a8d00fe0008d470102350c0028c6d006a072c1d88d3901c230dc94b8d44806b00046a3818d0102350c2bf847f01821c3438a87a90f0a1574250869f08b6352c6a086151216016a002c0811a8600046a3847f0006030405680d701b6036461b8d3919ea013c2bf8005000e34f41e383b1057a072c386938f0786212a003c0fd031a319c1a084e70272156c0a187b10e2a0722002c0811a8600046a380d919ea15fc06b80c119364ffc9f187111dba0102000c0030102350c0608005020633d40c480011a7e001c61b8465040200cc36286c70d961be4369871300b2332401a8d9b00ae0724636857901b60fcc69c85190762059469e80ef007d00d600291b5006a31b40818043000603dc0008d3f000e11940408c3704021b143b78d430156146421f8d4107be482c794936280b3000469f80810206001c2328c3704021b143b780031a8602b40808173214203aa01ac0011a7e0204081800708ca30dc10086c50ede33d40018d43015a05ec07d8cc91a8204040b98519087d001e000810319ea000c05680d718da001c0bd8cc902020a3c0b9803d1e52046a003c0011a7e02046a180d718da000c002810319ea06246cd86d10df2001c633814d236a326c47b8cc8800f02046a180d718da000469f8d9b0dae1c4c0708d39000600140818cf50312193432480c1015a300c69e83c70762019c4c181c701fe22dc64d812112d100066a28059186e035c63680e11a72000c002810319ea06240408d43018202b42c0803502f603ec6648d4100be4d6423e87d706a60d9c00080071e2234d201ac059186e05041eb8034828302046a18141020633d40018005031235c438786d30b02016461b80d718da038469c80c1054e020c1af845b07b235020c4c18b031234f401fcc67193500d606b8c6d0006192432780ab180600d468f80f7007d05060818cf5000a000c3268649015a300c0a1814701fe326a02cc10319ea02046a180ad00aa11940a08c9b031235142c0842700821b2c36787130f0a1bb402c8d4101f60e4463640598102350c23e80588283000c00280ad01fa05041858315062640749b087952369040e00280030c9a19240568c0301be30dc08181951a7e02ac05880af1f3234e40568c4718da037c61b80030c92193c0408d4318063b2c3628ee5061a116c6a083d901ee012c0158e6703fa347c7b68d3486bf000c05780ab05120a541468d1f1a6a07cc026917b050d0c3676586c70da6000c324864f015e02ac6018f1b20ca)) (q (ReplayFast.packedGroup 6 0x68c77540678856001202fc0430022016c07980c480b700142158d41002634fc6a48d4500b6010c01e804918da30dc68f85c9208d016e64d80050022016c27384eb1a8e1234216805f23ce056a02fccd10f821cd4211405b80be35244358c9b002634fc00280110006000461b80330916015c36286e90246332451e90b302b6066c9c9820d215e314c75184b904ea4e5202bcc3700060172009c425000b00446a18d4500ae34fc02580050b0233d470080571a7e004c43584271a91004e64d8d4300ae34fc0028d450b0233d403380131a8e125c02d84e723cd019e00180a70136120423e849f0082352c6a08d39085230dc97686cd0d72039c174839318d9001602b8d3f1a86004400280831936019c23e8d41084e10a403d804104cd020e0258e0080cf004c6a3800500ce139c24b91e680cf001402dc0131a8e068402b8d3f0096350c001800107ae109c21484971a9230dc43580cf017e0adc7d18cc901ea0834857827f0055001602f8d4319ea034c0098d4700ae34fc0258003186e020c636805b1d96019c0ad86cf03561e1407d8d4108fa0012041c0d3000600049e4808188aa11ac6a0847d193d019e0698003005e3b2c36386cb0da61c4c0418f87267e11541e440139a8611fc6a2857b00ae34fc0258011002633d47008c9b01020d1c0018066810313ac0cb80030dd21ea41b1855b199214649c94067819e1b1479740138022004c45d81b11fcd016e0088003147a0e54452401380ae34fc00880f30025015e6a28d430022000c02b8d470af611fc02d8cf500ce326c83f8c3700ef49943678785006a1f3a033c18d01a611fc2bd800309d601dc2af855b0a32020466483630de61e140334081800603d401a8173094206943c08c591a7a3ad41c7812680ef034c3d6878300cf00d4250405b9a86015c6a3847f1a8a15ec001800100b6326c2758067032e33249c9819b0a32077c2ad81590f5630dc76e926480cf015c6a38d451a86016c64d84eb0af60fa4008800306c61bcc70a879d0d9614549328c3702b210bc48f8d49083a1cb4489405b8002054c033405780b633d40d0805702b24bfa02bc00100b633d403b8c9b0342350c0018c3724ca077c36286e90ede0bec664812309ce015a03bc4f72035016e02d8c9b03564c9202dc05b186e017e03580111175016e08f81b1002201540ad88ba806b000422a846300690166195908280af15b428c8003186e4994362876f087e350424991e7241215d200bc57d067a4e1a009c07f26c100466a280111a86004c00b80571a7e3ca4001842f186e4994367878500b209346a087c51be2179422a8d4b09021f3a02cc5810af633d46a384971c0d015e2138012806b4f2463640178022004c6b48d4309aa000c000842f084e30dc69f8f29006649946f893c90d8e35044c68771002d004e6a280111a86135400180011a9221ac00980351ad24acc9e48c6d082a507402c879b0d963b2c61b842902b23ca467a85810b5a015a02cc4e70006300c28885130af603c40fa8d46806b004c00880351a01015e3648df1131a2da45b28015064900d60098d490022350c001800107fe138427183f5187e10a46368c3701923b2c3678785006a1f149bf8d411a96116c3f94035986e000c017886b018e3514601841b0b6a00d49c48d46806b479c44640139a8a00446a1800300ae0164202805b0852004c01a841b00be16042bd8cf523ce351a02fc247127500d66a48d45000650dc19680350176351ca1584eb1935004e39a8013065a237a02dc01100ae01642028d491a8a350c26a8001187e31b42738003180610a461b8ecb0d961e6c2898511002a008c2c0857b117a33d46a380090ae101666a28d43000634fc21c8f291be2350422b89050b0215ec67a8d4703424bfa02bc0110a8a0ffc31780568023109469f805b1a820f5400884d5000600049e48c6d006e117c1f687750d9e3b2c02c405b8022000402d4013800615b4009405b891212e200bc3d507d90046008854508aa13540018001180635141ff8d3f191649649378f290c8e192c32784ab085a10ac8c98c370bea00cc00b81531c3638b467a8d4723f615f49c386c70d961dc43cd83f10046145a00bcc37006635140018c9b2116056c35a93931a8e332427581230dd61bcc3b8879d07e2008c2894011802e33d41ff8c031a7e49bc79484c301f20d0c09e8c9b002201662168c36806b248c55489268023351422a84d500664e1c36286c70dd21dc41f680110f9613ac2b68d46802f35a40018f2d0d6a004e48e8d46800700d467a8017186e347436c80f3033a000c6a1800100b212bc02d801300ee15940b8401380be34e401a8cf5002e30dc68e819d0006350c02c84af0002016c7bf8d35057216446a385792036139c36c801318da030c027814318063324920816b1a8231841a7405b8006350c01a8cf500b216446a384b10af2017c69c8017186e347480d84e70db203cc0ce801318da030c02781431a7a503c8fd82bd00b5019e0ce81de80bf00d467a8017186e34740ce80031a86050c0008059096212bc7a68c3b0006350c01a8cf50b22351c2bc8017186e347480d84e70db203cc0ce801318da030c02781431a7a503c8fd890b00b703a42d98df1199205ac6a04059806a33d400b8c371a3a06740a1800103bd005e0018d43028610cc01a8cf5002e) (ReplayFast.packedGroup 6 0x11c202fc05714ba010452b84ff20be017c53687dd0f2219848a48a7a80bf015c52e804114ae13fc539905f0fbe1e248938a4b124a3f4c468405794e6107453b912b14e6015c536805f083a29dc2d3865f0082295c41087e50fba1efc3108a4b004629ec033850d11a2137453284bf0d6e188c17f89cb0baa10542f185e10462189c7b986f106fe00ac82e84cf2801019e539805714da010452b841d14ee169c3ef86211496150c53d84b10fd21db43d087890fba197c78e8a65115612fc1f486b705fe11c421d8c510a3a05742a383c31d8e06c451f921b0c4628c46da89ca80bf05d4539405780ae29cc3108a4b14ee44ac3f387b70fbe1e240208a5700be0fa4869405f8082295c2848579065e21e202bc04114ae14245398023002a18843428a4b00ae0fa43f387b70082295c28485b114f6016c1978a6480b712fc12a40578082295c2848a730046005434287df0f12188452588ab099616c44678a7a809b088445340418082229c026929114e5013646d804180820ffc48d804c808301041948a6c80ab10ec6e5855714f501360208a6d009a35a42a284b119210136410805714e6008c0208a6d1ad2297402a8a65002a15142d886bb03ca00fc5488a7b011a155ca1a86f08083015c539802300aa299400a804d0d0a1f7c3f387a10f6e0104016c57912c2465493c81bf146200b451f405788160d7453d93a723ae297420586810fba37743ef87a1272e29942ab84c11fe61cf428e405591c2142c62240518d0a3754027c015143d013628180419ad2297201ec043221900d69978a78805f1fac7794017871640f2009c2c7104a346a008c18f0d810016162856c8007006418d8db5011900060008005002234fc0098c9b01e6000c6a18035002e41fc61b804100b631b423f847d00ea010c75993631a8e3504700811509ee0f7c10c888c802f15040af84e51e52406c1e181ab1bc5000e0088d3f000610b461b803300ad000e3638771002234fc0028001085a12c42158c3727923524347803318da000c1e983df082e350422f8e2307dd000e2158d4910d610b40098c9b01e6300c001864f0c922a52001c001000a12c49e48c6d0856352443586cb0e263b742458013193615e4001801719ea4cfc664859b005e13dc7448cbb0cee147a017c0131936001482d82b701e6068c978859b000210ac6a4886b002e33d42168c3709624f2463680c300da013c6a3859d031a1a5435686e10506121c8aa83690fde352a00bc48b033a406c7b286d902a616442ca859708ce13e41cd83488027004469f8d45000a15e40018001002603d46648017186e00cc0178d4300ae1b1436586e90e260d8c6a384b10b224f2467a933f18d900be00b8c37002603d466480111a7e000c601805b24ca12043628d4b0dd217a42738122802f004c002801101f23cf402f4013823e005c664802f002630dc01e807f00d6044a009ccf5002234fc6a280050af2000c00080550026056c3658713267e31b403a80431d664f2408a8c27022500be0088d3f000a0004601802f1a8e164c0d085910b1a350c01a804d186e010402d8c6d09023acc9e48d4b13c6354c2d493630cb611ba026c03d02b2001a017c017199235140028579000613ac1b186f31c2a1e74365851109aa00bc61b8159117500be0088d3f000a000c00092651d96350c63685971d664f244f19362802f01440088d3f1a8a019c6a384eb032e005c9c9820d1e5200bc0ac8c37009a350c23f805a809b083400893931e5200bc0ac8c37000a0d4c28c80011806122c41a804d02360dcc2c7404d856e00142bc8003008601246368d1f00da3b2c06186c523423b942438f77009a352a00bc0671a8e3514275811f002234fc0028579000633d41e1842d186e056c0198013002e1b2c3cd851109aa00bc08a817718be01de02480f080cf047c0088005034e4284295907b1256350479e8519005e019c0ad803d0189019e0088d3f000a15e42c881591a86099461b402f822e0454024871e802700cc9c34011868e00442128d428023004c636802f00220f5c00285790006010422a845b1a8201ec2488df126be000423f84811a8e352c2b085631382108a020c0031d961b3c3c286cb0e26030c0028579094211fc240847d1a8e352c6a090a100f6039c6648d39267e010467a4013800611b46a18429186e033c2218012802300142bc8001002231b49e4846d00ce350a009c46d1a8600049e480050af2033c0094067800610a461b80cf010100460798c9b01ea33240c7806f00a2007c6a280050af2000c0008c030852109461b8d4301863b2c00886c502f61ba467a83630246351c27381a1092e17a405f8d4b056e3b0a02dc0050af2000c03b401388aa11ac24284a08023063c01780c300060044765845508b61b143678d410df21e1496c8519205211ec25340119d96030c618400580b60014000801108d24f22008c011002630dc02fc06b1175004e002842b18da000c76586c50dd2001402d84890002017c0128019004e03cc07a8c9b1992048c2738bd900fe12e400180550026115478d8289045e43c466f405f80222f6403f908280b7016c02f8c6c80b7019c6a4886b0022016c83f8013186e34fc6a083d5000a000c6258ecb0186117c3628f1b20921dbc14485bb0b92347c0248e0103e233d469a817b051a11046648d391a96)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc71e84bf0982219c43980071ca220b207bc06f00e603dc62d87031c8a3484046887a81ef0244428408d912e02440468850819f1884426408d811a01bc038880b18b61c0c76b8ee7019e216c3108837008e2222070c27d1b6a3194294837f1fca1872067c06f00e202344058c5b0e063b5c773850b106d02364498653012201bc036808d100a212c354853b198e497c418881521321d5c3848180811b224c06783750a16011c04688590c422202067c8371126033c070881f15da220a070c89300de220c7b081fb1051035e10190d0819f1aa444140c18c42215a04dc0cf2735025e347860b11110246847889280fb315c6e6815d087609b201bc39b14d1008608f8a6c803f10740108007003e008c03e401f812223b400f840500fe008400c8d69000e2f7455080f10406306c0ed850f006e447c09140918122008403f8019003e101c08980f5000e008c07b8db50135024603f8019003e101c08980f501e603dc00384051ad236d44ea83a5154210a4337407d803e10146b48dc6806f389482c8aa28043007c33884270d19007e03f8019003e012408980f30042057c0f08d69217a00dc216822a806f42f40108019012e1a4c727815f03c210747948d69051237c403e842f0d9226347128c811a1236646d28d8f1b4200dc2c087d680fb35a400f90bd0032012408980f30042057c124402180fe057c00c801f0092044c07a80210e5e025c00380cd079e36d4513402185ea3ca400c801f053a095c024815f1ad2078403f81131be203cc8f98deb1541007e04b86931c9e35a407890bd1b8d00667de801f1e5235a420a941d0b72006200fc3f5021a35a408380cf003e25f401580790041007e1fa8d690012195c13d86f10c3e008422783990cea08e200cc27b0041001e00f8315062e0064003807b07be00aa003c007003e193430f807900320c5418b802b25de108421840078032007c18b8006809701ec1ac40199ad2012c00c801f0092193480a88f08043186c010861e803f401c00f85ab019e130c025804924de0064478401f898604d400884e50d26007c62e867901ad007e80380110b560c5c261926f1e5204d433c8df12006125c0af8025003e009ca0e81e10122187403e81ad1efe01a41154091a10e0d2a00cc0970d26393a008c679084e004426780910852106400c807f022e138c0608317003e038412092be818304d433c80f50022490400c807f022e0ffc6f8801f0bb6109c95a84cf012213ec012841d01824adc13140c18cf203d49208135062e00241a6834b1c0a33ac30e4011826a19e421480250832133c27d801901ea041403f81170cae0ffc2718405256e002409c917d05d619e409a8317069606b407684e7073648047b8922f0c2e03042528d05185e33040088c928273006409a842900fe045c20283ff18462a82082c01900fe045c1ff840501e245f46e340958822025203ec135062e3b8a00cc3172352006409a8419003e0c5c125807d1c264aac1cd8a5e80fb006403e86550b9e480203ec135003e009420e8019049619e421393470852133c20c84fb0272009ca0e8105028603d418b92b726ca20f48ef82410512002422a837f035a06c4623833b002a00d44de83270e821d9c6da807d076a2b8209cc20300330c5c09a8ee3004e00641548025003e19e41408497084e10a40d68b39017e03941344127956a19b45dd41238c422b1a090c07f01cd00e601c804e823f388458341198b56186c45885ed047504560e781308207005434041019c7a1f84881825b0d0100ee1c2803a81ff4a1c516907081fb070c1e640fb8cc6461a023d0c5008d03e686288be81d716e425a405981ee0162074d353115d039e0168a7881c74acc13940e18d5a0b0a06fc043195d037692c858a81b713fc7db40d782be0d92069c5b70825033e2d888a08193285c31c91b0818b3ed43fa85c11e1502f63318d770716080c30286bc816b005477d40b382c2391c77340ab8aca1afa052c375016501567288a74808f0154023404f87fe35a42588f3d009e4edc2628eb31dda2502051cbe7070e2d2a04dc40f1379023629d8f84810b139432784c7061e5072041c03f0c96405201ecffd098a00f496340818126008a03ac4050a82012401f40678cca40f202fc9c1250d015e2199072809f3cb4256404d8a5e1c8a020c50d1fa900b60168051009a4a4c02080bc809b4a440164041887629ec32e805114620134532804114ae25840b08c510f461e9c3f087590d023bbc027405180a2113401640518082295c02b850d11a201440168915114d015e026802d0082015c00a835d23a60fa474388aa80af010402686850fbe1e244384051805a16ac0208a57009a29945368b5900a2016c53d40558b564e6c10d822d26761144015404d805a0154026929280ab010402b8a6d08960154016889f0c4e16ac9cc853f0caa295c4108a7b272e0fa420683fb0b7e29742659233075a3dbc33a88410ca23eac10b4057805a112ca1f4055805a0104a1f8b58805b00b402f8a3f14e6015c52e804114ae13fc82f87df0f12449c52587e70f6e258426f83e900aa29b426c87d480ab29cc02b8a5d0082295c27f905f0fbe1e2426f83e9005a449c52584b11c7100b6539805714ba010452b84ff20be1f7c3c491271496008c3f387b70f42299445583e9005a29b42a184b100aa) (ReplayFast.packedGroup 6 0x2fe40008be91802304c06581890062029c16082c9180a306477586151c0a30446078bfb08b234ea06ec6970d22167444686b307b502e631e8643069238ea02ec0b90302050c038805b00d6094c12c8be9000230040f3803100ba1b1475680dd181617bc80d8bf281bb039431f82d11f36479439c871c817306040ec81cf0c7a0ef40a1807100b61a5c3218641181610bc5f4825304b20d240008c0103ce00c402e86c51d5a17bc5f98f6b07c615b40328c1480e319640388657022d01c603880bb016218fc448407180e218fc05c930d05fa02e403586970d22266c0e8920911b102e605c899b01ba016c32a863f0c82226c3098ba881bb02e402d8575182902e6038805b0d2e18f432186530c8202e406e90e3025e305c1a58015035a042c5d18c1481bb02b405c807100b61a5c32a86530c8203740cf8f99106a14cc1a880de81bb01c4035805b174a037206fc6550c861a643298c0b182a48dc0fc40dd9816195432186990ca6056c0d1836b03f101c6035805b0d321a4406e897f039e0f2c1ce83eb00e103761798697017603746f28b7e81bb016c20d86970c821f1424b853117523052038c2f5075e050c02d86970d321a44320897f039e0f2c9ce81a50a6601945ff8bed17ee382406f8bf080cb1954329835080b7107405f805b00ca01c408a818104ba04c406e80e503c503760c081310cae196434b8b39086a4d8c06e86550ca6371a08ac05b04b201940bf81150326063a08ac6970d224c5c98e407180b60964032817f04ba094c34880bf00e203c4a229317032637da038c643022a46a40388c12822b195c2fb8655004630040008be9024a00c40f387df0e82304c4eb8aab00ba394410840bf8c7e48b2038c657122d019632b8659022e016c179825d04a6096408a8fbd0832019202dc6550ca6016c42f8c1700b602fc3298be10c861a6409b8f7b1816387c03880010bbe306424c8df2826f194c5f0863f017202ec6f98c190bbe05f400040bf832a0bc417b818b1f8218f43218641083202fc09b932726d642141a541958caa194c02d8f8e8317062c0c0419385ee0bc4989418f8d2e1a446fb83da831718fc990930d08323d346f9861a8303195c32c811680b7016c0c0818b0cae194c32c81250fbe039c1df8b968317016c32a8bda8303195400a802317b5016e31f922d1a1a3f040c08c17002a373c02d80010bbe306202dc6550cae194c3d98015261e18fc91686970d2218cc7a98495017616848068bc3179e016c0ac418983ce345c3f641818bf2305a0bfc6991f924d0a098d317026105ee13b922d056105de0118bce82e7040c3ef8741005a3bcc2f9417180fe43a4016413f9076189409f416b844e4a4a0b2c319115905660118ac50d0619f41bb8509179d054e4fb86231725053e39f9102828301fc016413f88120e5a08dcb39023504f60ed8ef302a904ee07882030e82076c7798b0c827303c410181db223e048e0918aa2826b2a7c0358b3881b7270c06d89c4824b040c6db411f8372058410a411981664a4a081c0151df604648ea81028233040c32f80151df610745f1400b8016357a084c00b0e75041e0059022820b002c37340f780161b9206bc00b0d61033e24d939c818b1d641ab40c1908a4e7205ac38d061219a425e85531dea13f406240a1977e027e89a8b84813b01fc52340979406188c5e1408d84e2372203cc3271f2e3b42039c2d700f240041054071859e373c188406d8cd242aa006c27d021236d2005c08d00da1f7c05a882900da1fd43ef808d00e2198c3408897071643f484f8627001617742ef8073251a373c000400b80da1f7c038808d1baa1d9c3a5800d0016028404e809f0c5a1f1c75a8ee1046a0cd4275859f024901ce046806d0fbe198c340874b2256177c6e4809680df080c0784047808e448a036c06f0e0a01b40604071811a033c0388889016a008a038c08d019e01c443d80731df6225a039c07f103e02340378073002a18141ae88290406088440891030c4a1cfc42d8e450816041204bc07f103501c604680f71052198c4288023111219540388371019e19ec4418ded0d061a0440185090b5a218a038c07f012e023407b802300de01c4444883701ae4a4a07bc0cf011a02d605a8896819f21443ef8753019e023433e8889010220dc84c8120819f01fc3ef87410256207c72888288183060440540b384060c9a04bc02d0119024613e83d1023102360488851012e0234408409780fe207c04b88831126188c0598609111102ce414880b18b61c243b587071c7a06fc23a9102812f224c3118096811b0234037807300da02cc43f880d0182033c43340c181662034046887f00de01cc036801f10e6130408f8522816703dc441889311ce224c354880b011a024403780710166211c43a80c10d360dec1ba8009103220cc43483870cce25c41ad88010a8e3d8446c83a51256334a060c08d112628e406040b391261aa4405865300de01cc03681070166188443680090d3a150443080cf823e3142059c8930122033c03780730a4a1e943fc8557098201c4059909f233e32241bf8627149e3d84413410780de01b4083811f8f4e1c2c0c0410780de01cc6288525020e0024437410791261aa4329869d1472150442a410598a2218a07bc80b01220234037807300da01fc07b887f10a6208c62d81bf0e0e)) (q (ReplayFast.packedGroup 6 0x2f2202ec06500fe299402e916f178d01760288f6100ba2f2c1d2866517862ae457f88b90b4e0e041dc909d0c761fec5d08d8309d21a92032c3f900a1014e03a892f00a60194081809d00ce1f7c5e183bf1709019e032801500a601e4101929280cb01440338053122a019204ec07f013e008c08187df013a03c41019053148d027604e80b710fa136a05bc075125d027603a892f016e027c01183150b76027404b40b795fe014c04f802302061f7c3a08ef3060601745e58b3701431fa43b687df0ea6486c787936723f1027e03f8a65013e0284a1280a100a201d4078822d043621f42bb892e81431e4c03a82d3125d027e04b806700ea24b443b93af09b60c5408187e9013a0ee457e409d923609e203ac05100fe050c04f809d01421f8c078820300ea019c53090df0205028604f805323122e1204ec08d013e2f2c03f814300a2008c08187df0fd21c143b680b712b606dca118a2b013a1f8c52885d7030614340ae80a0813b027405bc09f0046040c3ef874100fe050c0289189064e080c07887e31709027e04f8bc8814f06440c140a180ba01fc51d8f970d061fa43b683b506fe3c7c8838299143640cc4e3409f9352023402880531ec22f2c8b28ab88133034406b405180a22efc03f8a6515fe017459b89a9037e3ffc5e5405180a22efa046c05d166d01464d4805100fe299402e8b3714320e2c5e54051957201448be8bc880a3023404b803100ba19f4357808d00fe331c9d78bbf00a2151404f408d80fe29945e5805d135202845df81030fce1edc59b85ab037e45847678ba080e300c4a10405d80ba423c5e480151796023403f807114c90236049805c80e343e457f405da11e01745e4806780462f0a02ed08f1792014c02e806581e2080c55c932b0bee4a3c3c9405d80a62ae402e840106b90176180829e80a701fc5324035816e2652017c0f10406040c3ee8ddd0fbe1e843a0802f02220d1421b882b0c721304522402f86ea1afc13e88f307420e7c0138eb0804b16e40128285063205949cc912080170cc4011800b1689005e03f8a7480170cc40118bdf0cc60e2c01a800b0d020e9c82e8cab0fba1fa4243818d0e921db41d982bf01a2014a005c331004601fc02e91c10ed21f846ea874d0ece1d043b28663002e189c81f8035071619f44da8887005e2f6c0739287060245946bb83071b9203ec5058339040e081416481970dde002a02ec035071601746ea8527219e441c3ee82bf031a121c068874900a7014c316405d80ba17dc198802300fe00d41c586630cfa221c5ed80e7141616c418082e305ca019411880670c4e47645d683390e4a053a033c07f0cfa039c14b8e5480bb0b8403f80350662008c33e802f17b603fc07340538ec61ebc082810700a60cd201ac5dd0716198c33e807f00ba005c8e087690fc21d3477d85df1b9200d202ec07f0662008c331867d110e26d4073805d0d021f7c3a0806680bb0c041c5866300e2177c31586291b920c143a581bb03661d0402e407187163e743fa874100fe019e33e8e5101cd01768b680d6805f275433e80e7161a22e40338ac70cfa039c5a289d50cba00bc81e805d011900be33e89d5168a039c5868ac7117200bc443865d05c60b94032805d15ea43cc3fa828b11fd0176118867d13aa2d140738b0d158e00bc5ed85b1134617dc31391d900ba1cfc3928a8880cb0f841828337090e18b40c687af01ed00be32e85f700ca0b8417280a7017202640178dc880cf2b1c4438b4500e202fc032c0670766177c03240bf8cba17dc17080a7057202e41f08305066e121c068818d01ad02e62fb82310bbe098410190f2814f37648f1875504061d348c1826080e319745ed85b100e2029c22940a9890e0422053c26b0c36189c879873307c101c632e903d0d861d4481f848703d209ba032c7690e9a372202ec0e7175a2b1c45c833880b703540e0858880672c8c87e8b788063032c329865901ce016c0198be918120174018865504be099c10185f70c0e000415d818102863cbc36286cd1d5a1ae417487b5265608cc0928e7103d9017602d8c06806300cc608805d00b600cc5f48c0904d217dc02d8c071802019414b87ed0d9e1e14018805b180e195479980a7057e0af425183a728950196600805b180e1fb4367878500621954329865901ce2f741048f33014e1884251405d97d20194019805b00e2301c1278c1700ba09040f7805b181202a414486590caa194c01a82030c7e1ecc686827d04d60a8c58a8bef23c60bbc97340a98ca619545ee86970cae196495b909b181a11e4166407180ca18fc6e792bd0c35019603285e7182d019602d8c0700ca0afc2f88c1880cb01c4019823f048a196402d8c090bee195413480a90f721cdc03282e8815317742fe80230bf501c65f5886b00661a5c34886530cae107420d81af0e561664986824280bb18fc00a81b50d1500ce019842b00b609a2019c033084a3032019c05d00b6195432c8c0717d2306415f80330856099c0f78f3300cb0a242de405d80b610ac13382dd0be202a202dcfc100e2094c032805d0302016c34c8691019633840c0805d019601c412c80bf00ca288c05c40cb80d6060205fc60700e1019605f807104b2094c303818100d6017402d80dd00b61a5c320815b017206ac0d181a9025e14cc03280de8173016c71d80b90662) (ReplayFast.packedGroup 6 0x4672006c313268a01dc006405b8a8213c2029c02300b6014c030806f007a0552037c65d0022040c3ee8ddd0fbe1e8401e83130d7e09f46da837f02ba176415286270a8e1bc430e843b18a20144070816f01e21e1c11483bf11b5018601e890080b701fc1a981030fbe1d0401e85bb00de04f2029c3a3007b0044029850b1f7a100c225803d0f2e30e2029c02302061f7c3a0814106460bfc028801b0022414c71087890b9649243188af2808312c42a18449118900f613d93bc8023188c008807f0046040c3ef874101024b3201bc53100a100d683e80508023188c2dd83ab0046040c2dd807f002205cc2f988e100a62852008c02302061fa43b687e70f6e00542dd8623006e004409483ab0d56203c833850f1d02016c673901308fe0af40cc80d6802300dc2dd80110bd6188401181030fd21db43ef87050c46277c4a683b5076e0af403f8a6d014e414a008c023062600dc0308679006a3e440af8011022600f478c8566806b00d4028802302061f7c3c480370b76188c355804113ed00d603080372482057478e802302061f7c38285bb0c420dbc45985d70069018603f80610046040c3ef874111c2006c05980f080c3188c03f82250046040c3ef8015077e036a01bc037044a008c03080f11f7a03ac26d406180c2006c0e2406180fe008c10181030fbe00dc3119053138500de01181030fbe1e243a088650281009e33e813e8033477c003c0190266001c08187dd1bba009c1898e1306fe00dc73a85471c162f9412081d900c2075c0e8841905aa343201bc019000e009c1898e1306fe01fc0ec81030fd21db40d883b51486001c0ec8019004e0c4c709837f02061f7c3a0801503620c8c1938637040632ac0788b4700360efc5954027826607640e883a9200616342c9807f06fa00e2003c01900e2009c4d58007011a03640728686800f009c4cc801900fe001c8f2883d2106009c00c899923ca04cc9d48071001203c461581e3034234b2013c0190aa201c4013821f05ea03c40458816804f075400c808302660254013936d083200da04ac019010600ac0e781d5279a107a041c07f000e061a038c07f000e006408187df0e0a06c403885472146014404188a9012a15345368507135902564ed8a748107040c3ef87890c46020c2a685c313f5020e08180950fbd01c60d88019000e040c3f387b70fbe1d0438280831152025c0388a6d135a0c9c14d8182812f1c144d0850714a9020e08187e70f6e1f7c3118083012b29b41df8b8e8107180c2c240718a121612003c019026619e400392ef098606848c8810f02a235a407840198032076401180708033020c00c80858036226a041c02300fe29cc011807f15ca008c55f8a6d1ca241643a387e9083a056203ec6af007101ce527827d0c3a0be415740698982453464487f502ba1e840b1826c80cf29ec4a38ad1177223545cd403180624dda02ac0312289013e0188e18807f00c47ba403d80620f7201cc0310d3900b601886508037006c3a786472085006e03f804f003635a401c803f00462d3c796802d174e01fc02883ff0a8a0d4434187df0e821e8401e404f805a0ffc2a2808309c900fe6b48039005a251401f8f2d00a22c544de8bd5023e2eda016c02d003600e402a802307fe04340278383087600fc2a284e509763cb40288d6901d20d4428e87a31c7a4472016c055021e00b202ac0e91f1e013e2a283ff24b2136c01c8d6900363cb41ff85af021e1514272864b097609ec378861f0c4e10ec1a88051009e049c28e87a50ff21a845f3404f80a2008c0b4851d0f461e9471e87f920a2015201fcf2d07fe00fc0278f3d12360dd40f28c87099201a4237403f9e5a35a42b683ff0a8a49640338ba301d200fc03984db190e3e3a039c09503c2341a01fc07f007d01a62a29259004a13b201fc54506e203a403383ff00d200fc024804321963e3a034c54507fe4964796808480cf00c42a283ff1e5a006c6b4802300ce40248bb800b03fe25b455f8ab1153206fc46940678d2a006c011854507fe49647968d69004a136c8bb87d900a215140ff8ba700ce1f7c3a087a100fe00f65d382ab1c6a1274238843b0a3a372c31c8a5b24ea2482014d3eb1c8601f2002c4970009006e00d81030fce1edc3ef8741002a15141ff925900fe35a4039849d096612ac2588069007a00a404b80510156027403f8020813b243445182470b11025e00d80730962127446381030fce1edc2a283ff24b201fc6b480290bd60b6c2c4850f0d5501ce6b483ff0a8a11c4224925907ce025c0398c90812f010c6f04073806235a41ff86071a0219dc12284ee803701fc1ff8069007a01a400d807f07fe15146b48073008600fa039c7c508ed006e018807f00d2006c5be8d690a8a0ffc92c802922fa0cc42ee85b10cee091435d85210fc615b45d18049008602540f08c3319f633cc63580c3046d01a62a283ff24b201ac2c1810d09b6139448d8069047a055c8fd908b1d660e0c1f384451c5a01cc30d406987fe35a403484b32872153a046d3450aca4fda023c313008d01e629f805080eb470421e407180162b1a033ce6915b501960f58739190605ec319405d86020e2c3a1405386060282028c053012e01441fc806680a7014c028805d0d522f2202ec0531792014402e807100ca4eba02ec08d00a601745e4406780a6))) (q (q (ReplayFast.packedGroup 6 0x28ba012c00b002a005c0138a2900f20204051803101320474053400b919a00940498053002e23bc011807f01ce009c71087450e1200ac037800b22ce01e404080b88057009c0498017001a00648ef803b036201e404080a3014e0574474402580fe00a44668053001a001c0738027077e1d9c01283b5036200fc25880030786005c04b816115b900961bf86bf00c2005a010c08100c21abc56e809700a10076011802f001a01fc3c780e68023023405380830055000e00183131b6a00749dd80f50092004200ec01d000500461898db504fa0dd48aa91251f7a1b7c04d8d0d009a004200ec3131b6a09f41ba91551f7a03d403b804300561b7c0128d0d0cee00b2001c003003a472c13e8fbd06ea011c83889c9008a00943dd917b004200aa023c003008e3c14150805480070074001827d27761a1c7bd805913f1007613e837512c6293c403836d0c221254032827d100e0c6418d8a4f12c612541ba836d1f7a01c402f80a1003a022c025401d811e007447d405f84fa201c18d8a4f12c612541ba836d00be4b446f980a3139101c613e880706360dd41b6808712c5000e13e8fbd06ea01d4326831b0c3e01c41b680910006021e056808725a2027c8bd409184fa193430d873900cb3ef41ba86871be60bdc032864d04fa187c02f8333014101c613e80750c9a187c7de8375239605344838035000601941994003800601c203ac27d06ea029463289f9015e3dec16f89c90d0e1874001c4490005011e090831f00ea011c00c803301ce0dd413e807501224c2405e80290c4e080c72a80148173057405180a6810b2dbc05c401f803e006c02d8843003e021205ed0b505660ab417b8c3e811b023404f80a6817323b445d40b7918e22ea059c5050aa60e2c06440ab80360152028c15d0a660142054c53500a1029e29b80508147112c02840a182da014204fc45100a102762b18050813315ac02840978ac2014204ac16f00a1023626880508107134c02840818996014203dc1f700f5017e732805e80fb4d1c071407b847a05e203bc375111501d686283d080e344dc111400386ea009403d808b005603d40014007800e2f72037c0071289018600380a280bb001c5f0405b800e0a4a02ac0071b8d014e0038f8e807f001c858403d800e387a019c007112900be0038bb68053001c5a54027800e26f2011c00717a900660038be6802f001c58a4015800e2b3a006c0071731002e00383bb1289001e00580070036231c44d400b80fe003400b80f10442008c005810302761f7a005c015002e03c4110800b0031008e01380070a7a00a42db8015002e03c41108023000e007c005807f005e05a2014c051002a005c0788221001a008c13e8375000e007c005821f130e0dfc5738c1b0052435c5d7402780460dd400a867d00f9008e00b80f1043e084c003807f0a823ef42238b211a6e008607a8db4802f006c00340158046008400388ed004200340038027003e00545d380331592005a00ac007003603c410f821305ea00541b886871f9a0de46e980cd018d00ce003801b01e2080c03f800d02d21f645d386830fbe1f9c3a087b7055624fc029803c804f024c00ac0150047231c0034015802a00860428006802b001c00a801b001a4a4403f8021003e23b45d38138804300540038fbd00360bd40788213043e111c06683cf039e4a7c25240158282040c3ef87411c4204ac01f4007800e4a4400a800d127e05048c48022802b001c9488014803300340914015804e005400c800716de050489a8176803301fc0038b6f0282040c04987df0e8244d40104015801600345638027003200540a0800d16d619fa013c007001a4a445c94023801a2e4a003c00700aa009c0a080072526080c88187450e1200cc4668509004626bc02d80230cfa04b431288c080b74314306872d07ee233409a81b116ce4d345034033800e009c9498203223e0502013c05b000e009c1ae83e90046005401987450e8e1e343f492070a1227444668a048067001c013860504060c9c0a04027800e4a4c003803300b6040c3ef87890e82008c0a0820301f245dc46683e9064218e401384d680672ab400392930406008c0a09135064e43dc5614023800e00cc095806f000e00cc9498203218a018432e805b028201741ae8abb119a0fdc011821c80bb001c949820326560502019c06100663bec3ef8741000e04640a04033800e01840a080150c0a080c01989e113a6203c72a80bd242201748cc8487057e065c04c4033800e0054019806f919a10f2019c06100b6001c1ae83e90282005430282030cba2aec93586250bee45640b581010ed21fdc4668a67164601d401980ed1fea48448cc82bf0151018600388cd1011016e0038055919a11ca003c00702a500e62a18038800f05c444d867d0ade0154003806b00fe0ca408d400780aa13fc0068007175901560b8850d0d55014e00685a3136900fe0068b0c805b00b439c939b07ca0dd49cd827d00a900f68818a5a80634bdc028402383b204d2006c6210019004601f8030801b00f4006801101022c8a008c03d0cfa2bac0088120801b003401e8b78802300f401180f1037a040a006c175001a050477d830301424782006c00d007a2baa006c175007a014c008801f04fa008c18986bf1b6a0dfc15283a70c4e1bc4641861d0c96016c006805121ae) (ReplayFast.packedGroup 5 0x2aca00dc07f242a019a007c0090072003c01c800b003a006c0208ca2803b0084024806b001601fc21280198ad2337a001c003003a00ac01080390c8a01342e98f350032002c05b4019951e014402b40179286006400b405180324632001c6090005013e00c80c0809b1a9c001404b803201ea024d2b30005011e37b8002808b00644224043803215ca020c019135500fe00c88d6807b006459d403b8032433201cc68f000500d66fe800280670064598403180322caa017c019074900ae34680028053006459f401f8032152a007c01903c1001e00180191932002c0f08003000e45f400f40078006003c015806319321bdc005800700fe0254089401f8032002c00f88d706a9003e001800f19321bdc0058007006a00a2007c0030032340c017802b19321bdc0058007003e4e742ba8d81030a069c0d58cd7195a03bc01688d706a6059c37e8701001e1ae4000825105da35aa017c00322fa00640018c990dee002c00f88451b02074c4d988f5092e367a016d17d000500ae0018c990dee002c0038026805301fc0058116804f000c30786f722de1a346fe832d0c8e1f1434980368017000c30786f700d645bca1b80b1017601f2003c01f0016001a00fc003003e31240a186f7004e00a465681491b3900a6001917d131d009e00f8c49004e340a00fc00300fe00a468181431b3a051c65680f3205e007c8be92c48053000c64c801902860782013c14b1b39009621284e4804732640014021a2de000a00ec60b000500668478002802f000c5f18b491762154c07e80b30cce2c4c56586730d121a54447837f285a397200acda70afa36aa005c00b125224f2005c557001500462828501171d0036069937e8017153448f40098c1e000a003c1451b3d000e00188c70155000e001805b00064a4402a400380122334003800d005e014c00c8021002a000c00b801d0a86013c00880610015000e04980028023233400380a300f20024017866700a60034019804f008217540018029002e0e1c01380110c4e1a8c8dc87f5036e0efc037821901cd004601986f11ece0042010c02f0032199c25e8033004201e40518023009e12c40018e0d0052005c0448309004a309430e805d04d6031433540258612189c87e806d0fea05743e980a90b4a02742d4861e8047028c03c8019005e008c05a8017000601cc9cd89630c96033c01b4021866200640108023016a005c00180690c4e01ca010c0190a86013c001803d002e002e4098026801301fc07388cd00a600240058015004a150c0428039000600a400b802712d60082012c019119a014c01984150046009413e800305f20bd4343808b0832)) (q (ReplayFast.packedGroup 3 0x2f5c560807f14da24e48b289ae800300b4004849d000a003400880350d2a003c01080131a1e011437d80170002177c00a8d0a802f00bc02593fa802300b424e800b2592008c0278005001e360c67f92031952051c49c400d8012008c24e800b0042005c5e94005801a00141bf80090056192401a8695005a12740058023004200441b48dcf08521f6c13390e1003d00460a2803b007e010c2a485051b450036002849d0852009a002c0090056191c01a8693004600843e2800d000a00da006c009005a127400580350d2600843e284710056003432384e506fe008c001814500360dfc03f80671afa420400880330716) (q (ReplayFast.packedGroup 2 0x6004802b0c8e00d434980470002001c00180251701000e004802b0c9200d434a802d0046011c0008007000601fc0028b8f001600346d4848d009e239401e8d86801b00c45cd8aad14ae4c645c9400b8aa62e6a002c0090056191c01a8693000200940034001808e008c0008029005a127400580230002) (ReplayFast.packedGroup 1 0xc00084d51175000e00084d5001e01fc0358b3926c2000426a8009008e008403f806b0031)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29741 : (runProg 6 (evenMask 217) (s29741,get4 s29741 0) p29741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h100 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29741 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4019,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,Z5286,Z859,Z859⟩,⟨(R u100 Z1750 100),(R (R Z6362 u28 28) u92 92),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u100 Z2695 100)⟩,⟨⟨Z268,Z4651,Z268,Z268⟩,⟨(R u117 Z1062 117),Z5420,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1987 7),(R (R Z6999 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4837 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5564,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2246,(R (R Z7447 u28 28) u92 92),Z2246,Z2246⟩,Z3447⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),(R Z4981 u78 78),(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1554,(R (R Z5758 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2472,(R (R Z7736 u28 28) u92 92),Z2472,Z2472⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4304 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),Z5325,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1805 99),Z6753,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u7 Z310 7),(R Z4741 u78 78),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1105,Z5457,Z1105,Z1105⟩,⟨(R Z2052 u36 36),(R Z7234 u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z503,Z4870,Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5603,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7495,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u71 Z740 71),(R Z5015 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1591,(R (R Z5793 u56 56) u120 120),Z1591,Z1591⟩,⟨(R Z2505 u108 108),(R (R Z7761 u28 28) u92 92),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4420 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z5350,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1894 u53 53),(R Z6835 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2952 121)⟩,⟨⟨Z334,Z4782,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5491 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R (R Z7297 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3339⟩,⟨⟨(R Z545 u67 67),(R Z4893 u127 127),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨(R u126 Z2386 126),(R (R Z7591 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3564⟩,⟨⟨Z776,(R (R Z5056 u78 78) u127 127),Z776,Z776⟩,⟨Z1642,Z5821,Z1642,Z1642⟩,⟨(R u54 Z2566 54),(R Z7839 u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3795⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4567,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5391,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u54 Z1934 54),Z6911,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z366 71),Z4811,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,Z5519,Z1182,Z1182⟩,⟨(R u74 Z2171 74),(R Z7366 u108 108),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3385⟩,⟨⟨Z609,(R (R (R Z4949 u56 56) u78 78) u120 120),Z609,Z609⟩,⟨Z1484,Z5726,Z1484,Z1484⟩,⟨Z2428,(R Z7656 u108 108),Z2428,Z2428⟩,Z3611⟩,⟨⟨(R Z807 u78 78),(R (R Z5244 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R Z5866 u56 56) u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R Z2634 u35 35),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4100 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z5296,Z882,Z882⟩,⟨(R u100 Z1754 100),Z6514,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u100 Z2706 100)⟩,⟨⟨Z289,(R (R Z4683 u56 56) u120 120),Z289,Z289⟩,⟨Z1076,Z5425,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z7026,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3119 u92 92)⟩,⟨⟨(R u74 Z476 74),(R (R Z4856 u56 56) u120 120),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u57 Z1248 57),Z5570,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R (R Z7451 u28 28) u92 92),Z2254,Z2254⟩,Z3456⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,(R Z5767 u127 127),Z1558,Z1558⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7742 u28 28) u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4359 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z5330,Z907,Z907⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6773,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,Z2842⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4748 u56 56) u78 78) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,Z5466,Z1116,Z1116⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z7248 u28 28) u92 92),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u126 Z3302 126)⟩,⟨⟨Z519,(R Z4875 u127 127),Z519,Z519⟩,⟨(R u74 Z1320 74),Z5610,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2330,(R (R Z7528 u28 28) u92 92),Z2330,Z2330⟩,Z3519⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),(R (R Z5799 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),(R (R Z7766 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3750⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4441,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z969 u67 67),Z5366,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u117 Z1903 117),(R (R Z6843 u28 28) u92 92),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z338 7),Z4788,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5498 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3353⟩,⟨⟨Z555,(R Z4903 u127 127),Z555,Z555⟩,⟨(R Z1389 u92 92),(R (R Z5644 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2402,(R (R Z7595 u28 28) u92 92),Z2402,Z2402⟩,Z3572⟩,⟨⟨Z780,Z5202,Z780,Z780⟩,⟨(R Z1654 u92 92),(R (R Z5835 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2576,(R Z7849 u108 108),Z2576,Z2576⟩,Z3823⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4591,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5396 u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1954,Z6930,Z1954,Z1954⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z370 71),Z4818,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5536,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2190,(R Z7384 u108 108),Z2190,Z2190⟩,Z3422⟩,⟨⟨Z637,(R Z4953 u78 78),Z637,Z637⟩,⟨(R Z1495 u125 125),Z5736,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2438,(R (R Z7691 u28 28) u92 92),Z2438,Z2438⟩,Z3616⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R (R Z5990 u28 28) u92 92),Z1712,Z1712⟩,(R u99 Z2651 99),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4243 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z888 u20 20),(R (R Z5304 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1763,(R (R Z6550 u28 28) u92 92),Z1763,Z1763⟩,(R u117 Z2757 117)⟩,⟨⟨Z296,(R (R Z4700 u56 56) u120 120),Z296,Z296⟩,⟨Z1082,Z5433,Z1082,Z1082⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7184 u108 108),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u74 Z486 74),Z4861,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1271 121),(R Z5576 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2264 u36 36),(R Z7457 u108 108),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3471⟩,⟨⟨(R u7 Z719 7),(R Z5003 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,Z5772,Z1574,Z1574⟩,⟨Z2489,(R (R Z7747 u28 28) u92 92),Z2489,Z2489⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4371,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5337 u56 56) u120 120),Z917,Z917⟩,⟨(R u100 Z1856 100),Z6787,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z322 71),Z4770,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),Z5475,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u100 Z2067 100),(R (R Z7254 u28 28) u92 92),(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3318⟩,⟨⟨Z526,Z4881,Z526,Z526⟩,⟨Z1341,(R (R Z5622 u56 56) u120 120),Z1341,Z1341⟩,⟨(R Z2342 u125 125),(R Z7553 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3525⟩,⟨⟨Z758,(R Z5040 u78 78),Z758,Z758⟩,⟨Z1614,(R (R Z5808 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7772 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4459 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z5374,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1914 117),Z6850,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z342 7),(R (R Z4796 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R Z7349 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3372⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z4937 u78 78),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1393,Z5708,Z1393,Z1393⟩,⟨Z2406,(R Z7619 u108 108),Z2406,Z2406⟩,Z3589⟩,⟨⟨Z791,Z5215,Z791,Z791⟩,⟨(R Z1658 u92 92),(R Z5842 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2602,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4616,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u53 53),Z5403,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1971 u118 118),Z6986,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z402 1),Z4827,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),Z5545,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2215 u35 35),Z7405,(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3428⟩,⟨⟨(R Z646 u78 78),(R Z4964 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u126 Z1530 126),(R Z5742 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2450 u127 127),Z7699,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3633⟩,⟨⟨(R u65 Z843 65),Z5268,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u36 36),Z6090,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R u99 Z2658 99),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4283,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5316,Z895,Z895⟩,⟨(R u100 (R u99 Z1796 99) 100),(R (R Z6566 u28 28) u92 92),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z305 7),(R Z4734 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1092 54),Z5437,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7211 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u74 Z490 74),Z4866,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R u121 Z1279 121),(R Z5586 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z7481,Z2295,Z2295⟩,Z3495⟩,⟨⟨(R u7 Z725 7),(R Z5010 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,(R (R Z5786 u56 56) u120 120),Z1582,Z1582⟩,⟨(R Z2501 u108 108),(R (R Z7757 u28 28) u92 92),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4412 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5342,Z943,Z943⟩,⟨(R (R u100 Z1870 100) u108 108),Z6812,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z330 71),Z4776,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5485 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R Z7279 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3326⟩,⟨⟨(R Z540 u67 67),(R (R Z4886 u56 56) u120 120),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1364 u28 28),Z5630,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R (R Z7578 u28 28) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3548⟩,⟨⟨Z771,(R (R (R Z5048 u56 56) u78 78) u120 120),Z771,Z771⟩,⟨Z1634,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1634,Z1634⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7788,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4527,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1009 84),(R Z5381 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u54 Z1927 54),(R Z6870 u108 108),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z362 71),Z4800,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z5512,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z7358 u28 28) u92 92) u108 108),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u74 Z583 74),(R Z4942 u78 78),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5716 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2415,(R (R Z7646 u28 28) u92 92),Z2415,Z2415⟩,Z3596⟩,⟨⟨Z803,(R (R Z5232 u56 56) u120 120),Z803,Z803⟩,⟨(R u65 Z1692 65),(R Z5852 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2611 u118 118),Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4637 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R (R Z5415 u56 56) u120 120),Z1054,Z1054⟩,⟨(R Z1976 u118 118),(R (R Z6995 u28 28) u92 92),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4831,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1222,(R (R Z5556 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u99 Z2235 99),Z7418,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3441⟩,⟨⟨Z651,(R Z4969 u78 78),Z651,Z651⟩,⟨(R u126 Z1541 126),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,(R Z7723 u108 108),Z2454,Z2454⟩,Z3663⟩,⟨⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R (R Z6310 u28 28) u92 92),Z1743,Z1743⟩,Z2668,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4039 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5289 u56 56) u120 120),Z864,Z864⟩,⟨(R u100 Z1751 100),(R (R Z6410 u28 28) u92 92),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u84 Z2696 84)⟩,⟨⟨Z269,(R (R Z4663 u56 56) u120 120),Z269,Z269⟩,⟨(R u117 Z1064 117),Z5421,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1992 7),Z7003,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4849,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5565 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R (R Z7448 u28 28) u92 92),Z2248,Z2248⟩,Z3451⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),(R Z4982 u78 78),(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1555,Z5759,Z1555,Z1555⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z7737 u28 28) u92 92) u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4311 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z5326 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z6754 u28 28) u92 92),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u7 Z314 7),(R Z4742 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5458,Z1108,Z1108⟩,⟨(R (R Z2053 u36 36) u56 56),Z7236,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z514,Z4871,Z514,Z514⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R Z5605 u56 56) u120 120),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7518 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,Z5794,Z1600,Z1600⟩,⟨(R Z2506 u108 108),(R (R (R Z7763 u28 28) u92 92) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3737⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4428,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z950 84),(R Z5351 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1899,Z6838,Z1899,Z1899⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z335 7),(R Z4783 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5493 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z7301,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3341⟩,⟨⟨Z546,(R (R Z4895 u56 56) u120 120),Z546,Z546⟩,⟨Z1384,(R Z5637 u127 127),Z1384,Z1384⟩,⟨(R u126 Z2388 126),(R (R Z7592 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩,⟨⟨Z777,Z5198,Z777,Z777⟩,⟨Z1646,(R (R Z5825 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u54 Z2567 54),(R Z7844 u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3799⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4579 u56 56) u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1019 84),Z5392,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1937,(R Z6913 u108 108),Z1937,Z1937⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z367 71),(R Z4812 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1184,(R Z5520 u127 127),Z1184,Z1184⟩,⟨(R u74 Z2180 74),Z7371,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3386⟩,⟨⟨Z620,(R Z4950 u78 78),Z620,Z620⟩,⟨Z1485,(R (R Z5729 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2431,(R Z7674 u108 108),Z2431,Z2431⟩,Z3613⟩,⟨⟨(R Z808 u78 78),Z5245,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R Z2637 u35 35),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R Z5300 u56 56) u120 120),Z884,Z884⟩,⟨Z1755,(R (R Z6534 u28 28) u92 92),Z1755,Z1755⟩,(R u84 Z2707 84)⟩,⟨⟨Z292,(R (R Z4684 u56 56) u120 120),Z292,Z292⟩,⟨Z1077,(R (R Z5428 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7027 u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨(R u74 Z480 74),Z4857,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u121 Z1265 121),(R Z5571 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2255,(R (R Z7452 u28 28) u92 92),Z2255,Z2255⟩,Z3458⟩,⟨⟨(R u7 Z713 7),(R Z4989 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,Z5768,Z1560,Z1560⟩,⟨Z2482,(R (R Z7743 u28 28) u92 92),Z2482,Z2482⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4360 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z908,Z5332,Z908,Z908⟩,⟨(R u100 (R u99 Z1850 99) 100),(R Z6775 u108 108),(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,Z2843⟩,⟨⟨(R u71 Z318 71),(R Z4749 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1119,Z5467,Z1119,Z1119⟩,⟨(R u100 Z2057 100),(R (R Z7251 u28 28) u92 92),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u126 Z3303 126)⟩,⟨⟨Z522,Z4876,Z522,Z522⟩,⟨(R u74 Z1322 74),(R (R Z5614 u56 56) u120 120),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2334,(R (R Z7529 u28 28) u92 92),Z2334,Z2334⟩,Z3521⟩,⟨⟨(R u71 Z749 71),(R (R Z5035 u78 78) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),Z5800,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7767 u28 28) u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3753⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4443,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z997 84),(R (R Z5370 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1905 117),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z339 7),Z4791,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5500 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z7326,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3355⟩,⟨⟨Z564,(R Z4926 u78 78),Z564,Z564⟩,⟨(R Z1390 u92 92),(R (R Z5650 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2403,(R (R Z7596 u28 28) u92 92),Z2403,Z2403⟩,Z3574⟩,⟨⟨Z782,(R (R Z5205 u56 56) u120 120),Z782,Z782⟩,⟨(R Z1655 u92 92),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u54 Z2579 54),Z3824⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4596,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z5397,Z1023,Z1023⟩,⟨Z1957,Z6943,Z1957,Z1957⟩,(R u57 Z3032 57)⟩,⟨⟨Z386,Z4820,Z386,Z386⟩,⟨(R Z1206 u56 56),(R (R Z5539 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2196,Z7386,Z2196,Z2196⟩,Z3424⟩,⟨⟨Z638,(R Z4955 u78 78),Z638,Z638⟩,⟨(R Z1496 u125 125),(R Z5737 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2440,(R (R Z7692 u28 28) u92 92),Z2440,Z2440⟩,Z3618⟩,⟨⟨(R u1 Z823 1),(R (R Z5265 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z6014 u108 108),Z1729,Z1729⟩,Z2652,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4260,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),(R (R Z5310 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 (R u99 Z1792 99) 100),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,(R u117 Z2758 117)⟩,⟨⟨(R Z297 u78 78),(R (R Z4723 u56 56) u120 120),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u54 Z1086 54),Z5434,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u71 Z2018 71),(R (R Z7192 u28 28) u92 92),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R u74 Z487 74) u78 78),Z4862,(R (R u74 Z487 74) u78 78),(R (R u74 Z487 74) u78 78)⟩,⟨(R u121 Z1274 121),(R (R Z5578 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2266 u36 36),Z7458,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3472⟩,⟨⟨(R u7 Z720 7),(R Z5005 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R (R Z5776 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2490,(R (R Z7754 u28 28) u92 92),Z2490,Z2490⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4391,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5338,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1857 100),Z6790,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z324 71),Z4773,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),(R (R Z5478 u56 56) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u100 Z2069 100),(R (R Z7255 u28 28) u92 92),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3319⟩,⟨⟨Z529,(R Z4882 u127 127),Z529,Z529⟩,⟨Z1358,(R Z5624 u127 127),Z1358,Z1358⟩,⟨(R Z2344 u125 125),(R Z7561 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3545⟩,⟨⟨Z761,(R (R Z5041 u78 78) u127 127),Z761,Z761⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5809,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z7783 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),Z5375,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1919,(R Z6852 u108 108),Z1919,Z1919⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z343 7),Z4797,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z5508 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R (R Z7353 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3373⟩,⟨⟨(R u74 Z573 74),(R Z4938 u78 78),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨Z1447,Z5710,Z1447,Z1447⟩,⟨Z2407,Z7620,Z2407,Z2407⟩,Z3591⟩,⟨⟨Z794,(R (R Z5219 u56 56) u120 120),Z794,Z794⟩,⟨Z1659,(R (R Z5844 u56 56) u120 120),Z1659,Z1659⟩,(R Z2607 u118 118),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z5405 u56 56) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1973 u118 118),(R Z6988 u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4828,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1213 84),(R (R Z5548 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z2226 99),Z7408,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3430⟩,⟨⟨(R Z647 u78 78),(R (R Z4965 u78 78) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1533 126),(R (R Z5744 u56 56) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2451 u127 127),(R Z7708 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3635⟩,⟨⟨(R u65 Z845 65),Z5270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1739 100),(R (R Z6194 u28 28) u92 92),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u99 Z2659 99),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4291,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z5319,Z897,Z897⟩,⟨(R u100 (R u99 Z1797 99) 100),Z6678,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z306 7),(R Z4735 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1095 54),(R (R Z5440 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2023 71),(R (R Z7217 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R u74 Z491 74) u78 78),(R Z4867 u127 127),(R (R u74 Z491 74) u78 78),(R (R u74 Z491 74) u78 78)⟩,⟨(R u121 Z1280 121),Z5598,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R Z7484 u108 108),Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u71 Z733 71),(R (R Z5011 u78 78) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1584,Z1584⟩,⟨(R Z2502 u108 108),(R (R Z7758 u28 28) u92 92),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4416,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z944 84),Z5344,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1871,Z6823,Z1871,Z1871⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z331 71),Z4777,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5486,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z7280,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R Z541 u67 67),Z4887,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1365 u28 28),(R Z5631 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2377 126),Z7582,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3550⟩,⟨⟨Z772,(R (R Z5050 u78 78) u127 127),Z772,Z772⟩,⟨Z1635,(R Z5816 u127 127),Z1635,Z1635⟩,⟨Z2560,(R Z7791 u108 108),Z2560,Z2560⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4543 u56 56) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1012 84),Z5384,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1928,Z6871,Z1928,Z1928⟩,Z3018⟩,⟨⟨(R u71 Z363 71),Z4803,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5514,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2160 u10 10) u58 58),(R (R Z7359 u28 28) u92 92),(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,Z3380⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4944 u78 78),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5718,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2423,(R (R Z7649 u28 28) u92 92),Z2423,Z2423⟩,Z3608⟩,⟨⟨Z804,(R Z5234 u127 127),Z804,Z804⟩,⟨(R u65 Z1694 65),(R (R Z5854 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2612 u118 118),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4639 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R (R Z6996 u28 28) u92 92),Z1977,Z1977⟩,(R Z3069 u127 127)⟩,⟨⟨(R u65 Z424 65),Z4832,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1225 84),(R Z5558 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2238 u108 108),Z7420,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3443⟩,⟨⟨Z654,(R (R (R Z4976 u56 56) u78 78) u120 120),Z654,Z654⟩,⟨(R u126 Z1544 126),(R Z5752 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2459,(R Z7727 u108 108),Z2459,Z2459⟩,Z3665⟩,⟨⟨(R u65 Z853 65),(R Z5276 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6330,Z1744,Z1744⟩,(R (R (R Z2689 u20 20) u36 36) u56 56),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4071 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,Z5292,Z869,Z869⟩,⟨(R u100 Z1752 100),(R (R Z6454 u28 28) u92 92),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u84 Z2701 84)⟩,⟨⟨Z270,Z4668,Z270,Z270⟩,⟨(R u117 Z1067 117),Z5422,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1993 7),(R Z7005 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u74 Z469 74),Z4852,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u57 Z1244 57),Z5566,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2249,(R (R (R Z7449 u28 28) u92 92) u108 108),Z2249,Z2249⟩,Z3452⟩,⟨⟨Z705,(R Z4983 u78 78),Z705,Z705⟩,⟨Z1556,(R (R Z5765 u56 56) u120 120),Z1556,Z1556⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7738 u28 28) u92 92),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4312 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),Z5327,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 (R u99 Z1845 99) 100),Z6758,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u7 Z315 7),(R Z4744 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1110,(R (R Z5461 u56 56) u120 120),Z1110,Z1110⟩,⟨(R Z2054 u56 56),Z7242,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z515,(R (R Z4873 u56 56) u120 120),Z515,Z515⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5606,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R Z2321 u61 61),(R (R Z7525 u28 28) u92 92),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3506⟩,⟨⟨(R u71 Z745 71),(R (R Z5020 u78 78) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u127 127),(R Z5795 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2507,(R (R (R Z7764 u28 28) u92 92) u108 108),Z2507,Z2507⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4432,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z5364,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1900 117),(R (R Z6839 u28 28) u92 92),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z336 7),Z4785,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z7303 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3351⟩,⟨⟨Z551,(R (R Z4901 u56 56) u120 120),Z551,Z551⟩,⟨Z1385,(R (R Z5640 u56 56) u120 120),Z1385,Z1385⟩,⟨(R u126 Z2391 126),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3569⟩,⟨⟨Z778,Z5199,Z778,Z778⟩,⟨Z1652,(R Z5827 u127 127),Z1652,Z1652⟩,⟨(R u54 Z2572 54),(R Z7845 u108 108),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3800⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4584,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5394 u56 56) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u54 Z1940 54),Z6926,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z368 71),Z4813,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,Z5532,Z1196,Z1196⟩,⟨(R Z2183 u108 108),Z7374,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3388⟩,⟨⟨Z621,(R (R Z4951 u78 78) u127 127),Z621,Z621⟩,⟨Z1487,Z5732,Z1487,Z1487⟩,⟨Z2432,(R Z7682 u108 108),Z2432,Z2432⟩,Z3614⟩,⟨⟨(R Z810 u78 78),(R Z5246 u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5868 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u99 Z2645 99),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4119 u78 78) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),Z5301,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,(R (R Z6538 u28 28) u92 92),Z1757,Z1757⟩,(R u100 (R u84 Z2708 84) 100)⟩,⟨⟨(R Z294 u78 78),(R (R Z4697 u56 56) u120 120),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1079,Z5429,Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z7030,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3121 u92 92) u108 108)⟩,⟨⟨(R u74 Z481 74),(R Z4858 u127 127),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u121 Z1268 121),(R (R Z5574 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z7455,Z2258,Z2258⟩,Z3469⟩,⟨⟨(R u7 Z714 7),(R (R Z4990 u78 78) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1566,Z5769,Z1566,Z1566⟩,⟨Z2484,(R (R Z7745 u28 28) u92 92),Z2484,Z2484⟩,Z3713⟩⟩,⟨⟨⟨Z35,(R Z4367 u127 127),Z35,Z35⟩,⟨Z909,Z5333,Z909,Z909⟩,⟨(R u100 (R u99 Z1851 99) 100),Z6777,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u71 Z320 71),(R (R Z4750 u78 78) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),(R (R Z5470 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2058,(R (R Z7252 u28 28) u92 92),Z2058,Z2058⟩,(R u126 Z3306 126)⟩,⟨⟨Z523,Z4877,Z523,Z523⟩,⟨(R u74 Z1331 74),Z5615,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2336,Z7533,Z2336,Z2336⟩,Z3522⟩,⟨⟨(R u71 Z751 71),(R Z5036 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),(R (R Z5804 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z7768 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4447,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z5371,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1909 117),(R (R Z6845 u28 28) u92 92),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z340 7),Z4792,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5502 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z7337,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3357⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4930 u78 78),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R Z1391 u92 92),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2404,Z7599,Z2404,Z2404⟩,Z3575⟩,⟨⟨Z783,Z5208,Z783,Z783⟩,⟨Z1656,(R Z5837 u127 127),Z1656,Z1656⟩,(R Z2584 u58 58),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4599,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5400 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1963,(R (R Z6961 u28 28) u92 92),Z1963,Z1963⟩,(R u57 Z3034 57)⟩,⟨⟨Z387,(R (R Z4823 u56 56) u120 120),Z387,Z387⟩,⟨(R (R Z1207 u20 20) u56 56),Z5540,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2210 u35 35),(R Z7388 u108 108),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3425⟩,⟨⟨Z641,(R Z4960 u78 78),Z641,Z641⟩,⟨(R Z1497 u125 125),(R (R Z5740 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2448 u127 127),(R (R (R Z7693 u28 28) u92 92) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3619⟩,⟨⟨(R u1 Z825 1),Z5266,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1734 u36 36),Z6018,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u99 Z2656 99),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4263,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 (R u99 Z1793 99) 100),(R (R Z6558 u28 28) u92 92),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,(R u117 Z2761 117)⟩,⟨⟨(R Z298 u78 78),(R (R Z4724 u56 56) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1088,Z5435,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z7196,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R (R u74 Z488 74) u78 78),Z4863,(R (R u74 Z488 74) u78 78),(R (R u74 Z488 74) u78 78)⟩,⟨(R u121 Z1276 121),(R (R Z5584 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u36 36),Z7459,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3475⟩,⟨⟨(R u7 Z722 7),(R Z5006 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,(R Z5778 u127 127),Z1580,Z1580⟩,⟨Z2495,(R (R (R Z7755 u28 28) u92 92) u108 108),Z2495,Z2495⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4409 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5339 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1860 100),Z6800,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z325 71),Z4774,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),Z5479,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2071,(R Z7261 u108 108),Z2071,Z2071⟩,Z3321⟩,⟨⟨Z535,Z4883,Z535,Z535⟩,⟨(R Z1362 u28 28),Z5626,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2345 u125 125),(R (R Z7568 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3546⟩,⟨⟨Z762,(R (R (R Z5044 u56 56) u78 78) u120 120),Z762,Z762⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5810 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z7785,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3760⟩⟩,⟨⟨⟨Z141,Z4515,Z141,Z141⟩,⟨(R u84 Z1006 84),Z5376,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1924,Z6855,Z1924,Z1924⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z344 7),(R Z4798 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5510,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,(R (R Z7356 u28 28) u92 92),Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u74 Z574 74),(R Z4939 u78 78),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1461,(R (R Z5714 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2412,Z7637,Z2412,Z2412⟩,Z3593⟩,⟨⟨Z801,(R Z5221 u127 127),Z801,Z801⟩,⟨(R u1 Z1666 1),(R (R Z5850 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2608 u118 118),Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4627,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R Z5407 u127 127),Z1051,Z1051⟩,⟨(R Z1974 u118 118),(R (R Z6992 u28 28) u92 92),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4829,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1219 84),Z5549,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z2232 99),(R (R Z7413 u28 28) u92 92),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3434⟩,⟨⟨(R Z649 u78 78),(R Z4966 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u126 Z1535 126),(R Z5746 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2452 u127 127),(R Z7719 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3641⟩,⟨⟨(R u65 Z847 65),Z5271,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1740 100),Z6270,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2661,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4301 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),Z5321,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 (R u99 Z1799 99) 100),(R Z6690 u108 108),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z308 7),(R Z4738 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,Z5441,Z1103,Z1103⟩,⟨Z2030,Z7221,Z2030,Z2030⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R (R u74 Z492 74) u78 78),Z4868,(R (R u74 Z492 74) u78 78),(R (R u74 Z492 74) u78 78)⟩,⟨Z1282,Z5601,Z1282,Z1282⟩,⟨(R (R Z2316 u46 46) u61 61),Z7486,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u71 Z736 71),(R Z5013 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5788 u127 127),Z1585,Z1585⟩,⟨(R Z2503 u108 108),(R (R (R Z7759 u28 28) u92 92) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3732⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4417 u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z945 84),Z5345,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1876,Z6830,Z1876,Z1876⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z332 71),Z4778,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5487 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z7282,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3333⟩,⟨⟨(R Z543 u67 67),(R Z4888 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1366 u28 28),Z5632,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2380 126),(R (R Z7588 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3551⟩,⟨⟨Z773,(R (R (R Z5054 u56 56) u78 78) u120 120),Z773,Z773⟩,⟨Z1640,Z5817,Z1640,Z1640⟩,⟨(R u54 Z2561 54),(R Z7792 u108 108),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4556,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1015 84),(R (R Z5387 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u54 Z1930 54),Z6873,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z364 71),Z4806,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5515,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R Z7360 u28 28) u92 92),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3382⟩,⟨⟨Z599,(R Z4945 u78 78),Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5722 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2425,(R (R Z7650 u28 28) u92 92),Z2425,Z2425⟩,Z3609⟩,⟨⟨(R Z805 u78 78),Z5236,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1695 65),(R (R Z5860 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2613,Z3858⟩⟩,⟨⟨⟨Z247,(R (R Z4640 u56 56) u120 120),Z247,Z247⟩,⟨(R u117 Z1058 117),(R Z5417 u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3071⟩,⟨⟨(R u65 Z427 65),(R (R Z4835 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u120 120),Z5560,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2243,Z7438,Z2243,Z2243⟩,Z3445⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z4977 u78 78),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1547 u78 78),Z5754,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2461,(R (R Z7733 u28 28) u92 92),Z2461,Z2461⟩,Z3689⟩,⟨⟨(R u65 Z854 65),Z5278,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z6334 u108 108),Z1746,Z1746⟩,(R (R (R Z2691 u20 20) u36 36) u56 56),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4080 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z881,(R (R Z5295 u56 56) u120 120),Z881,Z881⟩,⟨(R u100 Z1753 100),(R (R Z6494 u28 28) u92 92),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u100 (R u84 Z2702 84) 100)⟩,⟨⟨Z285,(R (R Z4681 u56 56) u120 120),Z285,Z285⟩,⟨Z1070,Z5424,Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z7022,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u74 Z470 74),Z4853,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u57 Z1245 57),(R (R Z5569 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2252,(R (R Z7450 u28 28) u92 92),Z2252,Z2252⟩,Z3454⟩,⟨⟨(R u7 Z707 7),(R Z4985 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,Z5766,Z1557,Z1557⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7739 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4315,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),Z5329,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 (R u99 Z1847 99) 100),(R Z6760 u108 108),(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,Z2825⟩,⟨⟨(R u7 Z316 7),(R Z4745 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5463 u127 127),Z1114,Z1114⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z7244 u108 108),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z518,Z4874,Z518,Z518⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5609,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2325,(R (R (R Z7527 u28 28) u92 92) u108 108),Z2325,Z2325⟩,Z3517⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u127 127),Z5796,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2509 57),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4439,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,Z5365,Z961,Z961⟩,⟨Z1902,(R (R Z6842 u28 28) u92 92),Z1902,Z1902⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z337 7),Z4786,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5496 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z7314,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3352⟩,⟨⟨Z553,(R (R (R Z4902 u56 56) u120 120) u127 127),Z553,Z553⟩,⟨(R Z1388 u92 92),(R Z5642 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2401,(R (R Z7594 u28 28) u92 92),Z2401,Z2401⟩,Z3570⟩,⟨⟨Z779,Z5200,Z779,Z779⟩,⟨(R Z1653 u92 92),(R (R Z5829 u56 56) u120 120),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u54 Z2573 54),Z7846,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3821⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4587 u127 127),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5395,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1951,(R Z6928 u108 108),Z1951,Z1951⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z369 71),Z4815,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),Z5535,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2189,Z7383,Z2189,Z2189⟩,Z3390⟩,⟨⟨Z625,(R Z4952 u78 78),Z625,Z625⟩,⟨Z1490,(R (R Z5735 u56 56) u120 120),Z1490,Z1490⟩,⟨Z2434,(R Z7683 u108 108),Z2434,Z2434⟩,Z3615⟩,⟨⟨(R u1 Z814 1),Z5260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u99 Z2649 99),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4241 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R Z5302 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,(R (R Z6546 u28 28) u92 92),Z1758,Z1758⟩,(R u100 (R u84 Z2712 84) 100)⟩,⟨⟨(R Z295 u78 78),(R (R Z4699 u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u54 Z1080 54),Z5432,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2013 71),Z7182,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3123 u92 92) u108 108)⟩,⟨⟨(R u74 Z482 74),Z4859,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1270 121),Z5575,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z7456,Z2261,Z2261⟩,Z3470⟩,⟨⟨(R u7 Z716 7),(R Z5002 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1571,(R (R Z5771 u56 56) u120 120),Z1571,Z1571⟩,⟨Z2488,(R (R Z7746 u28 28) u92 92),Z2488,Z2488⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4368 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,Z5334,Z915,Z915⟩,⟨(R u100 (R u99 Z1854 99) 100),(R (R Z6783 u28 28) u92 92),(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z321 71),Z4769,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R Z5472 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u100 Z2061 100),(R (R (R Z7253 u28 28) u92 92) u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z525,(R (R Z4880 u56 56) u120 120),Z525,Z525⟩,⟨(R Z1336 u92 92),(R Z5616 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2339,(R Z7535 u108 108),Z2339,Z2339⟩,Z3524⟩,⟨⟨Z754,(R (R (R Z5039 u56 56) u78 78) u120 120),Z754,Z754⟩,⟨Z1606,(R Z5806 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z7770,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4448,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),(R Z5372 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 Z1911 117),(R (R Z6846 u28 28) u92 92),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z341 7),Z4793,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),(R (R Z5506 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z7347,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3359⟩,⟨⟨(R Z571 u28 28),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1392 u92 92),(R Z5652 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2405,Z7618,Z2405,Z2405⟩,Z3579⟩,⟨⟨Z790,Z5209,Z790,Z790⟩,⟨(R Z1657 u92 92),(R (R Z5840 u56 56) u120 120),(R Z1657 u92 92),(R Z1657 u92 92)⟩,Z2596,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4611 u56 56) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5402 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1965,Z6965,Z1965,Z1965⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),(R Z4825 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5541 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2212,(R Z7393 u108 108),Z2212,Z2212⟩,Z3427⟩,⟨⟨Z644,(R (R (R Z4963 u56 56) u78 78) u120 120),Z644,Z644⟩,⟨(R Z1498 u125 125),Z5741,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2449,(R (R Z7694 u28 28) u92 92),Z2449,Z2449⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R Z5267 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u36 36),(R (R Z6062 u28 28) u92 92),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2657,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4264,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z894 84),Z5314,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 (R u99 Z1794 99) 100),(R (R Z6562 u28 28) u92 92),(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1089 54),Z5436,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7198 u108 108),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R u74 Z489 74) u78 78),(R (R Z4865 u56 56) u120 120),(R (R u74 Z489 74) u78 78),(R (R u74 Z489 74) u78 78)⟩,⟨(R u121 Z1277 121),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u36 36),Z7476,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3491⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,(R (R Z5780 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2500,(R (R Z7756 u28 28) u92 92),Z2500,Z2500⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4411 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z5341,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1863 100),(R (R Z6808 u28 28) u92 92),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z326 71),Z4775,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5480 u127 127),Z1129,Z1129⟩,⟨(R u100 Z2074 100),Z7263,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3323⟩,⟨⟨Z538,Z4884,Z538,Z538⟩,⟨(R Z1363 u28 28),(R (R Z5629 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u125 125),Z7572,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3547⟩,⟨⟨Z770,(R (R Z5046 u78 78) u127 127),Z770,Z770⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5814 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7787 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3762⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4523,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R (R Z5379 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z6869,Z1925,Z1925⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z361 71),Z4799,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5511,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7357 u28 28) u92 92),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3376⟩,⟨⟨Z577,(R Z4941 u78 78),Z577,Z577⟩,⟨(R (R Z1469 u30 30) u61 61),Z5715,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,(R Z7639 u108 108),Z2413,Z2413⟩,Z3595⟩,⟨⟨Z802,Z5222,Z802,Z802⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2610,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4628,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5409 u56 56) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1975 u118 118),(R (R Z6993 u28 28) u92 92),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4830,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1220 84),(R Z5550 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z2233 99),Z7417,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3437⟩,⟨⟨(R Z650 u78 78),(R Z4968 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u126 Z1539 126),(R (R Z5750 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2453 u127 127),Z7720,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3661⟩,⟨⟨(R u65 Z849 65),(R (R Z5274 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1741 100),Z6282,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2666,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4303 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R (R Z5324 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1802 99),Z6725,(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z309 7),(R Z4740 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1104,(R Z5442 u127 127),Z1104,Z1104⟩,⟨Z2032,Z7232,Z2032,Z2032⟩,Z3231⟩,⟨⟨Z493,Z4869,Z493,Z493⟩,⟨Z1288,Z5602,Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7491 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u71 Z739 71),(R Z5014 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,Z5790,Z1590,Z1590⟩,⟨Z2504,(R (R Z7760 u28 28) u92 92),Z2504,Z2504⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4419 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R (R Z5349 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,Z6833,Z1893,Z1893⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4781 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1139 7),Z5488,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z7283 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3337⟩,⟨⟨(R Z544 u67 67),(R (R Z4891 u56 56) u120 120),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1378,(R (R Z5635 u56 56) u120 120),Z1378,Z1378⟩,⟨(R u126 Z2382 126),(R (R Z7589 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563⟩,⟨⟨Z774,(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),Z774,Z774⟩,⟨Z1641,(R (R Z5820 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2564,(R Z7833 u108 108),Z2564,Z2564⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4564,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5390,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1931,(R Z6874 u108 108),Z1931,Z1931⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4810 u56 56) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),(R (R Z5518 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),Z7364,(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z603,(R Z4946 u78 78),Z603,Z603⟩,⟨Z1481,Z5723,Z1481,Z1481⟩,⟨Z2426,Z7654,Z2426,Z2426⟩,Z3610⟩,⟨⟨(R Z806 u78 78),Z5240,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2620,Z3859⟩⟩,⟨⟨⟨Z267,(R Z4647 u127 127),Z267,Z267⟩,⟨Z1060,Z5418,Z1060,Z1060⟩,⟨(R u7 Z1986 7),(R (R Z6998 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4836,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R (R Z5563 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2245,(R (R Z7444 u28 28) u92 92),Z2245,Z2245⟩,Z3446⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4978 u78 78) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨Z2463,(R (R Z7735 u28 28) u92 92),Z2463,Z2463⟩,Z3690⟩,⟨⟨(R u65 Z856 65),(R (R Z5282 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1749 100),Z6338,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R (R Z2692 u20 20) u36 36) u56 56),Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29741 ok29741)
