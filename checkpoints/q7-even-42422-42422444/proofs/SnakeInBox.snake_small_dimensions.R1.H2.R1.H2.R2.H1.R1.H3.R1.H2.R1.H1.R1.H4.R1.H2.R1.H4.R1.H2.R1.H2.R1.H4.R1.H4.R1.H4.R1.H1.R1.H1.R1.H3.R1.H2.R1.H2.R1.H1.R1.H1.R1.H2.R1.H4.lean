import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27851 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874315) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 954875283403079734) (lf 125905692565667) (lf 125905692565667)) (node (lf 15436792014) (lf 1130507970409906202) (lf 15436792014) (lf 15436792014)) (lf 2056411)) (node (node (lf 9887580933094851559428) (lf 14227767320) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 16643981370) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 134705745166440) (lf 14430134419) (lf 14430134419)) (lf 3293463)) (node (node (lf 14161240211) (lf 8265123215508996046876) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 14631403610) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 105784551419033653416149022) (lf 8781316788803793485836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162443)) (node (node (lf 156132597465100) (lf 8486322028001467220020) (lf 156132597465100) (lf 156132597465100)) (node (lf 864796144030826654) (lf 1103473177297993736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449944145) (lf 1044942878038360132) (lf 7449944145) (lf 7449944145)) (lf 864776894657298443))) (node (node (node (lf 1335435) (lf 116559775957016) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 1026940574022451254) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300426) (lf 1103509463061299236) (lf 981897982156300426) (lf 981897982156300426)) (lf 1153061709118619886)) (node (node (lf 253969) (lf 136354743648280) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 8265123235300205346880) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 138002266046538) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522845)) (node (node (lf 810733704834072708) (lf 981884785868357686) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 119860995244116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 1071957876316946452) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 2080595991) (lf 12080185396) (lf 2080595991) (lf 2080595991)) (node (lf 12953575609) (lf 1130531058946473992) (lf 12953575609) (lf 12953575609)) (lf 2007267) (lf 98960878764043))) (node (node (node (lf 9463472261) (lf 864791188308672536) (lf 9463472261) (lf 9463472261)) (node (lf 15637815463) (lf 954868679756480570) (lf 15637815463) (lf 15637815463)) (node (lf 6376005711) (lf 1103512761730449446) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 1695903) (lf 810733698726395932) (lf 1695903) (lf 1695903)) (node (lf 4362477615) (lf 1671240) (lf 4362477615) (lf 4362477615)) (node (lf 16644833492) (lf 828747002958528520) (lf 16644833492) (lf 16644833492)) (lf 3244337)) (node (node (lf 118209782210711) (lf 116559775957064) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371814629418) (lf 15302574166) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16040927463) (lf 882806692369694746) (lf 16040927463) (lf 16040927463)) (lf 3482023)) (node (node (lf 15100780689) (lf 9150566944242804670516) (lf 15100780689) (lf 15100780689)) (node (lf 1614019) (lf 1103509461450686476) (lf 1614019) (lf 1614019)) (lf 2007253) (lf 117653516009483))) (node (node (node (lf 40133852274697) (lf 1116998268757737496) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044931881714614408) (lf 14227767354) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123709085556881) (lf 1130514568956166192) (lf 123709085556881) (lf 123709085556881)) (lf 3244301)) (node (node (lf 14026940553) (lf 10469457948) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 136354743648328) (lf 12282405043) (lf 12282405043)) (node (lf 14832853149) (lf 8560199052099731406856) (lf 14832853149) (lf 14832853149)) (lf 3211583)) (node (node (lf 85232590957989897410068490) (lf 125358956707930) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956079) (lf 136354475212896) (lf 69823350956079) (lf 69823350956079)) (node (lf 16712016103) (lf 1044936279760633894) (lf 16712016103) (lf 16712016103)) (lf 3359103)) (node (node (lf 11476983971) (lf 981884780365168694) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 1130496975025029142) (lf 125908377247941) (lf 125908377247941)) (lf 17114783975) (lf 14227767307)))) (node (node (node (node (lf 548871) (lf 17046790270) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 1144026467752984630) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1130531060154433562) (lf 57729259970569) (lf 57729259970569)) (lf 2105589)) (node (node (lf 95118293082253) (lf 1008923970718318616) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123812) (lf 1035933474257174592) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 186922681647172) (lf 1130511271360757822) (lf 186922681647172) (lf 186922681647172)) (lf 3490073)) (node (node (lf 29139004497941) (lf 1026943870812553244) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 1117015866581385312) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818512) (lf 7453250294686092181516) (lf 193520556818512) (lf 193520556818512)) (lf 3342667)) (node (node (lf 14832345243) (lf 954862082686664756) (lf 14832345243) (lf 14832345243)) (node (lf 9371810785588483047582) (lf 1130500272620437512) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 663601) (lf 1071971072872398928) (lf 663601) (lf 663601)) (lf 10469212171))) (node (node (node (lf 1597603) (lf 136350985551896) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 123157516910646) (lf 12282290339) (lf 12282290339)) (node (lf 112713566560397) (lf 1103478676869480486) (lf 112713566560397) (lf 112713566560397)) (lf 1148555360443678910)) (node (node (lf 385035) (lf 17046683672) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 1026943873228472384) (lf 11879702699) (lf 11879702699)) (node (lf 2023639) (lf 1103509466014089296) (lf 2023639) (lf 2023639)) (lf 3162407)) (node (node (lf 7822230220957683957892) (lf 1116992774689718326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 1035953272848695380) (lf 106115288719541) (lf 106115288719541)) (node (lf 125909316706469) (lf 828759098526138390) (lf 125909316706469) (lf 125909316706469)) (lf 3277151)) (node (node (lf 6375596055) (lf 1117004869854494772) (lf 6375596055) (lf 6375596055)) (node (lf 17248559295) (lf 1130484879725854732) (lf 17248559295) (lf 17248559295)) (lf 2023651) (lf 125356406300724))) (node (node (node (lf 10000375941) (lf 12214255640) (lf 10000375941) (lf 10000375941)) (node (lf 12416589989) (lf 12885426234) (lf 12416589989) (lf 12416589989)) (node (lf 7449862223) (lf 1130507971483648042) (lf 7449862223) (lf 7449862223)) (lf 3318163)) (node (node (lf 1140957193) (lf 1026919681556381724) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 1117009263874179144) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275482) (lf 828752500516749320) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3506485)) (node (node (lf 117659959279767) (lf 136350985551944) (lf 117659959279767) (lf 117659959279767)) (node (lf 12953559221) (lf 9371981935014948159574) (lf 12953559221) (lf 12953559221)) (node (lf 15504007335) (lf 8560172040397571784730) (lf 15504007335) (lf 15504007335)) (lf 3424627)) (node (node (lf 123155906789520) (lf 1035953270701211700) (lf 123155906789520) (lf 123155906789520)) (node (lf 1663171) (lf 1130500273425743892) (lf 1663171) (lf 1663171)) (lf 8121147495) (lf 1138746))) (node (node (node (lf 9740205143286557491204) (lf 119852807815192) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 125358687567930) (lf 1400875) (lf 1400875)) (node (lf 123159329751184) (lf 1103509463866605616) (lf 123159329751184) (lf 123159329751184)) (lf 3211535)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 17046683720) (lf 12282388627) (lf 12282388627)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 711654513434574986) (lf 1867948) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705591) (lf 16644866168) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523735143) (lf 1044936280029069354) (lf 8523735143) (lf 8523735143)) (lf 3506559)) (node (node (lf 15235113123) (lf 1116992771199549494) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 138001058545686) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16577781943) (lf 1144031961552699403)))) (node (node (node (node (lf 548883) (lf 864776894657298456) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 8486457137089800208438) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175256455500754599946) (lf 1130500274499485732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2007229)) (node (node (lf 112710479093893) (lf 125358956036120) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580074636) (lf 13691781184) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916693) (lf 1130531062570352702) (lf 14295916693) (lf 14295916693)) (lf 3244315)) (node (node (lf 83417800140907063963435012) (lf 112162267037748) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503578646) (lf 139653279219838) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843421) (lf 828752501322055700) (lf 1843421) (lf 1843421)) (lf 3424597)) (node (node (lf 10537312397) (lf 1144013269854797876) (lf 10537312397) (lf 10537312397)) (node (lf 175926223028272) (lf 1103489669972656136) (lf 175926223028272) (lf 175926223028272)) (node (lf 974931) (lf 8781695118660283990078) (lf 974931) (lf 974931)) (lf 98967589650443))) (node (node (node (lf 1409359877) (lf 864790088797028376) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 1117018064128245814) (lf 15503646887) (lf 15503646887)) (node (lf 121509793800333) (lf 1130507971215212582) (lf 121509793800333) (lf 121509793800333)) (lf 17249018081)) (node (node (lf 1187979) (lf 94568469446684) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 1117018064799334464) (lf 11745452199) (lf 11745452199)) (node (lf 16711868629) (lf 138004682096734) (lf 16711868629) (lf 16711868629)) (lf 3309863)) (node (node (lf 30238650343447) (lf 119858310889530) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 126458065109076) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003056068993060733092) (lf 101165136855062) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3375457)) (node (node (lf 1564831) (lf 116560312827956) (lf 1564831) (lf 1564831)) (node (lf 17248559289) (lf 1130500272888872972) (lf 17248559289) (lf 17248559289)) (lf 2056403) (lf 954863182198259723))) (node (node (node (lf 13221666949) (lf 119852807700504) (lf 13221666949) (lf 13221666949)) (node (lf 15637880997) (lf 589882) (lf 15637880997) (lf 15637880997)) (node (lf 1695947) (lf 138000118562858) (lf 1695947) (lf 1695947)) (lf 3383707)) (node (node (lf 5435957257) (lf 7084369465202851627036) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 1144031961552699464) (lf 12953460881) (lf 12953460881)) (node (lf 1126020867820241098) (lf 882806691161735176) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3424567)) (node (node (lf 153933305790472) (lf 981901278542774356) (lf 153933305790472) (lf 153933305790472)) (node (lf 12685058205) (lf 123159932829786) (lf 12685058205) (lf 12685058205)) (node (lf 9076870068535266394278) (lf 1044936279626416164) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633)) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 1130514567077117972) (lf 15235375299) (lf 15235375299)) (lf 8523800663) (lf 12885426187))) (node (node (node (lf 221195) (lf 119860458373144) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 1117012562409111610) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107603027) (lf 134702926594110) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 10134659219) (lf 13691486236) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 14228750420) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701915) (lf 6493920523659648335884) (lf 69825498701915) (lf 69825498701915)) (lf 3506497)) (node (node (lf 981871590588432522) (lf 1144040760733057126) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251522628260181950494) (lf 139654620758136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 139654017630382) (lf 8781505959779352690736) (lf 139654017630382) (lf 139654017630382)) (lf 3892510731)) (node (node (lf 160532187619362) (lf 8043645207327418089526) (lf 160532187619362) (lf 160532187619362)) (node (lf 1026937276964839556) (lf 1103496267982045206) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 206716307161192) (lf 1117012563684425818)))) (node (node (node (node (lf 1204357) (lf 10469212184) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 8486466144289054965814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 1103489671851704356) (lf 120410416455883) (lf 120410416455883)) (lf 69826438225983)) (node (node (lf 7526974222789667537028) (lf 1144034160575987736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 9150539929242110165056) (lf 4228259887) (lf 4228259887)) (node (lf 14295802005) (lf 1103509465208782916) (lf 14295802005) (lf 14295802005)) (lf 3375389)) (node (node (lf 99516339626117) (lf 12081004596) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 8043744303011894837332) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821457) (lf 882806691967041556) (lf 17248821457) (lf 17248821457)) (lf 3408215)) (node (node (lf 14832345229) (lf 9150449850652492824628) (lf 14832345229) (lf 14832345229)) (node (lf 106115691421881) (lf 1130517864806744072) (lf 106115691421881) (lf 106115691421881)) (node (lf 679987) (lf 1044942872669569092) (lf 679987) (lf 679987)) (lf 1409163))) (node (node (node (lf 2483134469) (lf 12080021528) (lf 2483134469) (lf 2483134469)) (node (lf 11208532105) (lf 136351656640566) (lf 11208532105) (lf 11208532105)) (node (lf 990904631520952460) (lf 1130517866820010022) (lf 990904631520952460) (lf 990904631520952460)) (lf 3162371)) (node (node (lf 1302667) (lf 125355869569052) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (node (lf 15034138836) (lf 828739306377019400) (lf 15034138836) (lf 15034138836)) (lf 3260715)) (node (node (lf 84023517438318590189256710) (lf 139649520484410) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622837) (lf 119861129461846) (lf 16711622837) (lf 16711622837)) (node (lf 61029942616103) (lf 8560226081394077073430) (lf 61029942616103) (lf 61029942616103)) (lf 3514795)) (node (node (lf 12953313437) (lf 117659824472116) (lf 12953313437) (lf 12953313437)) (node (lf 5033730115) (lf 1130514566540247052) (lf 5033730115) (lf 5033730115)) (lf 1728691) (lf 1116992772475125814))) (node (node (node (lf 188423) (lf 954868679756480536) (lf 188423) (lf 188423)) (node (lf 15637815433) (lf 139651667968058) (lf 15637815433) (lf 15637815433)) (node (lf 6510223433) (lf 134702523875376) (lf 6510223433) (lf 6510223433)) (lf 3260681)) (node (node (lf 11879456909) (lf 9371765730346996776988) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 15033172040) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 1044936277747367944) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391803)) (node (node (lf 50031738740763) (lf 1144030865128407124) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 136354072559706) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755017) (lf 882806693175001126) (lf 66527500755017) (lf 66527500755017)) (lf 3539321)) (node (node (lf 11208532131) (lf 100060390441014) (lf 11208532131) (lf 11208532131)) (node (lf 1459212463588810756) (lf 1130531059751780372) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 17114800375) (lf 116561923440651))) (node (node (node (lf 1269899) (lf 1671192) (lf 1269899) (lf 1269899)) (node (lf 94569476931722) (lf 1867834) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 134704134553680) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 10403111059) (lf 9150539909450900865052) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 14362968150) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825364451415) (lf 7453151215494289850380) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 1279038238836817932) (lf 819754092120686644) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117039) (lf 1130485978969063432) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144045712428351662) (lf 1071961177267748926) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 123151744958475)) (node (node (lf 11611185315) (lf 9150449851752004452406) (lf 11611185315) (lf 11611185315)) (node (lf 15503909071) (lf 1130494776270176282) (lf 15503909071) (lf 15503909071)) (lf 17249018041) (lf 1867787))))) (node (node (node (node (node (lf 286725) (lf 16643981323) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 981896881167351862) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200178882) (lf 1130514567479771162) (lf 126458200178882) (lf 126458200178882)) (lf 2105595)) (node (node (lf 9887580933094851559428) (lf 1117009263874179096) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 17046683706) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 138004280049768) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 1026940572277620764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 1117012568046501978) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 105785658228184424664121374) (lf 6272586616372495335436) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195211)) (node (node (lf 10537361557) (lf 100067638165556) (lf 10537361557) (lf 10537361557)) (node (lf 1144019871287656622) (lf 1130494775062216712) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7449944113) (lf 936859785516154954) (lf 7449944113) (lf 7449944113)) (lf 112160655245323))) (node (node (node (lf 1597579) (lf 119858310889496) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 119858981978166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982089117834) (lf 1103512761596231716) (lf 981897982089117834) (lf 981897982089117834)) (lf 9445881521099734106302)) (node (node (lf 385041) (lf 139653278580760) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 119859653066816) (lf 4228243495) (lf 4228243495)) (node (lf 1540295949585891350) (lf 1130531063375659082) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3178789)) (node (node (lf 954848892909928580) (lf 125356540788790) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 9150566961834990714964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 8560172037099036901396) (lf 15504007331) (lf 15504007331)) (lf 3539291)) (node (node (lf 4228112411) (lf 1116991671688036404) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 1103512759717183496) (lf 141300197744825) (lf 141300197744825)) (lf 2007251) (lf 112162266054667))) (node (node (node (lf 10000343173) (lf 954863182198259736) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 981890277923356730) (lf 12416508041) (lf 12416508041)) (node (lf 7449747535) (lf 1130534359494672422) (lf 7449747535) (lf 7449747535)) (lf 3252619)) (node (node (lf 1695919) (lf 7084360458003596869660) (lf 1695919) (lf 1695919)) (node (lf 1369129474381430800) (lf 136353133035592) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1794139) (lf 7231817306008113594376) (lf 1794139) (lf 1794139)) (lf 3375413)) (node (node (lf 100066162565266) (lf 15302230088) (lf 100066162565266) (lf 100066162565266)) (node (lf 1414164371814629402) (lf 1117018066275729494) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16577798375) (lf 936849887898239002) (lf 16577798375) (lf 16577798375)) (lf 3506545)) (node (node (lf 15101075613) (lf 9371927873127721943092) (lf 15101075613) (lf 15101075613)) (node (lf 13624713411) (lf 1130534357749841932) (lf 13624713411) (lf 13624713411)) (lf 2007221) (lf 119856096297018))) (node (node (node (lf 9739988966106397196292) (lf 1144019866924613656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936279761125512) (lf 1117009263874179130) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 123159329751244) (lf 1103496269726875696) (lf 123159329751244) (lf 123159329751244)) (lf 3260685)) (node (node (lf 1450129) (lf 1116978477548388380) (lf 1450129) (lf 1450129)) (node (lf 12148170915) (lf 15435874376) (lf 12148170915) (lf 12148170915)) (node (lf 15101305045) (lf 936823495592640520) (lf 15101305045) (lf 15101305045)) (lf 3244351)) (node (node (lf 87421711769747) (lf 14631141466) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956063) (lf 139653010145376) (lf 69823350956063) (lf 69823350956063)) (node (lf 16712016101) (lf 1071957877524906022) (lf 16712016101) (lf 16712016101)) (lf 3383707)) (node (node (lf 12013854883) (lf 1008906378532044854) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 1103478675795738646) (lf 117111747289221) (lf 117111747289221)) (lf 17114783959) (lf 1117009263874179083)))) (node (node (node (node (lf 155659) (lf 94568469200920) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 7896161326730020814902) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 1130534358689366042) (lf 57729796874249) (lf 57729796874249)) (lf 2105565)) (node (node (lf 112710479126669) (lf 14362001432) (lf 112710479126669) (lf 112710479126669)) (node (lf 792728653582860428) (lf 12885491776) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647124) (lf 1130514569895690302) (lf 186922681647124) (lf 186922681647124)) (lf 3522841)) (node (node (lf 46731190542357) (lf 15302098972) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 1144037464345657440) (lf 34638307581975) (lf 34638307581975)) (node (lf 23623114846) (lf 936849886958714892) (lf 23623114846) (lf 23623114846)) (lf 3244369)) (node (node (lf 86322065875085) (lf 981883680853540916) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019320927797406) (lf 134702523547656) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 7047094321) (lf 127555697705054) (lf 7047094321) (lf 7047094321)) (lf 1116978477548142603))) (node (node (node (lf 873787397950750852) (lf 139649520484376) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503515811) (lf 9371954895824997842998) (lf 15503515811) (lf 15503515811)) (node (lf 121509793849485) (lf 1130500274633703462) (lf 121509793849485) (lf 121509793849485)) (lf 17249067257)) (node (node (lf 647199) (lf 1144050653250650136) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 9371954901322555981888) (lf 11879702695) (lf 11879702695)) (node (lf 1761431) (lf 1103512764549021776) (lf 1761431) (lf 1761431)) (lf 3211559)) (node (node (lf 954862087519248516) (lf 11543314490) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12416639157) (lf 15302557780) (lf 12416639157) (lf 12416639157)) (node (lf 128108474179749) (lf 855785094336987158) (lf 128108474179749) (lf 128108474179749)) (lf 3293535)) (node (node (lf 6375858207) (lf 7896161325630509187124) (lf 6375858207) (lf 6375858207)) (node (lf 12953559225) (lf 1103464381473275916) (lf 12953559225) (lf 12953559225)) (lf 2023635) (lf 12080734260))) (node (node (node (lf 11074117765) (lf 1144014369366392856) (lf 11074117765) (lf 11074117765)) (node (lf 11879620745) (lf 1116998268757737530) (lf 11879620745) (lf 11879620745)) (node (lf 14027448523) (lf 1130511270018580522) (lf 14027448523) (lf 14027448523)) (lf 3449251)) (node (node (lf 3288473613) (lf 98966515908636) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 981902372551442504) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224209946) (lf 828753600028393480) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522869)) (node (node (lf 963870386419851410) (lf 116561924161620) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559213) (lf 136353804124246) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 8560226083593100328986) (lf 16577847527) (lf 16577847527)) (lf 3252619)) (node (node (lf 123158188507292) (lf 15302295604) (lf 123158188507292) (lf 123158188507292)) (node (lf 1728707) (lf 134702523645972) (lf 1728707) (lf 1728707)) (lf 8121147479) (lf 136347495383051))) (node (node (node (lf 9664798852) (lf 589848) (lf 9664798852) (lf 9664798852)) (node (lf 10994520702000933650442) (lf 1008926169741606970) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123159329734800) (lf 1130531061630828592) (lf 123159329734800) (lf 123159329734800)) (lf 3244303)) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 819754100241744018) (lf 1144050653250650184) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832803997) (lf 6051198665889813790732) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 8043492070650799079562) (lf 136354744074360) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 17047519358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140203773452495) (lf 855785096081817648) (lf 140203773452495) (lf 140203773452495)) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 1144014369366425654) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 1130507970141470742) (lf 954875284410613892) (lf 954875284410613892)) (lf 16577650871) (lf 1008926169741606923)))) (node (node (node (node (lf 548899) (lf 85766739034136) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 116560447045686) (lf 125906229502117) (lf 125906229502117)) (node (lf 1486230763019452426) (lf 134702523777060) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 1810621)) (node (node (lf 112711552835717) (lf 1035947767908483096) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 1144026468424073280) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1130534361105285182) (lf 117112149942421) (lf 117112149942421)) (lf 3277083)) (node (node (lf 99516339626131) (lf 954862088592457780) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091763) (lf 15436709990) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305041) (lf 828753600833699860) (lf 15101305041) (lf 15101305041)) (lf 3490133)) (node (node (lf 12684861589) (lf 7822284277342989189172) (lf 12684861589) (lf 12684861589)) (node (lf 21475369022) (lf 1130511267736879112) (lf 21475369022) (lf 21475369022)) (node (lf 974899) (lf 7674755369545411149892) (lf 974899) (lf 974899)) (lf 11543199755))) (node (node (node (lf 2483101701) (lf 112162266054680) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 1144039661892517942) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990906280989769924) (lf 1103489671985922086) (lf 990906280989769924) (lf 990906280989769924)) (lf 17249018049)) (node (node (lf 1302673) (lf 864785696924631068) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 1144039662563606592) (lf 12819226795) (lf 12819226795)) (node (lf 16711950551) (lf 1103512766159634536) (lf 16711950551) (lf 16711950551)) (lf 3162411)) (node (node (lf 47830836387863) (lf 15302230074) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622839) (lf 136353669906516) (lf 16711622839) (lf 16711622839)) (node (lf 1099004218327990436) (lf 1044936278686892054) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408225)) (node (node (lf 10671579287) (lf 9150539922645040398388) (lf 10671579287) (lf 10671579287)) (node (lf 17248559281) (lf 134702523580428) (lf 17248559281) (lf 17248559281)) (lf 2056371) (lf 963870381587218443))) (node (node (node (lf 13221798021) (lf 475160) (lf 13221798021) (lf 13221798021)) (node (lf 15637717129) (lf 136347495497786) (lf 15637717129) (lf 15637717129)) (node (lf 16040714443) (lf 1103509463463952426) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 5436219409) (lf 7822239228152575868956) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 1008926169741606984) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1126020867820241050) (lf 909828288926007304) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3506487)) (node (node (lf 153933305774088) (lf 125358554054740) (lf 153933305774088) (lf 153933305774088)) (node (lf 12684992669) (lf 9150593986731289870426) (lf 12684992669) (lf 12684992669)) (node (lf 1908841) (lf 8781505953182282924068) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1103496267847827476) (lf 1613893) (lf 1613893)) (lf 8523800631) (lf 12886040640))) (node (node (node (lf 352267) (lf 123158993305624) (lf 352267) (lf 352267)) (node (lf 96218878664867) (lf 1144034160575987770) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107619411) (lf 138001461477438) (lf 6107619411) (lf 6107619411)) (lf 3178773)) (node (node (lf 10403094675) (lf 8043735265026314502172) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 981902380201885782) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701911) (lf 828743704692031500) (lf 69825498701911) (lf 69825498701911)) (lf 3522881)) (node (node (lf 1286173) (lf 16644407416) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 1103458883646619656) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407076245678) (lf 882809992917844030) (lf 131407076245678) (lf 131407076245678)) (lf 105557411430411)) (node (node (lf 160531180961796) (lf 8265006136212335362102) (lf 160531180961796) (lf 160531180961796)) (node (lf 14430101699) (lf 137998776385558) (lf 14430101699) (lf 14430101699)) (lf 25233924214) (lf 1144034161448697946)))) (node (node (node (node (lf 1335429) (lf 1116978477548142616) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1103496268921569316) (lf 120410282221763) (lf 120410282221763)) (lf 1720444884563640414)) (node (node (lf 7527046280383705464964) (lf 125359358738456) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485359) (lf 9371900858127027437632) (lf 7449485359) (lf 7449485359)) (node (lf 9003002017000365523092) (lf 1103512763743715396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391773)) (node (node (lf 117108525670533) (lf 1116991675178090548) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 1026938377012428884) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 936849887495585812) (lf 15504023779) (lf 15504023779)) (lf 3424599)) (node (node (lf 121506572181645) (lf 9371810779537410097204) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691421873) (lf 134699301978120) (lf 106115691421873) (lf 106115691421873)) (node (lf 1666396739890462770) (lf 8560226109981379395658) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 136350985551883))) (node (node (node (lf 4630618117) (lf 1116991671687872536) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 139650191573046) (lf 15637733541) (lf 15637733541)) (node (lf 990906280989720716) (lf 137999850127398) (lf 990906280989720716) (lf 990906280989720716)) (lf 3187075)) (node (node (lf 1433739) (lf 11544002588) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 139650862661696) (lf 16040583343) (lf 16040583343)) (node (lf 136354475983060) (lf 828743704423596040) (lf 136354475983060) (lf 136354475983060)) (lf 3309867)) (node (node (lf 84023517546408279781031942) (lf 125357211877440) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 1026943874704867414) (lf 16711688377) (lf 16711688377)) (node (lf 13208400242012188368994) (lf 1044917583902130198) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3539297)) (node (node (lf 15100797085) (lf 1026940573888233524) (lf 15100797085) (lf 15100797085)) (node (lf 5570650179) (lf 1103496267310956556) (lf 5570650179) (lf 5570650179)) (lf 9224480056518695862450) (lf 105557411708939))) (node (node (node (lf 319495) (lf 981890277923356696) (lf 319495) (lf 319495)) (node (lf 15637880969) (lf 963886874261880890) (lf 15637880969) (lf 15637880969)) (node (lf 53331750363153) (lf 138001058758704) (lf 53331750363153) (lf 53331750363153)) (lf 3293449)) (node (node (lf 14026940557) (lf 864776894657544220) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 1144037459110920264) (lf 3557187619) (lf 3557187619)) (node (lf 15101305051) (lf 7453367386077380771848) (lf 15101305051) (lf 15101305051)) (lf 3440955)) (node (node (lf 85231410240267290920763402) (lf 14362706006) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 139652607492186) (lf 35738356244511) (lf 35738356244511)) (node (lf 8121032777) (lf 909828290939273254) (lf 8121032777) (lf 8121032777)) (lf 3187075)) (node (node (lf 11476967587) (lf 112162400321590) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1130534358286712852) (lf 117111747289283) (lf 117111747289283)) (lf 16712130791) (lf 119860458774618))) (node (node (node (lf 1400971) (lf 139651667968024) (lf 1400971) (lf 1400971)) (node (lf 95668988559498) (lf 136354743648314) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 138002669437008) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 12013723795) (lf 9371900838335818137628) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1144031966787518550) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451407) (lf 7674512144379207122956) (lf 69825364451407) (lf 69825364451407)) (lf 3227973)) (node (node (lf 156132597514260) (lf 7084369478396991160372) (lf 156132597514260) (lf 156132597514260)) (node (lf 140200686117023) (lf 1130488177992351752) (lf 140200686117023) (lf 140200686117023)) (node (lf 909417) (lf 909834889216999492) (lf 909417) (lf 909417)) (lf 94568469200907)) (node (node (lf 12148056227) (lf 9371810780636921724982) (lf 12148056227) (lf 12148056227)) (node (lf 14362984642) (lf 1130496975293464602) (lf 14362984642) (lf 14362984642)) (lf 16712016057) (lf 1867915))))) (node (node (node (node (node (lf 548869) (lf 16644137080) (lf 548869) (lf 548869)) (node (lf 12148121765) (lf 125358017265718) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 1130517866014703642) (lf 57729796874309) (lf 57729796874309)) (lf 2056413)) (node (node (lf 1206973497100812292) (lf 1144030862041055256) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511117) (lf 1144050653250650170) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 134706147819630) (lf 14698569875) (lf 14698569875)) (lf 3375385)) (node (node (lf 1220629) (lf 119857237147676) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1144034165810774106) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 105785658223678075989245982) (lf 828753600296828940) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244363)) (node (node (lf 10537361549) (lf 9371765743541136310324) (lf 10537361549) (lf 10537361549)) (node (lf 1144019871287656606) (lf 1130496974085505032) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7449747505) (lf 114361558089808) (lf 7449747505) (lf 7449747505)) (lf 954848888546885643))) (node (node (node (lf 1335443) (lf 15302230040) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 9371927874227233570870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 1130534359360454692) (lf 114912724082885) (lf 114912724082885)) (lf 1153061709118619838)) (node (node (lf 647185) (lf 15435874328) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 9150566950839874437184) (lf 7449468967) (lf 7449468967)) (node (lf 1540295950055694358) (lf 1130534361910591562) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3195173)) (node (node (lf 954862087519248530) (lf 1035927981396901942) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 9371927890719907987540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1035953273856082082) (lf 8560226080294565445652) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211615)) (node (node (lf 6375596059) (lf 981896881033134132) (lf 6375596059) (lf 6375596059)) (node (lf 12953575601) (lf 1130534357481406472) (lf 12953575601) (lf 12953575601)) (lf 2007219) (lf 954862082686615563))) (node (node (node (lf 11074084997) (lf 981884780365135896) (lf 11074084997) (lf 11074084997)) (node (lf 15637880999) (lf 1008911876090232890) (lf 15637880999) (lf 15637880999)) (node (lf 6375989323) (lf 1130500274902138922) (lf 6375989323) (lf 6375989323)) (lf 3285391)) (node (node (lf 927837191354318986) (lf 810733699665920028) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702701) (lf 981901273039798344) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 7674539163777948139528) (lf 52232909840411) (lf 52232909840411)) (lf 3391797)) (node (node (lf 117658348609682) (lf 126455380754504) (lf 117658348609682) (lf 117658348609682)) (node (lf 1414164371814563866) (lf 1144039664040001622) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15638257831) (lf 1044936278955327514) (lf 15638257831) (lf 15638257831)) (lf 3359091)) (node (node (lf 15101075601) (lf 1026943872423166004) (lf 15101075601) (lf 15101075601)) (node (lf 14161584323) (lf 1103472078591655956) (lf 14161584323) (lf 14161584323)) (lf 2023543) (lf 15301959738))) (node (node (node (lf 79791760533807327459983364) (lf 13690798104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044936280432230536) (lf 1144030862041055290) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1008921229322190992) (lf 1130517867491098672) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293453)) (node (node (lf 1712273) (lf 7822284264148849655836) (lf 1712273) (lf 1712273)) (node (lf 12148170899) (lf 1144040757645852744) (lf 12148170899) (lf 12148170899)) (node (lf 15101305037) (lf 1044909887320735752) (lf 15101305037) (lf 15101305037)) (lf 3277119)) (node (node (lf 120407194837147) (lf 1117012565899018330) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 15436906598) (lf 34638576148527) (lf 34638576148527)) (node (lf 136355080093924) (lf 8781505954281794551846) (lf 136355080093924) (lf 136355080093924)) (lf 3408255)) (node (node (lf 15235080355) (lf 125356539854902) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 1130500273559961622) (lf 125907840311429) (lf 125907840311429)) (lf 17114783927) (lf 1008923970718318603)))) (node (node (node (node (lf 286731) (lf 819740897712504856) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 8043735279319965663286) (lf 15369412773) (lf 15369412773)) (node (lf 12101532530700077006856) (lf 1130496975964553252) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 2105533)) (node (node (lf 112711552868493) (lf 1144031961552699416) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123788) (lf 1116998268757803072) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 186922681532436) (lf 1130517868430622782) (lf 186922681532436) (lf 186922681532436)) (lf 3162395)) (node (node (lf 46732801155093) (lf 1144039660147687452) (lf 46732801155093) (lf 46732801155093)) (node (lf 65425170161687) (lf 1867980) (lf 65425170161687) (lf 65425170161687)) (node (lf 193520556818512) (lf 1044936278015803404) (lf 193520556818512) (lf 193520556818512)) (lf 3375445)) (node (node (lf 103914386186381) (lf 12080070708) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 138001058430984) (lf 1581121) (lf 1581121)) (node (lf 1657385142991847472) (lf 130854232637534) (lf 1657385142991847472) (lf 1657385142991847472)) (lf 1116978478823964700))) (node (node (node (lf 1089541) (lf 819754091852234776) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 1035953270835429430) (lf 12282355879) (lf 12282355879)) (node (lf 121510062301381) (lf 134702523793446) (lf 121510062301381) (lf 121510062301381)) (lf 17249067233)) (node (node (lf 647215) (lf 810742501396086812) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1035953271506518080) (lf 12819243183) (lf 12819243183)) (node (lf 14430134423) (lf 1130534362313244752) (lf 14430134423) (lf 14430134423)) (lf 3227943)) (node (node (lf 1237015) (lf 13691617338) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 1117018066141511764) (lf 136901614297269) (lf 136901614297269)) (node (lf 1099005867797004484) (lf 882806692101259286) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3318163)) (node (node (lf 1302683) (lf 8043735278220454035508) (lf 1302683) (lf 1302683)) (node (lf 12953559217) (lf 1103472078054785036) (lf 12953559217) (lf 12953559217)) (lf 2023603) (lf 1116991671687872523))) (node (node (node (lf 13221601413) (lf 105557411708952) (lf 13221601413) (lf 13221601413)) (node (lf 15637815461) (lf 1144019866924613690) (lf 15637815461) (lf 15637815461)) (node (lf 1712335) (lf 1130514568553513002) (lf 1712335) (lf 1712335)) (lf 3514795)) (node (node (lf 5435957261) (lf 9150395794262824747036) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1008923970718318664) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 828755799051681800) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359031)) (node (node (lf 13745439023113) (lf 119860459044954) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 139652339056726) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 828753601907441700) (lf 16040911015) (lf 16040911015)) (lf 3375481)) (node (node (lf 123158188507280) (lf 1117018063994028084) (lf 123158188507280) (lf 123158188507280)) (node (lf 1859779) (lf 138001058529300) (lf 1859779) (lf 1859779)) (lf 8121147447) (lf 136348770959418))) (node (node (node (lf 1138699) (lf 116561923440664) (lf 1138699) (lf 1138699)) (node (lf 1342097980609806346) (lf 125358956036154) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1728595) (lf 1103512762401538096) (lf 1728595) (lf 1728595)) (lf 3260687)) (node (node (lf 1812111379) (lf 9371810766343270563868) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 981901280690258004) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 6124985642184786214924) (lf 14832738461) (lf 14832738461)) (lf 3408193)) (node (node (lf 981871590655615114) (lf 139653278957694) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96114251527134608856825886) (lf 136354877866086) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140203773452463) (lf 936849889374634032) (lf 140203773452463) (lf 140203773452463)) (lf 85763786211339)) (node (node (lf 1351717) (lf 918839889314185270) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 1103489670912180246) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2039929) (lf 14630469643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981870486713761816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 9371900852629469298742) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486237360290619402) (lf 138001058660388) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1153058959936684220)) (node (node (lf 112711552966797) (lf 14630469656) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719403) (lf 8043735284817523802176) (lf 3288719403) (lf 3288719403)) (node (lf 14832804037) (lf 1103496271069052996) (lf 14832804037) (lf 14832804037)) (lf 3293467)) (node (node (lf 117108525670547) (lf 981883686356729908) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 16644669560) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843409) (lf 828759098391920660) (lf 1843409) (lf 1843409)) (lf 3539285)) (node (node (lf 14832345237) (lf 8043645206227906461748) (lf 14832345237) (lf 14832345237)) (node (lf 175926223028272) (lf 1130514566271811592) (lf 175926223028272) (lf 175926223028272)) (node (lf 811091) (lf 8560199085085080240196) (lf 811091) (lf 811091)) (lf 105564659515403))) (node (node (node (lf 4630585349) (lf 981883680853491736) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 126456051843126) (lf 11879637157) (lf 11879637157)) (node (lf 936861435992506508) (lf 1130514568285077542) (lf 936861435992506508) (lf 936861435992506508)) (lf 17248821441)) (node (node (lf 1433745) (lf 954857689472204828) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (node (lf 16711950549) (lf 1130534363923857512) (lf 16711950549) (lf 16711950549)) (lf 3195179)) (node (node (lf 47832447000599) (lf 1409082) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 139652204838996) (lf 12953526453) (lf 12953526453)) (node (lf 1099005867796758692) (lf 1071957876451164182) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3440993)) (node (node (lf 12819095707) (lf 9371900851529957670964) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595545776) (lf 138001058463756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1859795) (lf 12214255627))) (node (node (node (lf 7231862348606289805445) (lf 136347495383064) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589961) (lf 119860458373178) (lf 12416589961) (lf 12416589961)) (node (lf 1958095) (lf 1130531061228175402) (lf 1958095) (lf 1958095)) (lf 3211529)) (node (node (lf 9731940489) (lf 8043600157037493141532) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 14630469704) (lf 1466419) (lf 1466419)) (node (lf 1126020867820175514) (lf 936849886690279432) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3522871)) (node (node (lf 1269787) (lf 14228488276) (lf 1269787) (lf 1269787)) (node (lf 864795044384964764) (lf 15302606938) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8121032807) (lf 828759099599880230) (lf 8121032807) (lf 8121032807)) (lf 3473785)) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (node (lf 46734143692867) (lf 1130517865612050452) (lf 46734143692867) (lf 46734143692867)) (lf 7986798679) (lf 1116998270033264704))) (node (node (node (lf 614411) (lf 15302492184) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 15033172026) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 134703329247300) (lf 14430150867) (lf 14430150867)) (lf 3227925)) (node (node (lf 12013707411) (lf 1026937273742688284) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 1008923977966157910) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701903) (lf 7010429357724455305228) (lf 69825498701903) (lf 69825498701903)) (lf 3547567)) (node (node (lf 15944730714125) (lf 17047060606) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 1130480481410842632) (lf 106115691372703) (lf 106115691372703)) (node (lf 139654017433774) (lf 936853188446388286) (lf 139654017433774) (lf 139654017433774)) (lf 116553869885451)) (node (node (lf 1315079680977813508) (lf 1026926280371077174) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 15503843523) (lf 1103509462121775126) (lf 15503843523) (lf 15503843523)) (lf 25233924200) (lf 15033171979)))) (node (node (node (node (lf 1597573) (lf 1144000075715018776) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 9371909859828724056118) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 1130517866685792292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1720444884563640382)) (node (node (lf 7527046286980775231620) (lf 1144037459110920216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1026938375670251584) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (lf 3440925)) (node (node (lf 117110136348821) (lf 1144013272942362676) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 9371909876321398472788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789635) (lf 101165002637332) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 8117414155484147122316) (lf 954862082686779444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575613) (lf 137997836861448) (lf 12953575613) (lf 12953575613)) (node (lf 2023669) (lf 1044949469739335760) (lf 2023669) (lf 2023669)) (lf 139649520484363))) (node (node (node (lf 4630683653) (lf 1144013269854748696) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 9372062982216054931510) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 1103509463195516966) (lf 1695823) (lf 1695823)) (lf 3195139)) (node (node (lf 1695883) (lf 1116987276057837596) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 9372062987713613070400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16644751572) (lf 828744803935240200) (lf 16644751572) (lf 16644751572)) (lf 3178801)) (node (node (lf 100615985488019) (lf 12886310976) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998273120780468) (lf 123159664394326) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15638257891) (lf 828753601236353050) (lf 15638257891) (lf 15638257891)) (lf 3457383)) (node (node (lf 15101075615) (lf 8486484157588052852788) (lf 15101075615) (lf 15101075615)) (node (lf 6644392003) (lf 1130517865075179532) (lf 6644392003) (lf 6644392003)) (lf 2040053) (lf 13690683403))) (node (node (node (lf 1122313) (lf 1008911876090232856) (lf 1122313) (lf 1122313)) (node (lf 828759099600830600) (lf 981901273039798330) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12396644407632502259728) (lf 1130507971886301232) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178765)) (node (node (lf 1187977) (lf 954848888547131420) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 126459138850888) (lf 3557187603) (lf 3557187603)) (node (lf 14832853205) (lf 882780300064096264) (lf 14832853205) (lf 14832853205)) (lf 3506491)) (node (node (lf 85232590831888008332066826) (lf 1144031964640034902) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 9372063002007264231514) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904835916005) (lf 936849888703545382) (lf 136904835916005) (lf 136904835916005)) (lf 3219847)) (node (node (lf 12013838499) (lf 954863182198292534) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1130488178931875862) (lf 125907840311491) (lf 125907840311491)) (lf 16712130775) (lf 1671179))) (node (node (node (lf 1663115) (lf 981901273039798296) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 139653278580794) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698602707) (lf 16443179102) (lf 14698602707) (lf 14698602707)) (lf 3227927)) (node (node (lf 14161207443) (lf 8043744272225569259548) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 1008926176989413466) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451359) (lf 666609716973174796) (lf 69825364451359) (lf 69825364451359)) (lf 3408201)) (node (node (lf 156132597514252) (lf 7822239241346715402292) (lf 156132597514252) (lf 156132597514252)) (node (lf 140200551833775) (lf 1103472077786349576) (lf 140200551833775) (lf 140200551833775)) (node (lf 909393) (lf 936856486981271620) (lf 909393) (lf 909393)) (lf 810733698323546123)) (node (node (lf 15369281699) (lf 12214403126) (lf 15369281699) (lf 15369281699)) (node (lf 15436726466) (lf 1130500273828397082) (lf 15436726466) (lf 15436726466)) (lf 9445854497302812360888) (lf 136354743648267))))) (node (node (node (node (node (lf 286727) (lf 17046683659) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 13691699254) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 137999044821018) (lf 44535120437257) (lf 44535120437257)) (lf 2056381)) (node (node (lf 95117487743109) (lf 981902372551442456) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 954868679756546112) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 138004682702958) (lf 1744981) (lf 1744981)) (lf 3408153)) (node (node (lf 29139004465171) (lf 9150566931048665137180) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 15034056800) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 3260747)) (node (node (lf 12684861595) (lf 864790088797077556) (lf 12684861595) (lf 12684861595)) (node (lf 1144019871287591070) (lf 1103478674856214536) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 860241) (lf 1044949475108126800) (lf 860241) (lf 860241)) (lf 963856087935844363))) (node (node (node (lf 1597587) (lf 1409048) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 1026943872557383734) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082829) (lf 1130496976098770982) (lf 114912724082829) (lf 114912724082829)) (lf 1153061709118554302)) (node (node (lf 253963) (lf 16643981336) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 9371927879724791709760) (lf 7449600047) (lf 7449600047)) (node (lf 1761491) (lf 138002668699728) (lf 1761491) (lf 1761491)) (lf 3227941)) (node (node (lf 954862087049461892) (lf 12215222326) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474425541) (lf 828753600967917590) (lf 128108474425541) (lf 128108474425541)) (lf 3244383)) (node (node (lf 4228112407) (lf 13691682868) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 1103463281961631756) (lf 141300197744817) (lf 141300197744817)) (lf 2056439) (lf 963869282075574283))) (node (node (node (lf 13221568645) (lf 1008906378532012056) (lf 13221568645) (lf 13221568645)) (node (lf 15637733513) (lf 125357210992698) (lf 15637733513) (lf 15637733513)) (node (lf 7449731147) (lf 138001058709546) (lf 7449731147) (lf 7449731147)) (lf 3293443)) (node (node (lf 1187857) (lf 8043591149838238384156) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 14227767368) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558297154224275530) (lf 8559982879317617229832) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424565)) (node (node (lf 117659959222418) (lf 1409096) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 126458199326806) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16040911075) (lf 7674728324857902694426) (lf 16040911075) (lf 16040911075)) (lf 3391859)) (node (node (lf 105563720745104) (lf 123157382692916) (lf 105563720745104) (lf 105563720745104)) (node (lf 15235326147) (lf 1103478675661520916) (lf 15235326147) (lf 15235326147)) (lf 8523817079) (lf 475147))) (node (node (node (lf 9740205138888510980100) (lf 116553870278680) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432214152) (lf 981902372551442490) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912791199888) (lf 138000521216048) (lf 114912791199888) (lf 114912791199888)) (lf 3162383)) (node (node (lf 14027202705) (lf 8043645193033766928412) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 16643981384) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3309887)) (node (node (lf 120407060603027) (lf 15033794656) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 1117019166726881382) (lf 34638576148511) (lf 34638576148511)) (node (lf 1957999) (lf 936849888971980842) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 12013887651) (lf 12214288438) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 134702523662358) (lf 125908377182341) (lf 125908377182341)) (lf 16577781975) (lf 14362001419)))) (node (node (node (node (lf 286739) (lf 85765799510040) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1026937275487518774) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (lf 2007261)) (node (node (lf 95118293049477) (lf 1008926169741606936) (lf 95118293049477) (lf 95118293049477)) (node (lf 846771849111306380) (lf 125358017347648) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916741) (lf 138001460740158) (lf 14295916741) (lf 14295916741)) (lf 3195163)) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 136354744336504) (lf 65424633159703) (lf 65424633159703)) (node (lf 23623114832) (lf 828744804740546580) (lf 23623114832) (lf 23623114832)) (lf 3391829)) (node (node (lf 121506572230797) (lf 1116991671687921716) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028272) (lf 1130507969201946632) (lf 175926223028272) (lf 175926223028272)) (node (lf 974947) (lf 1071984267011932264) (lf 974947) (lf 974947)) (lf 1144000075715018763))) (node (node (node (lf 872488965) (lf 98959939239960) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 15302311990) (lf 15503581351) (lf 15503581351)) (node (lf 114912724033677) (lf 138001058676774) (lf 114912724033677) (lf 114912724033677)) (lf 17249067201)) (node (node (lf 81605370723245044590002182) (lf 819749700650844188) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 15302393920) (lf 16040468655) (lf 16040468655)) (node (lf 15101255893) (lf 138004279394398) (lf 15101255893) (lf 15101255893)) (lf 3260711)) (node (node (lf 47830433718291) (lf 116559775957050) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953526455) (lf 1144039663905783892) (lf 12953526455) (lf 12953526455)) (node (lf 1099005867797004452) (lf 936849887629803542) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3342687)) (node (node (lf 1302679) (lf 1026937275353301044) (lf 1302679) (lf 1302679)) (node (lf 12953526449) (lf 1130496974353940492) (lf 12953526449) (lf 12953526449)) (lf 2056419) (lf 1144013269854748683))) (node (node (node (lf 11074183301) (lf 116553870163992) (lf 11074183301) (lf 11074183301)) (node (lf 12416491657) (lf 126450682888250) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 1130517867088445482) (lf 16040730831) (lf 16040730831)) (lf 3547567)) (node (node (lf 3288473609) (lf 9371756723147742019612) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 14362001480) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 855785093397463048) (lf 120410684874907) (lf 120410684874907)) (lf 3408183)) (node (node (lf 153933305790484) (lf 1671340) (lf 153933305790484) (lf 153933305790484)) (node (lf 12685058221) (lf 1026943874973302874) (lf 12685058221) (lf 12685058221)) (node (lf 16577781927) (lf 936849888569327652) (lf 16577781927) (lf 16577781927)) (lf 3408249)) (node (node (lf 123158188490896) (lf 1144039661758300212) (lf 123158188490896) (lf 123158188490896)) (node (lf 14161633475) (lf 1130507970007253012) (lf 14161633475) (lf 14161633475)) (lf 8523800679) (lf 139647305891898))) (node (node (node (lf 106507) (lf 117661435084824) (lf 106507) (lf 106507)) (node (lf 1342104577880973322) (lf 14630469690) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5839167571) (lf 1130534360165761072) (lf 5839167571) (lf 5839167571)) (lf 3293455)) (node (node (lf 1812127763) (lf 10469572636) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856932) (lf 125358554316884) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034775) (lf 6272559594774731063308) (lf 53332690034775) (lf 53332690034775)) (lf 3440961)) (node (node (lf 981870491076804746) (lf 1117019162968784998) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251527134608588390430) (lf 9372063008604333998182) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 139654017630414) (lf 1044936280431722544) (lf 139654017630414) (lf 139654017630414)) (lf 11542921227)) (node (node (lf 1315079680977813508) (lf 7822284278442500816950) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1026937276495052932) (lf 1130514567211335702) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 206716307161192) (lf 14630871130)))) (node (node (node (node (lf 1138821) (lf 125354794778648) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 8043744286519220420662) (lf 125906229436549) (lf 125906229436549)) (node (lf 12175256455500754599946) (lf 1130507971080994852) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2089087)) (node (node (lf 6346382602072256233604) (lf 1117012562409111576) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (node (lf 14832803989) (lf 134703328510020) (lf 14832803989) (lf 14832803989)) (lf 3326235)) (node (node (lf 117110136283283) (lf 125356406571060) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091735) (lf 17047322750) (lf 105015777091735) (lf 105015777091735)) (node (lf 2105569) (lf 855785094202769428) (lf 2105569) (lf 2105569)) (lf 3359063)) (node (node (lf 12684861581) (lf 105565196386356) (lf 12684861581) (lf 12684861581)) (node (lf 21475369008) (lf 1103496267042521096) (lf 21475369008) (lf 21475369008)) (node (lf 811059) (lf 936856480941473860) (lf 811059) (lf 811059)) (lf 116559775957003))) (node (node (node (lf 1409392645) (lf 125356405587992) (lf 1409392645) (lf 1409392645)) (node (lf 12416508069) (lf 9150620988537844842550) (lf 12416508069) (lf 12416508069)) (node (lf 990906280989769868) (lf 1103496269055787046) (lf 990906280989769868) (lf 990906280989769868)) (lf 1157564758855778496)) (node (node (lf 1695889) (lf 981879287236476956) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 9150620994035402981440) (lf 12819226791) (lf 12819226791)) (node (lf 136354475983060) (lf 5460866824533992112136) (lf 136354475983060) (lf 136354475983060)) (lf 3244331)) (node (node (lf 84022336846697872777953286) (lf 136350985551930) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136902151184565) (lf 8265123247394833252438) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 8560172038198548529174) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 12819095703) (lf 8043744285419708792884) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1130507969470382092) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 12214951990))) (node (node (node (lf 73735) (lf 139646432919576) (lf 73735) (lf 73735)) (node (lf 15637881009) (lf 1671226) (lf 15637881009) (lf 15637881009)) (node (lf 1712209) (lf 1130534359763107882) (lf 1712209) (lf 1712209)) (lf 3227913)) (node (node (lf 1187981) (lf 100066027552796) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 1144034160575987784) (lf 3691421747) (lf 3691421747)) (node (lf 9224362949183415074970) (lf 101164197330952) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359035)) (node (node (lf 50031738724379) (lf 1117009267364134996) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1117018066544164954) (lf 1564735) (lf 1564735)) (node (lf 7047274569) (lf 855785095410728998) (lf 7047274569) (lf 7047274569)) (lf 3506553)) (node (node (lf 2886000675) (lf 864791188308705334) (lf 2886000675) (lf 2886000675)) (node (lf 1459205866317692932) (lf 1103509461987557396) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7986667575) (lf 126453166161992))) (node (node (node (lf 1155211) (lf 126457528238104) (lf 1155211) (lf 1155211)) (node (lf 95669055742090) (lf 1144037459110920250) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698586323) (lf 138002266783818) (lf 14698586323) (lf 14698586323)) (lf 3277077)) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995733) (lf 125358688534614) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909938767) (lf 7231790286609372577804) (lf 52232909938767) (lf 52232909938767)) (lf 3359043)) (node (node (lf 1279038238836817932) (lf 1144050656337707128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200686117047) (lf 1103464381204840456) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144045712428351662) (lf 1044939579503476798) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 117653515730955)) (node (node (lf 160532187619332) (lf 105565330604086) (lf 160532187619332) (lf 160532187619332)) (node (lf 15503909059) (lf 1130534358420930582) (lf 15503909059) (lf 15503909059)) (lf 17249018089) (lf 1117015860944044043)))) (node (node (node (node (lf 1204363) (lf 98967589650456) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 8265123229802647207990) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 134701181026340) (lf 927853687049044106) (lf 927853687049044106)) (lf 1720444884563509310)) (node (node (lf 139275) (lf 1867800) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 117660629778496) (lf 4228243499) (lf 4228243499)) (node (lf 1540295950055694418) (lf 1130517869235929162) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3490077)) (node (node (lf 117110136283269) (lf 954863188104085558) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 1026940576035717204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789603) (lf 1044936278552674324) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 1302559) (lf 1035926877187407924) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 1103509461182251016) (lf 106115691389105) (lf 106115691389105)) (node (lf 2056437) (lf 8781695128555888640080) (lf 2056437) (lf 2056437)) (lf 864790088797028363))) (node (node (node (lf 4630814725) (lf 100059450884120) (lf 4630814725) (lf 4630814725)) (node (lf 11879637129) (lf 112163071459386) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 1130531060959739942) (lf 5436465227) (lf 5436465227)) (lf 3219847)) (node (node (lf 1433759) (lf 6715425576528734748700) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 126457528238152) (lf 1450033) (lf 1450033)) (node (lf 16644833494) (lf 8559964864919107715080) (lf 16644833494) (lf 16644833494)) (lf 3211569)) (node (node (lf 118209782145171) (lf 1116998272247857216) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 9371954913417183887446) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108608643239) (lf 7453250302382673575962) (lf 128108608643239) (lf 128108608643239)) (lf 3285391)) (node (node (lf 12953297041) (lf 119858847760436) (lf 12953297041) (lf 12953297041)) (node (lf 11880144581317376901187) (lf 137998105296908) (lf 11880144581317376901187) (lf 11880144581317376901187)) (lf 2007269) (lf 116553870163979))) (node (node (node (lf 40133852209157) (lf 12885426200) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044936280432230564) (lf 1035944469373550650) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 123709085573325) (lf 1103489672657010736) (lf 123709085573325) (lf 123709085573325)) (lf 3195149)) (node (node (lf 11879456905) (lf 981870486714007580) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 1867848) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 7674755336560062316552) (lf 14832853197) (lf 14832853197)) (lf 3522875)) (node (node (lf 85232590957989897477251082) (lf 1008926174841929818) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 15302656096) (lf 69823350956087) (lf 69823350956087)) (node (lf 15638257893) (lf 101166210596902) (lf 15638257893) (lf 15638257893)) (lf 3416479)) (node (node (lf 15235063971) (lf 963870381587251254) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 1103472078725873686) (lf 125908377182403) (lf 125908377182403)) (lf 16712130743) (lf 963886877818667092))) (node (node (node (lf 1155085) (lf 125358553333784) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 15435874362) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134467) (lf 16845832286) (lf 14430134467) (lf 14430134467)) (lf 3277079)) (node (node (lf 12013756563) (lf 117658213859356) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759956) (lf 125358956970074) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364418639) (lf 8559955859918876213260) (lf 69825364418639) (lf 69825364418639)) (lf 3457353)) (node (node (lf 1279038238836817932) (lf 8043600170231632674868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551833759) (lf 1130493675550572552) (lf 140200551833759) (lf 140200551833759)) (node (lf 909361) (lf 107764488323140) (lf 909361) (lf 909361)) (lf 85765799510027)) (node (node (lf 99517413499043) (lf 1116992771199664182) (lf 99517413499043) (lf 99517413499043)) (node (lf 15436792002) (lf 138001058578458) (lf 15436792002) (lf 15436792002)) (lf 2089211) (lf 139653278687358))))))
set_option maxRecDepth 524288 in
private def p27851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c41b98077000e30ac4a48e07050231143218e491d0d190e0eb82a500b618042ff86bf17fa190c1108dfb18c2319c2628bb58ad22d6a321c6bf17fa3a2c152805b0d5a190c3358bb5015d0a0603b85ff056609dc1408387071609ec197801b01ae01ac12e4e0780e201cc5fe8c451c0e0acc012827a9d0f3a2c152805b015e19ac32186ad0c7639ee02d821f1c1a074462282b304f518ee2ff83070c7539267448e8686e70dcc2ff863b87060e8462d4373800e25240d88e4918ca30ac73d8e41188a075c152805b060e087c35686430cd618ec1b94e8b8c02111c6fd8c6086e72ec403780e518ce112405780c9171211347368373018a005c6e24e6d81ca392e28a81cc9c9330ac73d8e41188a075c152805b060e087c35686430cd62ec403780cd088602bc0cf863b8c761afc5fe8bb5834a319a35fc0791c9518ee5f281a918cd001e4a485ff056e3a2c7248007033e0e1c1c5832f0636316c1c6819f01420a840398bb505861af435f863b0c7e1acc32f8e911cda05cc040800304d9001e4a48e491d1639ec72082b70bfe06c4734838707160c6c62d8bb5071a001c21e844308921e6406280e5194d001e03980cb000d39267458e7b1c820adc2ff8c47062a392274cc063000204da74bc74b0cf93a5633e8e938e9619aa748ce91180e06a45ee4e91834206945f9400785360b0c72986bd000e016431d8be10d6609b2747c07100e62fea746c0d3019e2e62745c2b700ee3a044a485ff03620e1c1c5838d062a0c6c06b80c51d12311c5f48c5b17fe0a840d08071087a016472980d3089a31ea743cbfd03422f92723c0770322391a33cc75b0cf1394603180af1ca2194a742c73f0d253a060f0827a97b70c541c14949929239cc637494997b6252430382bf05120acc7348c8697b706c45ed4e77834204da72dc2b706452f6e74383071d0225241418c6f1d0a2e9406780570502315c14a8e770bfe396c1c381c7056e06446218bdb1c1a00c4354863b0ca6018c643814d062e2fda744c1851cd93a1e2ff8e5b07053a161278c869bef0b0c6fb821e9d071d6c3544e81929239fe7398e7a9cfb1d743474e7b8c0e39e6146829100f60acc3834e779292181c2ff80b1016602d41c382cf01ae0a3473ac2910e0f076c13d400982ba1a3c349863f0c8a19a438380af00121042739c1b10bfe39c61568e6f874a0e1a736c6011cd701e40b64e698bfe06c4733c3a1070d39960da8e069cc719fc39f86ae9cc304dc0318e5f8cf21d6c3294e5d8082371272dc3a1190d390603d8e409cb301040354e57884e1082324c6490d6125264a489689cab1ac405786490cdd392e3008e549c830acc13b4e0d83ae087a4a4c5ff12920e0c7208e4b017602fc14982b7055a0acc6218c6f18ae016c0398e0d196218040d481a517ee302c72ac0f902e138361c68cb11c8a394c0678ba51c1a01aa729c2c3015e1af4728c75b0ccd393e30080d305861af431d8667015e10fc7214e4d85861af431d8667015e39146584e4b929217fc724c1b10715391e02480969c8b18042228e439bf63292720c5ff1c7f02cc6d8c0b5071525264a486030b4e167c2b183330bf925264a48db112e538362d7859f008a011c2994db18aa60d5c1c285ff12e932d66d885ee9293252471f8cb50b5e169c2aa89451c1a154271fc55b196925264a48e3f12de155c65a4e3f8b5e169c11885509bf308346fc4e078c0236d603c8170870b171c6da4383870a02fc1c146d588b2156c703464f8c9e1b52710c2f103cb388436b41e383c607942dd464d89161c4c2f9864d0ead38f6045843a9c77055c0bd4e398e260b6432686c905e138de1788e358e9e1b163af86c49c5f170c7174e3388de122a718c5d5093d38be17082fe9c5b04141784e2b8b320bc2714c5c70be51bae0ef802a8ca319443754e278e22122a378c7370c9a1bc41c94e258ba6187a711c6eb0d9b1d8c36646c78e1e1d7c399464b8d8e0e4c32586ee8ec31d84710c7630d85387e16b82f09c3b04d418847498e92166a70dc69d0e231d4c38846898c9a1a2270cc64b0da20c4238bc7630e2d385e70885ba9c2b1a74709c7530d8d384601280270a49383e2eb8135094138362aa82311289382e15882749c1313a41f084329c0f17bc702c50908d71d443a9873488c7118c05b846a8a5b16fc2964e038c5617f2700c60b0c2613940e581c903620ed26ffc2f901ea04826fec3c9083937ee03e84510792108a6fcc5c3066a0d2417e4df78d5237d63ad86bc9be717fc3178df1869618526f7c0b7018207226f6c3fd0bce0fea6f5c73f0cfd37a62288de787fa379629e85430b75378e05e802a83bf07740ef85ba9bc311441fd4ddf8bf613026eec0dd035e071a6edc4e5086d1436278850c9bb303740d781c89baf03740354dd581e2048a0e7c4e50875072e0e780b30395374e2ff8a828a33038c169441d80fa114420e45138a32144c30a4dd1972a13145ce4dcf8b86083429a4dcd889a372e1e083fc9b9311342344dc7889a0ff26e2c0e100d5370e22683fa9b83085c101802a9b7f13b41a986149b7b13b430a4dbb856a09da6dcc4e50c2936de2a68da29b6b17c46d9c61d1b631d346d7c7630ec136b62e585f29b5704040b54da98b9a17ca6d3c47908f600aa6d2c2df06b20d026d1c1e1056208ca6d0c4ef08e6131a584c4591611) (ReplayFast.packedGroup 6 0x2bc0d48c8e8d0b2edc0378c5d18920a5413681d703aa30c460b823718e518fe13d8c4886b71afc30385ff0c060d6c31f8c051de60ed419a81ad1d120a441048a790d0a275451d82d91dc91a1653c8369145d18fe40486070b66169c1938321045a3a0411b832f051218fa1adc8090c0e16cc2d3838d0c7e0d9c1938321045a3a04753421b98b630041ad821b06cf0e347808efb1ba5086e62d8c0106b630143288bfd0532181c3018ef3076a086c5fd8e8f1dfa0a245fc824f03ae2dec13680cf0d6637d4161421b8c06181c3288c5b18020d6c77983b5066a086c5fe82990bfe09a415882b517f2302c02d8b4d1de2201c4ea88a914760b641b3830b068e1b5c3b18685180e112472980cf02a10d6e10d80bf016a19445fe8c5b18020a642d985a7060e08b45fc831f065e0ccc195835b04d20ad460585ff039a2d343548ef115752d366058ef11ba51aa62ff835d13aa22a45b882d9068e1b5c3b186c30e9a0bc46d6810d169a12bc59a463f8bfe24d44ba835d12790d6e02d8bfb1d1e18fa10dcc5b1802194430386031dea2fe41ad821b076a0cbc3544ef59802202430385ff0c063a0477e8ef5126a25d41ae893d065e0ed277ac6071de93bf66008607180a3bd6144823717fd3bce7808a48980b17fc27ecf031269086e328880918b6181c301821b06b60e341da832f09f92026303807b00ee0a343cc46a98c0217fc0d781bd17ba301c1858a3b144613c451444fd80b619445fe8c5b18020a6430085ff1012301451d87b5144618ec354875b0d7a0b0c06380c509fa3bca602c8090ca2316c60086070bfe0da4185897517ba050c012827b051208245b548098ca2316c6008607126a279c1858bdd0286009413d8289041229e21adcbf90ca22ff462d8c010532181c77a835b1ba624d43e487c714920d7c31d86ad0e961adc1378bfb04f6076c14880d7038e025452b435b9dea316c5fc865117fa30041ad80c7019e071c5e48b7a86b73c04183805b053217fc77e835d06b6202431d86b10e5a19bc6028807015d30162ff843d018a15d40728c0b0886301231dc05b0c753bf602d87d305861b043a586ad0c77383410f863b17f53bd662d81af17f230042d985a717ba0c9c1858f0113cd316e3288c5b1da62ff2753c237051119467398ef50b3e16cc2d785a70bfe19446008efd05963c04753835d1e0a0c7c11a82411dfd3c162cf85af0bfe092412b8eff8a5e2daa753cef50ca2300477e82cb1e020b142d985a71d4e08c477f831e9d4f17fc2b88ea718153bf63288c011dea167c2d985af0b4e17fc4ba835d06d224f4493832f063e08d4120852f12d1194677a85b30b4e17fc35f8efd047a0c9c3288f0105963c0e4ba8369124d3c062ff8f0106b20da455d4f018bfe28ec1ae89f68ca316bc2cf8efd0492095c29786bf0b66169c11e83271dfe28bc77a82bf05be19441a14eff8b5e167c12482570a5e3bfc55746518722194436b4eff859625a277ec6bf1dea16cc2d385ff06423bf416589751dfe249a77ec5b30b4e0c8477a85ff1dfa27dc55d8eff86d231ca77ec5b30b4e0c8477a85ff18e60d741ac8a3a9deb16cc2d38dd3126a0b2c5248e731dfe1afc77e83211de93bf62cf85af1df93bfe2cf85af17fe3bf612482570a5e29e277dc35f13cd3be611a831e9def38d41774ef593ce0d7c6394ef398163bc630c8c069ddf09c435b874b0d5a0dcc764c5370add399e0db832298b73b6c0da8ec91cce316a776c5d109e6187a775c2d905dd3ba6645844719253b9e0da838a9dcb07b42ff833b066a2dc44ea82ef0d961bd4771c7591b513b8636586f50eb217ca35fc1b30d7d3b7e03c860101e6062c0b74edd83620e1a76dc2bb055a0a02764c1b50d7e16cc2d385ff057e0a0415d8e6707163b241914ed985be0da41a14e4781ae391a76bc5ff05763b5622785749ba337445bd44fd887a114c22784fd1ca6034c6538c9f098a3012769c2bf05023b4615d8ecf8bfe11542ba4ecd8bfe15d2765c44f01893b2611885709d8f11147594ec581aa31aa732c0f31cc93b0e06085749ccf17fc7334ec1857e0a0275fc0dd038d3abe16c8eae9d7b1d6c3594ebb8c0237ec6264eb98e961ab275bc74b0cad3ad63008dfb17293ace6fd8c349d6301640578e9502753abe17781e583ca0d0a756c7630dad3a3606780cb1d1a19145ba463f83ae18fa755c0c107153aa63008dfa8c7f18fc7064ea78bfe2ad42b48aba9d4b38d42f84ea3898a3142750c58318a93a7e0218dd69d3b17fc51d8569146938de71b85f09d3717fc2d985a7036239a4191838a9d271d7432f4e91860e3832140c9490afe0a02745c013082d3a1e02580969cf71d7435a4e579d261ab233fc05b06e513f60ac84fd180d18fe355863f0cfd3926333875b0cb9381e28a846498d701dc0208096979301ac30386050082010c0ce464588961912321c66b015d18ee0e8827a86e7075c1104281800e25241b986430c7630ac0db8281188a075c04f8077054a016c2ff867f0c7e1aac73d8221060e14dc1c580c30956100233fc6b504d9191603b86011cad18ee32180c701420dcc4a4800718560a9402d8be503620a0462281d718d62e24744863b17fa087c07786af0c8a19fc09b814d18b62f241d08191038d31ae003894918b630ac2d785a70b3e096c127855118d614bc29c8b648c87)) (q (ReplayFast.packedGroup 6 0x398464f4ec7898a2a9c0688ca71d1f0304730c0b317f12fae19f8a6e954f05b40d683091de63a3c0cf80c1017e015c76381af0362300473080af0cd21d7434786b50e062a9c3008dfb1e162fac0778161067e3c5620a8c8a9e0b2fdc7828c929e1718042ff8c4918a2315c783c61916b53c16077833f02c12fae5f58bef1e071d1c20b46718ce202ba763c1ad06123bcc747819f018202fc02b81b11caa30047268e61015e19a43ae86b504df0cfc1374ea397e613145f74e9b996213147214c0198020a7c1508aa7192530067798c49154e30026efcc011bbd398606080bf0c023b347228f0b0c75390e3008e429cab18046478dfb098a322a726cea31d75377e62482a119253036007826a981702bc333875b0ca6019a603c4990981300614f8e6097bb3adc3854aa78bfe3b1a3a3c29f067e004c13847078cce02ba371cf0d05323122332c601088a37ec64546478c8e0a941538c308c8f310c1518c928c7737ec65043bd88d2313a1b7c5ff0c320cfc5414309835e0c221b3c53707f90d6e72a822086130c2406080bf0bfe3c0c1848bf3035a2f7405f86010bfe3aa45f784c516b6186474d8bea861316cc2d3812d154e0c241ad835706160c9c31d8647077a0324185866501de0c2c15180c1017e02e402b85ff06ce0cfc1b78223043e14dc0e881d30af209ec3838c0d18ae2ebc30c8b4d037227ea1b7c19f0c021ac4356872d0e961a04371813b06de13cc27c8a43037a287a1dec30b0c7603bc03882a3033e015c33283bd03a6087c35886ad0e5a1d2c33786810dc602bc09d84ff06dd199663f8c67075e290c33289d68c8f2a9c184835b061604b42d985a706ae0c9c31d8057019e0c3c3238cb100e20a8c3a38c5113b30cfc4f34747833e030405f80b90c0209ec01484231ca6111c650464780ae0a8c18580cf061e18ec038819f1c9a18642248f068c7f3c14057463b854606b40cf80c1017e02e42ff8c070c761ab43a586e306de18642ba8c0a877b02fc2ff8367067e1c1c1de83af148627ec0ab84f111a206ec4f943bd988e09f460a43678c0227644f0435b835a3c6c6008aa7025a16cc2d38327017e3c641848f1d18e60d6c1b343bb817e15d21b3c1ad180218047548c8b098a2a8a1adc1ad180201c40cf8057075e2f940678297061e324c2248e52861f030405f8ecc861304b40d680bf06ce0c2474d8c00861302fc09683671e322a9c06085b30b4e17fc78d832706b618fc038819f0182015c3008309191a034422080af0cd219ac3ae874b0e061ab411085371bf6322c2628411076e0ff2184cf1d18e60c3c184863f01de0e3402b83bd04421ac43968ea91916111426283ba877b030405f86050b3e17fc2d885370af2324c29c8c911b9a14542fd81cb1bbe0cf408e849a877701c40cf80570cde191c34a80af02ba033c0b98f15071e005437683bb077a1d7c3a3859a9e3b18fc0778071033e015c30085ff1e3a087c358872d0cde1a0409d8dfb1916111426280af144a03442798c8d0a2a287a78ec0c1017e17fc1adc2a506b53c6e09680bf1d353c6674d8c8e86cf04b42d985a706ae0c9c1b34f1783b60a42332c071054602fc05c8057067e055c628827b04fe07445df821f019200bc04086650d612fe628a846893b303bc038819f0bfe27ac27d84f91d6220fc03089d8954f04b40d680bf0c0216cc2d38bf91d360c9c6188c3b154e3c6c784c6010bfe3c241ac835f14e52a9e05f80c10bfe3c6478b4a438c0217fc4f88aa706d2290a78ccc3b017e04b474d8c31035a2fe430085ff0c323c64613833f14e63c6e2628eb29e3330ec05f812d1d3630c430c82a71d3206b45fc8071033e030405c80570c0217fc13d8029084630d42628aa7185e0ebc61580cf1ca53c5e2ba8c429e27015c789436b867e0daa78ac0b3017200b40178035176e3c54644463f817e02e40e881d70c7d3c5621780989e2700cc0314f1198ae09f46124f0f80ae3942786c29f052a3172785c0c1017e17fc2238cb11d8f15342bc4e998c023b1a730c2a718ad196e02b865b0e5a1ac410f800f0006398232dc0570cb61a0474c4e458892391272bce5704453c2630085ff144a0d744f04f07815e0dbc782c66d0e7e1b92781c57517ed3c0630084451bf62fba5f2cc5d06162f9235dc72d0d7530460db831e8e0f3044622807b0e0d3bfe77f8c0a84fb076c13e4eff867e315a37dc74b0df53bf60ed828c84ff01dc13f82769df70abc2ba4e499c9202ba77acc45067e31725edc5ff17b53bce03d82b09de322a41cb427d80f609f413c4ee59d6e1982753c33f04d53a2623984ef09913a1e0da8e81855a0e1a6fac07304d5374e0da832698b70d741c84c178c0e0a4414782a904f51b663af86d8980b1cfc35c4bfd8d7619963968664979f171c27886d4969b01dc06c82831d0d22a635486ee85630784158827a90131d4441c89b10216232a3a8c7510212043447b47519102043c40c471f8e5a191a387c4710c991b5e2e385f08d7f1d94359c75f0e3d1aa63a987508d0b19bc057465f8e3a1ce43b446518ebe1c3a10dc2d905e105b63288c5b02da086a1adc575192505c612d8c9082db20241ad86bf17d6016462e8601035a05c40b68e89004a009c0798173176e2f3c03780cb006e020432f865d0eba1d6c33486b30d0a09ec0618293056a108c6498c8b088e) (ReplayFast.packedGroup 6 0x204176810902e604845ea4f058eba1c0a767c07b05520312210c07d08412ede767841086cf09bc03880570c022edc7958f05191e30c40d28dfb19163bec32380af0cd21d74381836708213cae3008441087e18ea782cbb704de029430085ff1df6191c7828c3b1886186453987f3067e309c15480e301893c163008dfb00e2068c02b80af0cd21d74381826f0bfe3ccc795833f14e63cc40d1807104de19a43ae868f067e058407480a51e0a3cd625581449e5719a43ae870304de01c47958c929e6701c40d1805706cf0edc00983669e63105c7964f2f80ae02bc333875b0ca6019c001835a9e4f038c0e44bb784de01c402b8601087a3c9c64781a51bf611546458647015e199c334875b0eba197435a8703082200140098bb704da31225dbc27f010a2eda793c43d04de01c402b86010bfe068c22a8647015e19a43ae87031bf61d1c7938f2b067e105c5398f2d8c323282795c4570c0a18042ff8f2b0c3210445828ebb04fe10da793c05704de115421e80710346191c0578747014a19a43ae868f0cda1cfc3948f2f0cd61d2c35683b70022004c0b0833f1e4e12741ff853704413c9e0d1843d018602f41388f2917e6314413d84ab1e4d1d1e334875d0d6a01c464987471e593cbe30085ff18763c1c6214f2d8cd21d74381843d04de01c42088e429e57105c6504f298c321412793c02502893a560578e9502713c962ff8f0a9e471804211c07d08453c8615580c49e3b2ef413f8c4e9e33101c22e4efb8bfe3bea5dfc5ff177d3c461558ecc9ddf15bc393c0570e4d09c60d1807104e13b3e02b800500cd324e335874b0d5a315c03d82b118860d5c32380a500ae3c4415481d304f6087c01283070616050c5fb4bbf857215d2553c30b0cb50a8614c82a3185509c6077830b1d6109be3008dfb154e0a8403880a504de031c06780c901a2319c5df8ca71ce601dc647827f18a20cfc13882ab0d6f113406242718bfe2a0c0678c6701922efc13f8c51014632c461d81d704e21adc3a586ad0ad2028c02b837284ff0aa413f426f854232841378c8f154e0a8414080a50bfe0ab4792838684df2a9c1508cb1088e01c402b81a3054e02bc334875d0d6a324c779826f18a1324e55382a11962111c03881a300ae0a9c05786690eba1ad461d8c9318a2392e19f81d704e1324e1508aa71962111c03881a300ae0a9c0578c930afe319a649c6670eb619741508071055209fc1b68bbe92930c1c1c547cf815e19a43ae86b504d51b964a48c9286db00bc04242a18c0237ec26282a11e5a13141b68c4d154e3bba1b6caa7054213141548c610afe3292150cf19154e13146528e45034a01c405280571d9e3134150836d0dca322c3e780af0cd219ac3ae874b0d6a1ab47978f288f9f033c78e46e5989a17fc19f86190f9e0dbe07280c486db2a9c2628ca51d9e31341508e45034a01c402b836d015e033c6308e7306de322a1b6caa7098a32947678c4d05423c6405285ff0cd61d2c356836d19160e2c1838f211e5e30d21b6c66d0e7e1b9405b8ca50542069419f861906da0e347254ecf954e13146528e45034a01c47918ecf1e4d3c8e06780c918c209fc5dc4f19954e13147918f2b189a3c64796cedb19153cae64f8ca505523caa791c4c5193e03445538ca51c8a069403880a500ae3c8c7938c4d054202bc334866b0eba1d2c35a86ad1e523cb46458f2f9ce6001a796cc9f194a17fc19f86190f9e03140718f2b8b0a3182794c2a1014a17fc61a8f2919160e2c1838f209e5330d40eb82a11d4f01c47534f2780ae01ec158827b186a00a40e882a506cf0d9c1ad4f23898a327c0688aa7194a39140d28071014a015c2ff8ecf189a0a84057866b0e961ab478c8e5507160c1c7908c35062a31da790c0571c193c662628eef86de3292767c0bd154e13146528e45034a01c405280570bfe0ac413d8c35004a074415280af0cd61d2c356821f060e050c1c58ea30616322a553c6011bf63c8c553807100ae17fc767844f1e320a4c15c82b5187631440eb8eee9e333c64767cf23194201c402b85ff194e034421f8ecf01860a4c15c82bb056a30ec6478c5103ae068c7904f25873e31fa791cecf098a2a9c03886011bf63c8a5d8c0cf01922ec2791c2b505720a4c0618057189a30d40eb85ff1ddd3c86764835a9e3b39cc6304e618c0e01ec13b827b018a076c7304c4b893a0512553c159154e3c7415d8c4b191d3c766258c8f1cd231fa78cc44f1d992a9e5538f190576395278ccf19154e131464582bb1cd231da625c0710bfe0cfc628807b05620ad4625827b187632840e882a31e3a3c7e76a8ca69e3b015c2ff80d1087e0d6c29b84550af13c6e22985749e33114c7664f0b857615d2763c0d701892a9e262815900e217fc19f8e4d00f60ac415a827b03a2312c76a8aa69cc3036c1484c4b80f60ad413d80290c02114c2114aa780ae17fc64f8c3508aa034422082a30af21c9e29b835a8cfb113c184c5ff056a15d2052c16d1d8e180453781b101822a9c06880a5067e398464640a5817e03041848ecd1d8e06c477986010bfe31246288c570c32029456b83fb08020f042a28c4b08123152052c0bf01820c245538ecd1de6315c0d88c4918a218640d78be101de3b1c052819f00ae18042ff849d0a0a1c9c56b874b00c219f409c4ec781822a9c0688ea91d8e))) (q (q (ReplayFast.packedGroup 6 0x18041588beb03a200447228c8e8023074400882b90bfe10f42ba401183a200443328c8e80230dbc300826f05620cfc00881d1014a30ec05589e106162fcc056c4ab029102ae19f826f187602ac0568071014a015c2d985a7060e0c7c706832f0d621cb434a815f01ca05cc0e3436f84de07bc1588011067e104413486070c020dba208c2b1067e09bc30085ff14e6074427a8a6b09fe299c2228e9903de0294303860308222784184830b076a070c19a8f0111be21444c58143021203c45e844118b66169c255832686e71cb40e3869502e6057a1b7c645051a24c2008c1d1002218046fd8c9f088a329a184cf0914850ac60e882b11c8a32c422386010c750ac60e882b11d76111462842b1887a0c22138cc65188a0ad473041d183de09c414085ff04e20aec00881d11daa315461c41d18e8e074414a80a50bfe09c415d838b060e004403880571c1a1ac4396866f015e069478f41d18e8e004413882bb1dae02942ff838b060e0e1c1c68057189e01ec158827b1872074414b8df684e31d1c0f7826f00e2015c3008bd504e23bcc37180af0cd21d74381837306de395a1b9c37300222f5403880570e8e07bc1388ef30dc602bc336873f0e5209bc62b8c491926104475085450801104662b826f093a3ca43e1437380222f5403880570e8e07bc1388ef30dc602bc334875d0d6a1a3c208864706e63232323c26f00e23032208cef3189e0dce2278bbe84e300445ea826f00e2015c30087270c8e02bc334866b0eba1d2c38186ad04e210446468c311bf6322c1b984170a6e0ee46e68c88882309bc1b7c60117d509c60088bd500e2015c3938647015e19a43ae870304de18041388c8d186237ec645836f1b9a32241dc841086df02bc334875d0e0614dc745835a84e300445ea807100ae1c9c32380af0cda1cfc39481ef04de02941388c43184e30e42268c3b1cc2186460e850284e300445ea807100ae1c9c323874704de18042ff8c9d06de1fbc63780c30a6e2ed4138840086df1c9c00881ef04de029430085ff057a315c64987c30c321fcc1b74c9d8c0217fc6568bb518df02bc333875b0d7a0d9c1838f0905851fbe03d87470fde09ea393cbd503de01c42ff84550e4e3c346378eef186131be0388057015e19a43ae86b50d1e09bc606472788aa1c9c1848c488e4f2f5422a874705320c2475d8c2700e2015c05786690eba1c0c22a826f0bfe15bc7458726981b0cfc60681608fdf0744768474783de1d1c1408747002207bc76b8c648e8f00440f78c6500e2015c62e81a30fde31bc15380af0cda1cfc394844d18ba31bc0d1826f014a319c3a38619188a140c7308c1d8a0e2fde05a8dc88fdf00440f78c65089e09bc30083090fdd00467958010976f0cfc18589e0802307bc008828100222edc60e8bd500222edc7748bb70b0a0044323807100ae02bc333875b0ca6377c7218c431d66019c2038c9d07820fec138c49d095609c45fb4eb380e2015c05786690eba1c0c13780050821377e5db80111d9230767798ddf1dd2068c0388057015e19a43ae87030d6a3bcc008826f0f8630747594ec997aa00445db86471dd2004406180bd1d9209ec0e88ed10b0a310a768c07100ae02bc335874b0d5a09bc729821f060e3c22764c07100ae02bc334875d0e061ad4008826f0b0a3ace7218f0318ad2ede0f780110c0231746378dfb18c2319c0d1807100ae0a9c057866d0e7e1ca4334875d0e06199c3ad865304de18642818459176d0046768801118ab11545df401197aa3bd422a80710bfe00446188309052e3bbc624401180e2015c77a8299015e19a43ae87030d1e115413786010bfe15bc62a833f02c20044007872708223aca62ac5ff08aa15bc2ba82b51d9215042058c549deb07bc03885ff18ba068c22a8309177e311461582a11ddf075c7774ec980e217fc6138ec91e5d3ba62c286e48fdf3bd4537474798ba3c4463741ef84de029430081ef05561d1c21e8f2b1d9a391465380e70fde0312649cc931dd20ef43e18f118c0217fc19f861914e53ba622a844d1959324e2268c4e980302bc78286688e8f1d1c7398bd48e8f39cc0f78747191e3bcc13787c38c02324a3a3c07100ae1d1c0f782ab180202bc334875d0e0609bc3008ee91cae1d1c0f782ab1de609bc0aa80a50c0217fc07180c50f861fcc30c8efe9dd31d1c78881ee8e8f39cc5ea81ef1de611546ef826f00e2015c30080af0cd21d7438187471caf37ec78a474783de3bcc22a8ddf00e2015c057826f0c021d1c60e8c9397d6314260ec6010bfe3c1a5eac1a3034a323a0f7ce7303dd0d9e72b80ae84db0a7470641ef8c0207bc136843d1df637ec774426d83de323c1b381ef191a039c618826f00e2029402b81a517aa3bec32380af0cd21d7435a8c1d018a0aa462481d704d9307630087ee97ab0d9c0f783bd889a32320f7c1ef0c020ef47228cb1088e18ea1dec43d1df507be0d1807100ae0d9c0f78efb0c8e02bc336873f0e5209bc3008bd517d602941de8ca718a2039c76743bd834609bc05286010bfe18643f985030a0e038c06282a907792f560d1807100ae02bc334875d0e061ad41378c931e06390a0f7c1a306ce09bc03880570c0217fc05e80c308aa191c05786670eb6197432986a3089a329c656861914e60cfc6278f1d04fa09ec0178c1d003600940e88f1303de) (ReplayFast.packedGroup 6 0x2047798607015a05c4138824304720a2463b833f0c0209fc63f427182e20cfc05680811de600440dc8271046e2e32138c6070c0218ea0dcc0111ba105c60408ef300222e141218c46815b020411f80ac82bf06bc06240ad802208f45c640a5971e090c6394081810205b2050c07b1b75020605080811916029464784c518e600445c7859f0b5e093c05680af0a6619f4303860105122582057c0471b8902b66468c5d00222e3c2c58170814b00445c780a504b631ca052c6e518ba160c64840818102028400880a5172a0dac65280ad18c102960528081014200440af80af03722e7413b825b18fd02be63383bb098a02bc138415f8542068c03880110b66169c5d28c431962037402d8e45098a09c4184824f060e0c9c61281af1bba074c0e68173043e141c358872d0d2a1cac0ae850101d2312a052c081014200443038603076a02945ca8c61194a096c056c5831945029630180a10c0e0ed404080a502be02bc056825b037209de2c18cae815b0cbc15881af015907460658e52837318042ff84c51e0d057e057838d0542068c0388011174a310c658805b1c8a057c5e1804100222e947278dc51959057e0658276815f01ec0088b8901ba093c057801b0082305c13c40af802201ac5c440a58c06028430383b5002202940578b83184e057c72e8646814b180c0508607076a02042d985a7016606bc0dc8327014a0ac4127828918d502be05080810822111c05780d700ee020405082bd018a07441b78e5d02bd07460088b85089a057a057c05b01420eec04082a1034601c400880a50c8e2ebc5c280cb01ba074405744118022181c3008ba51dfe32c412784c50c750eee3228c4484ef310c02d8e528443016c110426b80f6181c73a827681030284303808100f60ad413b827b03b60a4406b826b01550dae12d8c7684d7020415a85ff1d8502062ff808103df03041dd40a58142191c303828d0b66169c1938601184e31445f084c506162482040c0a10542068c0388081186a313402d81d7067e0294008826f172902966268c610c0e18042ff828d1772032c498826b12721ad43ae8669015e13ec65040818142029404086471cba0284150807100222e0c2088dd100b6075c0f7875d0d561b841b58e9106110dae19f81a300e20e341b58307028603a40b086930e7e1ae41354647867e0284303828d1269191619f86010022181c5c48c67098a09c4127863b851224c2040c0e50542068c0088b85188a309c628805b088a131472c80e500e22ebc06580af0cce19a43ad875d0cba1a3c04083bd8a2a0722040c0cb00e205cc0ae800101010c3e33680ae814b0284052815f84de181c302828d086e057c19f892c84ff131449842718c0e16cc2d38603063e0ed4184415f8c0e0a343008c51098a2532052c2a1034601c40088b8317322e145c4805b01a610fc19f81d70f9d02860b68271014200445ca825518ed02862d985a7014a0c9c18780a1033e02fc05c85af077a09f413f827b0052057c15882590aa2371a158c0110c0217fc5c18b79174a37445ce830b0561057e03885af0b4e057c12c85510cc90ef6322833f0cde279a187c30f014109c6008863a814b06bc050c0a100220292050c66b014201ec154801104e22e3c37280df018a09641de8581192109c6038866b014201ec154827f04fa16cc2d381a30cee1ab413883270c8e0964332c605086e199435b8e9d061630e42c08c3e8d6f310c18586b68c8f16bc2d386468d6f180474d8a028d5b00440af8b948cef039c35b4271814201ec154827104f5057e0088ba5088e2e0c02d815e8cd7028422a82a91d99199630284370c0217fc7518a55160a0da45014271804a16cc2d3827082bf00445c18b9916fe2dd41518039019a392404240a18022057c050816d0cca18ec2d985a7064e17fc19f866b186a2fbc652830b1e5a27aa335c33f0b66169c193860114de19ac4ec466f8cd61f0c1848f11075e321a335c4c51d460c2c61d463b8c762e3a332c0a102da16cc2d3815f064e3124322cc2717c2315c18586448c8f09642a846458c0217fc6288e4d0563186451240a182da057c158845501420abc30286010822037c0628077086e191472a87da8c8b0cfc3e4463b84aa31ca27ac13517d110462d985a7064e00443008b8316f22e3c6e88bb685630abc2d985a7064e00445c28c49184e2f8406f830b08aa1edc062415f82be05b41b784ab05610dce16480c484e309c40a1436f802218045c7833f1ba229ba158c5b30b4e0524138c255063d09be0208dd683df1ad40088b831c962e3a0e8c66d0e7e1ca46288011170a313462b844717f6312430c84c50a06141c5e48dd882bf00445c28255188d02965bd825517fd028e39f8676802300440b640a1889e3bea008c0a50022031c06780d10142028c5d88c6500ee0a0415d8eca814739cc050c011019e0284068826f0192028c22680c717f1028e6328c8d195a3c747888ca68143004406880cf018e09bc052860102be113c77d82711762317403b833f018a0ae461580a113c202b45f240a1814a057c2278efb00220344067827118ba0cfc13780c7176201dc06282b918560284051807100ae16cc2d38307063e383419783730d61057e00880d10192033c06380a518ca2ef4157807701571154062401183de0044140801103a210f4792401184de)) (q (ReplayFast.packedGroup 6 0x1002730c44d08cd382e0d88e0a9cbf06c41568e5d874a0e0272cc04500d51c260d8870903991afe5f98da889931afc2644e5788aa188272ac0e501ae33ea727c3cd0c42151c1fe4df787420c1c2d68df69c9b00bc0414e4b898a105a724c04f024d391632e808297fb020c5fe8df49c8715341194e278c6218526fbc1b1070237dc05a81cc9c1b0684077815a9c170ab41c0471f8e3e1982701c07b05660312700c0cf00c537fe02c8e949bef0e041c182bb1bd318b43104de18a42377e2f485ba9bb30b3c1a5808d0519052e0d980f9029532262288c889ba30b841a882fe9b7706d415983809b5712bc1f54caf9c261bba656c1950c2932966d7861a99473bb4650c50b193f1b8c3b44c9d840a0bf2649c6330c2932462718614991f171c3874c8d88fa134a095c0f302d1049609580190249322e34d873299130f241fe4c778c0218521f8c09505210fa61f4801d07e131be026842907860faa635c5b70a65319e278850a98cb11dc24d4c6186ba0d1262ec2130605315e1f0849a98ab17ac1904c5189e6142a627c349041a0c12626c2d706be0c42625c3490c2931261708300988f0d2417f4c4587c214ca621c6db1c26086a61fc7110db530ee39985089873147c01544cb89e2132a61ac07100ea2ef42388c319c4e1c82615c2b3070d309e60b82f0984b046c24d4c1d8a3e14740154c178b2617ca606c48907a610ec22b850e980b11dc2684bfb8b7e18525f9c8a907252fbe0e081bb01892fae08e830297d30aec2b94be5821e05fa5f0cead0d312f4616c834684eb076c13a4bc985960ed20bec07100de05f25e1c6a90be52efe2298572977b11c42664bb985663b9a5dbc0771d8d2ed6309843297630f041fd4baf809a02625d2c42108460f0c0e74ba18cf21972020c04101312e7607c836a973311f42684b95836603e40b44b93816e02d42ba4b8f81fe05a25c6c0f3035a060c0b44b7b82d239ac08084d08e7b06540c9873c850b2dec723819100920a1414181cb0f9217042894b898a221cf25c2c1b103992e0e0cb86148a97151c2a585ba96ff14942dd4b7b875a0ebc0718e470322012414180990f9213a42e08a4296f313ac30a4b75855a0b4a582c5e50c4129ce1e683cb0b7529ae1a882fc94ab0c2c075826d1cc604da521c3b3075a1852512c5a90bf9276617082fc929b0f042558dc29273178c428c62d0c491fce017840700ca3b94041439f873e0e023f7c0bf038d1f6e27486148f9f0cfc0d1815a8f93048c09580f505f91f0e02983ea8ec7051401383fa8ebf0f141f7434185b20d023aec2ef0d8a1bb41c8475b889a1192143c2870c290e8e1d186148ea70f041f5474b80520fb23a4c2bb0aed1cde39b83808e8f0f0420142a182b60a846fa474583be08623a0c4551b951cfe2e185bd06791cf628b86148e730e0c1c085e30e6f0aec310472f8362071a396c04b01ae0a1c395c197012d1ca601280fb05fe0862393c38d07011c7e75b80628e3b0f041f7471b9cbe018a389c6e507250f161e383c50b751c261c0838305761c1e31687038bc61882380c6e30a110c9619281448d7b032c14b803903a6087c3558e831d261af404182c302e60e346ee43258bd60c7a18ec31d0b5a0c9215ec1ab0579002603a800886b7016c1ad436780b60d9a37fc3c91bd11be60688f188def13b4700436d80de0db2033c05700cd018e02b806280d3015c034406580ae01920adc07102b5087e02d821e810b01bc042415d80e205720b0c07102c1104e03a8412844b016c112422380b6088a09dc059027504e602c8138826f016409b441580ea1052041c06f0105105e03a84168deb1d4c3a446f38ea61c6a368c7530da11a6e3af869a802b1d2c00a46a78e961a9a33ac74b0ce91ba63ad87068c731d6c31c46e78eb61c02372c6f50de51b7e37a86de8d971bd436546a18dea1a82345c6f50d151b8e39c87368dc31ce438e46b98e721c4a34fc7390d3d1ade3a0873c8d6b1d0437f459b8ec6166a1dfc763077d1ac6374872e8d5b1cfc394463d8eba18f2352c75d0df119063ae86a48b371d142cd43bf8dee0efa00ac641002918f631e80148c7318e400a426d80b609b2349c0ef00b239da347c07b1c151a362de8e028cfb013c6ff466f81c2372204ec0770139026e03b809a8a5f16fc29743018b860c02181c5c30605107e03e841e84f701ec13d427580f609d2314c5ff0c51189e2ff86268c4717fc31146218bfe1882312c5ff0c49134e30084d289ab180426a44d78c02135a268c60109a1026603b8098812f01dc04b45358b7e14d2298c5bf0a6114ce2df85328937170424d42ff8b860bfa182c5c306090bf62e182fc8bfb16f42fe466d80f236aa0b5c07902d505a603c816882df01e40b744d98c02136213bc40f04ed19ae0088eb48cd30f246f04667808e375a332c0111739195e0088b988c8f00445ca464580222e4a31fc011171118ee0088b848b3f00445c144fb80222dfa27bc01116f110460088b7a877700445d0436f8cae1d2c36082c286d706bc0a14309869e0a2215ec2bd1d6204ec27d868104fe0dc215ec4f909ee18fc1b842b18a2a072a150cc050d2509fe39686e684f31ba438442779ce60202138c65d02e31d6c34640ad802a1c7c3584081810205540b640a580222e32040c011010202945bd824317fd02960408011014a) (ReplayFast.packedGroup 6 0x1c4c3b5504584120a2277bc2d71ded410e5f08bd0a08317fc2f185baa07f112c234503d859601ac1304fe786963f9a81dc5f50e9e1b1410d82f105ae279a7c0cf810be540e608a802aa06f15fc1c84e359c6a17d281ac423089610ea612c4e907c630925e1c6db0b8e2f0a819c32f063940c61a58c92a05f03cc090502d88b2143a815c3590d7d40a63158fcea04f0d7c35f5025804a009c13d80c30845408e0da8386a0431acc61d501f804e00740934c0d981a17d280ec353012a3f4a387c5c70e1d389e2de8e26a03711fc0154ef19de217ca387c10d0e1d40662e9835f0c39405e1e88422981b13b43a787570ca21b8c60650158c5a3d42809c62f0c41404610d8e350dad403e2aa8f4ea01b156c2f7500b8ad215541c2416b836603e40b546d58daa2682804c5f3200f1d3c36286511c5540160728468a0073bdc2fa50018c96387a7ebc5631fad3ffe2ae8f909fa70b2c7e94ffd8b9e15a430d4ffb8ad22ad27fccd210b0a346a7fbc56916612076087810d10393e067c0874e9feb12042dd4ff3821e04344084ff182161c3a7f7c59d0c291936237864c992716f46494fed817e0732235c50f08d617d27f5c4f306ba328a7f4c6b90eae1b5a7f3c2cb05213f9638987149fc7157c297464d8b9619327f0c05308753e167c28da89fbf0f947eec2150a653a462b48e909fb706b40624fd987ca10ea7ebc2090a693f56104852e9fa708241484c8b8a1e322c0bd4fd1816a02cc13d802502d13f3e2ec86249f9b081c1484fcb859a0a42715ce2b0915000614c80009c9f12a4727472981e21ca27c6c5cf1f193a5602d8e9494ab069c52a4189835a06227e4c03901093d660d28f589e9b17047a64fc7819a020a745c2ad1d151fce06687f29d4f0a7c7534fb3887e3eca7bec4ed1ef93f160d781449c870ae47214c4f866a313a1b6c0c906d9300e038860100ea37ec6014fc38c0205bc0138e6b0182108c0da80808d7718bc35d4f39869e3ce25e8c07100e62f4235dc3770d751cae06b872a9f8316e4191470987421c227dfc04f025117562ea85cb0ba22dba5b3c5570ab62d9a570c56915c52b76570855515b93d960178f6481ab074c151821e808303540204fbd808637527ddc47709a53ee62dd83c51f6f148c0154cb58b8e32d430d4fb58782370a7d9c3b9082d3ec62a08f5c8d1f07843474f6581921c7a1ebc03f080a0f5a582c387160a0e02781c34f1ec906260c48f0302d538060188e008ae30764119456f8ade030c2b84faf808e01aa7d6c1c91be2071a7d5c01d07f53ea63308fa78d4e07ca7d2c4e909353e8e0c28098891311c42444f9984ae3e627d0c3071b753e7e2df8df09f3b1b8c2874137835204da7cdc3a107013e66124852e954f069c5534271807a09c27cbc5b509353e5626084bf1f2713a423a849a9f23146c29646838a021ac43414f8f83a6087a7c6c5690a753e2e2b4835f1d213e2673480809f0f075c1ad467f853a19fa323c5cd1d4a387a13bc2770c8d3b86770821a9f0b1d3c3628e1e9f07146c2974f698b863da2553c2a3154d3e0636282f29ca300bc728471f8e3e020a2c9c5990b26127a62bc47509d2315a7bfc5c70c353df604a843a9ef7074c7b04f199e3217d27bcc64b04351a362ec868c9eef00d403283d70d4a19527bac407029a34b27b9ce9301053dc62ef83311e7508767898653043a1ba23aec2d70eb934c61ab83269a3b0894731813a994b335c698814d1a391cc665287308e031c043b44f6f87223db6372876a9ed7384c39a4f6986a236f27b3c4e10c293d961098c6b98d60bf27b1c10d1c653d8614b835a9c47388c1c94271819a06940ba84c5010609c45fe4f5f9bc60ff27aec45507f93d6e06080b703992ff6076817502b91aee2f2862280030cfc35d815b0002003c5fe46bb8d2a3a1435d86631d4e000c0414f59898a05825fec29517f93d5e0d080ef02753d5602c81a90d093d4e1e885ba9733069c09d48c989be10645cc487f97e617d241bc45307a2107a40bc83710fe205c08688f490ff0424087887e906f20dc464810b135d3d462f086209e9f17242f74f4d88ea3b562f585ba9be318d46f845918b22164c76a4f4b8bca0ddc7614f4988fa32242684f478362380a7a2c33b1e753d0e172811706053d061a9809505193cfe1af83929e7b176c79dc6330bf93cde79b87989e7301dc03d8213051d3cde03b807b05963cce102828a9e6308141824f2d80ee376a795c10b1c653ca61a482fc9e4b04d46984ea3817a02c403e80771d453c7e27684369e3b136c77f4f198e9e1b1410d4f15821a3c4677082f09e1b08241454f0985ae04241784f0786d20e12781c4db03913c063a786c51dd53bfe03e807909a93bee2a9852e9deb11c42454ec980fa01e426e8ec89ddf175c70e4ee98d921ae47194ee78b82185276bc471021a3b562458ed185e21b2c38a4ecd80ee01ec1464ec988ee135a763c07700f60a3a761c62f0c493ace1a78eb29d7711f426c4eb585960a32759c205051d193e2e6864e9c3338643b3464f862217cc32787589897170c625463983ae18e2751c469086d3a8603e807908fa135a74ec01f0172050a37ac6f50ecd07a62c78595093d079e0f381e90b753a6e20f84231d33137c6464e95854606ac3214e918b9e1872745c0e31cef06c40624e759a36101c68c4e7388aa)))) (q (q (q (ReplayFast.packedGroup 6 0x12fa8d2c6d92335468e2f684baa343055c744519f821e387a8cec2d71dcd466e16c8342893f11bc24f519982aa3b628cbc5691b19166e16c859aa32b3e5c299519383ce09ea056c1d3015a03527e9c34b1fa543ee04a90fa9f93032c7e44fcf8c563f3a8c8c4db191943ce27090f2a31f03c47e2518d9bf6020210ec05b04390af602c82bc995b0d34656518b880e00d403242c7859e0b1c0624ed19ec60b647684fcf8bb2188415d8fcea31308247c15187808601aa64ec34f193946162f0856d0c45460e087821aa3030d3c30a516d80a20faa50dc62d143645b48bfc85103621cda8bec2bb0701286e8b68a1b10a145ee71d91799c2a086a8bbc1c506f545b62ec8a390bc228d42e2859d22da18b42ff85550be21d3c36289270c2a0d4c1a788d713ce260c10d8109109145d65f985f0a2e718b42ff861494370e7450d505985b23b9e0848f109437070c46b884913ce3b9c2d5859d0bc6416450d51718832134282cd1711426042c8b78e3314461c5426d84d30d4241628b8c62d0bfe3242773c1c311ae279c3db81c506f621240de862d0bfe404c229916d16f61354511916f1dce284a8b7c4710216386e2458e1b1c7545b62728a0686f70dec1bc80c4995f32bc897516b85220a3c163827aa2d301dc03e843889af01e403e84d6a2cf32246e38432a2cb04fc1915163864208dc1935121a22a44828b0c3e10a59457e3488e971ead457628d915b8bd208c484b51598a3a0f7c2964001819600028abc5350a5e14741f551558b6e16a4190483f86ba20fa889c3e72225454e28f82010a5d454605a8feca29f06b46da514d80a2049a898c2e91b69431e8988abc969317ac86345d58baa2d226e0c2171b813b4e769863ea2970f8421d514987be451e23c849a9feb179c7fa51458362448c0e6513980fa44e28a0c6012281450e1ae8342a283445476a50bd8b5642f289fd0ef0cd143ce0b390f29dab11f476a513d8366051289dc0530a593f1e01d8fc6a2730f0c015441d883a14741e18532a26f03ac09c5135856609ea791cf23010144ce24d84af0b5616e423d8da703b2192e191831f036e0512177c64b05dd37061a88dc082c7058c0d78102989b174c6265131950a0d6451e512f86ba0e4a192c325063943e624284e121f2134c20f81671bc544ae0b284d29b83370488c912aa22317a488a85baa207440c888512d85561542895c11305fd44a61e09118a24f0c8c892c0fd0b75448e05a80b3070d44862f58ff4a23f14bc2db82fca23b14bc2db851d0a3e0c0c88dc1130055446617182e50055444e1a883df2225445617391148af302d405b8578a22f11f487c511585d200aa6d9c5c71b65444e08e910ea223292c1b489f8a21f3d0c18182e30055443608e8304a21717ac24082e90b75442623984f91c61441e04a8f1e90af0d6442b50d1a1a2223c27c888891332264446c4ef11194416520836913dd440e1af835d13d144062ef90fc9c4f139c71350ff81ea03dc2dd50fd85d20c7a87dc4ed087143e627084d0a1ef0b6416b89e29e033c0436b50f586ba3a42879c48509a52d262e48b48a1e3120c20f50e1803e4382877c5e70aa143b64fb885f026a2a7a875c3c107fd43a61328e5904bd12862e884a0a1cf18d462550e5a1ae0bf2871c35f0721438600b81272149437e11d8322a1bb3db430e44c98ba213e423984c90c35436e230845f01893ede2f385bb1a6314847db44a18e2e36bc23984f90942187c0968d30a1b30f6c24d465f8cbe128286bc1fb041600aa86ac47f1bc1434e373865c95eb13e457a4ca19942187a847c33b211d1cc6398850aa1a313c42798886995f32bc17850cf8d8a1a1a768c10d1da1433616b8ed69b6736cc2f950cb856a18bc31350c981fa051a863c47f0b7543162fe85dd0971430e2798ffca18301340ce4e0f88e613bc70750bf8ac63d1282dc10d20b542f623e9096a177043477a409b833a035c04d50b9803600a41f54ddf8b7e146c6ef50b787ba14ca7ecc4ed01223f6285ac4ed003a02441f29034a167108c21b50b181ca38f2857c145063942b628f81fd0a6542ae2299052a153156c4d050a7816202e40e650a580f201dc0ce41eb8a3e07aa851c19d01ae073281ad035087142861f083c3083d427e2e38f10a13b08dc2fe502189de40846d0509b89e61c047bf50998bd208c428d855f0aa138b623685991c593dbe7b7861ca12f154484ac45507f5424e2798cb49c5b38b424d50918ac217f2847c5611e7930362388c0ca11b17847dc508b87861072844c4f11ff9414e3159052a10f156c56f50859c6a0bca841c049012d42064938f09104d41fe0849000a0fb17a429185baa0f313a483c507b80d6099a83cc09107c610ea83bc51f03fa14ba83ac5e70b7541ce26e847700a641c6027849a9c0b381436b475d86be1d72837c2bf072d38f62768e3ca0db0434245506b80a60fba834c10d2011419e06b8096a0cb042c41e50639da21232830c4f30c3515662ac853b8be61d5435b853a987314d429783e51871417e2f483229def3bdc6d4505d80fe060282dced11ec541660aa817aa0af1c54345814ea0ab0ccc2fe50538bb2188204ec04b01393d4e16b82ee879f0f3c7a9505188a60312827c10f201141360258098a0970afc14450098b224022800c35f200141261e88524a08f0f24228841e8e27) (ReplayFast.packedGroup 6 0x33b40cf80c10166110472c806b19d6007402383fd19ee14dc20280a91ef649ba0d9c15f1d1e33ec0608407081633dc67f8dcb0a820a94680415f9d1e33ec939815e81533a3c67d928124fe33b4060807500e202a467c8ce9079206cc0da8ce719ea089424e83fa82bf3a3c67d9281181649fc676819f02be06b40d88cb719d233d403882a31e5d4a060689280981714dc6058cb7018202cc1fe9285803a01aa605c537033e030494283fd19120f0467c8cf700ea302a942d27f250a33b2605c03518154a1e18580d4a50b0a8c0d88cf4a4ff067c0f981ad036232dc6748cfd19ea0a940388d0119e6091411e823719fe33c467580cf053200cc93f8cfb250a302c2228cf90a9a3222942c40919ee15346e6527f881649fa941c0cf250307cc65b527f8882302a937d26f19fd0a9632082a519fe49fc679527b89c6126a152c19f018202cc93d8ced054a14e40d78ce7035a06c46748cf500e20c2c1b380d124f949fe06080b304ae33c42c2927d97f233ea93dccf3047a091467892798b0633fa93bccf124d708f4679526781a2302a7a3c43f0772104a0f9c15f048633ca0afc0dd19da3d1c0af8dd71cb233bc00e802d19d6075c0f950c78b1633c20f9cf5d0a6e19fc0f986aa9e8f34048638cff0b0649aa340c25719e5057e22a80dd00f63d1c15a8cf5018a057c15181ad19ce33a418592770d0219247c79266a4ef3d5c24e8dd7003a4252112c1a700b20c2c68e86431d623ae400782249a3b002c0068d1ca4eb01cc0eb8f609cc708947318f568c83112467e41f38c8207ca892c0fb22491c9e0a18ce686df0a54393836ea4cf499c6755273888233f2938c5851a0149be12c8cf0a4db0344033526b99e209546794319863233ca934c31519e53e1e0398f86a4cf093c6795265846e33ca931c24519e5431e12d8cf2948f310c8cd4a4585fa38bc027812293eb28cc559835914f9244e48989f506d2291a489c35f06ba2792431c4a9094e16ea42bc83f10ae218a425c57104cd20fe41f884a916b440c86348ad93e60da45224885953223ac087899890434194442481fa22a3152405c80b103e22d408688ac903f0424085891290172084405810f103d44ae270912aa4c313b4219412980a204a292fc1b50205485e28a84c09083013490b483f907e2102832c81d20ca233a618c4711862131a4f1c35d06be278a92ec14d14a9496e0709186a4b3285453283591535495e00d802907dd492623a9074a14b047485247d78ff61f5c3cc5189846209923ebd2490aa6495c2aa91890fad495e2ad9248a14b0d4427590a4a4ab08347f1525388e2042c2454eb380ee01ec759525189d20f848b4524f89ce45ca926c07d00ee10da924c8050046007c00b80211ebe492405880b9211e0732925c07700f618341475249817a008c40284b307f5491e0a68d16995f0b646575245817602e41c05243817202c40e35241817602c4169523f886a253a91ec49907dd3ad603b807b0f320d2c75a4bc986962f2291dcead233548e66448dc7086d48de014802705d53e5e27483e11f2e311291ac28f1d9e0a4278bc48309a105961a9809502ce059401592351e2e3d0291ad171058d3f761f38fdca4670a3c06cc0d9013148c628f8201188948be1a78205051143761ae90dd225d041e16e810705e148b61ae91b7225d489606e8e589087101c912480d905a210c087880ca45716f42e084bc939315544e4522981d606a409c522781a2033c6314f219e421542752c5cd1d4a3d4a8f4c42701b647a2161c0d305851af66348c2117821af461e52259932014c90b4c6d854a0a5c636522383a6488614b8220a43f09445c5521d885e2eba90dc23304b9462e068918aa2eb17348ba5219808e1c7290bc5bf0b821c72868c8f9021a233244cd0d11132227290ac5e9064d484e6b08d33061635da908c33b1791412e1ac8da5072209a48254b798b820d4c5bc520f820a3c62906c62f06960ddc5e4474b80361d2a905c0cf1e25482606e81c8a243448401550558bbe4152903c5e30c4948162df8b82a40717ec603436f86de3c4a32fc5d10cbe187a900cf23078602028ffc4eb093547f619589d8a3f7170c17f86070b7547e60648066a3ef18942b751f5856a09ea8f9c44d080147c6118825ea3df18bc1bd86249f531664251403980723ea47e451ed81de04e28f5c0ef02b947a62258466a3cf3f0c20851e5805e01928f0c01923c1478e16f83429a0701cc0388d02a3c3009c1f651df8a6e074c11051dd884a119a8edc0dd035e07328ecc51b0aba14ba851c1af214544f607c913ca3af010c09351d581ba07328e9c4510792100a7f1c51b1fc54746137825ca39f136c26951cd81e2051a8e5c1b7029147260298218944b0ce410691c905fa1834512852ea39316dc2974fe988de3fa42454725823a374237ac6f50c3d1406280815d1cfa1c92783c5690aaa3c1a8e0c3492381471e1a4820d23814716847833b0ac63dc46d1825ea3870ca471751c186522762712c053227138662e98e191c4946fe0e481c709ca290a8dec1ad02d12e0e0cc8b82a37706b45db4e6f836239ba605c057181546e62a28dca87530ea41ce8614a36f46943764fbb89ba3eea8dac62f23670d342e08b789dd33ba410d51b186ae18928d7c5d11c323bb28d6c2d9213d46ae7b6912ea3530d648cd51a78bda)) (q (ReplayFast.packedGroup 6 0x3c678836f19de088429c8ce7003e36ec10e81a119d100360538ceb03a6019c3298e83043e33cc00580ab018e07cc65b805702621ba41d0800c80cf029c67581d303e632dc019800b0a72339c05580c7016e2ea45d3806719e639540718223081633c467b8cff02b22ec41e08dcb093a129c29b8de71ec237dc68e40a7815639540718cf119e609441cf400d80e601c40068cef19d23e8410f401f8a72339c05580c703e632dc0398071014e33bc6748fa10cb5003e07180aa801702ac20980ab018e07cc65b80570a72339c67a81a70016190c75c8e970dd2194c05b80d519ee007c676830b06ce0e2c29b800f173212743a3401f8a72339c67a81a703e632dc02b80ab018e002c374865301aa33dc152802d006633ac0ec80ab0162007c1e0802a854b14e46738cf5034e07cc65b80570156031c00586e90ca6035467b82a51ca9002e67a853919ce007c0398075001a33bc67c800b19d6076c7128cf701aa194c741838b24ca33b206ac0ab03e632dc1118e54801701d467c800b0a72339c67a82a719da0c2c06a86af1bd62e6424e8668854b07cc65b80ab018e02dc15280668827038c67842a781560a9c72a439f8b1633fa152c40b0a0902ae05581598a720a92055c39f19de01ec0ac8cfb015602a420980c5056a49c2209c15919f602ac22a9270873f056467d864101560e7c676829703e632dc941805700e63e1c32185371d6e088c67b83c11eba49c2111c035080e49b20acc44d03e632dc055839f19da4a0c05484650d5a380c67781590a6e373467b803504461c1475b8eb900c604c41364223889a056429b83fd076e1a0467c8641082505663408cf9089a02a423286ad1c0633bc1cf8ced03ae19040558297003e19fc3558e7b1e0a37d420a84c302b2088a232c68119f201d4226864101560e7c6768297250602a43388f8708ca1a12338c0ab073e33b414b92830d0233e403a81f3196e015c320867104f2113429b83fd076e104a232c64101560e7c67682972506007c054846506cd1ab667a81ab19f91a066448537073e02ac3408cf50c8233b414b92830cd2127411284ab19cd1a061e4844d0c8202ac1cf8ced250602a47018cef1b86322429b927509560a92320c43d19fa110493e4539803e02a479a4131860e007c05481310e4d100e22591dc854b0a94673439f873e0ae468080ab24c649e21cfc39f19f602a422680c500461f5c67f85451b8d0e7e05582a7857e498c8638cfe815702ac678429d854e37c423440ab873e100c14e87d7015214e40558d00853b1a0468087d701521ab467687631d9e0314677829d055a01cc33f8cf51d72190474a8cfc8d5b1a0468082ab0fae02a435649498a0e12fa3b1c7d70152030c356c6770b0233ea340c7d7015202ae15780aa88cb0c1c1858726875f0f047d8439f8d0233fa153c46709ca11a214ed28319e24a0467d80a919e60ebc73642239b6a33a20afc0e702bd007e232801f19da15342a28d0119fe49ac2c18cf0803f007c67382a5003e339c111830b19ea0a7423285370d5a1d8c18380a919e60a9c1cf8cf0854f0a7494186ad08ca14dc7c38cef003e339c111830b19ea0a9c3b1c2ad056633c467792831f0d1ab61118307003e339c01280a90c8233cc6808e4319da0c2c67a82bb1f351a1667a8e0319dd1196013846507f901a66f5865900d111961118307003e339c0138025018602dc1198ced061633d4679870907fd088e00f8ce7053a03a40138465087a11442268cfd19f233ec0d4807525023ac424e83ff08ca33f400f8ce7087a06a42268cfb25020a742288cf900ea0164342864908aa340429b858119fe15141118cec88cb1ab467d80a917522e9c6798e550a2a39b423281c907560ec46de46ad99fa4a0401383fd0a6e0fec240849d003e339c14e80e917522e9c0d484411d6201c468e8ce919da03fc7474505a37233fa201d26b19d90e2e185821e803f007c06180a909561d8a18cc4c30845007e00f8cf91d9603e407e802724dd007e765802707f60e2c30b8f2f1a02111c00f80a91d960314063831919da016c07c8ce900e20a7424e8cfd034a131418786ad0a090e2e0548c0b19ea100c09f838a88073cbc6808447003e02a476580c5018e302c67a831919da03e4674829d004e100c29b8cfd00e206944a483669e5f007c0548ecb018a031c18c8ced01f233a407e829d004e009467e81a524de33e4222827b19de3e1c29b85729d970c646768f2f087a016c07c8ce900e20a742288cfd19f20694262867104f23b2a797cc0b19ea02a49408cfb03e632dc0678cf1074a39b2765c43d0829302e07c8ce901d200947658f2f1d0a3d642298c0b19f93d6676580fd01f62ea45d3854b0ae63b2a605ccf91eb20cfc605526f8846107c26f84d29e5f3b2c07c8ce9034601c414e831919da016c797830f087a1abc01285730a6e19fc6054f2f803e02a40639281018a113c67d4ecb803e02a476580c7250203142268cfa9d973b2c255802707fd3b2e29b8d0101f233a40d1831919da0a74012827b19de19047c34319863203f407d802517522e9c1198e8f8a92153c2dd4c0b84f633ba14ec29d1816340414d92769817115414e82930a9a15ca14ecced053a33bc14982a7804a09ea152c1a919f906ce22182a70c85057e1578eca815333f40d98cb702be3a3c67d928124fe) (ReplayFast.packedGroup 6 0x26343128f4b02aa0d5c4c186e10e9e1b648f14165923210344e986d311960d344d389d50e6a26fc23e912b222e106c27684d311921eac04a82c71f9a059239ac5c702da271c37ec4f10da9122620689d313a23d3c3ab86e31e6910367a886330b7a1b4c46589a709da0d340b689c7134212c44d8840d07a6272c30a8fff0bfe18044e8856f13aa26fc2b484f1196110360b689c708b218cc2de84ed069a122437e840d0022324a244c651091231dc4df46d3934e05b44e386d30e6638ca369c73513621b4c4ea8651139616fc48c8df309be26fc6d6d25310711cd636989d50b82269c27487319be62462370c5cd1b591b4e36989d30e6a3cd2369c6e110723cd4399873513a6269c39885cf0da51cc634d816d138e1cc44df84df191a05544e5817b020a042c62b89b09ea336a44d047358e6a1aa42e38dac9e6b05b44e38e338a1e11644d04ca7826a329a0edc1db23e936b680689a0994f0da416f91ae8d6b0b7c777439589ca45ca188c669086505e628d8c4482db05b44e589190152274431689d50c62274c31a899720160d744c6416d862227540bc839513a6171c4e58919134e16fc272898d134242a480687550eb21ad43728ca702da44bc4cb4ca79b7e004420683d30a2a3df2332c2312065193e2ed851b0aba476484e9096872b193c4cb831113aa12cc4dc85d1096a26c42de883902f2272c48c89a7131a0d743328dbf1196042c719870d0e2a36bc37283948ccb16bc3008fdf137e13e43328dc5194d193e25989b9062227544e5864f1232269c2d78601038a3f7c4df806b09f219926d4c5570da51b862b486d3a11e2742327c9cb0b7e246479a8df08baf16fc6dc4395a06e18720bcc457062227540bc89b10b8212bc4dc89a70da605e44d8831113aa12d44e984af13720e543278996872b05e44d884e302db05b47ac41799072115c18889d5134e13941ca89b90966274c4d085c7201a1d3c3ac869b0ca21b940bc88cb0386175c4cb41798216122c77a848d08da26fc1e984d30876055403f8178872b139418889d508de1b84465810b09161c54372839513a6161c7f44395923205b48188997131a0d741ca46e18622275422b81c3132e193c4e985bd0da724647be8dbf0cce180433284f9137d193e6d687590dca175e897898c86231444188453b836a39aa188c7ab0a76274c25a90291f9e12cc41c89b106ae26e4237864f134e436c1bf8983131a175c09a82df06221b4c37084a28c9f14ec4e990291b52193c4d34da98a76274c8298fcf1ec215ca1cac5890729193e2de85ff016e42ac4e581b1075210dc90281c68a7714ec4c18f4b0bca265c3128357215221fa29dc5ff0a7626e449c83571eb21afc4cb453b9ea2159c41c8da90e9a1c5c2e68135094616542cc864f21520d5c29d8c0b13a13d864e580a912313d4631387071ea22744807874d0d9a20e44dc83571dde0b7c4c64f5993963e7c48c4f3589ca269a797c939014e1c1a326c10b0c9914c60fe853082db232c300816d131a055c4df4ef9915244ba767c34b05964112765c55d1ee13a56087817a9cf715a45b64e7789be106c1ee84389ca301bc02b80c91ca1395622784689c971aac7498fc89c872a6c08788ec9c7712646774e0380a248f26fbc32b024937d628d90749b9b038c0e64dbba46e29ca6dbc6011ecd20fe09a883e9a3b158c7b84d0184ba276615b8232865b0cb44ec4be182ae0d6471d8be123c5054602c805702a133fe372912e99fb03542a84cfb8052425a67cc109021a239267bceeb05e6042408688dc99eb14142928e1100360482679c0e3237d33c62f0856b8ad61882677c051203e0fba676ca7307f533ae00d802502451fbe05a87ee99d3009401490b918720fba089c119022634c2673c0510ebd32de2b0905498bb10ec26f84230869302e2f086248e6f1cdc3124beb836e0adc1c04ba9888a392a5d3c04f009606725ccc0f720352d9e60e82130a652b761a78213221d28f606b88578092026241fc109029e433c70f476394e60ffa3b0c5c322323c8c2dd4747a20628f2398c4f10e611c9e5b38adc8e0b16742d38df08a63307429846ad86b245d2342cf530ec24062340c34f22320c0a33fc3e31f4919c6305843a8cb70d248e0804f238514e629c865a8cc70d3c62e465b8b8e2d6a320c34f040a47f229cc5390c822d42194c34905c247041948ef90769190e21d84370786108a320c5cb0b9a2ce451189391e960d5c43f8aa28a73156c56a4505804e00740904465882e23cc08489ac882f042c08688c6882701f415c9050873f1d4441c436f9a5e346c0a68cd486cf06b490442a78b5616e419042a5a27a12fc2ef8320844306b40e4421f821e38e4246421d8b864602108c5ff1db60e1a0f9c35117d5066e108811f060505760158da707b647fa0acc433087204c606d809681ab16dc2d4831e8157184c794830501ea01240cd809909d2048a054c2091fc5029e15d8e7680cf10a4845401f907e215c1af83691099001622080cd098a057434b8e8504f2198c20b80050105003e1a491c2801b013489c400b8156038c678800b053233d414a8cef0536340414b8ced24d236da005c0ab001649cc72a400b801a33b400580ab016a02a467983151f3500360058cf3074207cc65b80a9014e33ac0e980ab018e02d400580670ca63a0c10f8307001a))) (q (q (ReplayFast.packedGroup 6 0x178c3a38624882f0d3c259835303ca12bc10f860d11ee141c4088907102a237c29c84171dc120464088cb111c5204640988110e61204e71c8ef49023402440e810d0bc61894409874786ae2fcc387c55b0be9079625784b3043e0d4c1a7834b0e1e079447288eb118641a440841e5895e18340a58747209e2a5442c8a9b148204242f1862505b2055c10d835703c91d1e25784b30c1a2a9454c8731157a292c77a85e30c4a055c386835724751c3e1a5834f06a61c3c3a3899513262664418881b8216323a3a3c70f0e8e2a9454c8a4b22de21823a3c70f0b8e1d1c42d8859109a11c6238810f1c351d1e0848ee120122902387c8e711ca23ac461870f10211cc639890d1021604244d947319106206c087883a8dff042441046bf86ba0d6446c430d9aea35ac2c28d78856f17b4260421f843e184c0548f48843f0c3410f83530c2632345ca82b71daa0c722a3cbc319fd0c3610f83531caa0d3c1998d9e856f087c23e83530c2632340aa84d1061a39541a7834b0c22181c306835722463a1c81181b5056e2e3c0b480190a8e1bfc0359055113e272c13081ed1d5e33dc365875914fa38a453d45478c22184c6468353036a2e3c398847d09a211441e4851b07f90c362f5847d0c26184430687030c4a38141be84d108a6151a10fc34b0c26183410f8f251919087e72a8353069e0d2c18688850d7e20b41ac835d11b2496408790090e8e087c1e98fd7122520b61a5834f06a6395418686bf110a11f430983930dda1b6469d919a8d7f22141a5834f06a6395418683830d7e26141ae81cb117e25f42598125067a236c41646bf910a0d2c1a783531caa0c341ac86bf110a0d2c1a783531caa0c341ac8383024a3cd4259883b119a27a44d9488586960d3c1a9888512f625e44cc497b869e0d2c442897b13360d4c72a830d0ba6184c2f9874f191a1b648cc49e9867a236e0858d16910b0d2c1a783531caa0c3423e861311b60d2c1a783531caa0c3479a84b3157a440c44249d7a2f23a524c3c5631fa922161a58e5506a60d3c44289f905b2184c64681551c42478a46dc8db11a2413c4f748db8b9a17cc770874f1c861b6469d8ed8861b184c6d4830d149a275c2e9898711b60b5c4268ee7149625e625981ca861b072c1c184b3067a0c344bc89dd13d232c64079008861b0c344c89027131d0c3609282d7101e343c68b830d06be32c4542480f9ea22374086880e9ea3043c084884e8a8f151c2b94f4f94f22abc62d8b6a9e6b0d4c1a581ca9e4b178c3128f11836a1cda776c2411de60a2a76ac2311e9139be7e8828a9cab0d2c1a98e33895e072a1c5c1d31c960e2a41bc83709a1381623e8c8d0bc618948208dad836a2e3a6d4cb95191927d6597904f1219244e48989f49b3f242c0a58b69209e2caa69dc15509a5340e82389a099ff0d748cd4cf18b5a16942d985b9232532d62db85ad0b6616e40f38ef323ea1542658cf111321322e1b48eec98ef17342e38a1c981b0f9c5864c0588b22bf21c5c2a307152fae2e8906095af17049244ad388363c5a565c34b24211cee012873a8e6b16d439a400183460002236c5a108d928f60738e548e0b13943824a2586362faa0cdc34f033527560d78e6c93a713a486c49d189b645c24e3c32f241926fe06491e4937300bc8fc49b1855a39ba2eac5ed0ba9269e3168cf0934313746024997832228f24c6c06f1a05260e2b18a24919717fc22a86011bf63c2c04048c981b64872425c4e3226520e62ff908c8f570d4488e476385d2449a3a1c34b22d51cee00c90f88e6b120c85e437986f2432a394c0190e511cc63008ed48bab171c2ea46fd85ce41f2375c3c1228d1b865658ad709e62b4a341c683226d1b563348fb5086d1b4e42582648cbf035c7d1458d809e1baa286c1a123d90e9e02683c308520fb21cdc39b074e1852244c5ab1f8111b62d485b70b5e1d8a0b6d12f115238a20a5c14b13a642a40a589d302da271c2fa87570dc638ca0a5c14b139624644d0862b02da271c22c80a913a215bc2ab85f90c5627542b4846d0b1a0afc2b182091fae367c057826688db05b44e38f9d0e85052e0a589a6881b0d6435a42c7984a40e20a5c2c7134205b44e38459131a16f40a58997123236fc2ff860113aa26fc2868cff0e750b1e4e58919119605b44e389a108b2143c399865110720b1c4dc84b11362042c9298c8b137e055474c42c782da127425c83e11fad05968558572829705b44e3816513720b1c4ea84f30296274c8548cb5066315f4702414b934e20e40b289b9029626fc239846d066210344c1446d88da3cf42ae89ca88db05944dc816d138e0b1c4ea84f313a215bc8cb414b8296260c19884df02ca26e416389d502da271c27989a1097211646028419200a36120a5c4df02ca26e416389d502da271c2798307026a103423684d3029626846d48d3b0bf63c92206c165137204d40b689c7058e2754279865f06d22632163c9a7058e274c2de873109da137c27488cb137e26c44c68165137205b44e391a10e421c446d642c7858e05944dc85cb02da271c4df84ef0da90b1e4d384df139616fc398416582da271c20689d3215205942ff860113aa26fc2e386fc82cb10344e989a70da6232c24485e702ca0b1c4df891902da271c317809516f230344d842c78c5e10344e986d31196269c276847d09a6) (ReplayFast.packedGroup 6 0x97a471c26304be011c46ec0df00d5236e89e90a291b348dc67648d1818215ca467cceb06050dce1688372919b024c14748c5a39e43c426a48c382123de2457c62b115d23065bd84d4916709ec8fa82b30c4522c60ab9253187e478a457c5ff1ed122a619a82cb040a22a2455c095051d22a60658e9f04cd225e6cc8d95098a3522442cf4909791bc6378850e9107046488d4867804a453a430c0f10289216e892814490b3084c88f484d909a0c0a0f9c11d03e616e48ff42719976330465c8cd119a609c466b485589ba3192427d24f098121362dc849a907b08140f9483b85ae416a1f8c35307e11f6e08e835123fe1f3e2dc82fe8e570144860466d88ee19b20f4c6f303d119d62e090ff092616320ecc51f03b214ba339c4ed087518e67798288890b421c5b4448380f23f6a19fc07f05210a867c183ee84fb172c63b42759b4e126a136cb492241075e30081d683cb18b48c241d78b7606de24284830055068e07183a505a5056e7df81290a65050e2b190548223491c66740cb869e3cc2063c14d1ca1028e2428102813f02cc0608468810b13c42778ad080ef17043ed40019a3601dc0428111069e0d2405183071892027c6858b951a8605d45ca8d43035e37743f781c719aa09d406380e31ace35b40008e4d1aea19845128eb904da3572051c11106920d3c3068077010a346c0a180fb0602027c68580a3036e1ce48e540a3972a350c0ba80ed1aea068c0ad8e850146359c000833f053e35b411a8d5d03ae0a82051cb951a8601c413e868f04ea0ad46b68d5d05263624065805b01460c3a0adcb951a8635d40d187cf02b6359c0f28275056a189a0a1c36b0109044668d8077010a2e546a18e2f060a0bfc74e82e5022235b45a6827d046a342c6b38d5d006e05d40eb805b02860edc86b414381da01c400a86910f9e050a088ce2f05fe0b940428111028735d40db814282230bfc17283051c5e346c03b8085172a350c798809f1a1605d40008d6704ea02fc0a14085810a04441828205013d04460888d6d010a34bc03b860d069e0d24396872b1d8a353c1808c49003233541b785ad237a350c31c8d7503621cdc1c14639a416194c75e80cf154e35743478d6703aa3a9a088c08500ee2d341828301189218341a783490e5616b42db804d0a66382c6ba86251225021603b8d1b1a160214182830118920d3c1a482e5237a350c0ba81111ada22bc45888b306b2382c6ba41119a36342c03b808506020b948de8d4302ea0c141a4834f189234bc176883b115e22c4459811106b206c46ba40859a3634bc0428d6d04fa08d46b38d5d0c7219cc52a8d748ce706c41d282ad13620e0417085e5064518e6125836e814711246c240859a16346c03b82ed014605d46a191bd035a03fc17f8349022218e468d80370196198404246399d6e18e47008cd48c7306b475f41119d7e0dba051c0cb1a3600dc69780eb0106198433a8111244a0dba04fc0770096419a03bc351060a48941a882ff05ca0c140b98d1b05da335402b8031107a34bc1b780eb022219cc051865900c6380404f80c91ada342c13e823500ee359c6ae863921ad20f61a882ff05ca37441b54639876e18e241dc0eb019600dc08886750cc2020a41ac0e708d120c673d8b70905f16e423c847b21ae07ca389c7131d2120b62d685b70aa1208604a9034903b0d4c487481b8bca214240ac37d23092046084917a8c87184c321480f8362481a03fc34b00fe0d4c0e5474781820ff2387ccf910b11bfe37691b107251b6e28d85328d7f46dc1c9446b88b2156c23546a980ee0a2a2a3c39311521b5a263d065104223ec08489b488cb07b47c14417827e040a1c7c10f13ad0d8e1048b0c857b02ec88a82bc8687014c295871c868307e4103802a83cb1afc0f288ec857b17ac72d881e843f078c747823105d507961b488d0820f119443e810f106901fe10f8353069e12cc25781e500fe041c15e8341120e1cc447c881311c50d060b68cb111b90af6466816d1181041e03f81e509660d3c257821f093a0d4c08382bd105e05b441d42bd857a0d044c7881b13150d068b7816d13810af64d9816d1311041e1a08109195e0d0c83f836106c6041c53187bf14ba171c2f9909f1de21d3c3a687570b320b7434d86b31b5e1a240c0814f01960af47588f7f088e131a083c36306c241fc0848caf201216443e58a5314e23bd438687151b5e1a2c3658153029e041c03082bd1d62186c2238c30868704243a3839f072629c437686511de90d061a08731021e203c2a3815710f90d061a08883235a213a1a0d009112e215477a82d902ae1c34756914280ff079425784b3043e0d4c1a7860d082e0d0c354810f20121b6c2f1862506ae043c804821f0dfe29c410d86c30d921b145ab8ead0d3e1bb41a08181071e09a403f82bf1e191bfe0878fe51de91b6e4558a8522de2d72354c6a906ae24e437f8a6522f62c92354c74710fa220c427886702ae466c36d86a90e1d1d1e084839f14c645ec591439f87261bb437786c50d52309a1a1c343136a26743a389b286870d0c085839e86870d0c4c8882f1316178c312925306ae3f921a1c5071022178c3128357068627048b7883a9023270c8b7883c86870d0c29c8bf30be50d0e77a81570e1a1ae47568757182e0d0a20bc1e509660d4c1a7860d082e233c46688c50e8f)) (q (ReplayFast.packedGroup 6 0xace0898e01040a0d3c05485c3164a3acc249861d04ae0fc41848291119e09ec04980c3056620e4527830302462e640138f231bcd293e1fb91189073190441c889e8c3b08141a780cb193a0b8c46687c901260a3e148861d051d233645583f10c3b0b1413d44939c022c9475985ed040a0d3c7a1861d08ea23342ff84931f26047c41b83f71a9112ee10283091de612ea466c641069e0e0c4668c9d0b6601dc2578636919b13a41a782051e863acc2e182f503362acc8c688368c3b2c9470085ed069e170c30e8395097d20e65a08aaf14f21ad4517461d9c021904054827d874609f42f8874d0eb236bc3728f4f0afe244c30e8b6a85eb16e417a8d9489773274102825d04de01ac79980b519e10d1e1ca84ba84ab49bc219423d8b72293c8e7411390723804102834f0b862c9475981130196327465a88cd115600743e44113869e170c2f68113072a1302089cc650bda0e8c1a78205047a02a41fb8a851d6623341818113119e13041a3828f012609521a3c27b016a0b148c3863882273acc10283f121f6044c1628f1b227d09562728205069e0c0c2e188ab0612048c12a80f3077646442898346919b0d3c2e18cb5119a4462542c34f0b860fbc0498051051e32d418148399c0231dc700834f0bda170c5928eb31072032c64e811f0b6644641ed8a8507ee12fa542c4e9095e144c18848399d6613a41a782051e86170c11e8b930bfe1784249884d023e0bd4698883719f62a12249c34f1e86170c1ed83e3223220e42498680972708f475984e9069e081432085ed1e86170c1d183831c22213408f82f51a622e4c23a8e0b1f6d2e4e2748491097e2e4c89f80810a2610ca11ec2051de608f41844b93972601ac1dd854a9c233acc10283db07c612643404e0b919643ba702c26f05212a162f085ff15092c965928e01a4aa25a26eec5b908f611e486b8300950b34c45424dd186a24432559c6011d4211f47db487f90fe2aca6d3c2e10bd20cac11883230b8604fc86a90d69b3f082c02883049b3316e46cac9d31a9135ae3168477239e3c444284d67944a435c1824d4985c6289433f911899ff04d47d48eee99fb18b48bf42178596253a101c60d051107ce08e81f323fe085c1014cf9934e40542b68bee99ef04d46264ced8bfe32c63178c3e98ef0cd41a485c3040a0b2c64e8cb5051130fe03b8b0c86ef17844d3837697d317cc778874f057e1a6c82e8290868f37ec21942df85be0d1a5bdc0a9129d2d2649c8be90e0d2c960548b0c8c7318e41304859869e216250cc5c914312a4e2da8b7b18392966549835914b1220e08c820b03f6220a08cc35114d60c1408c911891070d44441911905fd233e17188ce9433172c2e68a188747156c2aa83a315c52c1659282889513035c14642038406369a527cdad10a1267e28d916092f7146c8b0894e928b0f7c1718a24906f17044bd43a3a10e02a42ad8946872316fc1ca4377a2ee3b0a18dc5cd05ae3c5218bc239049e0c8a081cc77072217942ff90870aa60c6c05482091faa14d458285b50b6e0f844cf84e30c5a2a9461f883716f239ac18b849902050c6e1c883a3133e0c6c1bb894486370e444cf862d149e0c6a4a2d08718ee2a241c884e303fa1f5c1078da70bca17fc2df855322b245cc613911506aa04545a4849a8747421c1d185550ab625124cfc99f234d2d262df8529169120de2da88371bd1323e1a98bfa98ef267c632c5ed097930fe316831a9873035442d4c17816e0b4a527c391210e154c2f28231133e2d745274bf3a1fe048a5aec51b0782425a572c267062a098218dc5e513090c5e18b831b11c52a26195820d189212641068bf28723267c2ad85550722421c2a98a8915c9293e527908695cb421c2ad8555149e2b8a544c3e107be457455f4a4f8aa63e424cfc55b0aaa421c60b8ae287230e442aa855b15c50e4684385530a360e445ae915a836f06dc26848a596ba309a1c8d087182e22942ad8555210e2b944cf91c715120e445274c31841a47f2452c8a50aaa421c60b9069166122968438c170aaa229260bc5bf0a3642641fb88cb2216305a613c20f03fa00aa60bc7d70aa63f8c83b820f00552fce2a985349787147428f8a248747146c77d439987320e8a5c7ca2515b9295652a808096f704548ff4b5d878214b25a4c48f0b752c96826828c960b1f5c2a985350a5e2b461f38c1c959b0f742964abd8a6a0f7461c4aa79c2243fa552c5e506fe189254dce1122152a660f38288952b136c30a4a4194820c8a542cda70b75298e2e0860108ee16ea52ac2771da5294e021849a949b17046d39110949701fc1474a4185c20c5c0a280f105fd289608f8117005527e64e788a320b229f24f7c817201127a62f482ad055e33f24ebc15523490e461ae83908147059c05149c3822a09d21c8ce290eb21b946d98583072126d6320896893671d8c325457b8b0e15ec84d447f88fe3eda4d8c08f07d9267637084f109f22b32417d0a5105d266e37288e4933304d427c8e1893270b2c8e88fe693230cd4065498f89ca08724c2d1f70c4525ee23a8fb6920f19fc01542cd858a0b3406248fb8c4e06c458248f9835e0522476c0b70182071a475c5ff236915ae2f1856a91cf3d4c0f688e482cb414c7e78165134107961be81e48d6b0d6471186b491cb41bc1f848ab86a622aa12fc26311ba) (ReplayFast.packedGroup 6 0x1082530c027003a048a524c7c9060912362468954906b02d441a499d91d2027c6d88468906b02fc0e446e1889a20d2042c99d0dc2021456d4a459da60ea2520c031005e002a51dc26513b20ed251acd010769289676983b489eb13d4512840b080a3342512ccd9080e360250dce5900d6047c182470f89320f6c3874a1983a6392c91045218b6e1484291899f944a0bfa4c8ce7320a5256e2ae8f3c91d3030c75548e785fa0bfc0278dd4907b0144701802702450c0e6f79004828f0c0c25881471ee2177c17091c10c660cdc1a4832906ea08ec52044f59b0e33542048d7c828f0cdc31983030962051c1a48983145e30fc44f84f516810c0e41e830284273c0c10984bb89760c12181c633066e43144c1896906920b2c4c8820506061f22454cae115d120f64c18b0d0692170c1ca8983107a22a44b4483da11e15bc4c18337096612d447381470a2a06f45a0883d11d228bc09a889e91d334d469785851a5120f62a985c3107a33ca473c3370692470400782e10bbe29147b880f121bd23862ed83392121233e30084e117f5231660e91151e99036e92883e11525012e7cb925107c213a48a49035009609d49188097016e036c2118e0882d32a942f284db1bd22304229841f118a009c0b4485f8bca37a2427c3f111560aa48c94849a03215fc87146819f2e0f84918821504e907fe0ff86808fb70f8442a47b7984e3f8a387cadd05fd198e1c18c728ab31f6c85283df023111967f9870e8637046c08a8c1c861316ac428427d9efa44e4883419b874617b413e831b13ee21242fa874d0eb236bc372846511ae0e5c49382bf00fe0c240548a350d5a0cf40cd8a1b0cc5066e4fb8927015228d42e4820900fe066c2ac8a128d5b02a410488ce8cc728ec87a89e688cb0c6c493831b145e27dc1d185f50eb21b941048397057e11920cdcf39040a01fc7a18b8f03360f9c1ef911921ca480c340431b8636198c356473991da2d22331c663063609f403f8739040a1edc2e6902b11c229842ac88528f6f09f439c820500fe198c18d85cd06122bdc0cd8f3907be0f9c47887b70d011ce613e807f0cc60c6c1d185cd0bde1d64372874f0d8a17b419e814b1ea607b41cb82bf0e7202a44674739874617342f7874f0d8a2d9a331c31b0cc61ab61d186ad1269198e18d83a30b9a17bc3ac86e50e9a36bc3a786d904fa17b403f86630226081439c884f209629fc7c58a828e73198c089885f04fa0c6c1d185cd0bde1d346d782b70e722d947c58b6a90bf0c6c33181f3205629e2331c27d00fe0c6c1d185cd0bde1d64372874f0d8a17b419e814b11ce3d4c0f68b0d015241bc467431b927a217c1d185cd0bde1d3c362831b11d23c240a5865104fa17b403f8205155e256c54b8ff102162a8c24683d318d6373c29982570b6e0a443318049024603cc8c884c092b7081457b8a90863717b418d8113156a2abc4278abb1e0e292218dc27d10be0e8c2e685ef0e9e1b140a58aaf1c3e0c6c548810518ae2a5a49ccaa7024523960f984c0909f07cc1a885bf109d20f6641825901491ce649c862d1692030439c47b7820a2fa230ccda304b909f613e8c648b2b0aac119455982162fa2232c3f1140d09f613e8465145e249c3db84a307c2281a251c20905eb13ac2999195215a147408d903884fb0bd4232827d14320e8c2f784a30296256c41e8135104d128e4b481f3841a07ca17ac4a305ea2a2a251c27d05ea28641d185ef0e9a1c5c36685ed10be43b454f8ab519fe128c25283570b2a15642b386191576189c31684be919f0a241488da323a10bd6232827d14320e8c2f787590dca1d3c36282f502963d4c0f688e515f220f409a8878907b13ac3a687170e9e1b1425190eb1c590bd6852811d107a081406581f305ea2c32232c465133e09f450c83a30bde1d3c36288cf02952bde622925115ed267e232899f041a1e644a78c4515ef2f0c7cb499f88ca25a2426c87515ee383c57f44658bda12fc2328309041209f450c83a30bde1d5435b814b109a235c51a884914363b9c51d85971f1921367c281051f2e21e44bd88f088cb0c242f6884d097d066e1a78f4308ca14cc2db819a909b0824271884d07be0f9c24c899e909b0d3c7a18465023e21325c7cf3922b2454c29a83e7171d2d9e485889f1e12052a592cad31c9d2b762dc8d4893d33c7467c4493855627a2151c021054507ce24981f2847b16b411e41f3a14a07ca0d1c2ad03452b4e2f18e56959b137c5694acb8c662b2a39dc0270e752a963168aa493a71474566447988f2274a559c195092e0492542c607051d02b602d80ac948b0b845224501834a14024cfcf3915b925ee2e6919c8547006c674422585460892002c1a50009210e205884288cb3ce45b341199b82046213ec27d145e157c054897a84fb044c0a583a30bea1d64372827d08ca3bdc586896903da239455748ff8abe267a232c55f08ca3bda13ecc6504fa25a42af897a919f420445d427d8bda12fc0548a850746044c2fa88cf04fa1d34366874f0db2178450d8d6b11fe214c42f8819112a055c8d448ff821223fc474840d11c12a1608980a91395233e1d1903b029520e6084889e897701443e44147a39a051c1728c4689274294889430994f22abc8158a2e856702347e541139c02081408982b3066a264416584bb060701240218eed04b9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8c6088882915b408c269488385c20c7c0008c491d020c8c7de825c903747ec24d83c70a490f6e1ed83cf15ea04c45da47cf90362a9442f84db06fa2efc46046a386ae182c312459589ba3d2219bc00103350bb62ca89e311590b064508a3114f61ad45a14003800201f419c819b16e20bb446680010706083403e8339033622d4472856f1062354c3e780030d463a0c4a183371d221d943b586d90dca25142ab8d9104ae09146b8922f1aca0b041348f8f1b4a2a023e7c19b0f9e220c4a1c19b15710cde0cd83371eda250a4a2cf3f13fd250e79f8a3691cb49544664883910625ba466c00100fa0ce441e488392520d7c389483d83362da23e7c19b12ed1e6606182328c33126441e45598bce12f2182c20512d50bfe4d0889883e344e46ed407d80fa260c0f8407d800201f41a782fe85f30be41b4835f147d0be64ed835d13d907c603e834f12d1045e81f843880fb07c44c1807d193a25a203ec07d022e07c42d98e2683e307c42b7800103360e0c182400f8692097c17c800e83e301f43928117000207c42ac807d0e4a045c27386190dd612f230cc55900fa1c9430c81168e4b18c44704619823a12f22acc00100fa12cc08b83f703e3220c0cd880480fb045c00085590052045c30c81f700fa274c4b4407d822e186401481f700fa2a4c0f8470f9fee2cd20fbc205119901f61fb8619022e13b403e83c1154e10ca0f8c8e50ac9000e0f8800303ed186630c80010cb7066c58a407d80fa0f24441461993062c322caca7715560d645154559a14e220a29ec01d005201f40eb84208a4348cc14444bb808218621f9d259220a0d741af89dc8693099c2ca8262866f066c4188b6f156e406451b433596122b0a126c0bf0166093217fc19b12e5045e000924305fe170c08b8c9d0b662e2208bca93022d0ca63008a94822f045c000838312d2083425d86db0ade066c182c8b5106235e208bc117193a16cc17f84e30a2e087208bc2ff09c6045c18287cf041a1c3c58641178932047c08b8969041a307429942ff8002072a17ec5b7128a14ca17cc0b504650b960618c168567037c1484271817e02cc169424d85a6486a0a3c8251266254c4b0916f1171044e3018a9a8223064421c400f9cb201ac021830480030cd40008349066d000600081c30222000419a87252382003c2608f71049a180c1a48a24801f04440a385eb00020cd439285c3001e13043198329032a0ea2088c00103863cdc0898001066a0d244418205059600a46e88110822725a44c18001066a25a42ac84c0822328d426040ab822234aa000c00114aa3aa4000c0ab0c8202ac8e380ab2382051c2f5833505c200040898323001e170c11d84af19ce145427a894282270d240a382e1095e239a055c0ab040a02ac000833506921e64089827105fe0b941718635066a051c2598349041a435c1fb82b284e30004089879901560d2419a8635028e12cc10681fb04e20ace2b28a3a82271e640898147066a00041a482ff038a0b2405582e521ae06f41f980c482271e64055824d0592000419a820d009e051c0de84af0246009c1f78adf0cee13d2055c001066a051c08982cb0155044e79b8349060a18d4138811281570cd400080ab06920c1479485b70b5a170c56d853312d102ae257814680030cd40528000813b18143008081240229fa000c09d13060cd404e800112d20d2481882051fce0acc055409d813a190404e8349186225a2138c5c304e2013c17c81fb08fe14f42a4826484e3099c2a2825c82270d2455a409d898200040a38475066a0d242e18f370e1e12a47ca8117013a044c2c682f914e5044e19a83491e522bdc1718565148a0b245cc409d87ee1482000c335028e0d2400091c105c217ac04e84b11ee2239c86f409d80020b840a385eb0b8629cc32d800f238207ec04e8f5f022e130204ed1c1028e369c089880480030bf44cf81470c660cd425585dd1e7612c423183490b86260c847824d040a082c1f48c89076a02746f783fd004e29cc0918dad15be000413884851eea39d24cfc147066a12c41a483050f9200746f7908f07f90bf626082fd1e6e0d2419a8a4f03f6082c4cf83c1041a09342318afe949f293c17e82c91e6e0cd41a48f29173216dc5c985330ac92e66794826305c608ca527cf37066a051c1a483f7098214862908ad705ca0b8c6b342fd89820cd40a3834905fa0c1462781fb17320d24182820b1e6e293c17f42fd866a0bf417182f904ba2f0c41a823297870bf408f8f3722320fdc0a342fd822e047c79b8335028e0d2417e8df9106e07ec5ccc56514892e4e6cf912884e309c40004b8f898a33825b3c429204a0a3250dca1b197d11fe7fa847f00552b7601383ee866f489456e4147828e070c0a38b670c660cdc1a484b909d6047417f85b318952d9e0a381c3097d2a9e2318669089a10e40458468828f0cd40a34a1b9a72101c69b4147954e0d240a380dd1435291651d86d30c6a20d2242c45910e5051e553814709c6121479485b321cd12165228aa7028e083425a84e321ce12141dd4a45954e051c27183490c6a170c1268a450769051e0a384be933f44644cf47cf8f9e126a57fc4f515bd2bd6274843895c3301422c8af4946b18cc8478a3495bb3a7c1824adb80a22fca55dc05107dd2ad679482e314692a9e0a384bc9527260c4b44a7f8876) (ReplayFast.packedGroup 6 0xca64d78e1f141d008600d8020800f084406085ff070608c43a48007047e2f6c052421f8006087a192c0030e8900860108530820f05cc083431b8bc6404a17ac89f20d22caa139d237079d085e1a68db683d72dec00641b78c023b2423b9110808344e40db400d801a0104192827303d6253c10b8353214e17fc17a83e707be44542f285bf0932123c2dd851f183a0a3c0b1808903990bde1ef83e71d92445439d8c1d14c509ce0f58325008217b431b8217129e0d4c5bc88cf083a020476d8edc842f17b426081eb83d60c9427385ff0c5a323c4a741eb85ee12bc0f58b17074617542f8874d0e2e0c6a0f5c041001a0bdc192894f06a6139c76382f507ce0f7c88a873b08ee44ac2698c1d005608a40f582731856085c7cc818505210bde00182f6864b2c4c2e48003029623c443c905914ad07ee02481fa86372c4c580910915f10c16239859a86032bc40a5820d11e10bee2da831b23fd0bde578814b20d221e210bcef319e209ec01283248083085c02042df81022de2160c55f23e109a6779852f22a644d406a4041801a01041a6894f05120a44197826f04273bcc12e4041801a253c1a5828905223bcc020832f04b908161a982cb0d5900365038205074616fc160894f0336003413484eb1be617341094269801a066c4a782c10b9a0e8c767826906f2084a134c27b217242b2109c5f10e9a36bc0548b0716022c4c8448b16801b253c0cd800d1f7605541d185cd0be21d3c36c8ecf04d20b7c52b400d929e081439d819b06a6233c92582130a66138485c8743001a023c0db42e385960a02160c2050386066a126c0031231084e28f8c1d011e1d0a106c10f0b22401c2f742058746000c2fa874f0d8a0812105ce35233d08160a588f1140e3c2443c41ff88b22c2a0fdc52110ae02d413d41f7972a374c09541658c6a0ca20acc1a90d05051e1e2811e826317941bf89848247436c1be8850823f077c5bf409b974e026a089c5ff03ce22ca025c7db009501f62719148801f35a468f8d331ac2336492e8d768007003c000807d0226238439286030c1a18ac001832d214e369a089c131001e188c0548b6880fb003c03e833911c2176c306862b00060b84118905f1c5e032e078864a80fb003c09880cb000204c403e40cba4aa19044b5407d9502229c55c8b4b0d6a28e2007c00f130626d4007807d02ca16a203ec1470196000c0ac81f7001e047c2ee833900fa260c2e1820b0476048c0899054828f003c4c181590196000c17081f70c82047c2ee833900fa08b400091fd05f6051a0fbc00f0962047a0acc0cb00060b84320800f0672047c25989830b52170c7178c490c0e184c0fd820b15363a8c0ac40cb801e047c25880cb19d607dc32085a9130612c42e182e10656051a0fbc00f023e12c406589830bfe17742e181f7041624e20fbc00f023e0ce425880cb0c56298434685ff03ee08747d8862083ef003c08f83390962032c675862b0bfe17744c180010b86093449c40cb801e0ce40658a92823f003c4c189b50b52047c0078165915e000a08fc00f023e1904549411f823e12e4001800f130617fc2d4862b131e25a208fc003001e176400081ff03ee003c24889830c32047c2d4862b0bfe13a410e85d90b8601dc17b85bb07b6059404b41ff8bb218ac05c873683ef16a4274800f0672260c6cc8ddd041907ce86d8dda801f04c400783510582084c0f985a9001e13b42e185ff0bc6188c10281f71d660fc4427801b005207fc30e825708fa1eac55d88208427003c1a8813104260b060018641186225aa109c1f3001e0d442d485c3068d07ce09885a9001e07cc852811d105e19fc1a88479060a443a007c00f00061904311413d827a497c8b1420d860207ec40d400f841a188c1a785a90582003c64e82e30196081432082131492010c2b28348801f165400742c18002081432085a902620b04109c34f15ee084a0acc61304da00ac82483c702b1188e09889728c43182c381420d841a04c45b4420d8b8608341a785a9072a081457b84c086572b3423e852520810836098832b041a25aa195c32b026225aa195c6230b522bdc1958131000213042728f490c41188e4a185a88c4324a449b88bd12ae24fc414896506b222c219bc239119a01aa191c2bb11590bf67e78572816302c403542fb88fa184c4568da918a901f603e82e111060c8c17d88e6801f032c0828c9d069e08143208131000212c408f833705fa003a126c0430bc6093439b45c588a618822d4cb0d0262260c58a400f85c20b8c2b2800e891b1d2c1e28524814302847208622890b0e044c242c185822ac219bc78d0f9a1ee43ea8be10fe104c600081310c82066a190c48510c904c64b4820d00020cdc1958c3105c231245358613129e2bdc098848d0a6616d42d4851d012e220c11688ad06422e54269448d92d2083419b832b1892253c57b805105c229ac09180f102620004246852722aa448c5ba907a891b25a41068337065631244a78af700a20b84535812301ee0f4c0828c310c0e040c2e185bb0b8a17bc3a78651091904c64b4820d129e2bdc19b8c310c1a251429985ed164a12f204bd035009204c404b8433016e405a4a2c969066e17b44a7820d0656312417085e515ee30c4303860d14d6170c56d8b25041a250e57b84bc91cb178c25e48cda2460c7a441c2e114d6)) (q (ReplayFast.packedGroup 6 0x82410284ba89eb0d342df85ff0c5e36f2207c5db10410eb608686ff042b1b14328821484d73fac2588ace842b0bc42cc906c83cb09ac7a040b1934e2a940f280c4802f005c0584201842a0804015413781d604da1cdca4100c50e1e06b904c86eb334c66b84c519810c8e33491f321d610ca163c0951cee11dc3409231058d0b261c18080858323641fd42a5816a02cc1c0429f887e1be2116c6e71f6508a65888a0506be2a3a0ffc1b1205107467ad85791fda15da09ed1bd239d04c62ff83830102103c335411b8f9a0672057c01915b9021620083ff016e4a1203ec62b196d010603e800d097e40a41bf91d5008212fc25c82a520520dfc315800d09d602145bc872a810b373412e407d8082003425f84b90bbe01f465b86ad0ac2182c1918085019616dc416909707ea3c2a042ccb70c1615842ef85b9001a126c471872b0c32009c17491e1027a3a0413290e904de02bc05b90b280fb003402084bf0802030c06083870c450106118822d001a12fc4b480410c561a34120823b1eb6072c1a9829102622eda020c4bf0bbe07442fe860d023608c425f81d10bbe17f4305807d08c6003415280411c7613d43b186a8808312fc25c85df0bfa1834305822911b6021442a91e103fe188402041ff8972182c30688db010a11dc8958dcc83a3003403e8247048208ec0e581d106a6265c14841d189720d4c27588db010a0a440c28fba810b118c0e8836f194a021457081fe80fb08c425f85df045a08a4006829f0bfa01f4152411b847e08e4702407d897201f408d811504fa073e04f8e6c80fb025425c860d0c16067423c81cf035a44c403e42a5801a072a0e7c4bf0bbe16f423b81cf120d0a7e006824104760fc40e542358c1a182c0ce81ad23a907462318321113236120e7c2e91c2d01f681182a4801b06ac68e84bd065e07440d582c900fa0b040069225065e01f416481ab1e960744160800d053e099427185bf14850036271839d001a08d492d83e104de073a14fc5d502060cbc0f6820f0a56212c08285ef0e9e1b14179814a846b16fc197825d001a31141cd80d483a30dd40d5407d835601f412382390462347413784bd1fa63474244897280fb06ac68e84bd0356347425f81c3065e06ac68e82310592040c25f87ab0d1e01f41d68489046a0a7c0e84489801a0f161f0853483a3336402b8d69071a06f46b7886102560a546998d450342391c0e843ad865e347411884bf09c616fc11d81bd001a218462283a922a901f60d58d1d097a08c40d5837500fa0ffa1cecf9700190b260d5832f06ea1eac16443759a3a12fa0e8cd6f131a074468643738b561222153c32b161d06ae7a581ab073a0f1431a85112456185214fc43d080106ae1ba84bd0b820f140e2832f037a145414f81ab0bd208c461c8664853f3a7c035866700320a9a0d5c3c5037a18d41978bc906ea206c1b983ad0aca1c9c21e8d771b1606ac14f831d04c61ca40a2429f99b2361c34782351ad23544039829f0066499c87584f490370f1431a832f179207141ba838d0aca1c9c6bb8d6f21d2362c6c38cd90532033c34781ab0882015c6b480731ca50f161ba84be870b040c1c24375865e423c1ba81c3096a25a416585150ade049440b83c486eb18cc25c91b306e91aa62b788a9010a36321bac82f06ea0cbc2ef8531211e15bc4b4834b0d52206a432c06b1f5e294a417cacb12d120a611a828c904315742fe481f8c6e2de217ec2fd20a5206e41a8f2704f61f6a1d2c34b074a1f6a3f8d1530056085455e47438036085404987428fb72a2458243318662424a3eac60109be40c2363c6c718cd0af610480a900fe0af41478093183a42dc01547cd835a3732363c6c71de91ee61a0828a8d0717ac341478d8b7a1e323d5c2091d9e3bcc4c9478d8bfe18ac6df441785d2105a153cfc5054e49ea3b1d1d31e2e0ffa2afc63102850b2631a814312e50b067a5909908aa0b041648574858308c428d85e90b7e157c84c88cb0ec62294160474989e61d1a236c46d21d614b23a3c509193e3ff217dcad105f51d1629382fa857b0064013813f057a207a39dc5df0aba17f47ff8f830c06146c2de82310ec60f04613472b8bbe12c429885b904324724838472587ba0f9488a46d58ad22daa065c5e90195060670a81808d6b243c0878b32822f045c23146ad8bbe08c42b0831d220203542a884ab03de051230ec2310006187472491d704c51aa61a582cb15960b8c8188e79011a1bda341c2e922c9141628284788c9713ac08d872b23fd1906165896a8c4744048574621823641cc42a804704cd0c8e3008231064644f426985b98bbe16f4244c5b50b7226ca191c23120be0c7424483231059187617480f1090110e633486d5087114860f385208b9313b40ce44818462417a065c0cb20bd105e2408416857b0af42e446198dd60d02091caa50bca048a2e4c747070d16a689a8ef3063d166e00b802307de45a226bc4e509ae2744062459583f23894796834080f701ec3544531804a0b9c114864a8427084c144449189da02447f0441d8cd249821edc1f9040e270c1a043c79dca26e21e2cff91a290de680f914d20690d462d38fee869f22ec106895483f707ec147434784621492196c32d13890ce64868a330b9a0b5c77388a2865b226c4848f09144d0cae0f58b0c85a30b441648eb50189) (ReplayFast.packedGroup 6 0x14546ae403597421432004c009000a02cc01a8d59230e332c25c849d022235748c586530cf212ac693850d1a7a060c110411181663722067c3211ab900d60288009185a30bc38e80351a7a033c07c80f501e2349c07b851b1fea43fc2ed84b681ef0f040028c8907fe0ff46ad849d087a357c28684c50cf63c1420a40e981ee03d41e08c2d185e149c6f280e921fd03e60018128819f002402883c107d613b4751800900a21c741e08005016630b461780cf230e332c07c83430a52358487f8ded089a3574205886a81f302cc8c3800900a21c7407c852704c503e6028871d078230b461790ff0a5e150c074c4a907fd033e00480510e3a0f0408c8126806b0024028871d00f203cc60e83c107d600d4276818b0f6e48e201ac0510e3a000c0ad40138aaa2282004c0091aba12646ac8013090e00140599187199600d48c586550d4a0f62009c0b3080e461c665400988c613a424c9005089604446f74005816600146ae8515002605cc0028d5d0a2a30bc06781830326065469e80f91ab2002468280e9199600bc06480051aba02cc2348d5f089616d207cc5150932130464981ce819f03a46658d13029a349c0028d5d001202cc4ea834d0a2a033c23180f90b9103a600480051aba02cc92d8dc5003200ec067c515039e11a404f8463069a112c276819d1b6a268488b84b880771454009c09f039100260028d5d007603a404880091b8a332a004c0051aba03a42138d5b0076061469e81911a2603b40cc8173185a30bc0a68d2713aa004c1d48a431abe355c6aa8445098a0a64067800881d303a400284631ab903a601d8197000a35746168c2f0a2500ee0028d5d01660ef41378ccb00ae00146ae88c91ab230bc0cf81ad036206bc69e8d5f1aae349c038814d1a260a144cb8d55084e033c14c8d5b077211146008ba8802706946af4005800a09bc0028457016630b46178ccb002600ec68989970322391c07483c90cd210ac2288fad035a3a6a074c0490322265c5da8433092e1bdc5a687c88077332c0098d59029a349c0d784ab01f63f140138c2d029230bc1b9840707fe377c56f4013800a02cc6168c2f0782004c689814d1a4e06bc25580fb02920dcc84a90eb1ac637942c08d6080270f044cb81911c8e10c47d680c1176212641e38abb094e04946f38858800b30b461780131ab20014693803b017203040d880e919960534689805109320f045d88abb1bda0ff4253851b0ec243fc2dc40e98026010e3338d588077004c6ac803b000a349c0598c2d185e3ebc665814d1a26010c0e3873d1b99010e05980131ab200146938faf1996053468984990086070c2ea404380760ecc0028d27185a02cc0098d591f5e332c0a68d13185e32b40e440058956463c6898d05227a34f40ba81af028a03a43348d5f000a356a01dc0131ab2199c0098d5904ca097429580531996000c6168c2f1c76344c0a68d27078203ec25585770075004e0598013080e10146658d6100d6096400e8622802734140098ccb04461954749836c807737941ff40139a0a188400e80450086353468986351ac200ec0fa83670d4e1bec1eb801307b10d9e06686610e163f1c22e817302ea141c1b38d3c8c6b0964311cd550b0a3ec46b14621816601aa0fac4411abd004e009810d03e9175600181248b6b17546ad457b8cd2356a1e3c5b70b5a126456d40fb81f612ac7e240b3816602d405b8bb71a0a0374665857b078e0db22bdc0e51aba15ec6b0840b0b6915ee07280b70c42150406e857a8c4318840718d548c4303946ae85851ac516d606e8cca8af7332c6ae84071b9635622accbd917ae18520ebc55d03ad117e2df8dbc8847423c2b744199cf20ed21f2c56f1b1d0de616c85f5200615ec3ac42c7841207aa0edc3f103b63d020ecc9d3184e2af20ebc5df0b7a18047ff851b07ca1c942dd81d703b21cd2140c5db0ab109564768642840302a410482010a6a095403f90ea84fb0824100825500fe0f1425c42558b7e019c10482010a6a454c30a8431051d0806033856304020d2c1634201813a09f42da851d0a4e0a04104856300ce16fc6dc82011f2e13944768515171a0952140c563050201fc25f42818ac6019c14042c78bae0a0603b84c084fb0824622856300ce16fc2608db9040301fc25e40678bfe16bc3008607015208247ea856f0a66001c040806703830a4412c82570149001e2d985a70bfe0b8c14082110706001c12b8e66822f1164810409d813a045c0148027003a145413e41178006027404a83530b7e045c22f85131cfe3c8a08bc209022e009404a809d0b7e0d4c54285171b79045e04a8f1f013a3f64276924d022e10647be83e106a6378c1bc88670339045e0e081bb06a62e9487982012469027680e84ed1d463d6c310809d0f1a045c21182c70981045e04a84ed0052009c00e83dd04fa42c408b409da03a3d6c04a85bf0c4618dc6df9145039e0272311d01d1eb618842b189d30c45188688380e50c41188e2768ea30c4640747ad90f30845188e2b187f08c4311a4883457b83da266a0c0c10903023c2226bc4e50c5a168c308859d09a637a431281b50576135c0468fd101c60a32198c4f30af60cc230cc4f30e022faa2f7c003029517561dc8ba921a6020a2dcc499229915e60ff83808aef123c1f7450181da12ee2628500840b02a47678fd30596))) (q (q (ReplayFast.packedGroup 6 0xbc6f488ed0ae500d601a885f0c5a179478e84db01f200c422984d509a2061c2d18db68027040c03180fb16da043400940fb82062cb207cc7cf006b00d407c9029001e20f207cc03501f203ec05a80b701ba0bf40078003067a159436940fb8362003c8be81b1001e37a42d591cf038e061c3168de90b3a36da07cce5f01c618b426d88510c4e16ac15784d108a603e201ac00f0c5a136c01a84d509a206b42d58736806b00d4316800f021603ec85088548217030c47d40fb806a414c26d8884806b114c01a857281f33c7424180a70612473a01ac4530c5a136c300802f0b56473c01a8c8f237a009c100841e806b114c01785ab239e00d420f80270b7e18b48de81871b6d00d6001800f0722061c1aa400f9e3a18b426d86011e9603e40e181bd22ee0ddc0e28f2f006a2304062902910a2189c20982b50b5616748e78b8d237a0064013841f0386375c25e804b1b721c9c2b283ab001d03e631680c109b618040e188c108a61714313859d075103de62281ea81eb11dc269885520e640ba078c5d911c903b629a852d0a3a309a074d13b0a5d033e28e8532819b16fc6fa40c9821604244be40b3813a0b1a041c04901e6062c09040698a362ec4296406585ea17ba031c9c9139901467ff91d900a61d4a021c1571db100f61ae8384807706c4904403786be3dba01acb9d2192134a018cbef005f37a415d8850801302d41578f20800b00dc66580b30076356400284071aba11345fc40059abe00bc0048d13006e332c018800500d2033a017c0351aba00bc0598bf8806b00d46ad803b1ab20ee401b8ccb000a03442038f76805f00ec6ac8037199600d46ad8005089a35746af8407231600bc567865309de08b201dc3c1007612741fd8d5f1f6a357484a90eb006e332c01a8d5b000a30b4617803d01f644f447c83731a7a379426c84c51ac2102c434403d9abe00dc665849d1f6a35740688d63087a00246898031006a356c03a80051a4e06a401e8d5505363c3a01ecd5f1a4e06a401b8ccb01a2358c06080c300ae00d46ad80750012344c002803d0ca63adc33c81b3026e355c1838e5c807b00dc66580d10012344c018800500c500ee0048d13006e332c0188005007a3574068803b1abe1c6c067403b808600ec8758561097d010e002888b008600f401a8ddb001212bc02184e50a0e00d46ad803b075e358c2238d13009a1c740288173030a34f42808d5e80a330bc833807f0a2e2fea021c04300760ebc6b18051075e12bc259870707f20d0c1f481eb10610146002886e808700ec1e083fb095e12cc1a183e903d62c5201ec0b3089a119c6178c2d016600f46828fb5089a00d46ad803b075e358c22380091a2610b40218d27095a357c26884690a0e144c0288d3d030e05aa028c0ed02ea12ea021c0b3007a341422680351ab600ec1d78d63088e357c01b8ccb019200246898031000a06a404191371a7a19ec0ba8f72807700dc66580351ab6002468980b3007635742268fb5129a349c01e8d050192357c22281a9019e020c33d8d3d1cfa014201ec42f1cc100ee6b080371996102c56780e9000a00dc6658d6108160024689803101a201943298679226e06a46af4037807600d40048d13000a02cc3338dd704de00646828435000600dc419817302ea043c69e886d035a19b40c48864807714543374035816600ec68280350896109c70340359aba19a401a8d59000a010c329918b007a332a021c679019e357a01ec03b04de341201dc03b019a03d46ae403b816619a42558d271abe114424e80091a2600f40b98175007634f46ae8441010500f633480091a2600d46ac803d01e100d60218d05006a19a2021c0430cd103d62288515200900de6ae80cd0012344c01b800501ea1c7c66540f5824e35746ac8fc70cba1b9c07a86691e8e356a07ac0cd0012344c01b80f19abe033c7b9867a819f00246898005093a12ac9148d26808710a402683c3000a36ac8f480ce806b12740048d13000a02cc01a84ab1abe349c0d491371bd619644df8042806b02cc6af80f11f5e00d2078c4510cd202cc0788dfd098603d42018d5c81eb12740048d13000a02cc22084ab1a4e056422d80831a0a06145d740f18cd2127422884250852357468280cd0882020c074c4ab1a4d020e03780091a26001405980eb035237fc1498482806b332c334849d0012344c01880051a7a03a421284291aba12ac68280cd1a4e05d401a808281d332241e18669016637f48c88fbb0eb60fac1f48d5d00a647640f5833480a313145fe402fa3162f7414f4009805e00246168c2f01d203c46ac805109320f0407c871d22da03d427284392472146c7fa40f180120444059918701e2332a074c00902220024059802f10ae139422b80e9095e126418840e98166461c66580e91ab203c60fa811881d304a40178049078203e41f780f101e6349c69e80f701d20a82094c009016600bc42b84e5210630b46178517050d04660048507000a462c5ee86f8805f00bc0c88d0480873ebc665402f808605cc00481830376070c69e802f1a4e12ac8c7402f8a2a03bc0d08ccb0192015c03780051aba00bc33c8119027210fc24e857a805f332c01780c91c8904660d080050cf205c437486931c1a0a4c1b283070702355a021c1190085049e0598fae823300240b980050166461c66587f30223) (ReplayFast.packedGroup 6 0x11e04384b10aca012423a85c10bd6011c0148479010e013c7a6852503ce22ac2578def07f9011e01480870962011a024c02908ea02fc24d8605009102fe01480870962013c05f80478e4e011a05fc5eb0b8212347a6404780fe11d430283bb0936011c0b140498052021c02785eb00fe11d42e08f4d091a47fc53981c4805301fc014801b009100a6043804f0bd611d42e080291e9a033405f81e3068d02fe066802900fe058c24c81c9009e3d34043852507f211d42e08de500fe3b1c015811501e612bc05f86e104c102fe2f5807f08ea170424b8e9b086602fa0e4c5eb009e00a47a680cd093211d42e0852303ce32246e38a4b092e10cc4cb40cd8052013c1e68f4c805312ac03f816309320c1c24e84fb0c8a13dc01f8059019a00a41db828f1dbe300c2088f5701de19ec31e81d303aa167c779863a819b03343008f5d1bf6020476082770c7d033627b80a50c020c1c24e85371bf6020418a8e650b3e09dc20881d30c7e0a5c73140bf817e07ea043c04f00ce3d34104807f1d8e033409f851d118a12bc17d81410a3e0a3c04381c8819b013c23a8067019a08240e6839d18ae12c458a41cd809e019c257807f0412073425885eb08ea170424b8c0717f614d4122832f04ae0c9c31b820306fa464a0e6c04f00ce3d3428f807f08ea08240e683e703ea126c024c049051d07d6258860b09d2046458a41cd809e11d403380cd1e9a147403f82091d8e2314257813f0d06058c25881cd048214d424483c509320cd4231836f114d07361048212838b149408f80bf80361482027c2e7017e071403f8475012619fc027828e838b02fc2db8fdd161902fe2d9807f0b8202fc64881c50b6602fc5bc81ca838b16cc03f80bf00ee0cbc5bc883519e20e945e440bf895e01fc05f91151d9a0ecc85340bf8c160b842d9807f0b8202fc52181c50a0a20d467887da838b182c37581f50b82182c2d980bf14860ea403f8191051a3bcc255831c817f07d403f81cb043a07340c881c5017e05040d88cf110520c720e6c60b0dd507160e68dcd016a071210ec60b05ce072c2d985eb00fe11d42e0821c83eb182c17482e70b6617ac03f84750b820ec4853802b03ea072c10ec28f109e265c37541f58c161bac1d882e70396064418985eb00fe12c4124828d23ea07d20b1c26f056601aa0aec475093612bc03f8095214e05740b18e6d1b9a2d9c21b41f58c5218da0ebc5bf0e4a14a413641c599e20a320dbc95520d2209a0d9cb69162a02744b941ad902e2f2c5e68614834b19a46e18434832f0fbc02682908193203406488d3021a22fa0cac3ff080200a43cc418b968a29a41ae8a9c81af29f418289ce813318343038b79069623b4309821d00fe026406b8bb101e9035e306860716f20264104834b03961454396825516190266306860716f20d2c3f788ed03163eec306860716f20d2c0e58515069618343038b790132072c12a84b50c1a181c1958613043a20745408b5901ae229c08489a881af45ec4d440998c1a181c5bc834b11da01fc0ca80d71f5602620cac60d0c0e2de41a588ed0c26087403f850507f5062e24191bb01c639ba0bac21b14e905c6282809682b307fc8ea404b82b2012c2798b5502ae468426486b30afa30ea0acc04b02e20cc45b48feb155e1f544b4404b82e205d41ae8369066213cc0c5845902b2186428487330d8a1acc8d081950002065c0b9814b2306086c775810503da012c8ec8b30832f1b140a59183043625cc5998105005d065655c87d31ff62a8c0eb89f6831705d41ae8369066213cc2e8861703161d9430d8a8b13fa2b9c76588a8831705c40ba835d06621b1435991a10316460c10d8eeb020a07b47cb8a87158a2b243ea8940831705d41ae8a8b031300040a5417589e6328a0b8cfeb02ea2a44847817082eb0cc458a417182e22afc86187690dc631420b8c159162505ae22c874682d3000c19e415b82162b7a0acc4590e9105260d091ea805f4944017402589be45c2010c025004101160228336827b153c10f41398b8206da090c10902f5036656f89fd024203647eb894681b3157c06c8563028641dc68e860d066604e47f188a901f61f5c4a3828f009a455c15e84b8827308244a340d98666158c2588ae9028641dc3068d1d0bbe157c09c820901523f5c134828f05120f1435483e705ee036209cc92b15b209ac545412195d22b9c09c88ef0242294209cc0b3128d04de08185f482533bac10d812783da04147f1839c82430e8c780901103da04140878fe3073a2b1a08cc209040207aa088c32f1791042e1658ecf0412471207dc68d07c903e6199873a80fb14540e740639436053469284071a4500d60a68cd8806317ec68d402f89d21a02007c601005e405401a823d001e170423b854a801f00c426d800f191a12f2007c07d001e00bc0cd803500c62a9480a84db118208f430084cf1bbe25a426b854a80fb00d4018800300fa473c0aa80f9121e24dc48d838f12ad03e603184db00fa134420d862d005e40542b68f1d1816473c0da90db134e2edc62e8035001e08f42f08601027a1cdc26b80191bbe1d7a03ec03108fa12f2031c0350062003c0b4865a806b27a40174031806201f40174031805e17840078cfc805f3c7431684db006a00bc0c191cf09aa16ac2e28030805f136c01785ab09a2178c8e9402f801e)) (q (ReplayFast.packedGroup 6 0x2f443e3400d80ea201c401862b0bb2013c038800d0f7605f434d86fe809f01c4027877e80e3013c03a808700e21e3c001877d17a21b6440180738c56176437f407180ea200c038807302fa1a647568bd1068a0d5c81480030f5d021e027800d00e21e04001879f17a21b7434f81210ee501d6027878900e201cc03a817d0d323ab463087c680eb00343e8404f90060034027406f821a4002036c10d164d013e036804f00e2000c0378793245a1e42037c04f0f2901b6036804f0f3901b6027806d0bb218ac03a90ab00de40a48298fcf0142021c15280a6810f0dfc5db898c80df18ac2ec804f01420224037807320523f3c0da83810666341a03ac04f0c561764038807500e6021c0508d3e810f013c04380898c5617fc2de818d031e1852043c62b0bb201d4037807301423422027c7dd013a1fe2006c00d1006000425a804f0f4a1dd40e187850212028c3df404f8002013c04381c30ef9021e000804f010e070c3b640878002013c08680a303861dfa027c04f0d3a384c388814b021e38aa027c07100de2f940a5400d809e0034401800300e21fb406680870eea12c43bb847309de3a2439086f31c620222043c0cd01e601d403881111b42132c037811309721fa44758f4b010e1e1a089c4b10fc1044639087230de61b7c5e8908f100204443e084b10f7d044623984ef1c6103ce03a87a509621e9c08b87a0819b052c03a8071177a1c8c36f87210e2242ec5e887708147310c5e8404f801a1fdc3f5804f0fca11cc0388075000613340a587230dbe2f4453a404f800212c40a58b270ef2043461a400d809e0034401408783021eca006c003001a021a044d08f1001021e3c987d50f79003631985bd001a085c0a5807100de2f4436e869f17ca021a006c00d0fea02243f08bd10dbe1dac25888070f6a322c3f340898c6616f43d284b101110036300806d001a1f82044c7af0f4e085c025877c801b12c4006404f80e201bc001804f0f5a1f2c5e886dd0d3e02243c58be50fc6170426e8df30f3502263fe834d0c5e233a027c003009e1e443ea87a2809f16f43178217009e021e3bd87d50f05013e3008071009e1374818876f0f26410c090404f80e201bc043817f009e1a72043c10f0f2e1f543ec404f8e22384c70f82f10b32122c7a587b0809b1704260402b82ea052a014c02909d601fc015819d0112025423a91ff000e3eec845804f009a1c241d882de809b013c01484eb00fe00ac0ce8095000e0814275802b08ea00a403f819d012a1bac079402b809a001c043802b0705021e066802b814600a403f84750c96047408a802b010e0b2c08840879d6a34c2015ceb50146126401481bf00fe11d4325811d022a12c400385c1010e12a46dd802b0b1a078c81e4111800e01fc23a85c10bce2b5c17581dd1531033624c84af005211d474f80a3023a0414258804d000e17040b4819b116a35cc66780cd080e35d4072875b089a12a46dd926f21f503365468aeb13fe40044d140a3896200a40268007095e12640518169033622d433140a3837e3a7c32284110c0205cc2558dfb0cd613dc0dc90fb02921d6c34b865704f23eca043c4a30ac900a60c1847523fe0f04027847523fe00a4165808707da08240c2833e810f00a423a8c0d23fd00a602782cb009e11d4612809500f20134003807f1e8200a45dc802b02ce021c8128080810f01fc04a80291e8206fc2e0827b204a030c14e9106809f001c0cd84b102d201341c188b518e612c4257881f009b12c4023c0070bfe01fc023819b0c5e01dc1958209000e011c0cd85ff00fe32c2023c1b30bfe01fc719862f00ee12bc2f184750b82044c03f880f1e4e1f6a014cefd0521001e0038087009e17ac23a85c10052011c0268a73023d013619792250149011e003804704a200a400380870962013c2f584750b8201340a3872700910136023803b09d6001c02785eb08ea170425791ff214e45447ad819107b609240268f8914e501361e783d103ca14f2023c029000e021c02785eb08ea17040228f4d079a047a01dc03b1c6501162ff8045014900ee0148001095e011c301832f022200ec0524047800e021c02785eb08ea17047a6814719ea011a024cc83049e0eea023c00700fe11d424d8f930c16011a014c007040e08c423a804f0b8200a42f5800703be0124274804d027e1a0c1938399014617042f5804f027e0c9c2748683073238ca051c13f09d2013c08a80a302b90136014804909d2013c41b84af1d4501260438b0c808f0cbc1658387083100a600386011bf6013c2f584ab062e2952003c029000e12c47c9832b1629001e24a807f000e011c148826f0c71011e03f8ec7010e1704024826f074e011c13b8614808f011c04383a7009a013c01485eb08ea17043018de11f720fb409f8417012a013c3018f4d0bd626842a4853b064d012623a8007008e12bc04385eb0b82292c1549193149616bc3008a851de643bc3a58dfb147a10da003c029010e01fc23a80490c0a126c0e080cd0bfe0e9c040821103de001a066c2cb052209bc1d380a507420202024c04700fe00a404384b11d8e012414480cd054d03ce4d891fe819b013c7a6853f0bd611d42e08f930cfe3ee412b8682809301fc7638047009e3d3429f84750b821bf404384b10052012441b867f054d02fe12b831e809317ac09f9135064d) (ReplayFast.packedGroup 6 0x16f42e08c63170e30a491380330ca63a0c01b84070816317c6348343075e15946078c6d23bd00ce004822318be183c2df85c107d20f044208abb08722f1c1cd84ab029a2f8a009c0c301c616fc2de801300661c9c65440d183220492019c24518f1004e073824501be002406880e30c22004c1c6832f1b460a240c08c691842314c019829503aa0b0c7d386c08027039c12280df0012038c2df86110b7a17042e1815f1b46056c0c080130522162c00485c1178e06446fb415b8012030c634817102b5057e07382450012038c30880df05120604634859d0c1216140af8cb315ca47da0c0c5bf0b7a0e8c4b5415f801216743048c690b0a32cc15c856f11a21212073c00901be038c0c1826681bf002411b8c59046e08ec2c58c8081a303445cf800901be2e1a071c0e701c6030c2a2854d1952056e2c28cb281cf038c004854518d1038e00480e30186161c63140e38186160c2c5854d1955037e061858b172d03461228b8a818b16f42e084ab0979030e2de85c1242d02fe2048036809b10242028b96801348ac0c083f900120b4400481bd009902ee30785bf0c2218242e085c3024a06b2004c0bb030216fc30480bf248209c400482570186039c33b8b75230a056a061c181001209641208257017e14dc24e8c791716001406881a318e215042558c8517ce110c1124009817e0604920827100120b4c06f80c5017600dc39f8c8118f2102c5c540098b4216740618008818b09c492085a10b3a039c0af912d05a502fe05d81810c1202fc92281b1058a0b342b58388817f02fc05d873e817f06043048c0b017631c42de819b116901362de804c817702ec0a080c1017206042d282311d16485205dc1810b4216742d280c50176030c15682ab017e0022062c1810c1e18442e085c301c6071c87083f9018906060c081838b7a16fc2b241818b7e16f40c086410302060c0cb85bd0ade063a0cbc5bd0b7e1c9a0c7c8311965060e2de85c1030216fc2ce86090b862cac4e68ab1075a229a0c0c5c1009e0e8c2b78cb30b7e2d942df85c1009e1b520b8cca9173e00dc3a084071931056e4898c70814717441b48e1c806f028c01b40d98d0a15fc3ae4037806e2b8a051c0a315be146c4c38946806f251c01b815b014500de2f780d9006e251c0b886c501462b0456f89fd11de3f5c8cf83e1158d05c63b280d9030227f47c58a8a81b305c406c403782e200dc06cc307000603640a540378302173c4a381710a6e27f4001814b014622a401b815b151500de342803703da0afc1f88ac083032ba40b8c94701462b7c31582011581045e8d590f481472b9c0b88adf128e17bc0518adf1582019c08b819a824f3a94093864682e3251c56f8ae7000605c44fe8ac1013a23bc07a8ac7000e12fa0b8c00302960e8c7528647158207b4082809d1f2e23bc07a8ac682573c247b5902c809f04ac09b87570dc6013c0508b27205a2b1a050c003014205c40a59069103105c600180f5a09e052a058c4910431028600180f501660192027c12b009e18b4046800306a605c405080b118ca2b4c5a4417189ce4382056c0031229023600180f480ff07b4056404f80ca18b4012807f000617fc02783550bad013e027807f0499013e001807f065607b402781370e9e1b1440582f2809f013c195407f804a000c095810318ca0c0403f8391011a003c39c408d89ca166a007c9a70c5a2054552800f0162436c0468ba503e5013e0f6804e825700940cd40e58bb242fc586402581ca18bc08c802481eb06dc0a5402581ca253c27a80251e9603d40f6812a81eb000c0b883a3000603d20b8c17901ee13a41ce83e102e105fe28d87530a5903964b480e51e9605fc0c083a3004a18bc2ff86250b3a178c2fa8dbf0e9a1c5c5af884d140906060728f4b02fe397c0c091a30636076c586418181ca0d34676417f838603960c180e50bfe18bc1a5807700c9039607286bb02fd03960c180e5138e05fa072c1830596060c1a58ecd0302113c07290050e0a47ba0c0c183138e060400185ff1ce611546448f5d1b96178c219860f1b75063683581968307000c48b8f4b124620944bd88b883031fec1bb8969000618bc7a585ff06960adc03b808282ff000c04141758bda1592041c32b03da272c77b8a2e804b05d40128083161905f61d1832b03da3a9451740258c5e137c6f98eff0b46167401284d30c4a404c1bd82cf1bb2076c7e84175810625a2056c0ad123104ae001809e81eb0d3c0a5409f82963bdc4934083810617b400784c0810718bc2df821709ba003c0018fbb02ea215407a8083025607ac04f914a82eb0f84681411f83a6047a0b4c4890e8a03da0b3c231227a4852033c4e500ce3e7a056ceeb125901162d980451829003600680ac82bb00347bd4149801a3d520a3c00d0c7904fe006830e802b003400a411f801a0d6a08ec00d1ca5045e18380d8822b12fc00384c0822742fc448411196b612cc079d08f1321036e41d8ed113c10336482904f164102de1d185f10e9e1b147758a6e814718b408c40a1816a02dc5f7408995e6280c438883b15d9021e0f590b501b603da03ac10d042901c60388f711e7a18cc5e482cb04de01d44ec81e104720a2a03ac0dd21d101c67b88f3d0c660d2c16586d31476089c132404f9dee281a006c04f001a17d41d1800c809f000c0a5874f0db2)))) (q (q (q (ReplayFast.packedGroup 6 0xcc015804d00062c0c271850507c23e5c62280970a2e0802019c90500ae042401585070a7200cc7c0839f1de217cc4bd90591dce0a643a7874d0eae0b6c16e869b0e2e1a240a88153029e00e403081a702ee058434886951d0a3a5c13f813f02760dc427f8592806700cc5514057800600cc4ca802b0a0e00544e085390be61d643728057225e2d6c48a862d023226ea02bc003131501364828015000600ac2838033020e01344ca89c1135a14e4027864d0be62d6c3a7875702da409c34d868902f6053c0d080ef22be0582026c015019a2d6200ac04d005612d40448003024a12cc01980a30bf6005458c80750d0e053c0a9812d00ba0ccc50b82d720c60f4c20482b100c500560198003005612cc25a8125009a02240518507016e015c02f8061066602b434386ed0e32053c09a812f026627c450688d51da23d8c82d859108de1c3438a859705b61a840bd81610d221a5c74280150d620f541df849f088a140c09f8361072502de0198003005612cc25a8125009a022405185fb0c62054c3439055015b02243628e1f0ca23d8c50640a391da0ac40518cbb1f56375a051cbb11ce90136001802b009a157c4dd404d800601344db88c7005625fc09a84b5135a041c82b8f2a809b12cc015402f8746483c7cb402b80662a8c0158003005e262c0268b5b15aa11ac22c89c10c5626ec3788359028625fa026c02f0006262c4dd835d0e2626f40548914805f00ac48280a316b62b5422c846b005e143c39986c50c5601340a188951e12288a026ca6d009a086a017cb5714e22594581802f08b2086c7ce86c88147028c0568a711262409c827833113c229740038a66815b0d7477c8caf015a02dc2a38965005e2c0a05bc3a316b102b60198b57026e066a051ca6f05b20d7408b88c305de07b444891d9112500ae5a78003029600cc53a8aa11202028c5ad888f00662a84001814b120229d40568a1f021200ac365895f0eb204dc57e8b530c5609f2051c35d014502b61ac80a39186223a019c963015a000c0198067134a028c5ac80ad00ce0cac0f6802516b6171c05b40338066028c5ac802516b6040c00189bb14da240c41c9010815b2d4401b803301462d6409b87570dc640b2051c0330c66050c5aa408982120434479402f820a043c0178b22806700cc5ac80890006028c46380f51359028e0668089814602241d180ad005e04142f78647144502b619581ed000626947528a028147028c01b855b015a248445b820b12a1028e0448003074624840938914811328841d180031376240c323804d82122242019c033096a01340518089163e288441d8890814700cc2598b38811300cc25a8111009a02244798a0d10fa0b5c78486c30d9a028c52e4089806612d4259804d0112019c06d8822809b000c4dd89a500ce2452019c0330bba030c01984b10bba000c05d804d217e26ea026c04d006e40b4095873300ea283205dc0330bba044a026d0bf120500ce02680330175030e85f8b4e817703cc5ad404d806e000c4db8a17166e23f409588868067000c0a58033009a02ec08488d5194e237a05dc4f3006e423c0b58892809b01344228e1f0d8636bc6458852809b13cc2e8804d11aa04d470f86c30e2e1292026c83f18a21ccc362821b13c100ce001814b1202287c44782d71e121b0c36680a314e900260628008802701340a940098186004c2df85bd0176159412d824704a614dc0198009182632145f38c7d18f23164002829b089206a4069811e817700cc00985a10b3a16f42e0922b018e15441fc8017098208bc1218bef0175031e01980090b7e16f43938cb318d21614654404d80ea1a1a019c04d0066004c127826f0012184414885bf0b7a25aa026c0330026002430786110c1217042e1804f049e031c0688e9f04de096c148804d0ab103462e0804f002601742df85c302062cbc45189cf146604340a9868b1dc5031e2b380331b660d5c009824f01ba00dc035826f0032096c12180c706d6156c0048bc118d2308461e838b17e9031e00980090b3a169418381030d7a0c9a026c82b12b2043448e4033802616fc2e0803318f200dc0268405243231d2026c00918b2004c2df85bd009a3202019c013001231642df85bd0066013612985651826091c29b8005143209bc5d940338b7a16fc640872700260384004854d21d1004e01b8033002600242df85bd009a2e040638b9101a209845be85650a6e28644208b7281a316fc2e0804d018e2e441e0906a818f030c0268b97080a2e7c90f80c3009a2e5c2028b9f0b7e16f42b285411746110c29b803301a6004c5c08b7d018a05745bb81a9173501360198013018600242df85bd0b82170c91380c7186e037c64a804d1952159429b8c7904a2031460d8bf1244628647418bbb0ca63c4c0a680d117a5037e06385bf0b820fa40618013186e00cc30783c1108241ac91c8bbb183614dc50c40c78066004c203840b018e30f461983af0b0a3102063c407018e210c1288c750b820d0a063c033052e101c00980c3001216fc2de85c104c2159406f8c19078221041d780c515762eb46118c1f17be2f1422181a9018d037e29b8297080e002491392230d563a0c3248e930ca63c4c06f8541018a326c5f684430292325a06fcfc90b82170c2df8cef07d2183c4208439001612ac0a68baa8067004c06180090b7e) (ReplayFast.packedGroup 6 0x52032c4e10029017626e8014809711f400a40498c020052022c5a70089011e05d8158807717fc164402fa2a215e2014c5fb00d100062f7804700520004025802f06ba00ec024805c801f003c398405d801e243a025c00f157100be0078a808053003c5b84007801e013c0338b688003003c01d8a81005e003c02a834b008e20145408001166600ec487800302961ad458a8b69015a2b3426f8743005211f48c186c901a61a7c066805d183a229c092841702aa0482000c00f0366003c023805515022dc4487806516c2012c5a58007147200dc000814b0256229a032c00f00aa13743008f9f16d1011e0078047150101560078972808f003c453800f0006052c16c803b008e2ae4487810910220bc400a86c90d3e05ec0aa8f4b001e011c55c862f0076243c001814b0bfe28e441f8b4b0bc61c0c75d8e9908a6030c20f4047801e00f40238b610c5a25cc1008b14808f003c5408003029600ec487804716661ad4078918308e20e3c77486c5002a05545a586ed191a1a8c1c94047801e25cc0238948809f003c58a4049801e230c453403d801e2da201dc00f036500be0078015121e000c0a58811114d00a60078b7116c2012c5a5402587ba033a007c025033600a409b874f0d8a003c0324029804a00a401b807b001e000c1aa802f011211ac5af402f804a04dc3ac86e5001e25b449d803d126500a609b874f0d8a013c007c00f06c60caa007c02f00f600a401d91a70a2e00bc01480550206003c128804900ed003e03d8025056200bc014807b007613a4191802f00520154001807b0a0a13a4926834100fe040c6c3803b0412469c2f4823121fa003c1ab80d7070a16146b78283087101fe03f8055041205d203fc02f00520154103800300f614142748093249a445401d8209234e07e403f80db0b2a08ec2f4905f21fa003c89e835701c1024e017805503f2081c03d80290076082411d8253014a469c00185050bda15943fd8a4d0246037c06a407f847600a403d85ed0cfa032c2b24077813201da02ac02f09d201ec014803b064600bc03f802900f6000c3fd80550126141488a4093805e00a4274807b0076024c21c4055805201fc3fd85ed0166024c08a802f09d20f8c21d8461003a00a411885e900f6028481a805508ee07dc8e740b3805e00a42f68115000601ec282807f004a08c42f481370e9a00ec0718d31027200540b7800f016603842c7818b0942039a071c02f005217b408a800300f601fc01282310bd200ec00780df02ce03840c585cb01c6039e4fc890c81c700bc01485ed022a01ec23d800f0076009403f85e90462037c0b380e1031604dc3a684a1239e0052070c1370e9a040c01780d71f7600542508b4081bf01ec01291230e5d035e012887e81672d0409b874d0006172c25080d6814300bc274918708f22154137903480ff00bc014807b007617b408c8517097d01ee012807f00f600a40818003155e052c4b4837914f1023636a8b64810f11dc00a407f80f600bc01481030006021c1f081ed03fa083c06d8105210a052a03dcb0d0166253a032c02f00060382012c029026e1d3c3628025005e000c49a80df12d1013e001807f06550096014804f005e001c0818025000601940f6820700f61f143d48f010ffd01ee197802f000e000c0d58dd701490196197834b0596000c03d81ab0b4e16cc14485310b51013e19787aa805f019404680a1041200bc3aa86b70e9e1b141d180a90bde013c0718f1905e2165c5328f8d14bd038e04680650166000c404403d98b615fc01e40e1926a037e094814a810f021c0f581791d9205a206dc4e922d209d205bc0b70029029e2688014811f3eec00a4081860e0be452c405b814e0d341658291011e375c053834d05960a247798291011e0fc431f80a50b3e016c14b8601071a0e8432f8081082210847468bd501b5029e301834d01be092c766824f076a06fc1718455014d037e05286010742463206dc43d0239034e69d8a4681a3027457840cd94722a041b48b70805f04dc01740c79afe35ec2628d40818b330c2628cda815f0fa402980af03e102ee25986310176269c4c840bb8bb2000c2ff8991196e02ea004c00910c5030e00482728177002416040b78012085a056c00902c9028e004847e813f002419240978012216a044c0090729020e004813c80c700246df406180122e0a02fc00922150176004914080af00240ef404d80121852021c0090b7500a60178003005207b4104809e805f00a40f5802f008603dc1e292510e89010e01481eb005e0274046402f8052010c00181eb0746052c017812713cd010e00180430296284c47b897b1101010e1d180030296083446b87510c8d00a60cd89690002020c0148025008601340008037067238a402b874f0d8a0cb202bcbcf002a38a43a7869b00ae13a423b84d302aa242c090889e80af009440b89f51c521d3c36289ef065100a602185ed098200a425f40438386013401283a3008628cc48682d70b9a38dc08488a2808700241d1834b009a242c0b2801500ae1b5c323874f02121b64021885280af0024026890b069605f40b2801509ca37c47e183a313ca055c8f38c0904b62ffa026c001139500e62ef85fc8067155c01b401596aa258c00a809d160100ae80f83fe802b225401b8033002a2d5c00a8033005608244b2402b802a)) (q (ReplayFast.packedGroup 6 0xbc0004145800e08a20a1c2fd000104fe0038484827b001c11a4131800e04c209cc40f000104de003893c81f303e40004133800e0bb2097c00705f104b600384648257001c4764129800e1462093c1430001048e0038736824332dc000401f800e007a08fc00707e504767e780008233389c0004117800e429a08ad0530001044e7eb8000822340a4000410f8d1a0002085c0071eb504263158000820f18c400041058bbe0002081c5dd000103f62ed800081ef176400040f5800e2aba079c00713ed03c60038a9e81df001c54b40ed800e0e0a073c0071551039600382d281c7001c42e40e18aba000206fc5fb000103762fe800081af001c4f940d1800e27ea066c5f9000102fe5a284f1167502860ff80008133001c1724073840221e202ac0d116550136026805480bb01cc47a405580e6234a026ca01013a247a016c0071709003e0038aac801b001c000802d001a072c47684b3008e1002006c001001e01342b1800f001a21d47be8824809b00046be800d1b0e1f5c05f8cd504de375c00c801d01da21d433881a50bba17f2007c02d0cce33540b9800d1eca342c6378199030a003a023c0010966158404c402d805a000425a8025010e1a3402e800d014100b600080250cd212d4006899105fe361200ac40107fa009480f400d802a19a4001802d001a0dbc5598b8d001f003c03340158002000c016800d06de2acc63d84b30022064c00a85f7009900560038001001a00b41b780030966009400881911eb6407c5c68ab319aa361c05f84a707fa35f400a805506323c7a016c4ab000e00040d7913d028a009c07e802d096a3d6c1fd402d8972144400a8669001d003600080dd001a18c4259806b003a12d406683fe801b0374006802d00d500360008007008e00340028247047e361c6b685831b1215340e8400d800e476c69791d5036235d47ad80dd22a2120c6a180ef033e003472c8d4e801b0c2c0069287076e1abc6f583fb093a04ea02ec02500b9016e593805b029501ce00381cb000201cc06b85fb000e127447685110a2a01a65d8866907f600741e58dd700d2029a06bc007000218c424e88ed080203362b08092818b001c476840080e7001c0008a9700e6031458d87df1416158c19980f90d1a2d1c58e811714b503160038979000101ce440800700022a5c0628003135641fc7848b1d0d8a01ca065c07b0de103160598007164e2a5c001807b0de2143c1ac87330d8a3c244c440b389660002044c333000100460e5800780020cec00880010c66001c04490c50ac601ec5af4011800200443198007011243142b18003102e04940598d1a802700dc00940b7a1d647cc68c80371a3502ce28a8303002300041a6801101ca1e3431985ff08be25a2038c5cf0ba22d1a02dc06d20c500460448011019601c405b80b3018a016c4aa40c58002022468e8aee816f032c0088001038602dc44f80c512b613c4190874710ed02de02d8826802302dc541800100e23474000818905b202243198b2b00263b5c00840cb838629d40e180cb038621cc0e1805b12cd032e000818901122c9c319801301ae0042059c001031218cc08680130d8e004600880ca80e3000421180b300e202de43d805b12e901c600080b300e2158c0008089031218cc5198b2b219a02da059c00100e203340e180890166036c84780df164e2ca42b4807b1b11037e0c480750e662d7c28584f10189036e2b18000816700040388563113d01c600080b3069a01c464984ed129d035e0c48003011201b44098b26819b06fc0e18dc880430a8c01040c5800218cc05b405b800218cc02d8062809713c402540c380f61d1a032c4f100ca3224053406d80da052a059c0010b4e3d12050c0cd1b090226000908f011212d40128def080101a633483fb009e009c034408980020cec061404f809e02cc04480c5017e028466240c59b2613146a34089811201fc06240b38166022403f8cdc8167338c05f8d96809f02cc44b8037009d030e00084eb069a18cc06183510bf9030e00086330bf646cc06b84eb0b62126c0df80c281af0004275834d1926035c2fd81bf1f5e029206bc00109d60d3431983511e89004e08680128137000404d8ffe81a700042ed855d16ba3ffa067d0eb23e635cc01b8d74819b0334446889c819b13e42788888810f1584000405d8cd2021c02e40cb869a019402640c7818e00dc1ba40558f8647641f4403d8b6e16b422a8550804b12c4012803c809f352c6ce84c51b350096258802518ae013a012c4b100aa082424b80cb07c205e40129166819712c402740a199be1314671400f8142360a003c00f000e0152061d1870149001e00780068063030c68f400f838612cc25a908f0676000c00781250186347c0658d19019a145401840cd806e021465d40cba11e12cc87540c3818643ac68c40c380fe47cc68d400f8386000c056880b0386000c056800f0216205a059cce5171e331a056c4b5000102866c284c51a85026e04d908f0395026e05487d701f2123c1f0908f0142146c2ed809b00850286823803a813713ac28d85db07c20f7c3eb85530b6602843068f830f6e19d407f809a81430f7c258864e80bb01740534099897a18c4049c4bd050217f201bc407006d0226205803680ff101401b407b88b200da03bc4c31b6901a6261816e802b134c00a406789aa) (ReplayFast.packedGroup 6 0x244b4400f800a042c0a88089007639a41e48f22801300140448009000200bc0884009800a033400480ad0166003602889d3029d0026002808902a2042c0168029000a009428d80fd0aea129c1fb85511e4608dc04186db00320a82003c089000b002401280050012009401180bd07f500160028001021217fc0038003024e0102004c005000212e40848ad30012047408a83f70ae50026002810f0096150408a40058012001c0028107024e25a2004c009000a001c083812101660312004c5ef000a041c00381210ade002409380ad0166000c0468c8700c621d4086802b1a4100260038005015a041c093800900ba00140838007024202b4093856f0e1e321c0318b0c8013001c00280ad020e049c5978005000e02b40838127024200242b48b28801302cc03880ad01de43744974005801200140038231010e4624249800d090220b401e8574801b001c0028231010e00248c480a5001a39c4007400d800e000c05c81410019003e0038105063a03542558096801300140088009000e000c00b800f004a04843018040801f021c13780070072187409e4009800e04e428d80e11fc6180c074852d0472034c004801b002e1c92006c0f9008100160029225002201f400f8007001e00140f68045002a045c08284a700ae00746688307093a32ec2558cbd01d6335c0d4813b0cf63a4c7828c8919a605cc0068fb31f8e0dd40c28cb8803b00941e080530f86075c8354015801e001c00281ed008a00940018e4900be0f3408583fc800b007c085801d1992003c00384ab003e127418380031b9600541fe83b7003a334465e8cd7197600fc02c81a901d604ec33d814703a607540028ef3199900761fe801d1bad007e03e800f0956000c0068037003e34b40108321029a042c00a8d18804332249308010803f042c6e5400f801e036c236400f800e000c0078117008231fc05d80be801f12e400380030092023c03c80408017013c0334007800e23e42558007801e036c01081390a3614b4305860301fa007c005849d021e001c3348bb107ea02f4613804300ce02ec25c809b1b150086010800f003e0824005849d01b60654200809904c90086912801f801e036c7f19077008d002e007800b01e2007c7f18064803f003c104800b026d006e012817e8017003c06d801b0a3614b47f180fd000e007c01288ff013612645ae800b1a66347c11c8034803f007c00d80070972003c06d81390a3614b41e98fe303fa07b4074860b0c06001c001817f1d46028c16a80270296016c06c8846803f006c00780db021e02a44ba401b801e006c5a3806503da082400f8925000603640a5401f801e036c08789708037003c06d810f000e006c00f8a1d00422cfa03bc0750dda00ce3998031872e16242874021801e036c0878007006601ec006907717ee26741199212803f003c06d810f000e0094081802101ba00c4305860d13a63a8c0408019003e019403b807f02a215c203fc26501320ff203bc26f2471019600780db004a0084023c53511c60d2411980b51f5d007e00780db0412058c1a4401b801e036c2b4803301f5003e003800f144e003c003804700ca007c00d80c3145901ae508810d1301003e0078065000e011c00f85d306be01ac00d8ca080d7001c5af400f800e039c003804700ca007c00d80c3001d006e00d801080cb007c003806182161002025c10915a60ff2023c047021203dc00f800702a2028409f4047800e009c5b1403196c6118c03d800c804f01ec018401f961a03f404380dd0c16001c013801f004a011c04a8438808f05240129079008e01ac030841d01322ec2023c0b51c7a199c03b401f804e03f404380dd000e000c02384570096007c03280b5011638f471d813d00ef04a4030406588ae021c001806524ae47247d788e300c208bc094406588ae03f404380dd0c0619c4137809100c2039415584a7013e097a030c08700060994133822b0161012e07e808701ba183430580951efa441c1e1818d1c06046a023c007006305240064027800e004200fc0070971006e02580648017118c190800c800f006c00380b30002021420088e9019e333a003c003015a001c09280b30002007c0188d0f001602dc65d400b84de002c1298259048e344468a838b0009007e26380c906be04b40a540078166006c8758007003602b40598003004e00ac00f8515003602cc003800101b6011c3348401086a23a40558874808f001c098810700c1007e28a800d000e139c0598027003e061433480c700cd009e28a81bb0036139c059810701ba16ac33483ff014e009c03b804e803f1454059800101b619a421a8144800f199c003401b815a011a003c0ad0166041c003825911ba024c00e83fe800f145474f826f0ce60034003800101da007c6b9807f10ea036c6bb400784de005c0008dd70036006400e80ff0f7247d400340ff800203b4056800301fe345c488810d129503fe00084fc800f03b4003830c805b38fc01640a78cd2029a060c1230182050a021c10101fe010a003c007025e282205dc4ef09f22d8a010c0db03fa0082040c0db03b1000605d8000800f001c040403980720002022c0070089054e00382b082a3001c8a8411b800e046a01dc007007503ee07d8000829f193c000407d800e01f2014c0290001014602880008293001c0e7402f800e))) (q (q (ReplayFast.packedGroup 4 0x24003800f1425005e0598013001200560038a2880270024007800700261bb403a8a128027003c0038013009a283a009c0750065002e00780090002004c059800b000e285403b8a2a8027003c00480010026001c50a40138002002400980071da227aa009c0090002001c50e400b8012000400380d08013003c00480ef05ae418c1e98137022603d2004d001001e0004004800b1c3e1b1437686c90dc62c740598031164d002e0078e1f0d861b3409a840d189a2992004ce1f0d921ae436286ed0dc61b0c6d782d71ec6418c00080090166002c0378b628017004c2874009801600044248afb168a08044ae4001800202840a88009000e042407b813e801f002400780f70016001c060400f800e0094007850700120182007c00f015a04ca007c0ad004a2cf42f780ad21ee29d45b1800f002a174423980bb0dea187c0f48766802b29d404781550d7d003e06b80e313323bbc04789d70d9d001606f8004801703340024009810e002400881530256144405980688013002c0078515002a00247be8b0c8017001400785150a22005404480170076006400581870231006600b800f002a1454137923e802f003c0598668802b00140078515015a0024066801524ae0fa40318095015e2a12007c015001e0024586400f800a03340078062802b) (ReplayFast.packedGroup 2 0xe4c37786d1001a003c08680ef00d633dc5a3400d801e02cc083800902960434006881700aa254a009c00f019601b2005c00f029600240868001023d00262f7800b0012001c079400b8012004c00a800b0012001c493400b802e002c0048019000e32bc4ef40198032002400381071da2281c10089e48033)) (q (ReplayFast.packedGroup 1 0x1c000810700e5001e00088270006000443c809d0021000e44f80018006001c0078009029604340008b35001e00240a5810d01de002c00980b30e26) (ReplayFast.packedGroup 0 0x1400088270006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27851 : (runProg 6 (evenMask 217) (s27851,get4 s27851 0) p27851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s27851 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4695 u53 53) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R Z5454 u38 38),Z897,Z897⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u100 100),Z6260,(R (R u99 (R Z1816 u67 67) 99) u100 100),(R (R u99 (R Z1816 u67 67) 99) u100 100)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4864 u53 53) u76 76) u117 117),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1108,(R (R (R Z5582 u53 53) u93 93) u117 117),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z6562 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3428⟩,⟨⟨(R u65 Z431 65),Z5029,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1338,Z1338⟩,⟨Z2423,Z6900,Z2423,Z2423⟩,Z3661⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5322,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1600 u93 93),Z5978,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u56 Z2884 56),(R Z7746 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4774 u22 22) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z5482 u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1921 u117 117),Z6394,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u7 Z304 7),(R (R Z4892 u50 50) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z5625,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2212 u44 44),(R Z6664 u111 111),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3458⟩,⟨⟨(R Z487 u76 76),(R Z5214 u22 22),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1390,(R (R Z5764 u53 53) u117 117),Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R Z7136 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5359 u53 53) u100 100) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1638 80),Z6024,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u121 Z2951 121),(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4800 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1003 84),(R Z5511 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1986 7),Z6446,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨(R u71 Z331 71),(R Z4938 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1191 56),(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6769 u28 28),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3547⟩,⟨⟨Z538,(R (R Z5248 u22 22) u100 100),Z538,Z538⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5803 u50 50) u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u99 Z2645 99),(R Z7354 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3830⟩,⟨⟨(R u80 Z799 80),Z5395,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6094,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4387 u93 93)⟩⟩,⟨⟨⟨Z159,(R Z4836 u76 76),Z159,Z159⟩,⟨(R u84 Z1019 84),(R (R (R Z5547 u53 53) u93 93) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2071,Z6512,Z2071,Z2071⟩,Z3375⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),(R (R Z5696 u50 50) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2384 126),Z6872,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3608⟩,⟨⟨Z625,(R (R Z5286 u22 22) u50 50),Z625,Z625⟩,⟨Z1562,(R (R Z5848 u53 53) u117 117),Z1562,Z1562⟩,⟨(R u84 Z2701 84),(R Z7595 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3880⟩,⟨⟨(R u65 Z849 65),(R Z5423 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z6188,Z1755,Z1755⟩,(R u121 Z3055 121),(R (R Z4575 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4720 u53 53) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z903 84),(R Z5463 u38 38),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z6288,Z1834,Z1834⟩,(R u126 Z3200 126)⟩,⟨⟨Z287,(R Z4869 u76 76),Z287,Z287⟩,⟨(R Z1124 u118 118),(R Z5593 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6572,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3437⟩,⟨⟨Z452,(R Z5036 u50 50),Z452,Z452⟩,⟨Z1355,(R Z5736 u38 38),Z1355,Z1355⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6976,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3670⟩,⟨⟨(R u80 Z682 80),(R Z5330 u93 93),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1604,Z5988,Z1604,Z1604⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7762 u28 28),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4107 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4782 u22 22) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5490 u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1957,Z6406,Z1957,Z1957⟩,(R Z3263 u111 111)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4900 u53 53) u76 76) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5632 u50 50),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R u99 Z2223 99) 108),Z6682,(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,Z3498⟩,⟨⟨Z491,(R Z5220 u22 22),Z491,Z491⟩,⟨Z1421,(R Z5774 u50 50),Z1421,Z1421⟩,⟨Z2596,(R Z7238 u28 28),Z2596,Z2596⟩,Z3754⟩,⟨⟨(R u7 Z723 7),(R Z5371 u38 38),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1642 80),Z6032,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u121 Z2955 121),(R Z4292 u50 50)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4809 u53 53) u76 76) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5517 u53 53) u93 93) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1997 7),Z6460,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326⟩,⟨⟨(R u7 Z335 7),(R Z4946 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1213 84),(R Z5670 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6796 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3569⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z5256 u22 22) u100 100),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u126 Z1539 126),Z5810,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u99 Z2655 99),Z7375,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3837⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5403 u50 50),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6128,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u57 Z3020 57),(R (R (R Z4408 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4841 u76 76) u100 100),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,(R (R Z5553 u50 50) u93 93),Z1023,Z1023⟩,⟨(R (R Z2081 u100 100) u120 120),Z6526,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3384⟩,⟨⟨Z387,(R (R Z4987 u53 53) u117 117),Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R (R Z5704 u53 53) u100 100) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨(R Z646 u93 93),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1566,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1566,Z1566⟩,⟨(R u56 Z2830 56),(R Z7650 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3885⟩,⟨⟨(R u65 Z856 65),(R Z5429 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),(R Z6196 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z3059 121),Z4619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4738 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z5468,Z907,Z907⟩,⟨(R Z1893 u38 38),Z6360,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u126 Z3206 126)⟩,⟨⟨Z291,(R (R Z4877 u50 50) u76 76),Z291,Z291⟩,⟨(R Z1128 u118 118),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2166 108),Z6596,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3445⟩,⟨⟨Z461,(R (R Z5197 u22 22) u38 38),Z461,Z461⟩,⟨(R Z1364 u28 28),(R (R Z5742 u38 38) u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z7085 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,Z3710⟩,⟨⟨(R u80 Z689 80),(R Z5339 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5998,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2940 57),Z7796,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4191 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4786 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z5497 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1968,Z6416,Z1968,Z1968⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z4923 u22 22) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5641 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2271 108),(R Z6708 u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3505⟩,⟨⟨Z499,(R (R Z5227 u22 22) u93 93),Z499,Z499⟩,⟨Z1427,(R (R Z5779 u53 53) u117 117),Z1427,Z1427⟩,⟨Z2610,(R (R Z7254 u28 28) u111 111),Z2610,Z2610⟩,Z3758⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5378 u53 53) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u80 Z1651 80),Z6060,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u121 Z2959 121),Z4331⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4818 u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1011 84),(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6484 u111 111),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3341⟩,⟨⟨(R u7 Z341 7),Z4953,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R Z5679 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2342 u111 111),(R Z6840 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3575⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5269 u22 22),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u126 Z1545 126),(R (R Z5819 u53 53) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2661,(R Z7529 u28 28),Z2661,Z2661⟩,Z3860⟩,⟨⟨Z811,(R (R Z5408 u53 53) u117 117),Z811,Z811⟩,⟨(R u65 Z1704 65),Z6148,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3030 57),(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4851 u38 38) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5564 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2089 57),(R Z6534 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5713 u38 38) u53 53) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2404,Z6890,Z2404,Z2404⟩,Z3618⟩,⟨⟨(R Z651 u93 93),(R Z5306 u22 22),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1579,(R (R Z5871 u53 53) u117 117),Z1579,Z1579⟩,⟨(R (R Z2873 u117 117) u120 120),Z7704,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u50 50),Z5435,(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R Z1764 u100 100),Z6214,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4747 u53 53) u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z915,Z5476,Z915,Z915⟩,⟨Z1899,Z6370,Z1899,Z1899⟩,Z3231⟩,⟨⟨Z295,(R Z4882 u76 76),Z295,Z295⟩,⟨(R u7 Z1137 7),Z5615,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2177 108),Z6622,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3451⟩,⟨⟨Z483,(R (R (R Z5204 u22 22) u53 53) u117 117),Z483,Z483⟩,⟨Z1375,Z5753,Z1375,Z1375⟩,⟨(R u80 Z2500 80),(R Z7129 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3718⟩,⟨⟨(R u80 Z693 80),Z5350,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1633,Z6012,Z1633,Z1633⟩,⟨(R u57 Z2947 57),(R Z7815 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4795 u53 53) u76 76) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),(R (R Z5504 u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1975 u118 118),Z6432,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3317⟩,⟨⟨(R u71 Z324 71),(R (R Z4931 u22 22) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R (R Z5648 u53 53) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6721 u28 28),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3522⟩,⟨⟨Z515,(R (R Z5234 u22 22) u93 93),Z515,Z515⟩,⟨(R u84 Z1435 84),(R (R Z5792 u53 53) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2620,Z7285,Z2620,Z2620⟩,Z3763⟩,⟨⟨(R u80 Z787 80),(R (R Z5386 u53 53) u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u1 Z1666 1),Z6080,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2963 121),Z4364⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4828 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5541 u38 38) u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u56 Z2047 56),(R Z6494 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3355⟩,⟨⟨(R u71 Z363 71),Z4965,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5689 u53 53) u100 100) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2347 u111 111),(R Z6846 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3591⟩,⟨⟨Z615,(R Z5276 u22 22),Z615,Z615⟩,⟨Z1554,(R (R Z5833 u53 53) u117 117),Z1554,Z1554⟩,⟨Z2674,(R Z7589 u28 28),Z2674,Z2674⟩,Z3864⟩,⟨⟨(R u65 Z840 65),(R (R Z5419 u93 93) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6164,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,(R u121 Z3045 121),(R Z4515 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),(R Z6550 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨(R u65 Z424 65),Z5019,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1322,Z1322⟩,⟨Z2413,Z6895,Z2413,Z2413⟩,Z3633⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5313 u93 93),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1588,Z5964,Z1588,Z1588⟩,⟨(R Z2877 u117 117),(R Z7740 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R Z4023 u76 76)⟩,⟨⟨(R u84 Z891 84),Z5441,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1808 99),Z6244,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u108 Z3116 108),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4715 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z899,(R Z5456 u38 38),Z899,Z899⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6272,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z269 u38 38),(R Z4866 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1114,(R (R (R Z5583 u53 53) u93 93) u117 117),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z6564 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨Z436,(R Z5030 u50 50),Z436,Z436⟩,⟨Z1339,(R Z5730 u38 38),Z1339,Z1339⟩,⟨Z2425,Z6920,Z2425,Z2425⟩,Z3663⟩,⟨⟨(R u80 Z679 80),(R (R Z5323 u53 53) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1601 u93 93),Z5980,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u56 Z2885 56),(R Z7754 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4079 u38 38)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4776 u22 22) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R (R Z5484 u53 53) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1923 u117 117),Z6398,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3259⟩,⟨⟨(R u7 Z305 7),(R (R Z4893 u50 50) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5628 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2213 u35 35) u44 44),Z6668,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3488⟩,⟨⟨(R Z488 u76 76),(R (R Z5216 u22 22) u50 50),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1391,Z5766,Z1391,Z1391⟩,⟨(R u121 Z2548 121),Z7150,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3741⟩,⟨⟨(R u7 Z719 7),(R Z5361 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,Z6026,Z1639,Z1639⟩,(R u121 Z2952 121),(R Z4271 u38 38)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4803 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),(R Z5513 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1987 7),Z6448,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322⟩,⟨⟨(R u71 Z332 71),Z4939,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5661 u38 38) u100 100),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2295,Z6771,Z2295,Z2295⟩,Z3563⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z5252 u22 22) u50 50) u100 100),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5805 u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u99 Z2647 99),(R Z7357 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3831⟩,⟨⟨(R u80 Z800 80),Z5396,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1692 65),Z6100,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4837 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1020 84),(R Z5549 u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6514,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3376⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4977 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1270 121),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2386 126),(R Z6875 u111 111),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3609⟩,⟨⟨Z626,(R (R (R Z5288 u22 22) u53 53) u117 117),Z626,Z626⟩,⟨Z1563,(R (R Z5849 u53 53) u117 117),Z1563,Z1563⟩,⟨(R u84 Z2707 84),(R Z7596 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3881⟩,⟨⟨(R u65 Z851 65),(R Z5424 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z6190,Z1756,Z1756⟩,(R u121 Z3056 121),Z4583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4734 u22 22) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z904 84),Z5464,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,Z6292,Z1837,Z1837⟩,(R u126 Z3202 126)⟩,⟨⟨Z288,(R (R (R Z4872 u53 53) u76 76) u117 117),Z288,Z288⟩,⟨(R Z1125 u118 118),(R (R (R Z5594 u53 53) u100 100) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6580,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3439⟩,⟨⟨Z453,(R (R (R Z5043 u50 50) u53 53) u117 117),Z453,Z453⟩,⟨Z1358,(R Z5737 u38 38),Z1358,Z1358⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z6996 u28 28),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3691⟩,⟨⟨Z683,(R Z5332 u93 93),Z683,Z683⟩,⟨(R Z1605 u93 93),(R Z5990 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u56 Z2897 56),(R (R Z7766 u28 28) u111 111),(R u56 Z2897 56),(R u56 Z2897 56)⟩,Z4115⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4783 u22 22) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z947 84),Z5493,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1959,Z6408,Z1959,Z1959⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z315 7),(R Z4903 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5637,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R u99 Z2224 99) 108),Z6686,(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,Z3500⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5223 u22 22) u93 93) u100 100),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1422 84),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2602,(R Z7248 u28 28),Z2602,Z2602⟩,Z3755⟩,⟨⟨(R u7 Z725 7),Z5373,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1644 80),Z6034,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u121 Z2956 121),(R (R Z4300 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4812 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1008 84),(R Z5519 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2007 71),Z6464,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3333⟩,⟨⟨(R u7 Z337 7),(R (R Z4948 u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R Z5672 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3570⟩,⟨⟨(R Z545 u67 67),(R (R Z5258 u22 22) u38 38),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u126 Z1541 126),(R (R Z5812 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u99 Z2656 99),Z7390,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3854⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6130 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u57 Z3021 57),(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,⟨(R Z1044 u22 22),(R Z5559 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6528,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3385⟩,⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1282 u93 93),(R Z5707 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2393 126),Z6887,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3614⟩,⟨⟨Z647,(R (R Z5301 u22 22) u50 50),Z647,Z647⟩,⟨Z1574,(R (R (R Z5859 u50 50) u53 53) u117 117),Z1574,Z1574⟩,⟨Z2868,(R Z7688 u28 28),Z2868,Z2868⟩,Z3886⟩,⟨⟨Z859,(R Z5430 u93 93),Z859,Z859⟩,⟨(R Z1760 u100 100),Z6200,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z3060 121),Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4739 u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R (R Z5469 u53 53) u117 117),Z908,Z908⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6362 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 Z3209 126)⟩,⟨⟨Z292,(R Z4878 u76 76),Z292,Z292⟩,⟨Z1129,(R Z5607 u38 38),Z1129,Z1129⟩,⟨Z2171,Z6600,Z2171,Z2171⟩,Z3446⟩,⟨⟨Z472,(R Z5198 u22 22),Z472,Z472⟩,⟨Z1368,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1368,Z1368⟩,⟨(R u80 Z2495 80),(R Z7097 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3713⟩,⟨⟨(R u80 Z690 80),Z5342,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6000,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),Z7803,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4199 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4788 u38 38) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z969 u67 67),(R Z5498 u50 50),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1971 u118 118),Z6418,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z320 71),(R Z4924 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R Z5642 u50 50),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2274 108),Z6710,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3517⟩,⟨⟨Z500,(R (R (R Z5229 u22 22) u50 50) u93 93),Z500,Z500⟩,⟨(R u84 Z1429 84),(R (R Z5784 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2611 u118 118),(R Z7255 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3759⟩,⟨⟨(R u71 Z742 71),Z5380,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1652 80),(R Z6062 u28 28),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u121 Z2960 121),Z4335⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1012 84),(R (R Z5530 u93 93) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2019 71),Z6486,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u7 Z344 7),Z4956,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u120 120),(R Z5680 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2344 u111 111),(R Z6842 u28 28),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3578⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5271 u22 22) u50 50),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u126 Z1546 126),Z5821,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2666,Z7538,Z2666,Z2666⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R (R Z5413 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z6150,Z1712,Z1712⟩,(R u57 Z3031 57),(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4852 u38 38) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1050,(R Z5565 u93 93),Z1050,Z1050⟩,⟨(R u57 Z2095 57),(R Z6536 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3412⟩,⟨⟨(R u65 Z418 65),Z5013,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5717 u38 38),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2407,(R Z6891 u28 28),Z2407,Z2407⟩,Z3619⟩,⟨⟨Z652,(R (R (R Z5308 u22 22) u53 53) u117 117),Z652,Z652⟩,⟨Z1584,Z5954,Z1584,Z1584⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7733 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z3999 u76 76)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5436,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1802 99),(R Z6224 u111 111),(R u99 Z1802 99),(R u99 Z1802 99)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4749 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5477 u53 53) u117 117),Z917,Z917⟩,⟨Z1902,Z6382,Z1902,Z1902⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z296,(R (R Z4883 u50 50) u76 76),Z296,Z296⟩,⟨(R u7 Z1139 7),Z5616,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2187,Z6626,Z2187,Z2187⟩,Z3452⟩,⟨⟨Z484,(R Z5206 u22 22),Z484,Z484⟩,⟨Z1384,(R Z5755 u50 50),Z1384,Z1384⟩,⟨(R u121 Z2535 121),(R Z7132 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3719⟩,⟨⟨Z696,Z5351,Z696,Z696⟩,⟨Z1634,(R Z6018 u111 111),Z1634,Z1634⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7835,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4247 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4797 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1000 84),(R (R Z5505 u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1976 u118 118),(R Z6440 u111 111),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3318⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R (R Z5649 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6738 u28 28),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3524⟩,⟨⟨Z519,(R (R Z5241 u22 22) u50 50),Z519,Z519⟩,⟨(R u84 Z1438 84),(R Z5796 u50 50),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2634 u35 35),(R Z7290 u111 111),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3764⟩,⟨⟨(R u80 Z788 80),(R Z5391 u50 50),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u1 Z1677 1),Z6082,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2964 121),(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4830 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5542 u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2048,(R Z6496 u28 28),Z2048,Z2048⟩,Z3357⟩,⟨⟨(R u71 Z364 71),(R Z4966 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),(R Z5692 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2377 126),Z6857,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3593⟩,⟨⟨Z620,(R (R (R Z5281 u22 22) u53 53) u117 117),Z620,Z620⟩,⟨Z1556,(R (R Z5834 u53 53) u117 117),Z1556,Z1556⟩,⟨(R u56 Z2683 56),(R Z7591 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3866⟩,⟨⟨(R u65 Z843 65),(R (R Z5420 u38 38) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z6168,Z1743,Z1743⟩,(R u121 Z3046 121),(R Z4524 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4858 u38 38) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5575 u50 50) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),(R Z6552 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨(R u65 Z427 65),Z5020,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,(R Z5724 u38 38),Z1331,Z1331⟩,⟨Z2415,Z6896,Z2415,Z2415⟩,Z3635⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5314,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1589,Z5968,Z1589,Z1589⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7742 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4055 u22 22)⟩,⟨⟨(R u84 Z892 84),Z5442,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u100 100),Z6248,(R (R u99 (R Z1813 u67 67) 99) u100 100),(R (R u99 (R Z1813 u67 67) 99) u100 100)⟩,(R u108 Z3117 108),(R (R (R Z4680 u50 50) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4716 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R Z5458 u38 38) u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1830,Z6276,Z1830,Z1830⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4867 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1116,(R Z5586 u93 93),Z1116,Z1116⟩,⟨(R u121 Z2128 121),(R Z6566 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3432⟩,⟨⟨Z440,(R (R Z5032 u53 53) u117 117),Z440,Z440⟩,⟨Z1340,(R Z5731 u38 38),Z1340,Z1340⟩,⟨Z2427,(R Z6961 u28 28),Z2427,Z2427⟩,Z3665⟩,⟨⟨(R u80 Z680 80),Z5326,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1602 u93 93),Z5984,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u56 Z2888 56),(R (R Z7760 u28 28) u111 111),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,Z5487,Z943,Z943⟩,⟨Z1951,Z6400,Z1951,Z1951⟩,(R Z3260 u111 111)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4894 u53 53) u76 76) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),Z5630,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6672,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3489⟩,⟨⟨(R Z489 u76 76),(R Z5217 u22 22),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1392,Z5767,Z1392,Z1392⟩,⟨(R Z2556 u117 117),Z7165,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3752⟩,⟨⟨(R u7 Z720 7),(R Z5365 u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1640 80),Z6028,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2953 121),Z4275⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4805 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1005 84),(R Z5514 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1992 7),Z6452,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3324⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4940 u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1209 84),(R Z5664 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2310,Z6774,Z2310,Z2310⟩,Z3564⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z5253 u22 22) u100 100),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5806 u50 50),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u99 Z2649 99),(R Z7360 u28 28),(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3833⟩,⟨⟨(R u80 Z804 80),(R Z5397 u50 50),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1694 65),Z6114,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3018,(R (R Z4400 u50 50) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4838 u38 38) u76 76) u100 100),Z163,Z163⟩,⟨(R u84 Z1021 84),(R Z5550 u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2078 u100 100),Z6516,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3378⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4981,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1271 121),(R Z5701 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2388 126),(R Z6881 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3610⟩,⟨⟨Z629,(R Z5290 u22 22),Z629,Z629⟩,⟨Z1564,(R (R (R Z5853 u50 50) u53 53) u117 117),Z1564,Z1564⟩,⟨(R (R Z2713 u100 100) u120 120),Z7604,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3882⟩,⟨⟨(R u65 Z853 65),(R (R Z5425 u50 50) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z6192,Z1757,Z1757⟩,(R u121 Z3057 121),Z4595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4736 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z905 84),Z5465,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1844 u44 44),Z6356,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u126 Z3203 126)⟩,⟨⟨Z289,(R Z4875 u76 76),Z289,Z289⟩,⟨(R Z1126 u118 118),(R Z5596 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6584,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3441⟩,⟨⟨Z456,(R Z5046 u50 50),Z456,Z456⟩,⟨Z1360,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1360,Z1360⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6999 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3707⟩,⟨⟨Z686,(R (R (R Z5336 u53 53) u93 93) u117 117),Z686,Z686⟩,⟨Z1606,(R Z5992 u28 28),Z1606,Z1606⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R Z7767 u28 28) u111 111),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩,Z4116⟩⟩,⟨⟨⟨Z35,(R Z4784 u76 76),Z35,Z35⟩,⟨(R u84 Z948 84),(R Z5494 u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1961,(R Z6410 u28 28),Z1961,Z1961⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z316 7),(R Z4921 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5638 u50 50),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 Z2230 99),Z6688,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3501⟩,⟨⟨Z493,(R (R (R Z5224 u22 22) u38 38) u93 93),Z493,Z493⟩,⟨Z1424,(R Z5777 u50 50),Z1424,Z1424⟩,⟨(R Z2607 u118 118),(R Z7249 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3756⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5374,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u80 Z1646 80),Z6046,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u121 Z2957 121),Z4307⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4813 u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1009 84),(R Z5520 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6472,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3337⟩,⟨⟨(R u7 Z338 7),Z4950,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1220 84),(R Z5673 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6819 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3572⟩,⟨⟨Z548,(R (R Z5260 u22 22) u38 38),Z548,Z548⟩,⟨(R u126 Z1542 126),(R (R Z5813 u53 53) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u99 Z2658 99),(R Z7491 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3858⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5406 u50 50),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6132 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u57 Z3022 57),(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R Z4849 u38 38) u76 76),Z194,Z194⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5560 u50 50) u93 93),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2083,Z6530,Z2083,Z2083⟩,Z3386⟩,⟨⟨(R u1 Z392 1),Z4990,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,(R Z5709 u38 38),Z1288,Z1288⟩,⟨(R u126 Z2394 126),Z6888,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3615⟩,⟨⟨(R Z649 u93 93),(R (R Z5302 u22 22) u50 50),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1577,(R (R Z5864 u53 53) u117 117),Z1577,Z1577⟩,⟨Z2869,(R Z7692 u28 28),Z2869,Z2869⟩,(R Z3975 u76 76)⟩,⟨⟨Z864,(R Z5432 u38 38),Z864,Z864⟩,⟨(R Z1761 u100 100),Z6202,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3071,(R (R Z4635 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4743 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,Z5472,Z909,Z909⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z6364 u28 28),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨Z293,(R (R (R Z4879 u53 53) u76 76) u117 117),Z293,Z293⟩,⟨(R u7 Z1132 7),Z5609,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 Z2173 108),Z6610,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3447⟩,⟨⟨Z473,(R Z5200 u22 22),Z473,Z473⟩,⟨Z1372,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1372,Z1372⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z7118 u28 28),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3715⟩,⟨⟨(R u80 Z691 80),Z5344,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6008,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u57 Z2945 57),Z7806,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4791 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R (R Z5499 u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1973 u118 118),Z6428,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z321 71),(R Z4927 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R (R Z5643 u53 53) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2280 108),Z6712,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3519⟩,⟨⟨Z503,(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),Z503,Z503⟩,⟨(R u84 Z1431 84),(R (R Z5785 u53 53) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2612 u118 118),(R Z7256 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3760⟩,⟨⟨(R u71 Z745 71),Z5381,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1654,(R Z6064 u28 28),Z1654,Z1654⟩,(R u121 Z2961 121),(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨Z87,(R (R Z4824 u76 76) u93 93),Z87,Z87⟩,⟨(R u84 Z1013 84),(R (R Z5534 u38 38) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6488,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3352⟩,⟨⟨(R u71 Z361 71),Z4958,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R (R (R Z5683 u53 53) u100 100) u117 117),Z1235,Z1235⟩,⟨(R Z2345 u111 111),(R Z6843 u28 28),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3579⟩,⟨⟨Z599,(R (R (R Z5273 u22 22) u53 53) u117 117),Z599,Z599⟩,⟨(R Z1547 u93 93),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u56 Z2671 56),(R Z7578 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3862⟩,⟨⟨(R u1 Z817 1),(R (R Z5414 u53 53) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1714,Z6152,Z1714,Z1714⟩,(R u57 Z3032 57),Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5568 u53 53) u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),(R Z6538 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R Z5015 u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1317,(R Z5718 u38 38),Z1317,Z1317⟩,⟨Z2409,Z6892,Z2409,Z2409⟩,Z3620⟩,⟨⟨Z657,(R (R (R Z5309 u22 22) u53 53) u117 117),Z657,Z657⟩,⟨Z1585,Z5956,Z1585,Z1585⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z7736 u28 28),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,(R Z4011 u76 76)⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z5437 u50 50),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u99 Z1803 99),Z6226,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4659 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4750 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z5480,Z935,Z935⟩,⟨Z1919,Z6384,Z1919,Z1919⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z298,(R Z4888 u76 76),Z298,Z298⟩,⟨(R u7 Z1141 7),(R Z5619 u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6628,Z2189,Z2189⟩,Z3454⟩,⟨⟨Z485,(R Z5207 u22 22),Z485,Z485⟩,⟨Z1388,Z5760,Z1388,Z1388⟩,⟨(R u121 Z2541 121),(R (R Z7134 u28 28) u111 111),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨Z703,(R Z5353 u100 100),Z703,Z703⟩,⟨(R u80 Z1635 80),(R Z6020 u111 111),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2949 121),(R Z7846 u111 111),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4798 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z5508,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z6442,Z1977,Z1977⟩,Z3319⟩,⟨⟨(R u71 Z326 71),(R Z4935 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5652,Z1177,Z1177⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6754 u28 28),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3545⟩,⟨⟨Z531,(R (R (R Z5243 u22 22) u53 53) u117 117),Z531,Z531⟩,⟨(R Z1443 u76 76),(R (R Z5798 u53 53) u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u99 Z2642 99),(R Z7322 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3789⟩,⟨⟨(R u80 Z794 80),Z5392,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1678 1),Z6084,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4379 u38 38) u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4831 u76 76),Z141,Z141⟩,⟨(R u84 Z1017 84),(R Z5543 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2052 u38 38),Z6500,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3372⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4969 u93 93),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1245 57),(R (R Z5693 u50 50) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2380 126),(R Z6860 u111 111),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595⟩,⟨⟨Z621,(R Z5284 u22 22),Z621,Z621⟩,⟨Z1557,Z5837,Z1557,Z1557⟩,⟨Z2694,(R Z7592 u28 28),Z2694,Z2694⟩,Z3868⟩,⟨⟨(R u65 Z845 65),(R Z5421 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6172,Z1744,Z1744⟩,(R u121 Z3047 121),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4860 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5576 u50 50) u93 93),Z1103,Z1103⟩,⟨(R u121 Z2121 121),(R (R Z6558 u28 28) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425⟩,⟨⟨(R u65 Z428 65),Z5021,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1336,(R Z5725 u38 38),Z1336,Z1336⟩,⟨Z2417,(R Z6898 u111 111),Z2417,Z2417⟩,Z3653⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5317,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1597,Z5974,Z1597,Z1597⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7743 u28 28),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,Z4059⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5450 u53 53) u100 100) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),Z6252,(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,Z3119,(R Z4687 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4719 u53 53) u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z902 84),(R (R (R Z5460 u38 38) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z6284 u111 111),Z1831,Z1831⟩,(R u126 Z3199 126)⟩,⟨⟨Z285,(R Z4868 u76 76),Z285,Z285⟩,⟨Z1119,(R Z5588 u100 100),Z1119,Z1119⟩,⟨Z2136,(R Z6568 u28 28),Z2136,Z2136⟩,Z3433⟩,⟨⟨Z446,Z5034,Z446,Z446⟩,⟨Z1341,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1341,Z1341⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,Z3666⟩,⟨⟨(R u80 Z681 80),(R Z5327 u93 93),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1603 u93 93),Z5986,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7761 u28 28),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R Z5488 u50 50),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1954,Z6404,Z1954,Z1954⟩,(R Z3261 u111 111)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z5631,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R u99 Z2217 99) 108),(R Z6680 u111 111),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,Z3491⟩,⟨⟨(R Z490 u76 76),(R (R (R Z5218 u22 22) u53 53) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1393,(R (R Z5770 u53 53) u117 117),Z1393,Z1393⟩,⟨Z2589,(R Z7217 u28 28),Z2589,Z2589⟩,Z3753⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z6030,Z1641,Z1641⟩,(R u121 Z2954 121),Z4279⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4806 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1006 84),(R (R Z5515 u50 50) u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1993 7),(R Z6456 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325⟩,⟨⟨Z334,Z4944,Z334,Z334⟩,⟨Z1210,(R (R (R Z5668 u53 53) u100 100) u117 117),Z1210,Z1210⟩,⟨(R (R Z2316 u46 46) u61 61),Z6777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5807 u53 53) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u99 Z2651 99),Z7372,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3835⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5399 u53 53) u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u65 Z1695 65),Z6126,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3019 57),(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4839 u76 76) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1022 84),(R Z5551 u93 93),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6524 u111 111),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3382⟩,⟨⟨(R u71 Z370 71),Z4983,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5703 u53 53) u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3611⟩,⟨⟨Z632,(R (R (R Z5294 u22 22) u53 53) u117 117),Z632,Z632⟩,⟨Z1565,(R Z5855 u50 50),Z1565,Z1565⟩,⟨Z2825,(R Z7647 u28 28),Z2825,Z2825⟩,Z3883⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,(R Z6194 u28 28),Z1758,Z1758⟩,(R u121 Z3058 121),(R (R Z4607 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4737 u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5467 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,(R u126 Z3205 126)⟩,⟨⟨Z290,(R Z4876 u76 76),Z290,Z290⟩,⟨(R Z1127 u118 118),(R (R Z5602 u38 38) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2164 108),(R Z6592 u111 111),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3443⟩,⟨⟨Z459,(R (R Z5052 u53 53) u117 117),Z459,Z459⟩,⟨Z1361,(R (R Z5741 u38 38) u50 50),Z1361,Z1361⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z7043 u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3708⟩,⟨⟨Z687,(R Z5338 u93 93),Z687,Z687⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5996,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u57 Z2939 57),(R Z7768 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4785 u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1963,(R Z6412 u28 28),Z1963,Z1963⟩,(R u126 Z3294 126)⟩,⟨⟨(R u7 Z317 7),(R Z4922 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 Z2269 108),(R Z6704 u111 111),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3503⟩,⟨⟨Z497,(R (R Z5225 u22 22) u93 93),Z497,Z497⟩,⟨(R u84 Z1425 84),(R Z5778 u50 50),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2608 u118 118),(R Z7252 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3757⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5376 u50 50),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u80 Z1649 80),Z6056,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2958 121),Z4311⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4816 u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R (R Z5527 u93 93) u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),Z6476,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3339⟩,⟨⟨(R u7 Z340 7),Z4951,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R (R Z5676 u53 53) u100 100) u117 117),Z1222,Z1222⟩,⟨Z2339,(R Z6839 u28 28),Z2339,Z2339⟩,Z3574⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u126 Z1544 126),(R Z5817 u50 50),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u99 Z2659 99),(R Z7526 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3859⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5407 u50 50),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1703 65),Z6136,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3029 57),(R Z4420 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4850 u38 38) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5562 u53 53) u93 93) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u57 Z2086 57),Z6532,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3388⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4998 u53 53) u100 100) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5711 u38 38) u50 50),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6889,Z2402,Z2402⟩,Z3616⟩,⟨⟨(R Z650 u93 93),(R Z5305 u22 22),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1578,Z5868,Z1578,Z1578⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z7695 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5433,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1762 u100 100),Z6212,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4636 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4745 u50 50) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z910,Z5473,Z910,Z910⟩,⟨(R Z1897 u53 53),Z6368,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3211⟩,⟨⟨Z294,(R Z4881 u76 76),Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z5613 u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2175 108),(R Z6618 u111 111),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3449⟩,⟨⟨Z476,(R (R Z5202 u22 22) u50 50),Z476,Z476⟩,⟨Z1373,(R (R (R Z5749 u38 38) u53 53) u117 117),Z1373,Z1373⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z7128 u28 28),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,Z3716⟩,⟨⟨(R u80 Z692 80),(R (R Z5348 u53 53) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6010,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2946 57),(R Z7809 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4793 u50 50) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z5501,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1974 u118 118),Z6430,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z322 71),(R Z4929 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5645,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6713,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3521⟩,⟨⟨Z514,(R (R Z5233 u22 22) u93 93),Z514,Z514⟩,⟨Z1433,Z5789,Z1433,Z1433⟩,⟨Z2613,Z7270,Z2613,Z2613⟩,Z3762⟩,⟨⟨(R u71 Z748 71),Z5382,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6068,Z1659,Z1659⟩,(R u121 Z2962 121),(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4825 u76 76) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1014 84),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2030,Z6492,Z2030,Z2030⟩,Z3353⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4962 u53 53) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1239 57),(R Z5686 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2346,(R (R Z6845 u28 28) u111 111),Z2346,Z2346⟩,Z3589⟩,⟨⟨Z609,(R Z5275 u22 22),Z609,Z609⟩,⟨Z1553,(R Z5826 u50 50),Z1553,Z1553⟩,⟨(R u56 Z2672 56),(R Z7588 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3863⟩,⟨⟨(R u1 Z823 1),(R Z5418 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6162,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u57 Z3034 57),(R Z4496 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4854 u38 38) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5571 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),(R Z6548 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3417⟩,⟨⟨(R u65 Z422 65),(R (R Z5017 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1320,(R (R Z5719 u38 38) u50 50),Z1320,Z1320⟩,⟨Z2412,Z6893,Z2412,Z2412⟩,Z3621⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z5312 u22 22),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1586,Z5962,Z1586,Z1586⟩,⟨(R Z2876 u120 120),(R Z7739 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4015 u76 76)⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R Z5439 u53 53) u117 117),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨(R u99 Z1805 99),Z6232,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u108 Z3114 108),Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4768 u22 22) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z5481,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u117 117),(R Z6390 u111 111),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R (R Z5621 u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6656,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3456⟩,⟨⟨Z486,(R Z5212 u22 22),Z486,Z486⟩,⟨Z1389,(R Z5762 u50 50),Z1389,Z1389⟩,⟨(R u121 Z2542 121),(R Z7135 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨Z705,(R Z5358 u100 100),Z705,Z705⟩,⟨Z1637,Z6022,Z1637,Z1637⟩,⟨(R u121 Z2950 121),Z7848,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4263⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4799 u76 76) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R (R Z5510 u38 38) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z6444,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3320⟩,⟨⟨(R u71 Z330 71),Z4937,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R (R Z5658 u38 38) u100 100),Z1182,Z1182⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6762,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3546⟩,⟨⟨Z535,(R Z5245 u22 22),Z535,Z535⟩,⟨Z1461,Z5801,Z1461,Z1461⟩,⟨Z2643,Z7337,Z2643,Z2643⟩,Z3823⟩,⟨⟨(R u80 Z798 80),(R (R Z5393 u53 53) u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1680 u35 35),(R Z6092 u111 111),(R Z1680 u35 35),(R Z1680 u35 35)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4383 u93 93)⟩⟩,⟨⟨⟨Z156,(R (R (R Z4834 u53 53) u76 76) u117 117),Z156,Z156⟩,⟨(R u84 Z1018 84),(R Z5546 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2058,Z6502,Z2058,Z2058⟩,Z3373⟩,⟨⟨(R u71 Z366 71),(R Z4971 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2382 126),Z6869,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596⟩,⟨⟨Z623,(R Z5285 u22 22),Z623,Z623⟩,⟨Z1560,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1560,Z1560⟩,⟨(R u84 Z2696 84),(R (R Z7594 u28 28) u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3875⟩,⟨⟨(R u65 Z847 65),(R Z5422 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z6178,Z1746,Z1746⟩,(R u121 Z3048 121),Z4556⟩⟩,⟨⟨⟨Z247,(R (R Z4862 u50 50) u76 76),Z247,Z247⟩,⟨Z1105,(R (R (R Z5577 u53 53) u93 93) u117 117),Z1105,Z1105⟩,⟨(R u121 Z2123 121),(R (R Z6560 u28 28) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R (R Z5025 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1337,(R (R Z5726 u38 38) u50 50),Z1337,Z1337⟩,⟨Z2418,Z6899,Z2418,Z2418⟩,Z3656⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5319,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1598,Z5976,Z1598,Z1598⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z7745 u28 28) u111 111),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4067 u93 93)⟩,⟨⟨Z895,(R Z5452 u100 100),Z895,Z895⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u100 100),(R Z6256 u28 28),(R (R u99 (R Z1815 u67 67) 99) u100 100),(R (R u99 (R Z1815 u67 67) 99) u100 100)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4692 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27851 ok27851)
