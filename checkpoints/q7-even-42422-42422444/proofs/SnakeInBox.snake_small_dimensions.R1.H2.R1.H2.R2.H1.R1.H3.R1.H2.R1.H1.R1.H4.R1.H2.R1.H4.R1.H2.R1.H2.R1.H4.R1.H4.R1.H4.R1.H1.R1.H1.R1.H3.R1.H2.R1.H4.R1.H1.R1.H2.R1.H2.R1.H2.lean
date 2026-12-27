import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s23651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918820090991296540) (lf 155653) (lf 155653)) (node (lf 1581233) (lf 8053932090) (lf 1581233) (lf 1581233)) (node (lf 9224371956933029675210) (lf 5682263782215928414216) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375481)) (node (node (lf 112711552868493) (lf 819749696892747820) (lf 112711552868493) (lf 112711552868493)) (node (lf 12684992669) (lf 8053882952) (lf 12684992669) (lf 12684992669)) (node (lf 827437) (lf 828743704692031500) (lf 827437) (lf 827437)) (lf 1008900883859898412)) (node (node (lf 117659959222406) (lf 8265006135112823734324) (lf 117659959222406) (lf 117659959222406)) (node (lf 963883583311200390) (lf 1130480481410842632) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2105589) (lf 891813891356016662) (lf 2105589) (lf 2105589)) (lf 139647305891960)) (node (node (lf 1368229) (lf 918834386655871030) (lf 1368229) (lf 1368229)) (node (lf 14027432081) (lf 1130517866820010022) (lf 14027432081) (lf 14027432081)) (node (lf 3244337) (lf 1071971072872398928) (lf 3244337) (lf 3244337)) (lf 139646433034264))) (node (node (node (lf 1335443) (lf 963856087936204828) (lf 1335443) (lf 1335443)) (node (lf 169328347856932) (lf 9371864829330008408128) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 6125012661583527231496) (lf 1826911) (lf 1826911)) (lf 85771235328024)) (node (node (lf 14026940557) (lf 1144008871808401452) (lf 14026940557) (lf 14026940557)) (node (lf 4362592305) (lf 112158239916108) (lf 4362592305) (lf 4362592305)) (node (lf 140753461969072) (lf 891813890684928012) (lf 140753461969072) (lf 140753461969072)) (lf 98965375615028)) (node (node (lf 1946329101) (lf 8265060178308352278580) (lf 1946329101) (lf 1946329101)) (node (lf 113813212455107) (lf 1130511267736879112) (lf 113813212455107) (lf 113813212455107)) (node (lf 9445881521099734106334) (lf 7453376403172240179226) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 864785690750451736)) (node (node (lf 828759099600830600) (lf 100062672502838) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916691) (lf 1103490772168654896) (lf 14295916691) (lf 14295916691)) (lf 3440961) (lf 119853479051288))) (node (node (node (lf 13221568645) (lf 954848890963263516) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503578646) (lf 9371954901322555981888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479638) (lf 6494019600652427411464) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 9060532248)) (node (node (lf 12013723795) (lf 1008900881645305900) (lf 12013723795) (lf 12013723795)) (node (lf 5033746499) (lf 981902373356781654) (lf 5033746499) (lf 5033746499)) (node (lf 2056419) (lf 7305658332095684329492) (lf 2056419) (lf 2056419)) (lf 918839886160166976)) (node (node (lf 6510092313) (lf 98963160858676) (lf 6510092313) (lf 6510092313)) (node (lf 114912724082885) (lf 1103489670912180246) (lf 114912724082885) (lf 114912724082885)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)) (lf 98962757812248)) (node (node (lf 26941055082509) (lf 117653516124218) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832803989) (lf 138003608961118) (lf 14832803989) (lf 14832803989)) (lf 3211601) (lf 6641602571436743295004))) (node (node (node (lf 9731907717) (lf 85769021325340) (lf 9731907717) (lf 9731907717)) (node (lf 9076653868811560468630) (lf 1144030862041055304) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15235301538) (lf 7305766411889671651336) (lf 15235301538) (lf 15235301538)) (lf 85770967531548)) (node (node (lf 810733704834072708) (lf 819754095341912116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 55531042086981) (lf 1144034160576069722) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523800631) (lf 8191237155624174780436) (lf 8523800631) (lf 8523800631)) (lf 117657073287254)) (node (node (lf 1351717) (lf 1144014369366425654) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 1130534358689366042) (lf 14966972619) (lf 14966972619)) (node (lf 3211543) (lf 7674728336952530599984) (lf 3211543) (lf 3211543)) (lf 6711361560)) (node (node (lf 352295) (lf 981902372551442490) (lf 352295) (lf 352295)) (node (lf 14430036119) (lf 1130517868967493702) (lf 14430036119) (lf 14430036119)) (lf 3162463) (lf 7822230220953321111580)))) (node (node (node (node (lf 1106053) (lf 85768618328092) (lf 1106053) (lf 1106053)) (node (lf 3691421747) (lf 981890277923422272) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956382669815962) (lf 7231790284410349322248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473785)) (node (node (lf 112711552966797) (lf 918828887084318764) (lf 112711552966797) (lf 112711552966797)) (node (lf 69823350956091) (lf 139646433312840) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449960551) (lf 828744804203675660) (lf 7449960551) (lf 7449960551)) (lf 94567060668460)) (node (node (lf 1677893641) (lf 864790092555223092) (lf 1677893641) (lf 1677893641)) (node (lf 963883583311200390) (lf 1130488177992351752) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007229) (lf 8191237156723686408214) (lf 2007229) (lf 2007229)) (lf 85765799510040)) (node (node (lf 12416508041) (lf 9371900852629469298742) (lf 12416508041) (lf 12416508041)) (node (lf 5839167571) (lf 1130500274902138922) (lf 5839167571) (lf 5839167571)) (node (lf 3506485) (lf 7674737355146901635140) (lf 3506485) (lf 3506485)) (lf 112156897542168))) (node (node (node (lf 872488965) (lf 85769021095964) (lf 872488965) (lf 872488965)) (node (lf 101716973740181) (lf 954868682172563520) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825364451415) (lf 6272631650169745866760) (lf 69825364451415) (lf 69825364451415)) (lf 98965375057944)) (node (node (lf 936845489248239752) (lf 918828888695078956) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115691389105) (lf 963886876543598676) (lf 106115691389105) (lf 106115691389105)) (node (lf 811091) (lf 7305586274501646270484) (lf 811091) (lf 811091)) (lf 100064618692662)) (node (node (lf 103914386186381) (lf 954862083760619572) (lf 103914386186381) (lf 103914386186381)) (node (lf 927853687049044106) (lf 1103496267042521096) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105599) (lf 828755800930730020) (lf 2105599) (lf 2105599)) (lf 981879282806915096)) (node (node (lf 58827831877675) (lf 1144014369366933558) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 1103496269726875696) (lf 14698569923) (lf 14698569923)) (lf 3162439) (lf 123152148201496))) (node (node (node (lf 11074183301) (lf 963856089278496796) (lf 11074183301) (lf 11074183301)) (node (lf 105015777091735) (lf 1144019866924908608) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 7231916385199915925512) (lf 1843297) (lf 1843297)) (lf 139647037456408)) (node (node (lf 46732801122323) (lf 1144008871808630828) (lf 46732801122323) (lf 46732801122323)) (node (lf 15235326147) (lf 1008923970986836054) (lf 15235326147) (lf 15235326147)) (node (lf 1859763) (lf 828755799856988180) (lf 1859763) (lf 1859763)) (lf 117656804573256)) (node (node (lf 158336117375000) (lf 98964100431924) (lf 158336117375000) (lf 158336117375000)) (node (lf 114912724033677) (lf 1130517865746268182) (lf 114912724033677) (lf 114912724033677)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913)) (lf 1144013269854748696)) (node (node (lf 103915460059277) (lf 139646433034298) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470487) (lf 1130512370872401982) (lf 52232641470487) (lf 52232641470487)) (lf 3277139) (lf 7527046286976412385308))) (node (node (node (lf 1400971) (lf 85769960898588) (lf 1400971) (lf 1400971)) (node (lf 12953526453) (lf 117654858416200) (lf 12953526453) (lf 12953526453)) (node (lf 61029808136231) (lf 8191237149027105013768) (lf 61029808136231) (lf 61029808136231)) (lf 810742500255236140)) (node (node (lf 7822230220957683957892) (lf 918833285130829876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 116561924366530) (lf 123152416669792) (lf 116561924366530) (lf 116561924366530)) (node (lf 17114783959) (lf 8781587009179482718228) (lf 17114783959) (lf 17114783959)) (lf 123154362826848)) (node (node (lf 11611185315) (lf 864791190724673590) (lf 11611185315) (lf 11611185315)) (node (lf 16040845519) (lf 138001058660388) (lf 16040845519) (lf 16040845519)) (node (lf 3162395) (lf 882809992917844030) (lf 3162395) (lf 3162395)) (lf 954868679756480536)) (node (node (lf 909351) (lf 1144031961552699450) (lf 909351) (lf 909351)) (node (lf 15034138836) (lf 1130517869235929162) (lf 15034138836) (lf 15034138836)) (lf 3440993) (lf 810733701679185948)))) (node (node (node (node (lf 1597573) (lf 7527136358968959959068) (lf 1597573) (lf 1597573)) (node (lf 3959840787) (lf 105561169920064) (lf 3959840787) (lf 3959840787)) (node (lf 14832853149) (lf 6124994647185017716744) (lf 14832853149) (lf 14832853149)) (lf 3219847)) (node (node (lf 1187979) (lf 94565114003500) (lf 1187979) (lf 1187979)) (node (lf 8523341879) (lf 9371900864724097204300) (lf 8523341879) (lf 8523341879)) (node (lf 17047609550) (lf 7305604284502109274124) (lf 17047609550) (lf 17047609550)) (lf 954862086109429812)) (node (node (lf 1270064574820999186) (lf 963869282075738164) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 44535120437257) (lf 1130496974085505032) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438225983) (lf 7305649328194964455450) (lf 69826438225983) (lf 69826438225983)) (lf 1008892084880637976)) (node (node (lf 11879620745) (lf 981884781036519478) (lf 11879620745) (lf 11879620745)) (node (lf 5839151171) (lf 1130514568553513002) (lf 5839151171) (lf 5839151171)) (lf 3424567) (lf 981901273039798296))) (node (node (node (lf 1409392645) (lf 918820092602056732) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 963875880487796800) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862875) (lf 6272640657369000624136) (lf 140202833862875) (lf 140202833862875)) (lf 9060286488)) (node (node (lf 1812127763) (lf 954857685714108460) (lf 1812127763) (lf 1812127763)) (node (lf 9445602264933595545776) (lf 1008922871877861460) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2023669) (lf 6272586620770541846548) (lf 2023669) (lf 2023669)) (lf 116557561364538)) (node (node (lf 990878240020267148) (lf 9371900851529957670964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1679437) (lf 1130494775330652172) (lf 1679437) (lf 1679437)) (node (lf 2105537) (lf 7674737337554715590692) (lf 2105537) (lf 2105537)) (lf 819754091852234776)) (node (node (lf 11476942986) (lf 981890277923356730) (lf 11476942986) (lf 11476942986)) (node (lf 186922681647124) (lf 1130534360165761072) (lf 186922681647124) (lf 186922681647124)) (lf 3342663) (lf 6845923352))) (node (node (node (lf 1237127) (lf 981870488727535644) (lf 1237127) (lf 1237127)) (node (lf 105015642742935) (lf 1144019866925072448) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321425) (lf 8781442887394336833544) (lf 15101321425) (lf 15101321425)) (lf 810733704162213916)) (node (node (lf 46732801187861) (lf 819754092120686644) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161633475) (lf 1144031961552814166) (lf 14161633475) (lf 14161633475)) (node (lf 2007221) (lf 855785094202769428) (lf 2007221) (lf 2007221)) (lf 9060679752)) (node (node (lf 11476967587) (lf 918834384642457654) (lf 11476967587) (lf 11476967587)) (node (lf 990906280989769868) (lf 1130500273828397082) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3195149) (lf 8781532975879558823974) (lf 3195149) (lf 3195149)) (lf 1008906378532012056)) (node (node (lf 792728653582860428) (lf 112156897542202) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12618104422856248672278) (lf 1130525565012131902) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3490133) (lf 774704904928591900))) (node (node (node (lf 1206988891270258692) (lf 7084360466799689891884) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1414164371814629402) (lf 119853479051336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181459531) (lf 8191246156226359771144) (lf 7181459531) (lf 7181459531)) (lf 94567060275244)) (node (node (lf 47832447000599) (lf 98962892079156) (lf 47832447000599) (lf 47832447000599)) (node (lf 116561924366468) (lf 8053899364) (lf 116561924366468) (lf 116561924366468)) (node (lf 25233924214) (lf 7231871356900223533078) (lf 25233924214) (lf 25233924214)) (lf 9329000548)) (node (node (lf 12148056197) (lf 954863182198407222) (lf 12148056197) (lf 12148056197)) (node (lf 184723389907016) (lf 134702523793446) (lf 184723389907016) (lf 184723389907016)) (node (lf 3440925) (lf 891820490707484740) (lf 3440925) (lf 3440925)) (lf 105560230330392)) (node (node (lf 167130062790700) (lf 119853881704506) (lf 167130062790700) (lf 167130062790700)) (node (lf 1794139) (lf 1130534363252768862) (lf 1794139) (lf 1794139)) (lf 3457383) (lf 7084369465202851627036)))) (node (node (node (node (lf 1597575) (lf 864776897476165660) (lf 1597575) (lf 1597575)) (node (lf 12282388643) (lf 918839883811356736) (lf 12282388643) (lf 12282388643)) (node (lf 14832804045) (lf 7305586267904576503816) (lf 14832804045) (lf 14832804045)) (lf 3408255)) (node (node (lf 1695879) (lf 864785693569187884) (lf 1695879) (lf 1695879)) (node (lf 17047224511) (lf 1008918473428697164) (lf 17047224511) (lf 17047224511)) (node (lf 16040730801) (lf 7231916387398939181068) (lf 16040730801) (lf 16040730801)) (lf 98965107032116)) (node (node (lf 119857170497674) (lf 1144013269854912564) (lf 119857170497674) (lf 119857170497674)) (node (lf 1663051) (lf 138001058430984) (lf 1663051) (lf 1663051)) (node (lf 141304358756543) (lf 7305703371390492999706) (lf 141304358756543) (lf 141304358756543)) (lf 85769960259608)) (node (node (lf 1351817) (lf 100062404050998) (lf 1351817) (lf 1351817)) (node (lf 102157552558725185994768402) (lf 1130534359763107882) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3440955) (lf 116556286296088))) (node (node (node (lf 4630683653) (lf 8043735265026314502172) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 9371927879724791709760) (lf 1499191) (lf 1499191)) (node (lf 140202699612375) (lf 7305658325498614562824) (lf 140202699612375) (lf 140202699612375)) (lf 117656804573208)) (node (node (lf 10403094675) (lf 963864885371519020) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620096901296) (lf 1144030862041186388) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2056439) (lf 6272631656766815633428) (lf 2056439) (lf 2056439)) (lf 9329000506)) (node (node (lf 990895282651824268) (lf 981883681927544884) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5167996941) (lf 1130485979774369812) (lf 5167996941) (lf 5167996941)) (node (lf 3260675) (lf 7231916401692590342182) (lf 3260675) (lf 3260675)) (lf 918833285130780696)) (node (node (lf 3288703019) (lf 105561169854522) (lf 3288703019) (lf 3288703019)) (node (lf 14295916741) (lf 138001998348358) (lf 14295916741) (lf 14295916741)) (lf 3195211) (lf 7114375192))) (node (node (node (lf 145137145552900) (lf 1008892085552283676) (lf 145137145552900) (lf 145137145552900)) (node (lf 9076653869361651925158) (lf 112157300195400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564942032) (lf 936849886690279432) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 954848891969896476)) (node (node (lf 117110136283283) (lf 7822239241346715402292) (lf 117110136283283) (lf 117110136283283)) (node (lf 46734143692867) (lf 1008926170144309338) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121147479) (lf 1071957876316946452) (lf 8121147479) (lf 8121147479)) (lf 1008922873824018516)) (node (node (lf 12013854883) (lf 100062269489206) (lf 12013854883) (lf 12013854883)) (node (lf 14027448519) (lf 1130512368456482842) (lf 14027448519) (lf 14027448519)) (node (lf 3195157) (lf 7231916403891613597738) (lf 3195157) (lf 3195157)) (lf 105557411708952)) (node (node (lf 401451) (lf 981901273039798330) (lf 401451) (lf 401451)) (node (lf 14967038151) (lf 1103503967650562116) (lf 14967038151) (lf 14967038151)) (lf 3490135) (lf 810733698726395932))) (node (node (node (lf 95117487743109) (lf 810742498040643628) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953559213) (lf 123152416637000) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 5682263784414951669772) (lf 876645) (lf 876645)) (lf 963864887317676076)) (node (node (lf 118209782145171) (lf 864790089333997620) (lf 118209782145171) (lf 118209782145171)) (node (lf 56630687899719) (lf 139646433427556) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056411) (lf 7305703369191469744150) (lf 2056411) (lf 2056411)) (lf 9060679786)) (node (node (lf 6912663591) (lf 100062672257078) (lf 6912663591) (lf 6912663591)) (node (lf 14027448525) (lf 1103490771497566246) (lf 14027448525) (lf 14027448525)) (node (lf 3211553) (lf 1071964475802632260) (lf 3211553) (lf 3211553)) (lf 119852807815192)) (node (node (lf 106114751766673) (lf 7114358842) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 6124949611188743929864) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391859) (lf 819740901202378780))))) (node (node (node (node (node (lf 548869) (lf 954848888547131420) (lf 548869) (lf 548869)) (node (lf 1450129) (lf 139646433312826) (lf 1450129) (lf 1450129)) (node (lf 9224371956933029675162) (lf 6124985639985762959368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408249)) (node (node (lf 95118293049477) (lf 819749697295401004) (lf 95118293049477) (lf 95118293049477)) (node (lf 864795044384964764) (lf 139646433263688) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 630829) (lf 8191020978444014092300) (lf 630829) (lf 630829)) (lf 94567060504620)) (node (node (lf 1677910037) (lf 864790091213045812) (lf 1677910037) (lf 1677910037)) (node (lf 113263053914246) (lf 1103463281693196296) (lf 113263053914246) (lf 113263053914246)) (node (lf 2105565) (lf 936849887629803542) (lf 2105565) (lf 2105565)) (lf 774704900767711256)) (node (node (lf 12416589991) (lf 9371864823832450269238) (lf 12416589991) (lf 12416589991)) (node (lf 15101206673) (lf 1130525563401519142) (lf 15101206673) (lf 15101206673)) (node (lf 3375413) (lf 7305793463174249873470) (lf 3375413) (lf 3375413)) (lf 963882476215304216))) (node (node (node (lf 1597587) (lf 981870486714122268) (lf 1597587) (lf 1597587)) (node (lf 169328347856916) (lf 8043735284817523802176) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690034775) (lf 7305604282303086018568) (lf 53332690034775) (lf 53332690034775)) (lf 94567060045848)) (node (node (lf 11879456905) (lf 7822338316140471222316) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028272) (lf 1144026463994675276) (lf 175926223028272) (lf 175926223028272)) (node (lf 974947) (lf 909828289194442764) (lf 974947) (lf 974947)) (lf 100064886734902)) (node (node (lf 1279038238836817932) (lf 918833286741590068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 120410416455883) (lf 1103490769484300296) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445881521099734106302) (lf 828753601907441700) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 94562832187416)) (node (node (lf 1400875) (lf 1144014369366786102) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 1130512369932877872) (lf 14698602707) (lf 14698602707)) (lf 3522881) (lf 119853881704472))) (node (node (node (lf 10000375941) (lf 9371900838335818137628) (lf 10000375941) (lf 10000375941)) (node (lf 11437512780695877238806) (lf 105559962189888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1144037465621479630) (lf 7231889363602151653384) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 9060565016)) (node (node (lf 14161207443) (lf 94564845912108) (lf 14161207443) (lf 14161207443)) (node (lf 13356277955) (lf 981902373625217110) (lf 13356277955) (lf 13356277955)) (node (lf 2056403) (lf 7674593213570546450452) (lf 2056403) (lf 2056403)) (lf 1008911878707740736)) (node (node (lf 158333969596440) (lf 98964100382772) (lf 158333969596440) (lf 158333969596440)) (node (lf 114912724082829) (lf 1103490770423824406) (lf 114912724082829) (lf 114912724082829)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707)) (lf 98962892029976)) (node (node (lf 3288703013) (lf 119852807815226) (lf 3288703013) (lf 3288703013)) (node (lf 14295802005) (lf 134706147819630) (lf 14295802005) (lf 14295802005)) (lf 3244369) (lf 774704901707366428))) (node (node (node (lf 79174032212100) (lf 85769960849436) (lf 79174032212100) (lf 79174032212100)) (node (lf 106115288719541) (lf 981902372551442504) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778806309) (lf 7674701293364533772296) (lf 6778806309) (lf 6778806309)) (lf 85771235967004)) (node (node (lf 954848892909928580) (lf 9371765743541136310324) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926090784102505085681668) (lf 1144034160576086106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798679) (lf 7674737328758622568468) (lf 7986798679) (lf 7986798679)) (lf 119855827959898)) (node (node (lf 55528894275619) (lf 864791188845625398) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040714443) (lf 1130494776941264932) (lf 16040714443) (lf 16040714443)) (node (lf 3227927) (lf 8191237171017337569328) (lf 3227927) (lf 3227927)) (lf 7114014744)) (node (node (lf 516139) (lf 1008923970718318650) (lf 516139) (lf 516139)) (node (lf 9076798001593970114710) (lf 1103503967784779846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211615) (lf 8043591149838238384156)))) (node (node (node (node (lf 1138821) (lf 85769020981276) (lf 1138821) (lf 1138821)) (node (lf 3959857203) (lf 1008911876090298432) (lf 3959857203) (lf 3959857203)) (node (lf 15101305051) (lf 7305577260705321746440) (lf 15101305051) (lf 15101305051)) (lf 3506553)) (node (node (lf 6346382602072256233604) (lf 954857684640153644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 69823350956087) (lf 8265096220299510841420) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523735147) (lf 8781325796003048243212) (lf 8523735147) (lf 8523735147)) (lf 94567329103916)) (node (node (lf 1269787) (lf 9371810779537410097204) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 1130493675550572552) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810621) (lf 8781532967083465801750) (lf 1810621) (lf 1810621)) (lf 864776894657298456)) (node (node (lf 1515687) (lf 963870382527004726) (lf 1515687) (lf 1515687)) (node (lf 6107603027) (lf 138001058709546) (lf 6107603027) (lf 6107603027)) (node (lf 3522869) (lf 8191246189211708604484) (lf 3522869) (lf 3522869)) (lf 112157300195352))) (node (node (node (lf 1409359877) (lf 85769960620060) (lf 1409359877) (lf 1409359877)) (node (lf 103916265447573) (lf 9371900858127027437632) (lf 103916265447573) (lf 103916265447573)) (node (lf 1576312652513886294) (lf 6493992579054663139336) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 9060171800)) (node (node (lf 1204243) (lf 918828889097732140) (lf 1204243) (lf 1204243)) (node (lf 141300197744825) (lf 981901273845153876) (lf 141300197744825) (lf 141300197744825)) (node (lf 811059) (lf 7674521155976508391444) (lf 811059) (lf 811059)) (lf 100064887128118)) (node (node (lf 103914386137229) (lf 954862083894837300) (lf 103914386137229) (lf 103914386137229)) (node (lf 981897982156300426) (lf 1130517864806744072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17249067233) (lf 7231916400593078714404) (lf 17249067233) (lf 17249067233)) (lf 94564711235608)) (node (node (lf 7181131819) (lf 105557948629050) (lf 7181131819) (lf 7181131819)) (node (lf 1744981) (lf 1130517867491098672) (lf 1744981) (lf 1744981)) (lf 3211591) (lf 123152416636952))) (node (node (node (lf 13221666949) (lf 981870487385358364) (lf 13221666949) (lf 13221666949)) (node (lf 101717107859607) (lf 105560230641728) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338129) (lf 7305703361494888349704) (lf 6510338129) (lf 6510338129)) (lf 774704906874748956)) (node (node (lf 29139004497941) (lf 94565114363948) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624729795) (lf 117654590095446) (lf 13624729795) (lf 13624729795)) (node (lf 1728691) (lf 7305703368091958116372) (lf 1728691) (lf 1728691)) (lf 123154362794056)) (node (node (lf 2617548835) (lf 1144013269855191092) (lf 2617548835) (lf 2617548835)) (node (lf 121510062301325) (lf 1130525562327777302) (lf 121510062301325) (lf 121510062301325)) (node (lf 3260681) (lf 7305793449980110340134) (lf 3260681) (lf 3260681)) (lf 100059450884120)) (node (node (lf 103915728511117) (lf 954875276826345530) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 1130514569895690302) (lf 52232641372183) (lf 52232641372183)) (lf 3375445) (lf 7822194192156302082076))) (node (node (node (lf 1663115) (lf 1144000075715657756) (lf 1663115) (lf 1663115)) (node (lf 105565532897460) (lf 117655797940296) (lf 105565532897460) (lf 105565532897460)) (node (lf 13208400242012121219142) (lf 8781532959386884407304) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 819749699509993516)) (node (node (lf 954862087519248516) (lf 981883680853540916) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 954875284410613892) (lf 123153356193888) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17114783927) (lf 828747003898052630) (lf 17114783927) (lf 17114783927)) (lf 123154362843232)) (node (node (lf 12148056227) (lf 864791191127326774) (lf 12148056227) (lf 12148056227)) (node (lf 1712209) (lf 1130496976098770982) (lf 1712209) (lf 1712209)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163)) (lf 981890277923356696)) (node (node (lf 909375) (lf 1008926169741606970) (lf 909375) (lf 909375)) (node (lf 1753300) (lf 1130534361910591562) (lf 1753300) (lf 1753300)) (lf 3490145) (lf 810733701947621404)))) (node (node (node (node (lf 1138823) (lf 7822284264148849655836) (lf 1138823) (lf 1138823)) (node (lf 12282405043) (lf 1144019866924679232) (lf 12282405043) (lf 12282405043)) (node (lf 15101305045) (lf 6272568599774962565128) (lf 15101305045) (lf 15101305045)) (lf 3416479)) (node (node (lf 1187975) (lf 94566053527596) (lf 1187975) (lf 1187975)) (node (lf 140200686117047) (lf 963882477154910284) (lf 140200686117047) (lf 140200686117047)) (node (lf 2105583) (lf 828753600296828940) (lf 2105583) (lf 2105583)) (lf 954862086377865268)) (node (node (lf 85772310036618) (lf 98962757976116) (lf 85772310036618) (lf 85772310036618)) (node (lf 1477224663142154308) (lf 1103478674856214536) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1720444884563640414) (lf 828753601236353050) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 85768618082328)) (node (node (lf 1450149) (lf 981884781439172662) (lf 1450149) (lf 1450149)) (node (lf 5839151123) (lf 1103496269324222506) (lf 5839151123) (lf 5839151123)) (lf 3522871) (lf 116554944118808))) (node (node (node (lf 2483134469) (lf 918820093004709916) (lf 2483134469) (lf 2483134469)) (node (lf 9002839869819446395028) (lf 981890278594658368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 6494001586253917896712) (lf 140202833862871) (lf 140202833862871)) (lf 112159246352408)) (node (node (lf 3422740499) (lf 954857686116761644) (lf 3422740499) (lf 3422740499)) (node (lf 1153027620231151800) (lf 116555078467668) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2056437) (lf 6493947549655459119124) (lf 2056437) (lf 2056437)) (lf 123154362794042)) (node (node (lf 990895282651873428) (lf 963869283015376948) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535388921925) (lf 1130496974353940492) (lf 44535388921925) (lf 44535388921925)) (node (lf 17248821441) (lf 8191246171619522560036) (lf 17248821441) (lf 17248821441)) (lf 98959939239960)) (node (node (lf 1417261) (lf 1008911876090232890) (lf 1417261) (lf 1417261)) (node (lf 1531270608053633044) (lf 138001461477438) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457353) (lf 7114358808))) (node (node (node (lf 1368199) (lf 9371927859933582409756) (lf 1368199) (lf 1368199)) (node (lf 135802505322663) (lf 954875276826345544) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821471) (lf 855785093397463048) (lf 17248821471) (lf 17248821471)) (lf 819740903416971292)) (node (node (lf 46732801122309) (lf 7084369478396991160372) (lf 46732801122309) (lf 46732801122309)) (node (lf 15235375299) (lf 1144031961552830550) (lf 15235375299) (lf 15235375299)) (node (lf 2023543) (lf 882806691967041556) (lf 2023543) (lf 2023543)) (lf 139647037456456)) (node (node (lf 12013838499) (lf 954863182198292534) (lf 12013838499) (lf 12013838499)) (node (lf 990904631520952460) (lf 138001058578458) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3244301) (lf 7674737338654227218470) (lf 3244301) (lf 3244301)) (lf 100062269456408)) (node (node (lf 846773498580123788) (lf 112157031759930) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12618104419007622332438) (lf 1130534361105285182) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3539285) (lf 774704905868115996))) (node (node (node (lf 1207006483456303108) (lf 7527082324569524437036) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1414164371814563866) (lf 119853881704520) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181459499) (lf 8781541966586139164680) (lf 7181459499) (lf 7181459499)) (lf 918828891312324652)) (node (node (lf 1252030384833749010) (lf 98963160514612) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1630279) (lf 139646433280100) (lf 1630279) (lf 1630279)) (node (lf 25233924214) (lf 7305658333195195957270) (lf 25233924214) (lf 25233924214)) (lf 9060679780)) (node (node (lf 810742502000967812) (lf 981884780365283382) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 184724396580940) (lf 138001058676774) (lf 184724396580940) (lf 184724396580940)) (node (lf 3490077) (lf 909834889216999492) (lf 3490077) (lf 3490077)) (lf 105561169854488)) (node (node (lf 12953460909) (lf 1144034160575987770) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 5460866824533992112136) (lf 52232909905947) (lf 52232909905947)) (lf 3285391) (lf 819740898920677404)))) (node (node (node (node (lf 1204363) (lf 864776898415689756) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 918839883945574464) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 7453160220494521352200) (lf 14832803997) (lf 14832803997)) (lf 3441023)) (node (node (lf 113259362467974) (lf 963864884029227052) (lf 113259362467974) (lf 113259362467974)) (node (lf 139650863194294) (lf 1008918474770874444) (lf 139650863194294) (lf 139650863194294)) (node (lf 2105553) (lf 7305703363693911605260) (lf 2105553) (lf 2105553)) (lf 98965107064884)) (node (node (lf 1286173) (lf 7822338320538517733428) (lf 1286173) (lf 1286173)) (node (lf 50032947060803) (lf 1103486371437723656) (lf 50032947060803) (lf 50032947060803)) (node (lf 140204310388927) (lf 891813891624452122) (lf 140204310388927) (lf 140204310388927)) (lf 1144000075715018776)) (node (node (lf 1515697) (lf 100062672486454) (lf 1515697) (lf 1515697)) (node (lf 14430150867) (lf 134702523875376) (lf 14430150867) (lf 14430150867)) (lf 3522875) (lf 1144030862041055256))) (node (node (node (lf 4630814725) (lf 954848889621086236) (lf 4630814725) (lf 4630814725)) (node (lf 34638307581975) (lf 1008911876358930496) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612367) (lf 7674593206973476683784) (lf 140202699612367) (lf 140202699612367)) (lf 119855827861528)) (node (node (lf 12013707411) (lf 981879283478380588) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 116556286476372) (lf 1597507) (lf 1597507)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651)) (lf 9060679738)) (node (node (lf 4362313753) (lf 981883682867068980) (lf 4362313753) (lf 4362313753)) (node (lf 5436448837) (lf 1130488178931875862) (lf 5436448837) (lf 5436448837)) (node (lf 3326211) (lf 7305703377987562766374) (lf 3326211) (lf 3326211)) (lf 954862082686615576)) (node (node (lf 24741897609229) (lf 1144019866924613690) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 138002266783818) (lf 14295916693) (lf 14295916693)) (lf 3244363) (lf 8053932056))) (node (node (node (lf 1188989885655097348) (lf 1008892086491807772) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 9076653869361651925142) (lf 1144026463994478664) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 999900281473581064) (lf 6913040483) (lf 6913040483)) (lf 954848892238331932)) (node (node (lf 117108525670533) (lf 7896026217641687826484) (lf 117108525670533) (lf 117108525670533)) (node (lf 46734412161093) (lf 1008926170412744794) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121147447) (lf 7674701299961603538964) (lf 8121147447) (lf 8121147447)) (lf 116557561659476)) (node (node (lf 15235080355) (lf 100062403706934) (lf 15235080355) (lf 15235080355)) (node (lf 14966989007) (lf 1130514567479771162) (lf 14966989007) (lf 14966989007)) (node (lf 3227925) (lf 909828291207708714) (lf 3227925) (lf 3227925)) (lf 4832313368)) (node (node (lf 401447) (lf 116554944118842) (lf 401447) (lf 401447)) (node (lf 16577716439) (lf 1103492972668338246) (lf 16577716439) (lf 16577716439)) (lf 3359067) (lf 7084360458003596869660))) (node (node (node (lf 112709673787525) (lf 810742498980167724) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953559197) (lf 123153356161096) (lf 12953559197) (lf 12953559197)) (node (lf 876621) (lf 6124985642184786214924) (lf 876621) (lf 876621)) (lf 963864887586111532)) (node (node (lf 100065692762246) (lf 7527136372163099492404) (lf 100065692762246) (lf 100065692762246)) (node (lf 1468220762355195970) (lf 8053932134) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2105595) (lf 7674638250666331865110) (lf 2105595) (lf 2105595)) (lf 9329115242)) (node (node (lf 12282290339) (lf 1144014369366540342) (lf 12282290339) (lf 12282290339)) (node (lf 15101206735) (lf 1130512369261789222) (lf 15101206735) (lf 15101206735)) (node (lf 3244321) (lf 936857586492899398) (lf 3244321) (lf 3244321)) (lf 6711476248)) (node (node (lf 12953460909) (lf 8053882938) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224209946) (lf 6272523563778688778248) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424627) (lf 9371765730346996776988))))) (node (node (node (node (node (lf 548883) (lf 981870486714007580) (lf 548883) (lf 548883)) (node (lf 12953460881) (lf 139646433427514) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029609626) (lf 6493920521460625080328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424633)) (node (node (lf 112710479093893) (lf 864785690750566444) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 7114375240) (lf 1564735) (lf 1564735)) (node (lf 1957999) (lf 6124994649384040972300) (lf 1957999) (lf 1957999)) (lf 94567060553772)) (node (node (lf 13745439023113) (lf 864790091347263540) (lf 13745439023113) (lf 13745439023113)) (node (lf 117661100425350) (lf 1103464381204840456) (lf 117661100425350) (lf 117661100425350)) (node (lf 2105533) (lf 7305793441184017317910) (lf 2105533) (lf 2105533)) (lf 810733698323546136)) (node (node (lf 11879637129) (lf 954863183272247350) (lf 11879637129) (lf 11879637129)) (node (lf 1008921229322190992) (lf 1103512761730449446) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3391797) (lf 7674728344649111994430) (lf 3391797) (lf 3391797)) (lf 981896874993221656))) (node (node (node (lf 1597603) (lf 1008892084880998428) (lf 1597603) (lf 1597603)) (node (lf 1387137825643986964) (lf 954868680830386240) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 8781343808202534502408) (lf 69825498701915) (lf 69825498701915)) (lf 94567328481304)) (node (node (lf 14026940553) (lf 7896125292435443646508) (lf 14026940553) (lf 14026940553)) (node (lf 106115691421881) (lf 112158239965260) (lf 106115691421881) (lf 106115691421881)) (node (lf 974931) (lf 7305793435686459179020) (lf 974931) (lf 974931)) (lf 100064618414134)) (node (node (lf 86322065875085) (lf 918833287144243252) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410282221763) (lf 1130512367248523272) (lf 120410282221763) (lf 120410282221763)) (node (lf 9445881521099733975230) (lf 7231871364596804927524) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 918828887084204056)) (node (node (lf 3959791659) (lf 100063612059702) (lf 3959791659) (lf 3959791659)) (node (lf 14430134467) (lf 1103492971191943216) (lf 14430134467) (lf 14430134467)) (lf 3547567) (lf 119854821228568))) (node (node (node (lf 11074117765) (lf 8043744272225569259548) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091763) (lf 105560230625344) (lf 105015777091763) (lf 105015777091763)) (node (lf 1144037465621446862) (lf 7305676339897124077576) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 9060679704)) (node (node (lf 12013756563) (lf 94565114347564) (lf 12013756563) (lf 12013756563)) (node (lf 13624713411) (lf 981902374564741206) (lf 13624713411) (lf 13624713411)) (node (lf 2056371) (lf 8781397857995132813332) (lf 2056371) (lf 2056371)) (lf 105562445217856)) (node (node (lf 158336117080088) (lf 1144013269855141940) (lf 158336117080088) (lf 158336117080088)) (node (lf 112713566560397) (lf 1130514567211335702) (lf 112713566560397) (lf 112713566560397)) (node (lf 3178761) (lf 936849888703545382) (lf 3178761) (lf 3178761)) (lf 98963160465432)) (node (node (lf 97318390292621) (lf 6711476282) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 138004682702958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260753) (lf 7084324429206577840156))) (node (node (node (lf 1155211) (lf 1144000075715608604) (lf 1155211) (lf 1155211)) (node (lf 12416639157) (lf 117654455763016) (lf 12416639157) (lf 12416639157)) (node (lf 6778560549) (lf 8191210127429340741640) (lf 6778560549) (lf 6778560549)) (lf 85771236081692)) (node (node (lf 954862087519248530) (lf 864790088797077556) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 117111747289283) (lf 119854821359706) (lf 117111747289283) (lf 117111747289283)) (node (lf 7986798647) (lf 8191246162823429537812) (lf 7986798647) (lf 7986798647)) (lf 119856096395354)) (node (node (lf 55528894341157) (lf 7822284278442500816950) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 1130496975964553252) (lf 14966972615) (lf 14966972615)) (node (lf 3277079) (lf 7453376415266868084784) (lf 3277079) (lf 3277079)) (lf 8053538840)) (node (node (lf 909355) (lf 117654455763002) (lf 909355) (lf 909355)) (node (lf 15101255893) (lf 1103512763877933126) (lf 15101255893) (lf 15101255893)) (lf 3342687) (lf 8264952078723155656732)))) (node (node (node (node (lf 1204357) (lf 85769960505372) (lf 1204357) (lf 1204357)) (node (lf 3959873587) (lf 105559827742784) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 7674512142180183867400) (lf 14832853205) (lf 14832853205)) (lf 3539321)) (node (node (lf 7526974222789667537028) (lf 981879282807029804) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 69823216705591) (lf 954875277900152908) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523735143) (lf 6272586616372495335436) (lf 8523735143) (lf 8523735143)) (lf 98965375107124)) (node (node (lf 50031738724379) (lf 918833285130944564) (lf 50031738724379) (lf 50031738724379)) (node (lf 40136939708425) (lf 1103473177297993736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153058959936684220) (lf 7674737329858134196246) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 85766739034136)) (node (node (lf 1368201) (lf 963870382661222454) (lf 1368201) (lf 1368201)) (node (lf 5704933395) (lf 1130507971483648042) (lf 5704933395) (lf 5704933395)) (node (lf 3359031) (lf 8191291225207982391364) (lf 3359031) (lf 3359031)) (lf 112158239719448))) (node (node (node (lf 2483101701) (lf 1144000075715379228) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 963875880085143616) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576329145255452758) (lf 7674584199774221926408) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 9328607256)) (node (node (lf 1543675923) (lf 918828890037256236) (lf 1543675923) (lf 1543675923)) (node (lf 141300197744817) (lf 981901275053113428) (lf 141300197744817) (lf 141300197744817)) (node (lf 679987) (lf 8191029990041315360788) (lf 679987) (lf 679987)) (lf 100064887242806)) (node (node (lf 121506572181645) (lf 954862084163272756) (lf 121506572181645) (lf 121506572181645)) (node (lf 981896882577490058) (lf 1130525561388253192) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17249067201) (lf 7305703376888051138596) (lf 17249067201) (lf 17249067201)) (lf 94565113888792)) (node (node (lf 11544125578) (lf 918839882200645690) (lf 11544125578) (lf 11544125578)) (node (lf 46734814781461) (lf 1130525564072607792) (lf 46734814781461) (lf 46734814781461)) (lf 3227975) (lf 123153356161048))) (node (node (node (lf 13221798021) (lf 981870487519576092) (lf 13221798021) (lf 13221798021)) (node (lf 105015642841255) (lf 105561170198592) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556818512) (lf 7674638242969750470664) (lf 193520556818512) (lf 193520556818512)) (lf 774704907143184412)) (node (node (lf 46731190542357) (lf 94566053920812) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161600707) (lf 117654858530902) (lf 14161600707) (lf 14161600707)) (node (lf 9224480056518695862450) (lf 7674638249566820237332) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9060515912)) (node (node (lf 2885984291) (lf 864791188308705334) (lf 2885984291) (lf 2885984291)) (node (lf 990906280989769924) (lf 1130494776270176282) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3326217) (lf 7674728331454972461094) (lf 3326217) (lf 3326217)) (lf 864791188308672536)) (node (node (lf 103915460010125) (lf 981896874993221690) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426780905495) (lf 1103496270666399806) (lf 65426780905495) (lf 65426780905495)) (lf 3391829) (lf 8043555121041219354652))) (node (node (node (lf 1155085) (lf 1144000075715772444) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 1144031961552699464) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219110) (lf 7453376393276635529224) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 94567060160556)) (node (node (lf 1237015) (lf 1008905279020417076) (lf 1237015) (lf 1237015)) (node (lf 112163408068740) (lf 1144037459110953056) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577650871) (lf 7305604289999667413014) (lf 16577650871) (lf 16577650871)) (lf 123154362990688)) (node (node (lf 12148121765) (lf 864791192066850870) (lf 12148121765) (lf 12148121765)) (node (lf 53331750395977) (lf 1103478676869480486) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244315) (lf 936853188446388286) (lf 3244315) (lf 3244315)) (lf 105559827677208)) (node (node (lf 1450033) (lf 119853479051322) (lf 1450033) (lf 1450033)) (node (lf 1835222) (lf 1130525566220091472) (lf 1835222) (lf 1835222)) (lf 3514795) (lf 810733702887145500)))) (node (node (node (node (lf 1204359) (lf 8043645193033766928412) (lf 1204359) (lf 1204359)) (node (lf 12148170915) (lf 7896125303430559924288) (lf 12148170915) (lf 12148170915)) (node (lf 15101305037) (lf 6493929528659879837704) (lf 15101305037) (lf 15101305037)) (lf 3359103)) (node (node (lf 1695889) (lf 8043645201829859950636) (lf 1695889) (lf 1695889)) (node (lf 12886466742) (lf 981896875664425036) (lf 12886466742) (lf 12886466742)) (node (lf 1958097) (lf 7305658327697637818380) (lf 1958097) (lf 1958097)) (lf 1008905281637974068)) (node (node (lf 119857237680266) (lf 98963160629300) (lf 119857237680266) (lf 119857237680266)) (node (lf 1477220814650114056) (lf 1130500272620437512) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1720444884563640382) (lf 7305658335394219212826) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 85768752300056)) (node (node (lf 12416491657) (lf 9371927874227233570870) (lf 12416491657) (lf 12416491657)) (node (lf 6107586627) (lf 1130517867088445482) (lf 6107586627) (lf 6107586627)) (lf 3359035) (lf 116555078336536))) (node (node (node (lf 4630618117) (lf 918820093944234012) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 981890278997311552) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202833862863) (lf 828753600028393480) (lf 140202833862863) (lf 140202833862863)) (lf 116557292929048)) (node (node (lf 5570224147) (lf 9371900847131911159852) (lf 5570224147) (lf 5570224147)) (node (lf 1153027620231151792) (lf 116555346903124) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 2007251) (lf 828747003763834900) (lf 2007251) (lf 2007251)) (lf 9328951354)) (node (node (lf 990895282651873420) (lf 963869283418030132) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535388921869) (lf 1103490769752735756) (lf 44535388921869) (lf 44535388921869)) (node (lf 3162371) (lf 828755801064947750) (lf 3162371) (lf 3162371)) (lf 864790088797028376)) (node (node (lf 26941055131685) (lf 105559827677242) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531270608053633044) (lf 134703329247300) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490121) (lf 8053882904))) (node (node (node (lf 1630343) (lf 1008892085149630492) (lf 1630343) (lf 1630343)) (node (lf 135802505322647) (lf 1008918473160097864) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305041) (lf 882806691161735176) (lf 15101305041) (lf 15101305041)) (lf 85771235573788)) (node (node (lf 83417800140907063963435012) (lf 819754093060210740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8338874188302428700867) (lf 117655798104150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523817079) (lf 891813891221798932) (lf 8523817079) (lf 8523817079)) (lf 112159514984524)) (node (node (lf 15235063971) (lf 963870381587251254) (lf 15235063971) (lf 15235063971)) (node (lf 990906280989720716) (lf 1130507970409906202) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3260685) (lf 8781541983078813581350) (lf 3260685) (lf 3260685)) (lf 100062672109592)) (node (node (lf 846771849111306380) (lf 112157300195386) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248573974) (lf 1103490773510832196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3359063) (lf 9371720694350722990108))) (node (node (node (lf 1207006484530044932) (lf 7822230229749414133804) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1414162721943142426) (lf 1144034160575987784) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181262891) (lf 8781587002582412951560) (lf 7181262891) (lf 7181262891)) (lf 954857688062918700)) (node (node (lf 1252047977019793426) (lf 98964100038708) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 47833655337027) (lf 8053932132) (lf 47833655337027) (lf 47833655337027)) (node (lf 3080313) (lf 7674593214670058078230) (lf 3080313) (lf 3080313)) (lf 9329115236)) (node (node (lf 1368103) (lf 1008906378532159542) (lf 1368103) (lf 1368103)) (node (lf 184724396580936) (lf 1130507971215212582) (lf 184724396580936) (lf 184724396580936)) (node (lf 3522845) (lf 936856486981271620) (lf 3522845) (lf 3522845)) (lf 1144019866924613656)) (node (node (lf 11879686289) (lf 123152013983802) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 5682227753418909384712) (lf 52232909840411) (lf 52232909840411)) (lf 3482023) (lf 8264961085922410414108)))) (node (node (node (node (lf 1335435) (lf 9371810766343270563868) (lf 1335435) (lf 1335435)) (node (lf 819754100241744018) (lf 918839884214009920) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832738461) (lf 8191029983444245594120) (lf 14832738461) (lf 14832738461)) (lf 3539327)) (node (node (lf 9731940489) (lf 94564711465004) (lf 9731940489) (lf 9731940489)) (node (lf 17047216310) (lf 112157031956556) (lf 17047216310) (lf 17047216310)) (node (lf 2105521) (lf 855785093665898508) (lf 2105521) (lf 2105521)) (lf 98965375500340)) (node (node (lf 1946378261) (lf 7896125296833490157620) (lf 1946378261) (lf 1946378261)) (node (lf 58829979623499) (lf 1130507969201946632) (lf 58829979623499) (lf 58829979623499)) (node (lf 140204310257855) (lf 909828290133966874) (lf 140204310257855) (lf 140204310257855)) (lf 810742494416699416)) (node (node (lf 1450121) (lf 100063612010550) (lf 1450121) (lf 1450121)) (node (lf 14698586323) (lf 1130507971886301232) (lf 14698586323) (lf 14698586323)) (lf 3350935) (lf 117654858416152))) (node (node (node (lf 9463472261) (lf 954848889755303964) (lf 9463472261) (lf 9463472261)) (node (lf 65425170161687) (lf 1008911876761583680) (lf 65425170161687) (lf 65425170161687)) (node (lf 140202699579599) (lf 8191102041038283653128) (lf 140202699579599) (lf 140202699579599)) (lf 123154362794008)) (node (node (lf 14161191059) (lf 981879283881033772) (lf 14161191059) (lf 14161191059)) (node (lf 4765294659) (lf 1144030862041235540) (lf 4765294659) (lf 4765294659)) (node (lf 2023635) (lf 6494001592850987663380) (lf 2023635) (lf 2023635)) (lf 9329115194)) (node (node (lf 6509797401) (lf 1008905279289163828) (lf 6509797401) (lf 6509797401)) (node (lf 44535388872717) (lf 1130496975025029142) (lf 44535388872717) (lf 44535388872717)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251)) (lf 981883680853491736)) (node (node (lf 3020251173) (lf 112155286896698) (lf 3020251173) (lf 3020251173)) (node (lf 117112149942421) (lf 134704134553680) (lf 117112149942421) (lf 117112149942421)) (lf 3342667) (lf 139646433312792))) (node (node (node (lf 145140366778372) (lf 9371954881531346681884) (lf 145140366778372) (lf 145140366778372)) (node (lf 9076626847213796245654) (lf 116554944118856) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 1071957875511640072) (lf 7181475939) (lf 7181475939)) (lf 981870490002604060)) (node (node (lf 117110136348821) (lf 819754094939258932) (lf 117110136348821) (lf 117110136348821)) (node (lf 55530505183301) (lf 119853881786458) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523800679) (lf 7305793440084505690132) (lf 8523800679) (lf 8523800679)) (lf 981902375571374166)) (node (node (lf 12013887651) (lf 100062672142390) (lf 12013887651) (lf 12013887651)) (node (lf 16040730831) (lf 1130517866014703642) (lf 16040730831) (lf 16040730831)) (node (lf 3277077) (lf 882806693846089776) (lf 3277077) (lf 3277077)) (lf 116553870163992)) (node (node (lf 516145) (lf 116555346772026) (lf 516145) (lf 516145)) (node (lf 14967038103) (lf 1130514570432561222) (lf 14967038103) (lf 14967038103)) (lf 3391835) (lf 810733699665920028))) (node (node (node (lf 95118293082253) (lf 9371756731943835041836) (lf 95118293082253) (lf 95118293082253)) (node (lf 12685058221) (lf 6845923400) (lf 12685058221) (lf 12685058221)) (node (lf 876589) (lf 6272559594774731063308) (lf 876589) (lf 876589)) (lf 981879286095626284)) (node (node (lf 117657878806662) (lf 7822284277342989189172) (lf 117657878806662) (lf 117657878806662)) (node (lf 1468229559387750471) (lf 139646433427558) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2056413) (lf 855785094336987158) (lf 2056413) (lf 2056413)) (lf 139647037456490)) (node (node (lf 100066766635142) (lf 8043699250522946633782) (lf 100066766635142) (lf 100066766635142)) (node (lf 15101206733) (lf 1130514568285077542) (lf 15101206733) (lf 15101206733)) (node (lf 3277089) (lf 999907981276201030) (lf 3277089) (lf 3277089)) (lf 7114129432)) (node (node (lf 11879686289) (lf 139646433263674) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 6493884492663606050824) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506547) (lf 864776894657544220))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1008892084880883740) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1466419) (lf 963875879145504832) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 828743704423596040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3449251)) (node (node (lf 112711552835717) (lf 94562832302124) (lf 112711552835717) (lf 112711552835717)) (node (lf 35738356244535) (lf 8053932104) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324327) (lf 6493929530858903093260) (lf 69826438324327) (lf 69826438324327)) (lf 94567328989228)) (node (node (lf 1677910025) (lf 864790091615698996) (lf 1677910025) (lf 1677910025)) (node (lf 117661570228358) (lf 1130485978969063432) (lf 117661570228358) (lf 117661570228358)) (node (lf 2007261) (lf 7674728322658879438870) (lf 2007261) (lf 2007261)) (lf 819740897712504856)) (node (node (lf 1450151) (lf 954863183674900534) (lf 1450151) (lf 1450151)) (node (lf 1728595) (lf 1130534359494672422) (lf 1728595) (lf 1728595)) (node (lf 3424565) (lf 7674737351848366751806) (lf 3424565) (lf 3424565)) (lf 1008918473160097816))) (node (node (node (lf 7158066364012550996100) (lf 85768618442780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 169328347742228) (lf 954868681233039424) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701911) (lf 6125057697579801018376) (lf 69825498701911) (lf 69825498701911)) (lf 98965106622488)) (node (node (lf 14027202705) (lf 8043699245025388494892) (lf 14027202705) (lf 14027202705)) (node (lf 106115691421873) (lf 1144026463994724428) (lf 106115691421873) (lf 106115691421873)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899)) (lf 100064618659894)) (node (node (lf 103914386186389) (lf 9371864822732938641460) (lf 103914386186389) (lf 103914386186389)) (node (lf 8043708269824413548682) (lf 1130514566271811592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445881521099197104318) (lf 7305658340891777351716) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 954857684640038936)) (node (node (lf 7181017131) (lf 1144014369366818870) (lf 7181017131) (lf 7181017131)) (node (lf 14430134419) (lf 1130514568956166192) (lf 14430134419) (lf 14430134419)) (lf 3195205) (lf 123152013983768))) (node (node (node (lf 13221601413) (lf 963856088875843612) (lf 13221601413) (lf 13221601413)) (node (lf 105015777091751) (lf 105561170149440) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144036915530088654) (lf 828759097586614280) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 9329115160)) (node (node (lf 1220629) (lf 94566053871660) (lf 1220629) (lf 1220629)) (node (lf 14161584323) (lf 9371927891819419615318) (lf 14161584323) (lf 14161584323)) (node (lf 1859795) (lf 6494019607249497178132) (lf 1859795) (lf 1859795)) (lf 116557292929096)) (node (node (lf 158336117375004) (lf 98963160875060) (lf 158336117375004) (lf 158336117375004)) (node (lf 121510062301381) (lf 1103496267982045206) (lf 121510062301381) (lf 121510062301381)) (node (lf 3211529) (lf 999900283486847014) (lf 3211529) (lf 3211529)) (lf 98964099989528)) (node (node (lf 95119232770189) (lf 7114129466) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1103490773108179006) (lf 1761367) (lf 1761367)) (lf 3342673) (lf 774704902646890524))) (node (node (node (lf 1269899) (lf 85769021341724) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 117654589980744) (lf 12953526455) (lf 12953526455)) (node (lf 1603336999258325028) (lf 7305793433487435923464) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 810742499986800684)) (node (node (lf 954862087049461892) (lf 98960878813236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 117111747289221) (lf 1144034160576118874) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986667575) (lf 8191291198819703324692) (lf 7986667575) (lf 7986667575)) (lf 119856096542810)) (node (node (lf 55528894275589) (lf 8043645207327418089526) (lf 55528894275589) (lf 55528894275589)) (node (lf 16040714439) (lf 1130500274499485732) (lf 16040714439) (lf 16040714439)) (node (lf 3326231) (lf 7674737344151785357360) (lf 3326231) (lf 3326231)) (lf 139646432919576)) (node (node (lf 516135) (lf 117654858416186) (lf 516135) (lf 516135)) (node (lf 15034138836) (lf 1130534361642156102) (lf 15034138836) (lf 15034138836)) (lf 3408225) (lf 810733701544968220)))) (node (node (node (node (lf 1335429) (lf 864776895194464284) (lf 1335429) (lf 1335429)) (node (lf 3959840803) (lf 105560230395968) (lf 3959840803) (lf 3959840803)) (node (lf 14832853197) (lf 8781316786604770230280) (lf 14832853197) (lf 14832853197)) (lf 3187075)) (node (node (lf 7527046280383705464964) (lf 94564711350316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8523341883) (lf 954875279242330188) (lf 8523341883) (lf 8523341883)) (node (lf 17114718415) (lf 828747003226963980) (lf 17114718415) (lf 17114718415)) (lf 98965106786356)) (node (node (lf 50031738707987) (lf 954862082686779444) (lf 50031738707987) (lf 50031738707987)) (node (lf 44535120453641) (lf 1130494775062216712) (lf 44535120453641) (lf 44535120453641)) (node (lf 2089087) (lf 8191246163922941165590) (lf 2089087) (lf 2089087)) (lf 981870486713761816)) (node (node (lf 12416589989) (lf 963870382929657910) (lf 12416589989) (lf 12416589989)) (node (lf 6107619411) (lf 1130512369530224682) (lf 6107619411) (lf 6107619411)) (node (lf 3408183) (lf 8191291226307494019142) (lf 3408183) (lf 3408183)) (lf 1144026463994478616))) (node (node (node (lf 4630585349) (lf 8043699236229295472668) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 963875880219361344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025195735) (lf 8781388844198808289288) (lf 123710025195735) (lf 123710025195735)) (lf 105562176487448)) (node (node (lf 5570207763) (lf 9371864818334892130348) (lf 5570207763) (lf 5570207763)) (node (lf 869299194305118384) (lf 1008922871475208276) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1666396739890462770) (lf 6051225691885624573972) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060286522)) (node (node (lf 846763051944411276) (lf 954862085102796852) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 981897982089117834) (lf 1130534357481406472) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105569) (lf 7674728330355460833316) (lf 2105569) (lf 2105569)) (lf 94566053412888)) (node (node (lf 94569476931722) (lf 954868679756480570) (lf 94569476931722) (lf 94569476931722)) (node (lf 186922681647172) (lf 1103512762401538096) (lf 186922681647172) (lf 186922681647172)) (lf 3260743) (lf 1144037459110920216))) (node (node (node (lf 1122439) (lf 981870487788011548) (lf 1122439) (lf 1122439)) (node (lf 105015642841239) (lf 1144019866924957760) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321437) (lf 8191147077034557440008) (lf 15101321437) (lf 15101321437)) (lf 810733703893778460)) (node (node (lf 46732801155093) (lf 1144008871808679980) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235342531) (lf 117655798054998) (lf 15235342531) (lf 15235342531)) (node (lf 2007253) (lf 8781442893991406600212) (lf 2007253) (lf 2007253)) (lf 9060532296)) (node (node (lf 2886000675) (lf 100060390441014) (lf 2886000675) (lf 2886000675)) (node (lf 936861435992506508) (lf 1130496975293464602) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178765) (lf 8191237165519779430438) (lf 3178765) (lf 3178765)) (lf 100060390408216)) (node (node (lf 846773498580123812) (lf 1008918473160097850) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12618104422856248672326) (lf 1130517868430622782) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424597) (lf 774704904525938716))) (node (node (node (lf 42333143932933) (lf 810742494819418156) (lf 42333143932933) (lf 42333143932933)) (node (lf 1414164371814629418) (lf 1008926169741606984) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400238163494748198) (lf 7674737322161552801800) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 94567328596012)) (node (node (lf 30238247673875) (lf 98962757861428) (lf 30238247673875) (lf 30238247673875)) (node (lf 116561454579844) (lf 123153356243040) (lf 116561454579844) (lf 116561454579844)) (node (lf 25233924214) (lf 828753600967917590) (lf 25233924214) (lf 25233924214)) (lf 1144037459715145824)) (node (node (lf 11611185285) (lf 918834384642572342) (lf 11611185285) (lf 11611185285)) (node (lf 1513262256791060552) (lf 1130500274633703462) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3326235) (lf 999903583229689918) (lf 3326235) (lf 3326235)) (lf 105559961894936)) (node (node (lf 4362477613) (lf 119853613269050) (lf 4362477613) (lf 4362477613)) (node (lf 1835220) (lf 1130534362313244752) (lf 1835220) (lf 1835220)) (lf 3391845) (lf 9371756723147742019612)))) (node (node (node (node (lf 1335431) (lf 864776897073512476) (lf 1335431) (lf 1335431)) (node (lf 12148170899) (lf 8265060184905422045248) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 828744803935240200) (lf 15101304989) (lf 15101304989)) (lf 3383707)) (node (node (lf 1695883) (lf 864785693166534700) (lf 1695883) (lf 1695883)) (node (lf 139650863194294) (lf 981896876067078220) (lf 139650863194294) (lf 139650863194294)) (node (lf 1958065) (lf 828755799320117260) (lf 1958065) (lf 1958065)) (lf 98965375451188)) (node (node (lf 981870491076804746) (lf 98964100153396) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1477224663142137864) (lf 134702523547656) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1720444884563509310) (lf 7305676349792728727578) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 85769020735512)) (node (node (lf 1515685) (lf 1008906378800791606) (lf 1515685) (lf 1515685)) (node (lf 6107586579) (lf 1130525563669954602) (lf 6107586579) (lf 6107586579)) (lf 3391803) (lf 116555346771992))) (node (node (node (lf 2483200005) (lf 9371864809538799108124) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424645268) (lf 981890279936835648) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245099727) (lf 7231871349203642138632) (lf 122610245099727) (lf 122610245099727)) (lf 116557561364504)) (node (node (lf 10134659219) (lf 963864884968865836) (lf 10134659219) (lf 10134659219)) (node (lf 1153027620231119024) (lf 116556286427220) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2007219) (lf 8191048004439824875540) (lf 2007219) (lf 2007219)) (lf 9060532282)) (node (node (lf 8117414155484147122316) (lf 981883681524891700) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 42336231399437) (lf 1130514566540247052) (lf 42336231399437) (lf 42336231399437)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139)) (lf 98960878764056)) (node (node (lf 26941055131661) (lf 105560230330426) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922681532436) (lf 134703463465030) (lf 186922681532436) (lf 186922681532436)) (lf 3162443) (lf 139646433263640))) (node (node (node (lf 1122313) (lf 1008892085283848220) (lf 1122313) (lf 1122313)) (node (lf 7010591510958326464662) (lf 112156897542216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821457) (lf 891813890416492552) (lf 17248821457) (lf 17248821457)) (lf 85770967253020)) (node (node (lf 83418980732527781374738436) (lf 7527091336166825705524) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 1008926170010091610) (lf 1613893) (lf 1613893)) (node (lf 8121147495) (lf 936849887495585812) (lf 8121147495) (lf 8121147495)) (lf 112159515033676)) (node (node (lf 11476983971) (lf 981884780365168694) (lf 11476983971) (lf 11476983971)) (node (lf 14027448523) (lf 1103490770692259866) (lf 14027448523) (lf 14027448523)) (node (lf 3326221) (lf 828759099868315690) (lf 3326221) (lf 3326221)) (lf 1144014369366392856)) (node (node (lf 846773498580074636) (lf 1144026463994478650) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134423) (lf 1103496271069052996) (lf 14430134423) (lf 14430134423)) (lf 3424599) (lf 6715425576528734748700))) (node (node (node (lf 1207006484530167821) (lf 810742497637990444) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12953559221) (lf 123152013983816) (lf 12953559221) (lf 12953559221)) (node (lf 61030076604459) (lf 8781650052977196253192) (lf 61030076604459) (lf 61030076604459)) (lf 954857688331354156)) (node (node (lf 1252047979033059346) (lf 1144013269854797876) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 56629748359235) (lf 139646433312868) (lf 56629748359235) (lf 56629748359235)) (node (lf 2089211) (lf 7231916392896497319958) (lf 2089211) (lf 2089211)) (lf 139647305891940)) (node (node (lf 3691307043) (lf 100062269603894) (lf 3691307043) (lf 3691307043)) (node (lf 123709085573325) (lf 1103489671985922086) (lf 123709085573325) (lf 123709085573325)) (node (lf 3178785) (lf 999906881764573252) (lf 3178785) (lf 3178785)) (lf 117653516124184)) (node (node (lf 1450157) (lf 123152416636986) (lf 1450157) (lf 1450157)) (node (lf 1558297154224275530) (lf 6051162634893771505672) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359091) (lf 819740900799725596)))) (node (node (node (node (lf 1597579) (lf 918820090991411228) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 918839885153534016) (lf 1482805) (lf 1482805)) (node (lf 8265136760400524181660) (lf 8781325793804024987656) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 85770966892568)) (node (node (lf 11879456909) (lf 94565114118188) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 112157300392012) (lf 1581121) (lf 1581121)) (node (lf 1712305) (lf 882806691430170636) (lf 1712305) (lf 1712305)) (lf 98965107179572)) (node (node (lf 1946378253) (lf 8043699249423435006004) (lf 1946378253) (lf 1946378253)) (node (lf 1486237360156401730) (lf 1103489669972656136) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 140203773386943) (lf 7305793443383040573466) (lf 140203773386943) (lf 140203773386943)) (lf 94561892663320)) (node (node (lf 1515657) (lf 1144014369366769718) (lf 1515657) (lf 1515657)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (lf 3408193) (lf 1008926169741606936))) (node (node (node (lf 10000343173) (lf 954848890023739420) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578662) (lf 1008911877701107776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708973774) (lf 8781397851398063046664) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 9060515864)) (node (node (lf 10403111059) (lf 1008900881242652716) (lf 10403111059) (lf 10403111059)) (node (lf 5033730115) (lf 8265123247394833252438) (lf 5033730115) (lf 5033730115)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603)) (lf 105562176553024)) (node (node (lf 6510092317) (lf 1008905279691817012) (lf 6510092317) (lf 6510092317)) (node (lf 5436448781) (lf 1130500273559961622) (lf 5436448781) (lf 5436448781)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795)) (lf 1008905279020367896)) (node (node (lf 3020251149) (lf 116553870278714) (lf 3020251149) (lf 3020251149)) (node (lf 14832804037) (lf 138002669437008) (lf 14832804037) (lf 14832804037)) (lf 3178833) (lf 139646433427480))) (node (node (node (lf 145140366901257) (lf 85768752889884) (lf 145140366901257) (lf 145140366901257)) (node (lf 9076653869361651826838) (lf 116555346772040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 7231979435594699227144) (lf 7181492323) (lf 7181492323)) (lf 85770967482396)) (node (node (lf 117110136283269) (lf 819754095073476660) (lf 117110136283269) (lf 117110136283269)) (node (lf 55531042054213) (lf 119854821310554) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523800663) (lf 7674728321559367811092) (lf 8523800663) (lf 8523800663)) (lf 1008923973335646294)) (node (node (lf 15235113123) (lf 100063611666486) (lf 15235113123) (lf 15235113123)) (node (lf 13893198023) (lf 1130525562596212762) (lf 13893198023) (lf 13893198023)) (node (lf 3162391) (lf 7305793455477668479024) (lf 3162391) (lf 3162391)) (lf 123151745237016)) (node (node (lf 909361) (lf 1144030862041055290) (lf 909361) (lf 909361)) (node (lf 16577650887) (lf 1103496271203270726) (lf 16577650887) (lf 16577650887)) (lf 3440987) (lf 7527082315773431414812))) (node (node (node (lf 112710479126669) (lf 819749695013699628) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685058205) (lf 7114358856) (lf 12685058205) (lf 12685058205)) (node (lf 827469) (lf 6493920523659648335884) (lf 827469) (lf 827469)) (lf 1008900883591462956)) (node (node (lf 963870385950048390) (lf 8043645206227906461748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1468229559387742274) (lf 139646433427562) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2056381) (lf 882806692101259286) (lf 2056381) (lf 2056381)) (lf 139647305891946)) (node (node (lf 12416508069) (lf 918834386253217846) (lf 12416508069) (lf 12416508069)) (node (lf 123709085556881) (lf 1103496269055787046) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326241) (lf 1071965575314260038) (lf 3326241) (lf 3326241)) (lf 8053653528)) (node (node (lf 12953460881) (lf 7114375226) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 7305541231908302716936) (lf 122610245001371) (lf 122610245001371)) (lf 3252619) (lf 85766739279900))))))
set_option maxRecDepth 524288 in
private def p23651 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96c71e817f04ce073c74b4e839d1a13fc26284b9053e3a5c740826104b638f47424e81853e3a047418db09d330ad47494e9789ee2244467828911313a4e74089b69d1b13fc034806503a61a1a73ece23096639f45a84e238966388a742c17f039d1bfe1548b52896708040ab859303ee1bfc5aa84b309ee233c144820111313a0627b8e81050e0a345274e8189ee269c144896a8dff066c70d84b3098a12e427b825b0dfe07cc4678e8111051bfe26284b904b612cc27b86ff12d6293c740c28d17651bfe26284b904b612cc27b8bb305120a1c4d344b383ee22420abc4f71d021bfc740815709663a4a741c28b12b912ce6d884c50972386c259825b12ba080474289b68967386c6d884c50972060c130895d096608044db44b3836612cc1458b8d03c22dd2740c1571b62131425c8e231d02386c7468e97173a3a6474189b69d3313fc27d82b49d2f13fc27d81ef056a26da74acdfb04413a0e1458e8312b93a462ff854900b13a3670d8db109fe131425c84fb0562096c4db895d1d0b0a2c5d94e8196a2388c73ec1dd16a939ee1be84a082af13dc73d81569b8313dc37fc2010531165626f84270a2d055e0ab8b550366165237ec20b0441165625981a5171912ce0338e7c82af06cc27b81a5096608e4106828d050e1bfc37e8a4f0b2a2d3c0d7802102ae2d3411d80fb1675165627b86ff050a06cc2628e8d1b82252c2ca8e7d835e2d960108e148b2b13dc7488b648967069425985950c2e18040d98e81051239f474a8067035a2e2a740c1a5050a3a1470d8e949cfb13dc73e8267149e37d45264e7d89ee269c6fa89a48967131425c8e81050a069413a820d04163a5470d8e8505123a5c259817f1cfa09844b544b39c36019c27f84b309f2131425c825b11c208c405c81189d2f131425c8e971cfa370412d88e09d2f13fc25984c5120e25ac132822e9d2b06cc7108b4e9d27066c5a94e9182ca2bda747c20105693a3627f84fb1d0e058427b826915fe252c1108e8b8b1616943068d969d13135472b4e8784020ac2742c4c5097213dc4d3825b1d07062c1304e81834a09ca73fc06709f202e409281169cfb099c13488e09cf70a6410084ff09f6397415c4e79841a0a341384b5b969e11dc5ad4daf9b5e2c222b1ce210ac639ca73bc4f7092139d61ae809a9ce70764722c1db16d5158e0f68e4909ee164c14f829d04720944248836706d239cc0f885810bfe158c0ec8e3f972e2e3c7228e3e9ce7076459e424989ee092414e4e4f813a393a738c0b91c2939b60288e6c9cdf07b47244e6d849203ea731c20b1cc539ae27c8b911b862e3a734c57b1ccf17fc2a44e6589f22c9c6e18b249cc70884730c15b04e1397e30b85949cbb13dc14c8e5b84ce0a7272cc2211caf37ec2784e558416381670284f09ca72df42348bdc9c932f140ef8e489ca318442a84e1f9c3e1282727c065007a022a70fc3571c3d39362ff85ac85ff11a416082fe9c3f019427c8e1e9c9700840d84e49978a38dc723c1e916dd386e0338e1a9c8b02ac0588e15169d390e0358357013539062ff85629c6f13fc27d84f71c6d157e307855e9c7f0f2c07b4e3d82ae06c271dc4f70552091c14b4e3983e60a6271bc29d0532091c15c4e2389fe13ec27b829d1c460a622b5c6110ad538d627f8e3383a6075c718c06902a206c2717c60f0b51385e27f84fb09ee385a716c4f9022b019c08a4e19898a12e4028805304ba3862715c0b701f538a602c8e278abe183c2a245598c221562712c2010571388e13382b89c4301a40d64e1f86860caa6dcc06b1b712f1627b8593053a099c5e24e1b89f2386a70ec0671c3702fc08c4e1989ee0a7270bc0a305720a6270ac4f91c27019c08c4d9f89aa367a2c9c4f7053115062a085929bd3088c0adcde90b2905660ac815b0999374613d841d1ba138461d885d109e614fe29f860a9c1f150c6f6461589aa381c2a1c5430c29383603f83549c17135c2774e098ba2082c29f85890445381e26a85169bbb37742ca4e05844637ee30185858c2616122d0c4d11bf514f6302853d0b420a8a2a1c5430c0213ca701c3890761380613f850c9bff138c17c83ce9bfb0dac2504dfb842608c26fcc0c7044537de25682229beb13542794df382821caa6f8c153004d37be2e783b09bdb138428b458d8c2e16322f3c44d0b9a184c2f34deb871e0fe26f4c6170b05379e10482229bcb103c2864de381e209022fdc5fb095d37861c084a08b9f181c2e74ddf8b96176e30b85da9bbb185c3004ddb8a7a16441204dd98b96175630b85d49baf374c26645718ae2161e30385869bab081404d4dd38042008c2304dd180fe04d26e7c4e71b9b03c41e84dcb84f614322f4c44d0c0a181c2f44dc989c20a2c11f4dc787120eba6e2c00d00460baa6e1c06b06be0b2c1974dc189a209a413b822e9b7f13dc2968dbd84f214326ddc5af0acb17cc2b2415382a60554266430180aa0d7c1804db986c20cba6dbc369013536d620a835080c7013c03145e18c1e17826d9c41506a936c627b8a029b5f2c9c1fa8b2c9b5b015416183029b57013c05280629b530d641804da7883a0a042864da5898612d413d8da3883a14322f7c6130bdd368620a850c9b3f13c428a8d9d8c02366e30b86149b3313642794d9789b613ca6cac39f0742009a6c9c20d050e09ba6c8c15702f9) (q (ReplayFast.packedGroup 6 0xda41ae8bec957f078c5b08ea100263b0c27c836306ba2fa45e78b371729078e55f8b611c760a140f18ea1178239dc5e94abf96c23a847618e7703c72d8475081e31c762afc5dc8bc5178307945c54bb986ce2ee255fc1e3157e2f140f28b611c763b124f4c9e9172d2afe0f18b611c760da45e084c303c62d8427b829d04a212e4179836907c60dac27d84fd08b23a8400984f9157e2f2c0d58ae715b6109c5614bcb89f213dc4f989eb084e27825e4c3cb01e92afe26184b905e60f8c1b584fb09fa116427c8b3d08960f2c55f4bbf97922e3c59b8bdc83c72efc5e581e317652f2e5b08ea117162efe0c18b6096d712645df4b619b82061a429c11f10a52cde136847513e1274e2d585b98c2216e2195c06b065516b61f080fc8aa307f404d4187892e184a009cb610aa2004c27c84f7088e061c2d68e7717a63a841ec81e5171d16b60098551166e16b472484f909ee111c26284b905320a7415483dd04b916b60c3801309f213dc2a8844716c23aca0c3c01309f213dc2a8844316c2061c4e985ad1c6e3ac2001c05b00060bea2d6c18716c22cdc2d68bd2966f13dc2a8849093a7061c2a88e77166d061e0c389d29663094414e49d79d4213e427b8bd10885274e2a88b611cee2f4c4e989d693c713e4197c06b065d275e27b81e503d2184c14c8b6b17020aa403480a71c32026a4e9cb610aa239dc5e989d713a607944f149d38aa2004c27c84f7088e0f1c2218449061e274a4f1c2f309f2394c234806b065e2dac01281b093a7274c17e49d7861e154427c801309ee110c2248447078e0b0417d89d38b52183c2df83748aa32d84009836506d215445e48e4909ee2d8400983651cd615465b0801306d20d6c2a88bcf1c9213dc5b0801306b615445e7829905522efa2a8cb6100260da45e981e500260da41ad84fb0aa212822d6c1df1c8d15465b085511d423b1c5c6455196c2004c1b48bd306c20d6c04b855113a616b44f18ea31d4d16b627e806d066a0d442d649d389ee2e445e58e39035916b627b89d513ae121c4e9455196c2004c27b810d0b5a15444f18ea3171a0a641548b8a93c72d84009836917a607a459845ad96c2004c1b48bd306c2278a2a8c02905820cd403985530aa217fc30885ad0b8237f25b0c1e316c13ade188836e9d5f0a844db4dfd89f213dc18782fb1d5e0dba407c2a1101d2d860f58b6097330d6c2234b6180262df45cc80691c7a2d825f8c1dd03ce2dba5e8c45117292df627b8b4586d212424f4c1e517e1004e4f48b7d17a2004c4f48e4909ee2d1414c4b3789f637f24f4c01313d22cdc0f28bd29cd72f2414c82a917712cde0f189e989f22cdc6e18013097213dc2618b7d17a63adc7508e6b171a0a7414c823904a20a7c59e83e301620f2c75c810d13ce122c4f44eb780262df45e984f70c26077c0f4829916de0aa45b94bd3978a2f4a753c1e916d52df60098b7d17d73a847534bbb830e12825bec01316c30a143094b4b805201d259bc01307ea2fac59b81e517212cde00983f517d601a471e89e383d22df2009ce770026025c4f18bd1166e2e5c27b8299002607645d68b4585522f0259bc4f7053238f476d8b8293c7004c04b8ed703c62e5a009c4f7166e13dc0098490849337541548e188027004c12483f509fa12e427d84c306ce0d8c5ee8bbb07c62d145b083cb084a11644f14b3786ba1242124c1e307ea13e47648ecb00d60d8c00c832e821f2cdc0e981b71d6d004e086810f0492004c5a584f71db23af45e840139da6004a2b1c1b50ac5004e00983f50492043c08684f7168a2f2c75ec29d053208e414f8eb880270fd427c826d1d9e005c0098019013206c475e42499daa3b645e8824917813b6e76d81e1172d3b6e03481ad03b607cc5d64ed984da2e5c0348ed79c7a079c5c14ed580a23b3c1fa8bbb1da70d8c73b4bbb979609245dd4ed180d206c401284f906c60cba767c26d1d973b2c766c35d1ced3b2e1fa84fd09f23b24035836306560cbc01282c506aa077404d81b1013e2e22764cb9100d238f40f38b7c9d8f38ec5c54ec59d422e2a5a2cb4b07ea2d12761cea71d8539ae73583f5172d3b0e5c681e517a53b061e183ee9d7f041c07a4b618986108425c82f307c613e427b89f313d20fd41e58b4496b7055c5ad8b6090a713e427b851107ea214a753c1e31d4d3af61978b909d77399c2e14eb9820e3a6275bc2a104da221275aceab170f07745c646138c2607a40f58b748c272e1c0f38bd28bf3184c2fc84ae92af13e427b8957050e0a2c4f9496789f213dc4b38a39051a26c2759c3d917913ac62288bce9d5f0f1c22484409d5b00b402c4eab83c607645ce4ea988960f2c4f14ea783d62e624cac44b06e9255e27c84f7132a0a244ab456d9c8215b25b3cb671c622e22752c05107ba03f22d8c59d0b613a8e03281c503593a860348e3c9d3f04343d04e9d9cce154a74dc2890545165e30985969d33050c0798e410af52ce670a80b91c36041c0848b389d2f171c2ce85569d1b3a143a2892d019a1faa742ce850196033c41f4e858f2e034438b4e83801a00f409c81169cfb0e2c708453f8a7e1742711c6190bbb184c2ee46058c0e18122e6c6130b9912ce105822282af055c2598e231cfa3a0c5ce8e8d09f2046401081b103b22e32741ce1b09fe13ec7418e991d1a13fc26284b904c2) (ReplayFast.packedGroup 6 0x16de30385d68b23181c2c8455b8bfe156a29ac60f0a69169630785b68b4716942d1459b8b4a166a2c5c5a50b1515d62d285748bcb17b42f545d98bda17622e8c5ed0ba116d62f685b48ae717b42b945c98bea17c22d9c5f50b6514ee30b853a8b3b16742f245c78b3a171a1ccc5f3073115f62f9857c8a6f184429b45a78c22169a257c5fd095d14ee2fb84ae873317241cc40078a76001a29cc539000d14de29b80068a6b14d400349eb816203ca4f4ce811d25278602a8da8864f01ac193408f80ca023a119c4d1046508d62688234865301ac194432d80d60cb20bec05302f906c603481b0835f01a40d7452789ee149a291c4f70a45148627b85208a4b13dc292440389f2100a202c4f90809101e27c8406880313e4200430380aa0c0a080c05102010236032808c8117019404540ff80a203fa07ec05101f90f1626783c484631344118423789a208da117c4d1045d044e0338112822f019c08b440989f21022182c05506090c1e02a8306834f0c640d349d780263992180c2cb0601259e0298d9092af004c596485380262caa38fc013164d1bfe0098b248c27004c59045bd80262c522d8c013162116a60098b0e8ad3004c585455d80262c1a24cc013161111de0098b1c861315ec0a142b780a238aa098ce8511e503ee02880fa825f04c4285812e855f16fc1b9426d80aa0c220f1c2b70a0a0aba0d5c59d0b79069e6e0810e8313183c2b4410f83122ecc0878613021e2fc20c4c10f033e004c58e81dd1629061e056810301e506160098b18821f043c0c280a300c600fc03384ff09fa13e474141858216055c0338013164e125c597847716222d940d8410f8026061c0878b0903122d4a08cc053049603ea087c24909f613fc08c82b5030e3a840098185021e2c9a0c2c187023213ec27f82b5031a3a840098b1503562df40f141198232061c7508ec2823313dc5a28187002604640c28b1c8233061c0098119030a2c9a08cc187023206140d34119830e3a8424c818500262c4413681188a9301046d54187830e09265d98013033e2c72123c03d013a018a0f8c35b0941078e0098b2f162211dc1368eae821f043c04e803d0026018c593410f97222e9c27f810e8357004c27c8b11162a36bc13681e2830f061c5f841a7802613fc27e8b2f1b5e2cb44f98b111d4604d44298b00823313ec27e8459002613e46d78b2d1656112c4f540ab8be61572009c54903e238dc2a4801303e213dc14e825104720a6414f8ea100d613e40d38e2d023216a408d80ab06c6255c0f28bc4834f152412381f0802715240f884f7053a09447508e3709f209240338119015638b408d854909ee0a7411c8299053e004c0ab8b3912ae06ac0d381fb0e3d09262a484f70532004c0ab8967169e07640d581a716a212642d8824903f619ba2d8cb5d167613f425c84fb09860da41b38b5f07c611647548b58848f13dc14e824700262d4a0f8c54909f2131425c84f705320a7414f82390b62019c70d8e2d0232097408d802101560aa40d881f112ad16c62a484f70532004c5a681db0dfe2d422a4c5b10a92275c3098b7493af15242d88ac68c273a844eb45ad80aa16b22d8c5b117d6184c2d8ce770a9213e404b85b1023200840d889d79d56275a2d8c01303ba2d422a4c4970b622f4c0f285b10a9116a627f84fd09f216a24b3c01316b5255e75c8b3c8b63125c5f581868b53019c7168119002a02e404d809f0271160671785448a93004c27c8b55171a019c725811883c70a844d841ad92ae259a009c1e30a9239240d681d9035a004c24a8b9500d238f40ed8b808a9306b40f18abf1d423ad20d6c1e30a9206b4724454983c62e740d681eb176106b60f180131d9a2eaa009c36b03c613ec25081ad09ee004c14e85491cee091c5dc454983c6160473b836703b62dea009c1ad002613e42a48ea11cee0d8c1b38bbe8a9306b42d48549035a07742d4c1e30b032e8c1b38e76835b0dac0f184fb094206b473b454983b62dd20d6c36b03c613ec250836306d206b4750830f05e6078c00984f9097213dc2618549053a08e412883e30b0207642d48ac3035627822d4cbad07962cfa2c0c2f3172e2e4459e82c11c7e0f2c2b385b105f515260f18eab035a3a844f441ad86d6078c27d84a106d2078c0d68b8303b62eb20d6c1e3035a068c0f8ce7303c22dba0d6c4f7157e0a6414f8363012e0c3c0f18b33036206b40108151036616a40ed8b63005a01742a485ff0b0207c22d4c09903c62e9c5b382c1005a01742a2860f0b520bec1e383cb01fa2cfa599ce4517112afe0f18abf16ea2b1e0ed8b9c957f078c5f849e983c6275e5c38b8883c7078c5b08ea100a613dc4eb8abf05320a7414f823904a227a473b8bc503ca2e5459e80a7020e02c404d8e9900ca047c59949e9958e07944f449f389f213dc136851113e527a64f48bef06b22f9a563cb9506b22e3a4f4c35d06ce2f824ebc1e316c23a8400984f7157e0a7471d8251166e2dac5e28b49158e27a40f289d6966f2afc5b084f7053a09440f18ea100262cdc5e28b49158e27a41ad81e517292b1e17984b9098610841f18ac696932afc5b084f7053a094475081e516792b1e27c84f707962b0c2458ac6966f0bcc27e84f9097213ec261836906ba2cdc22c83e3172a2d245e583cb03562b0a55fcb611d422afc73b8ec2966f))) (q (ReplayFast.packedGroup 6 0x10da2b6c0b1023a040c2b64701824e03aa37dc281026a2d64373c0b91c251b861b182d306511af608582708d631ac435e8713019e20ea35ec0cb01a21e4a358c7410fce033449446918c3e18d406886268c9f1a4432780cf0cb11a4606680cb0d21006e02880fd0036026a356c39b0d4713b426646938a6636f2345c4a5094e32ca340c41708b119f627582931c9119ee1d1840117960f8a33bc2810112074a337cd7918ba0c346bf4653986a34fc1868d408c431884329866e8c431884345847d0df519ce0e08c968cd701ac0338411080919a620a86bc8ccb10741a8462589061992310c62108fa12043784621831e19ac3108677041a136c312464d996a047c640463788161ab2312c06b00d213cc30186930ce618942fc868708e211cc6ad462580d6019c1c3838b16c219f2310c66b031e389c31086370cfa019c31286690c9a043467580f10cf60f943268625027a1a02334c06500ce09ec09b80c701ba365c334868d8c0616142594621883206963498672831f063c0d2868d1c76188433546a1819e3812310c2690c4209a43348625041a1a84326469388f61a1a346c1a51c7619ba316c2090196088a0d2c18f034a18b4351465584f6019403386928ca711f435c462d84d218b434682090ca61954350c0cb1d16088a329c68d041218b4032806704f6365c30185850446031c067813708361ac20d2ce650349188613d8b32834b09a40c78e27034a194c31081a90cc5188632886211d1612ca310c6210122002c03481030212018c60941a584d2006c00580e1034a1a8236dc28d1b3d1b5e30185850df91af6035806506fa0d42356c06b00ce10c420246a1991a047c646806500d2047463e4693882e04d2332c47d0dad191e1c583b08c6f01ac033840d0d4118a632386650c52034431b4665819a032c34946478c421944067865a8813139c6f1418f8d7a1ab40c78e650cca04343738647081a1b6c729820d00d6019c06882230b0616246cd85d11c061b8471f83a30e0210241468e468c8f1af40c78e650cca043437386ad00d6019c71b8405080e1b842108387073a1b6c32384e701e203341e88dd90761399613d82691665392e1c580cf19670ec4658c223195f162c2e94b3380ca006c00580671665063e032801b0016019c0c7866504f609a4599cb33025d31e6032806903a51a861ce8406831f392c0c7811b00ca006c005806900ce09a432380e10d42032c63c8caf037632c20c7c11b00ca006c005806900ce063c134864701c21a840658c79196606dc6584e4b8d1601940348e4b0d1609e40328069031e074a729c2690d41392e0f981d09c9314b42924e47884237b271dc2791c753236032806900ce32340908cb09c8b142c71dc06500d238ea71fc06b00ce38f61d18439081138ee0f981d29c73136c71c4ddb9bb6186a2a0c541048138e612084f30a8315043064bad89a22eb271bc06b00ce38ae1d184069c4f006c07d4bdd84f22f72712c50b0571128e25184a9079d05760ae815f09992f165e28281011914d60a585349c470ca4197840f179d386e04f81c5011d0c1e1b383069c33116c22f899a96ab2d5417d4e0f9c460fe2662c1db03be33126fec2cf060537be014833500e537061fa831e9b5f3aec1b84da99d22154a038ce9d00e1364671480f49acb14dc2a34bf18a5614825f7c1f904f202040e94bed857e0af46b24beb87b20d941834bcb86be2f2a5f4ccad07b232a2118c21304fe08c25f3c28d1c1d2f8620e808902712f760f982b897a7104c2864bd189aa39f25e7c3a3080503ae05c811281cb03ac00680e497970b2c18142f18112075a174c2e900220bc25e2c0a1011d2f061a282c505d52efe1ce83c4977313b41f14bb184120a2c1204bad84ee1432119c21304652eae2cc858709652e9e2108402974714bc28645cf8b9e16625cecdef0bbd2e5e2988e24972b036c1e24b91894e13ca5c7c3b1018e04e25c6c39d08012e2625e8400970f123c04d8b83870611625c0c0dd04692df6068812296f7082c13a42b183e60ac25bac59916df18142794b6b86b62d9e1c1809a96cb0e2c1fe4b638a160d325b0c40f080d2d7e023808c96bb0cac19782c51b652d6e72885aa8b03160402e4b59882e04e25aac58100b52d4e2058415022e0034046403d807a02325a8c0bf01f510de21b83a308012d3e05f8112960f01c45838144969b031408940f3847603ca5a4c035067a01d259fc46109992cf6268850c9677106c28642cd859e0b342664b3981c608be13f822e966f10541a64b3381ce106c09a4b2f886a14ac596c48f0a412cae109822e964f13a429584330a492c960148311067a2c8602d8e9d00e52c760148058963310642864b1585020752588c1450afa14e2587c2bd05f52c2e0288e74961305140398b079ca215e2580c2c905dd2b1e12a824f09992b0e2ad8552957f39a40a249f3841609ba4f5c33d00e5185e1ac83848c23126c286460f839a1432155c2ab0a19181e16182ea8bff00840b9456d81ea15b408840ab81ae02ac29c45fd858609b22fdce6700b917de29d85828bb3147c14c44af8bb212ba2aac0b10aa61554720857d01e6050c11c829f052917d6733805e8be70b0c17742c985920b1c26645f180b2389c4f5425f8a5613a4219852084af095c25f825e8bdb00fc03145eb802636ba2ebc6070bf5) (q (ReplayFast.packedGroup 6 0x274a1c8c69f00aa013c60586df19c60c440278055181601446548ce5020e014c660864507220fac31a84330c9237d430185cd076d0e461f286390c7e136427786030c0217bc2ea84a3079e119c1c88393005a052c6b28eac8dbf015434f8ce508a202cc34f836b0132024c1c286e90dd61bb426b84ef0c1218042d985d506260b5c16f86d908320f141c3839b1bfe1b7a34fcc2d01661a7c648830f00a232ac4e9c1070c791a7e616830d061e014434f84511b46014c661864503d2079c6748cd919b51a7e0288ce7195a338422a81070c860d044e98cb70d3e10041dc868893a70cc41a48c83023e274a616c04f180e308602780531806076c0cd8c04853713bc29d86008167013c22481b901660a6c606804f00a6127c24a8cc518090a6e22481c3016606e402a804f053631bc5918c5707de0f04308805300aa013c61c80150012005c11580e1050206bc0f08c448d33005400485310a1a2eb413d80e085370a6c05981b90d3230840f48c2c9843013c610804f092a065c6174c2d80a6013c0cb8c269843065c6164699837202cc029804f18b230d424f81db188d199e029804f1d8230da14dc0b31842070c24a849f07de133c1e0861119fe014c027801500120384140866709ea180c2c286990536013c23486b783b6314234cc69909661ada67fc16100a6013c11581a0999b005400480e701c61a4626886908b6b13d418b85b50c15308602781b918b217c62f8819b189917c6027805303b630ea059c1b900a630846668ec107de0f0467f80b3061a17c4695cd4d0336076c6b045f1899e070c02980150012005c24a849f0c2208ac0708281035e17c46a881df1a7117c60ed81e11ab102ce1f783c107da0f1c01684cf038601540298051002a0024059849f0c2208ac070864b024e08e405a8cf31a2a041c2f840b580aa014405a81db19f102d608381db0be23462059c05500a2343408386451d5a13d42a286010abe18fc3208ebf08b6135c05980b50a7533fe61081b919fe0c340cb8d2580aa014c6988d27093e076c6964cff999a3b040dc8cff032e308267fc0531a5e349424f81db1a5533666cf851f0c91333e2c28226999b30840dc8cbd992232f402981db198532f60cd8ccc9923125424f8c9100a6331465e4c9183d2076c6674c218372014c6108cd718ef32fc24a81e919b130860288c211c4e0c341f78c3f878630960838cfe984306e460fc645183717a427a4c0f9af630061868d7497d304ac0454ac3878e0f9a4e9c0291b5201ca4abc12115851be608986f38242047464846c18a521432321c01900120bb20dcc1b907d9125e26c84f50a1a180c300822b0b0a17543138223095a0f3a0dcc497062206e402a80510c5e190c76086a7820e3412321c1b9092e18bc02886338212041c5f4462f8c8618fa24ec4d50a25125e02781b905ff01540298c3903d2076c6398497189508ee044835483730fb41b6830f037214c4249849d0a0614a437986f905fe08ec31942ff80a6013c14dcc3f03be30ca11dc3a3078e0fc4028804f04760ffc3178c1f05fe306a11dc05500a2013c63b83e308d213b414d823b0d4d18be1f783c30c5d0bfe16082ff13a60c7a317c6c10c5e191432484f50c02366c31582891c0d1b06027810303d2303a319c30b061e0db41b5804f18d20ffc1a6863302821b0237cc30f061606e4281852909261bcc04c8053009e255c2228c010df230da600c3c707e21a241e18c0103d201440278c1f184a15b46074c0180a601440278c11184215b4601495798d2100c5e783b907cd1bce04c8053009e110c61e81e918ed06e6185830f0132013c0dc8c5518d20fbc3798443009e014c61b81e718be147c37cc1e918d51bce0278b1f18d2014c61b81c3081a0fb421c81e718be143415282988d770b0418f469f802a384a344c01900120bba094c129022506e600c800905de070c0dc468583361282325c22b04f609aa0e1c099009e13dc27c844312ad06e61df8e83061e133c02780170a1a192c14081af0336065c0dc866d038606f4620466d8d0611e434246678d121a7c0b286f28373013c615804f002e0a040d78c290372180c27a86bb0d1206a437c41b9809e005c14081af185209fc2c281b90cce1bf43364bf38b0a0882325c3c3077e192c5f986618cbe11e43304bf3827e04f4317468d8d1a13d2325c4cf0a1a024c0278015001209e413d808b0226192c5fa8bf3023e30025fac121023a2fd2325c64b0902197a741c30f1d03014c0278e7718692b0e0398ac301ad39de0f481db18ba125c6234e6b9ae2315a732c40f1759302602a8c09061e0c4466e4c0980aa013c605830b18113926028804f1c9135c618783111ae1394e2a28e2f05f5392660e8c0700a2013c60bc103182d319600a800901c609fc0734c1d820e0424653423b80a2013c60e823b18c9391e2d1861c97c30a045f04e3f8b0a088a321c4790c8518c6365863102821afa6d1c107021232aa348c27f1b45193e32786909c6f10442864e2780aa01440278d01020e315a6ecc6410c620be431c44af89c612bc6ff4dbd80a6014414982568b5f033c70140038a9616bc18780029af30dbc2fdc5fb0b85356e1b38302965b14a45964cb5812a147c2484327858a0c9a291c4eb0a4503de05880f699670e94646c2d3099931f605d800f042a0382599c40f0646) (ReplayFast.packedGroup 6 0x2cc261822d05fe2e8a311c04f18123032261c42101320154028804f0032005426184b909f215744f18e1507c60f2c2f586dc889f013c00a800909a2133c0738b0285ff014402782ff0627066c0ed8c1485ff065c1e582ff184208ac09586ec85ff076c0cd804f002e30146248c2b17fa1b0c18981af05fd0c4e33c83e50cea0b7c341422d816a0e44059805500a601440278c39186a30446018c3707960c2c61d845508ae08b463286c3032e0f9433f819b0cf2113c619422d809e014c58685a90a1902d6059842100aa014c0288013045a0c4c18880b51a8233046798d5316f21a7c1c68457020e143402980550d86065c33f819b0c46349c64a81c11a7502d6189802f045a004c02a80510dde1c7c224845508ae02d466a8d01176e143432586ed04fa1c0433f86891a36047c65046ed802a0024070464b80a20154680811b0d1102d622b84550dda004c00a80090c4e143411580e10336049c325823901691c7e377822d0166015438f849503d235fa38fc6ed0026108434f46ef86260c4411680551af6066c0ed8d668d13041c320cabf00b10e3600a80090782038c20b83ee80eb070403a4313845a0e4405983130c82015466e80511a0a1084083838d078e0fac1e086498a5e1162320c0551b120144682844b13a50c4e1c8822d00aa0144682810706d60c4c2d986450c1213d2116c39100a20c341168c25061e0c341c880531a5619041be86488c8308b4187830d00260e44059842100a2190434481071a0e1a7e37783ec8c830144612422d861e0c341c8805500a61a7c0598391061a0c3c32486410796108431c871f06fa08b466f471f80a61a24695863900261bbe313805500a20fbc1dd83c107c61a6430884ed076708ac135438d8c7211241f286450c6a13d430185cd07660e341c580f50db310ac2ce85668c830144683805100a633c424a8d0b08d21902324c6491bb20e44186830f00a601440838d0719e212540f48d0a8d3f303c69f81db093e3572324c30f061a0e4432486899922337a324c0b308420c3c18680130722015402980510d12341c6a6822d07de0eec1f184e9020e19140f386d90c9108b6187830d072201446838d75002a002422483e501c6039c08d822d020e1a7a344c6270132024c1c2845507ca31943084391803200242f88391197a1a221c8c391061e308434443918d120e44376c05300aa33040ed819b19950e4602a804f0dfe006400483c305d60e442978ec08dd306a46c946898032002417786890786014c63b468980aa013c34483c3180e33541878cd68dbf14fc1d746d983d2367a361c015001209f414080e08d6f01540298d27192a00b40e08da916951a9e20a82ea8d2b044c611467f812600245f444a3809e128c2de462b80a6013c0ed81d91861113e0278017036606bc2278bf7036a2fea24bc4db1cae379a227c1b7038230a217fc1bb1881070e00c8009099e0bba059c1c3009e02cc17f845118b6013c227819b189d113e027805303b630f21c8c3c319990bfe0598053009e0bfc62d8c3d0336076c62742ff8722070c05982ff089e114c24b830b009e0064004867f0c56061434a8c548cff014c0278019001216a434a8c368ac7158c2d8462b809e005c31581b103c216c2315c6270a1a07843154627802a002426886268c57013c00a8009002e08ac63280e107860a040d78c428c4f133c07344a38132013c00c89e3034f069c38f44978166014c0278c3b18b2066c0ed8c4c85ff02cc02782fe879f076c0cd8c4a8167070c1c880b300aa014c02884a306220c3431384cf07ca104c24b8d8f1aa6343408386450c72136427786011b3617541e7838f0c7610c432481e70a2d125e009805500a2114422b8d7d1a1e041c32284970c71189e186831105ae004c02a862708a2115422b8be30d4d189e02a8051002a00246078d0d01ce038c116811b020e199c69844a3838602cc1c8867f08a6114400980550032002425186951ae235d2251c391038602cc33f8453089e128c00986b7099e0f9431c864509b2143411586271caa18aa35bc013002a00246328b3d01cd1a7e3338d2e8d2b0f0c34a467f8946015400a80090cfe362c6be83c301ce038c116811b0cce34ca33fc053061e19fc22a84570d3e0f0c6bb8d4f03b61ace0cd8d628d3f004c34f8bd90d4f3194286469f802600640048695999a0baa33fcd8d07861a22333cabf1d59128e00c8009094617c61e182ee8947015402884a3061e1a9a251c67f08a2041c68441c3872202cc02881c30dda128c37584d709de180c2f785f1061e0c3433383ef187e18f2333c0511d820fbc31e84cf0782199c33fc1071a0d199e00a80090c2208ac374869501c2116c33f84668be302cc37686eb09ae13bc30185850946070c1c88053009e1a7c76083ef099e0f04333830b0be230ec308822b0d2a12cc35945f1861611a42f8804f18ea127c35b45f1809e12542f84667809e199c0cd81db18911a7e05986ed0dd6135c27786030b9a128c1c88053009e30d42348c5d092a31641858c5507860edc36c44a387de0e441e084cf01661ba431e8e270dda070c00a8009032e066c37584d708b613bc30486010b92366c23584850d321b0c25186ef0a521284286836b0456349434a80e10cff0594140867e8947145c14486b287230e4434f8055009e302c0288ca90166)))) (q (q (ReplayFast.packedGroup 6 0x14c6954187899e0fba009c0b30292031c04c809300260fb41c283b307dd05de20c83c4802702cc00a8105016a0c340158149015a03cc029844908a205dc6a781db002608b20bbc4490166005408280b5061a02b41e58bc902ee159c31a859d0c8a061c21540158166040c00a4317896a12c41f14015829202cc18b83ed07de031c049804f002a00241cd83c508361064206861f022e02345fa43178c8a02d46ec8149016602b405a83e50c6a13d430185cd062e0c2c17a83c70892013c31d842f18d21b645e4431789ea18242d983e50c6a0c5c16f863e829302cc16b8149020619142da80b3020602b4015838d068e0fb21c6c0b3020602d41c683e51bb10e36059802b020602b41f58347878e364217ac38b075d06e62a185128293006400482ed0166040c0dc83310292070e018838c829302cc08180f30c8a06e431e80b5061e02b400c800905de05dc17a83cb079a13bc30685a3032e155401b81c3068e14d42bb81e7054605221a3c053009e124a0e1c4690386014c027801703b616a45fc8c3d08a614341a3862a8aab014c0278c270336076c6154493833630ca22bc1450afe171c1b9434b87fe045a1a3c1c9035d08b6056822d1c8215ec0a2812103363262009c013025238a4116cbc90d6504a60e18128830f13d41c586de81e702cc0638e4901e505de1f2863881e703cc74041298132024c0048349070a2f1429784690a1903ce059802b00b204a4079414f82e60682094c129016601442a2855f0a8e02d4187802b00a6340c6a28187015a03d417a81770a6d04a605980510386151c72880b5061e00ac04c809302520e1431e8331069208b40a78421183d08b62618c888253152c2be804f030a02cc028844908ae1154228850d029e0514090811d191204a4675414f816602b42a2855f0a8e00ac05a80531d7e061c17a83cb0a6e05dc6a340f3816a0c341878d7500aa013c24a849f0cde077c6ae40b581e6053c05a80b3021200ac02a8051068e3434056822c868f02d40598109005619040dcc449037108b602c86890a8a151c224855f0ab23afc06b83c707560fa20a7c015023602cc089814e839b103c1a8414f823a01540298d151a36066c0ed8d188253005409440f3816a02cc084802b0132024c02a8015029e0e1419881cd045a0d2c3258493083210742078347022e1bcc32c862300aa01446528d051a3e130c05685550aa6360c72080f28c97031c02a80510a0e070c5a18bd5166a04e4056812112ae188e16f865e86970264049838500aa0d2c249849f03b62e82249c055009e1bfc308422d8132024c1c280b500aa013c37f80b300a62de41168c9506961842116c05100aa014c67980ad0132024c1c28331021200ac26189570aa60eac7208ac31d7d073604c8093029e0e1419880b50166042402a8053039a127c1168d411a76065c35b422d893e0424015805500b2151c72884c303b6326a0e6c0990126053c1c280b5016604240158009002e0d241a180590a8a08b40e6808b04fe05ca116c49f005601540298495045a076c0ef8d54845b015402980511a7633e46af8d2d015a2fb429a414f816a02cc084802b045a053a1c8c4550c9508b6748857a829f112405a80b30212015400a814502361be408e811b01260054004808d082a0d241a1814f045a045c0498009011a0d0c20a8055009e1bfc1c884b508a210021c8c0930012023420a864a845b015402786ff16ae192a0a7c09302360024045811d021200ac02a805300a200540e481cd022634846888d171a3e345467682bf1d5a02b40a78546816b015402780b318ae02d41c88449009e01540288c19015a040c07a8e410af6159c2ce8b230dfe024c00a8145045a046c090811d17fe308c08b8b5307e21434229842b18e10e46027805500a2306405980b5015a040c07a8e410af615842498c6f03720e440a241b9889606e2249c04f00aa026404983850926188c018803917fe0d24633462386623944027805500a2306405680531872130c5ff834918ce0d0c3118c6d188a0afc0a7462381260024045805300aa013c61c81c50ce9130e090807289270cc4728804f00aa014460c80ad00a630e4063801702362f842498bff06920d0c6338c6d00720afc0a781af1889053e0a78536892700c403944698032002420986a6816b013c02a80b300a2306408180b5078e0fac209852f0166013c02a8c57016a11241168b230dfe1432116c04f00aa014460c80ad00a630e423481450af639040c380f3047208b2234c055009e0e4600a811b023a1a521c6c12116110bfe0188956845b31841528294816b0f1c1f640b380aa013c0598421072202d411682ff071a11a437f869f181511a6261809901260e14210869f089f0fbc1e7c3ed076710641cd83c4871b02d474042ff816a0e4402a804f05fe315c62a830b18b10bfe1c880b50c4608b4059842100aa014c028804f089e0fbc1f6838d07760f8c25c84ed05fe0ecc63981e918710ece1c880b50c46113c1c680b308420154028822d07da0fbc1dd83e3097213b417f8053009e0ecc185844b186e31ac23486ea8767014c0278c3b03d231d217fc4930d320ecc286422d845a02d417f804f1ced0bfe11680b500aa013c17f83ce8ceb076c625464b88ae143217fc391016a0bfc00a800908aa104c20b80e30c450bfe1c880b5089e) (q (ReplayFast.packedGroup 6 0x139c1c7831d085233942db83f699e325ac3b880f1146133b61998d78860b0b0c1824ce588523392675c269172d33a622e8c6c99cf0a2c1514ce5871e3732655c095088d2e1e2958417170e1482554c38b071e2aa21bbc37f06ee026a2f3c5e7195522be23f88ae99c714c46ea82b8971f0b941e2461b8a623a1a0b8c595171e186a0b5c16b02e2009a670c47d1489337e463847d15e933762d2854e99b7120423c88cc98db136c6364cd9890211e445e4cd78baa180266ac4df071e10a47078516810b021400a4ccd8412033c1114c6598ca2bda665c20909ce175a662c10b0265167616f82f4800f16740034cb1819e32c2222c0950889179e1b0832a86db2a9416d836d0bce0bd2533c047026d1a661c784231b9d137626e8a66872f0d8419443958b96135c34c40ab872a0e5c05545e98bd213ca661c20909b608fa660c38106a1268e26a84db09ae268a65ec39b17d132de04a843e995b019c03281369957370c07d83e299530a142924bd997b20d4a60ac2c5065122b64568c1499370e1c2568c9a86cf10a424e426d86ce09b2652c0c71c0932862138128993737e41e24c99858a0cb22dbc5b70bbd325626a84db134d3246021808a991b11fc4c04c8b910618b43964c8989022262643c36d0899124e10480cb0926048a642c45f18a125fe23d897e9907013402483c48a7b14f42784c77890a07b42504c758bd237d2562c389158931ce20e8e0c98e3033c1d84c6f88fe2a5a633c35718cd31b6104829a98d711ec54a4c69819e18d2633c37d0655319623e88c898b703343a44c57884e144a628c2f909e618242e4846a987f11e461f4c4f8412139429d4c47988e313c2408ab4989f11f4623c8b108f222ca620c86908fa1f4a619cc3308f23102619cc3310c1311624088cc988705945f6cbed1b2d310624087d0987f11f444b4c3d88f230ce23e87ce9863080405a4c2f86fa1162616cc25185721e4614c4811281309e101809a984b11e423e887698470dac610c4850941307e0b28a9f84120882168c2d1191922b623d847d115922a64548a9f090222ae23f88aa953f23142418a9e983312f42014c15919a120c55248a988f611e423e88a8808b01140464c1388f611e45464c1183da073a345c0d10c6b1a2c31a4bff97fe2bd25fecbfd10c1303e23d84791541303616984608de7034434586f298170d5c1b184a098130d5c1944c05924611ec4a043b59bee0ed2601c47f14392ffe23f8aa497fb11fc4194a1988f628625fbcbf7124b250423f892497f70b2c1af832897f311e423d883097ef11ec23c892297eb11e457546cb80261b2a5f6c2091d292fa627b84e909992f9e09f813b0f4d1a0e13c86828de71bcc2794be39bf613d232cc659102d2f66197837906a92f1609f8716972b10641738b94971f13545b7425784ce095a5bcc0130da11afe00986be82af04340ab4b7582162dea5b2c0230022039a5a9c08905022ac655884f496132c2455d4b4b8412089259ec4d5166b033c73e4b0988f22ada581c47915bd2bf60fb81d68a2b138414585149587031c08581369563107430185cd171d1be61be852f0df128ee2a884a093c314b4290415b82b627ca4e9c2891bea37744f949579d1212ca2fbc2090bee379a38fc0bf022d18d627986030b0a173431a47059d2a13d2380ccb3065d1bee06880cf0e351be60fb84a08de7333c30146ef87162d946ef83ae8ddb2bbc2128ae48dd711e44b446df88f2289236ec47914751ade0668e7c8d6712c428646ad86f20d8c05a467f871219fa353c1f903ad1a7e5bd815b0df91a6622f853a8d2b0a244fd468985be371a341c1f303ad19fe26c8e108cf307ec05a467589aa2dd2337c2891cc5197e009868e8cb304f43b6464b80261b1a322c479144d19060a087048c7f06c401081128c7b07d40eb463b955e11e45584639927a11e449f46359bee0ec2315c94308f22522311c4791205187e25186988bfb105c37d45b589c22f9a2b8c0a50bd901d601980748acf133c3564099813e0262261c031098508ee20e823a8aab14c45ee4543817e16b229fc28b1bd9128e02784a300a614d60ed85a888a714b422944e386560ca41ce82c507890d961b283d90bf9124e2b8822288d314fc6cc44538526148a1e6c4cb04b90e361b4851f08850d1e21c8bce862714ac292422d89c6136426f8afc838b13b418241b992262974068882680b300a402c403d813a00f20a4c39d080504a626a81b881e70b0c4f040b58a621282038c2bf06660c7a02cc07100b102ce20b8281174502660e280470115024e0208062802f116c14d4015883a04e2009c01301e602d40298051009e00541868312802b03cc0a48051009e004c05a80b300a6005c00a8c1103c206c4609401580a20c3c049822d00a20052049c34700a2013c2ae81290132024c1c28331092a0424015805300a201642a38e51098632140f48c8a868f014402984528293004c07980b5016605241a3830d00a601441c683cd08a733c40cd81db19ed0f36028804f0aba014c0948c850336076c643438d821200ac22481210c810d1e00980f3009e01441a34313862630420a4c0510026013c0a480f3068f066c60a805303b630420a4c013016a014418780f3029208b60cd8cfa8293004c02880b5061e005602981db19e9004e07980b5002a0c3418781490026) (ReplayFast.packedGroup 6 0x4e20f8c5290136358c0f88b2c991f11fc49347258e4a1cac2418788915f12044574725890211fc3924703991e1c0a75cc39b1d713b260fb8ec8991f1204358464d991e193234ac695148d1d9e512828913b51d5e3a587670ee91d2e3a58756958b340c56247cb9b2e267a393ca2910360344484471d973a1e6a381c7030e3a1f2c06787c08e3b032c06688748e071c9c38180d10e3917ee2fd8ee89783011c2678bc081d3012c0744ee986660dc2773ccbb03a93a5e74b83709d7f011c75f4d19858a0bba62dc00505f51d3638a883d019e1fa23a5c74b0e992e7637d8c5b0fdd0fde1c58b9d07ed277e1458d18931326244ef82871455137626f84dc9dcb2eb413d80e49dc7120443f468788f212043434cad81ba09fc20d8cac8de311fc23d86f09dc30e2c06683b09bbb365c6ee8d929dbf0194033841b1d0d3b7620b8d76962b01940348b149977002c00e8cba9db714c45d64cbb83ee05ca0ddc1bb036e32ea082c10519a13b6631082949daf06a43394ed5823e0512769c2790561063e133818e9d9f397c6d44ecd804a008c10e4b6180460ea40898b609d97075404f808c9d9309f40b681ce9d8f133c1f54bf38bde2fcc25584669d8b119c25582208f1b11fc3c64a5388fe294a5d7c1e903b62eba761c34916bd3b0623c8828887b10f45964ebf899e17ca75ec841019e1fb275ccd5b07c53ad60d4827498230a1c6c982a303463042759c07d03ad2cee267828116753ac61ec83009d5f14b413c829305613ab60758b60828f112c0a34c67899e13e4633449d884a1272755c40b082e045a754c50b03a53a9e68d82c5021d3a8e146820d04dd02f605c80bd08053a7620d83c4965709945954b3786fa2cda647c121191d3a6625683d2991f04746474e9380420382748c0b101e93a2e68080e09d1302c40884e8784f604d2193c36107fe0c9a740c3411d013a0e014805a9d030d5c60a4e7782262096006882494830834138482580460bb2411c82d104a109441140bf817e03f242ec00d00c51c6e38d8a410eea04f440e471b8e36217409d87ae8e37050409f871a9cd30b141cb4e6584f207cc0e74e63848e068272bc40b0862100a71fc0cf1c7d3926206834691131bf44444e299ace22222f1c04d02e508c606e82308a27135c2438512885710ac088856b0bc5098e13b82629c4f121433c4e1590aa384623c885884c7098c5954e0f84f207ec29882b49c1b13e47324ddb809a349a607c4e11bb637b25ffcc0f17fd380616082fa9bff02942288d0c829310340a44dfb8a5a37e613d84cf167537de29485249bbf137c6ed85949bb30a1c6d446bd841a1af21c9c0ad07260f420bcc17908d918c600986309b9f03446f34dcd841235926d4c20b04e1050e0a18e6900b5368e0858e789b2309ec0894d8d81a20eda6bacd411ab30f2c6a34cff899212ec12e4ceb841614ea633c40d0a19305e0d181ce96df02340eb4b5598ce2d724d2c15d0361263e0818d208d6f022467f46a984ee33aa2efc5330d0115d62058c168acb02dc07e44698622083e017805a8007041c001830f0aca3afc002800116a901be0fc809a800f1aa42d78993134a14ac4ae8007130e104c1f28459131e108403785df071e0fe408687f9041e0a0418dc883042312044cd420f899e35d2037c4d916dd001e4ae86a90b5e264c3aa852b0a1e11241c58469131e2c9c219828508b21a0420a87f913020334086897907620b6c2e585d30dde176c72f857506360fe41388123085a0844107806f000d16be295840b1ab111a64d284d912ba1d5429584f708d225ac6c686b719621fe447084d11c0111a61c487550a5613dc23483b10b5e033447087f909a209dc20b850c88d311a44d24cb18b5e082c6584d8f809637140714d8d882e2d9e09d87f88d530dec35586a916cd362e1c7810d07f1362606884b29afb09f42864d799baa1282175c04b05d535de2958d7589ee14326b3c20b1acb032c7024d63891e026a6b0c3230801357629584f717a5356621884589aaf10946f646a780fa1a9a6aac06500d60d4a6a8c06700d6101a6a7c27b172d060e0c1826084b7132425d825a9a7709ec5ac474b85121d2a569c04b01cd2b165628a5085ab0e9416a405980b2314a116c22d15a534e668884a0983b06c40ea4c17885e2f3a603cc1d182e301a699cd09021d34c60da82a29a5306d44f946739aae19cc6944d2780d6349a696c4f91a5934be14482709a5b343c351c3a30d4527ae01a89ea9a5705440d74d27858a009a692c4210c29348605680f49a3f07ec0d881ce90f723d443d45639c42158a68dc9e3021d313607e825c87e7165c2fc83f304e12ec62708bb0958b281414389a8955b31346b0830d1acd2aa65548ac515593426605832a8a8313542a08df49a07340c6844d198512253a68bc02b00b5345612e80c38186133247ac8f50352252210bc215042e009a687c2191a1d344604a849099af335c6ff4d0f8436009a686c35b0709342e2c9810e9a1326e4146896c846f037411b4d0789da0e9c10d84cc9747105c5d1466581121992682c28904dd1d9e14387669a070a2c144895e9a0302ec05e84cc99ff10741a9415b8dfa0a240ad4cfb8dae37d267cc07d026917f604d807d0bf92b4e26b8ad299ef01f40e94cf5850201f40fc81d299e70ea419443219b6a2d741908db88b6f))) (q (q (ReplayFast.packedGroup 6 0x142c36180c7039a13b44a08d5104fa142406a867b1e2610843518d2d040e021c11183550b12162c1b585e50c1a113427a8aee839b09f413c826b04f2141410e8297072e0eac5b283a3078e0a0428581f51d5a1004203817707b22d3c0e68c070e960bfc67e8d6b18a60d240018d6c839b091c2a481cc843b10e42748f1083eb09e41cb82810a16315c1d58b650746141410e817713de0d141a082ff180e018c0fa8d3890b333440818cfc85ff0a5c3a58cd119fa327405682fe843b0a04285821d179e02f4089421d87460a0413e850909fe0f6c7898d01099a31f410e48359ba6341a1cbc3a30502142c41a80c7078a321c28583a3106a031c1e28281058a0e5c1d180c7078a0b14176800d02262f3a41ac83507b22fec49648358a1609e413e828116ca2e3c1f28835143e216462b83a317722a6c1e28bd31e120e5a54dc50b05020e8c54d8c87904a2b9254dc50b04f209f41408b6518ae2e3c1f28835143e21641d18e691771287e51088fb12ae26b242cc8590fbe04fc490485990b2273c09f880090b3082c4ab8e0509b6260a41ac835143e04fc54d47ab8d3a28f442c813b0f5519be0b0866e8dc31b842004c67851218521a3c3a3068e2d345f44c2b98ae19ea5b2cb65050209f423d847f1855315e1ee8b4f179d30a6614893c9857218406a8af50d162ad25b2c28104fa09e42858b64974f042c5d34b6586620f945b2871b171f0e8c21c8e4909d224b45a78bfb07c52d961f2847f16c213545c68b6508422f3c0858b8f1853240c0a08740971f11fc6fa86030b2e2e3c5e28809027a1d825e2c2891b512e3e23f8658971b27d442a893d1ace1e9a5b2c47f0c2a37d430585e516ca321c1448a0c96cb11fc4e28c8713e92d865238b0395d605043da44b7897e12dc26284cb134903fe06080fe91ef381447b4ae58226101a2cac28d0b29262e23c898a95b72c0c572494b88f229e24a4cad708f22b6a4a3c4df18ad25061928b608d4f09ec353493f8a6238aa49cc419171d24d61338eae82ab05542f1405d80520172496c40d171910f6274843c922b0284761490784363452479c4d918a1005e26b801691c3137c67246a389f21a8a116c4d504591b6636c8d2090f301246f842ad808e0b141a282ec854f0a9c156850c879b12f41e647eb9cd635ea3a2c2c305d91a7634e813d0282206234ecbc50ee11a6e3d984810e59035606a8907122a335c49f4389850e3c62184c26716c90a6e30185971481035648a893f01aa1fac09e874481ab14c448a893f04f603542108309126a109c211894b127219f44a388e11282116c2728c67129224b44798389041a0a6a184c0d50a62245449f83091296109449c8c2910f238ac1f743098d361a741848c2a81ab30ac34e869b01aa24d418489491bbe0f461428e0e861309ec274843d07a2026a06ac11b0a620a7c18482851292377c27b8c2b167603544964ddf8c2a252a1e8c6a71c6233d21c9c0f11bbd0c2613d85311d1d03561c484d909e6180c30085cd0baa380c6e383d1072600e408180d50ab60c22360c4f70d813c6e13d853118cd377e146820d1bbd3c6610684089c8f137c1448e9b1c8e145a72dc4151aed33160638cc4924b0c041a64915922a249266bc1410e892b062678ac0924b2494617c52f082a30ba48ac4510a5e245425081f7185524564a48421090a2454094894a922b10c42198939126a251c1c789490842396c66b89149e2f116c2354f1581020c8272dcdf5129610cc6cc8934856309e429882b09c6f0ba417780471b69322623c8c88903b28ac068881c9b8b13ac626492b878624aa2f8c04b0be10b3676682cc99c713e471b40e780960f0c6e280e6820f33bc0838c34913f11e444f46e5850a1b92607c20d0bf115b660786190b0a165c259856d1a5d187e14485948bb337542988c7e871b0da428f838d1e2a176413d861f00ce396c671462783fe0ae22e7c5cf1b51187e1c685d904f604e41c686270c3d3c567438298871b104420b838c9e273c242308dd3001e038272cc4d71cb12d9629682b2865f0d84197492b80962d94177490f801e0084071479592262434170890e8e9b1d343ca80cd01a21d0a3cac795019624aa580c04716013c4614a85249e1f0a1c1468a129ca7394c77c4f0d826a010c0994f0b88fe11ec57b4e2b84f2319a5e9c0eb1c552bf605c811695c7010c04649a99a0626a256cc52f1b412b062978bd2952f11fc23c8a96955705bc57e49ef85ce05da372c1a304dd129626b84d5094a2b8a371c27d02da2caa253c35506a20cbe162832e894b135c56c84d709b22b0421989ef164e0a141f28aab0dc61b9425384d3094a2e1c42684f50c06165c2e68271023a0ec2784c02300220382783c0cd019e1f8a782ce850e893c0e0688e09076d3c0627c840f1afb13446be4b8184fe2e0277fc47913ed1506146820d01e2150271fce79051a042c5d386149903082471f86031b311d5e050808a8e971d2c3ab828b051a1d6263fc27b056931ee63d8c8103b6066c63f442d889610b277ec02f0622017277dc3d9060d17ee01785fa9df30c3c02e45fb862217ea6bcc5311af13bde1618d5a9ceb029c73a4ef5865e0ca420784029de7171c1ba4ef18a9a171c4ca4eef8b8e0dba776c30b161d3bae1e582fc818703040614c7b98f6062c6404bab975636a2596c28100fa) (ReplayFast.packedGroup 6 0x32419783fb900e0504384432f84f209f414081f505360324197813f11d90cbe13c827d050207d414d80c9019604fc3af429b8ffa2394065875883eb05dc13c82810b0e09f40fa829b102a1f6c1c58bed18da118c40b429b81a223fc086838b041a136c27986030b2e303c13a847301a907d6064817704f20a042c384db04fa142c28284f30c06177414d8c0f03ea288c409810d07fa11c451341f58a1609e413e84db050203242c3850502ee08341cd81f50ee203546b2881885370e1c0fa869d147907d6063823909b611e440b84f30c0617742cb820d05360474142828d04ea11d419781f5144613a4292842107f50cbe1e2826b0e3613a4292832f022a347214dc20d09b6172c279811d0535172e71c81030e1508fe0f0823e8b0f0a1c6cb86030c1a165c2d18d9303b20a8a1d8c06503a10bfe5ce871d1086032c498428f88f20352139c0d101a507d651c890b14562074069416f82d205bc01340c982ee0a0413e83e5051e03240fa827305fe21442f2884101a6203217fc3af05fe200a1d7c4d509e618342d182d985123a6c0ef8d9e84e71f8c3f687e10fb21f7426a8c6709e6108430185cd05ea0b6c61787de83eb0324147827d07ca05dc14081f502761cf43998747021a135414484f31b3e180c2cb81e504e507d609d82d90bca03440fa821d021a1e4216cc2d90f32255c3ae42d98c6a1e943b28647041604342e58e5f1a5d032614783e502ee0a0413e850b0a0a032416c83af01a218d41d884e908661494142813b0f4a1d94323810d0b9d0ec609d87be875f0ebc1428b2702761e6a1d7c13b0f221e643ae810d1b5216642c38605076212ca16cc2d902761cea16cc5d10c9e2e74066862909d210cc292873d0e661cdc142810d05b20e2c1d786ef0b96397c13984751e090b6616d82d90e71174614586c309d210cc29282850ba204ec3a345d18ba204ec39e45d18c8e04342e585d11cbe182c5c8827081930f940bb828104fa142c282866101921f8c3f787ed0fc21f7421986511cfa135c3f446518fc20ec432886030b9a0bd416d87df05b30ddc22c40c984fa0a04330828f07ca05dc28585050192210c40188410cb613a421985210a4a082c14282d90cea13cc301860d0b0a165c2d1822104de0a8c0b081a303da11640e8835d0142026a33ac4d70e990b6672a84d71079032622480c910a21c3c40284a51e0e3952064c0c905fe2032064c0d301921792069ce090c8d032610584490c6a1bec06980cf019213a421985250e1a0a141d886030b0a173411082f505b2165c137814d16210ec6705874c851f0f940bb828104fa09e414783b11026206c3ed8c690e150ec61f285050cea0ec43458a230ed228ac4d780cb09d210cc292820b021a12cc1428e608ceb0f9447f890b11fa239439a838b09d210cc292810d1dc20a142e585db1cbe0ff4139847501a90ec61f28505146e28a42f28a511372191c27484330a4a04342e582851d9d0a3e13c827d050219d414788ff11fa242439a80cd17a10a3e33a83b1146e28a44dc8773021a0a3c77043b18cea135436c876b0ed21d64086838b01a20ec4147c5cb1cbe0a3c6d446d98196395431a89ae8ceb2054409881b0fb62cf438545e58bca3af406680cb125d17963cc871901a21d1a2c8cb4d1bae044a2b6c77b08f21df2270c47914bd113623c879682ef15b40bb439788f22a9a11ec47913a9087633a8bc4839b24f43f3813f120505de0bb83a30502142c5e78b4f17722f2c200417784f2141410e8177050209f413c823d072e11340e6828705121fec4c480d10c6a26a20e6c27904fa0a040bb82970a16315c1f883c7039a1124217826b01ca216467e8d6f0db233420e6c27905021c6c226839704f209f41408177047a0e8c1f883c70a16138409f81410b2236a4085840308420734383459184f209f41408177047a113410583970e0e166c30e85990b2237240f4851489c3082c1f883c709c207342108bcf021637642cc85870b22088c5d881030db113863fa813b0ea111361cb827904fa0a040bb823d052e138447182890fae2364072826b089a1cc2270c39704f209f41408177047a179427087ef0d8704ec3a445e5872e09e413e828102ee08f4143829701ca1d1c3f685e5125d0e5e13c827d072e242413e8279072e234c485828102ee08f4270c4e1051a142c30a84f30842180c5e785971b451796135844d819a33421cbc27904fa0a040bb823d0746142c1cb827904fa0a040bb823d0ada2944681844c8adb05dc21783ee8a7f1b7451e444d84f205dc140827d0e4e25b4105850b179e042c6f48a40872f0e5c3f8868b12c90e5e26d84f31caa180c300881d0b2e366c1468e79174e37b211ec50b18ae08f44dd894d09c223943fe82090eb235944dc4347828204ec403423d852e09ac11e88d112a6257c17fc1f50c6908f611e87d9051704ec399423d81ca08240fa8ca719a208f414588f7140907d60fa8803019e1c220fac0d101961d720e6c287041a15b429f4177872e2ccc140850b074614240e68177087239241a38b4f1bfa2ee20bbc50b05020e5c0e689410746142427f817715ca00842308d0682ef07d41cb83a303ee05dc59985050682124425041f5872e0a0428589410be2315c1f281cd04fa09e427f81f508f22d846148be3018e088c1038f130acd07d61cb83a30502)) (q (ReplayFast.packedGroup 6 0x384c743462f850218ba388c24716b11c2e340809b01422d62384c90f04691c1e21e809a8df70584305c1f705e10026004860a8de7002443c43a180120e820b7c00902dd1bbe0048c268bb300242ec46dd8012390a36cc0091bb51b5e0048e7483e300240f8406f801201ba369c0091af11b460048d628d9f002469346cd80122e1a10bc009042d0dde00483768d97002468745fd801217f20b5c00902d5154600485508d9300246db46c78012375204dc0090135009e00480268d8700246ca44e183261282139c4311cae33cc20241b989c209cc134840f0d4a06e432bc4390d8506e613982690d4a06e432885291e02195a0dcc27304d21a9429481b91e021902352c2690d3e197a33fc27b08221a946bb43cd88fe0f320dcca8114ca06e433f46c389d230aa35fcb8903f91abe00484eb170d1a960048637086212c45c342a38546068c0f686768d1f11fc4de466d82c21a0a327c0090cd20df4294855109423c546b1439589021f1a139c65f09c209a4327869f0c9609cc3488a7084e70e54415866d04e6245a336c27909ee134456c877f027a29ea1cac3950cda3b0423c856d027a29e2336c38b04f214a427b8415175a0c243368273051d19b641487dd19d21fca1cac827072a191e53b813d0ef50e56540838b0a5213dc20a8bad14fe244c0dc8a7d04160e54323464f8c9e13862708a5c8c9f197c327864b04d219b434786570d3f07dc34ec2f11c6219da347c68f0cd91a4623c8a728d1f13dc294869108f229e4414813f141d19b65408a0d14ee19b4489868b0c6a209c063841d0502022402a81f7026e074c0b0810b03461a7a336c4f70a521a4409f88268c9f193c32fc6410ca3120444f464f84d2105429484f71afa193c328865788f20354414868b150d19461be8529011219940fb8c0b16b9193e2948269082a13dc6be8a81122631a43bd464b938a11e44e3464389ee1a42184c293061118be04481d4894700242948b2f16d628ea134c26914ae0f3623c8a5884ef11e4543426988fe11ec53f41fd88622fc2061c3eb09d22f3c5a8867a80ab002404482f103fa107409b860b06f219941918c1d0042384a029c0c301f901461868d4c80270af4171400980120804009404f8a5a369200cc20b1cb1004e02a801916f20f9420980510012014c02780130c5e197c36482690d4a099c6de81a10da61abc0b08cfa84d33664300858d09b2004c004853304123734204865704af0a1463f4051801214cc2518bac80330154004801900262de413382690d4a0fb432f84db0736082465280130012099c35284db0c5e09a432f8dcd0cae3a74028864305e21b34621866c80a3002400982670d4a09a4328865e8033193c5bc83ed0026031c029804f0342058402886a51b2e180c2c28b4b0cbe0f3400c405596f209dc00480130c96099c134862f0d4a1a3c26d80cf1caa1aba028c00900a6014412b8dbd00aa0a1469286d284ef0fbc5bc800900a6013c33880130d8e195c0d0827702c21bcc3474277801214cc13b82b88ce314cc13d82b88cc3033c72a4631899e35721e6c00900a6013c0f983cc8a7710345df40098d7e18bc004813b0cc10026004827f0d7e134431784a317460504365400980261b3c317865f0d3a1b0c06580090cad006636684810cd9002600986d109ae13cc30086030b0a18c435786fd0416106c26784d70026128c00c80090d9a116c0b2853b0ce2326c1408ad905d91b0e00986cf0da2135c27986030b0a197c25986ae8d3b004c368865f0c5e31a4325442f885e19ea33ac2871a62364a32dc281039d19460b08bec85e30a0417843cd82da068202ac05500a601441e68bb88c9f01440278c070c5d19160258a668c8329fc23e889c8c532744241888e8c17019c04d46058f2a24a416d89228ba3140428482b88b9f0a544f0829c87ef043466a431d863a0fda2e5c3830941161e0bd81a0820b0414629452386c60ca2253ceed16b62d2223ac6d709dd11ce2678b1888e3365c6ce8514837706ec63d412f825e04e42088e1287fb09a46a743a189960e7c1d0816b17010fee0448bd887f3336c66f421d85020872189c4eb08620c4a064c38f084612ba00bc281002e0874064801707f20fec09d87ac87f704fc1fcc01704f20d1e523847914990cbe657864685eb142c253421d90c611e443441cd819e034a00bc1cd002e1a3410e429b8c8a289210ec279019208744d98281068e1d7a10ec28104f208743fe813d0eb1087614080c9027e0fea0fac9df139107360e680c904fa09e40fa873f027e1cd20fac1cd019209f413c81f5027624020fac13d039b09f414080c90fca09e432087da802f09e413e82810192005c06a8479039905de23f890c815711ec4914017802e0a0413c80ab0eda032c40b40ab84f20a0400b84790ee2032c40c4037884a319a00bc1f502820a0410e829b041605dc3878713050213d43828603006e11940b185cd05ea1c540558016843b04fc0fac29b03ea03240bb82810a0a0cbc3a8879f0e2213b4086821d0f5e1ea426b8e0b0c0618242cb85dd0b9236a414285250a46108424283f90952079c236432f84fa0a0406480cb10ae135c7088b8c85370324140827d04f20a6c19783fd100e032c3af43fd850209e413e829b028204fc384432f84fa0324476827d050204fc3ec41f584f209f414081f50536) (ReplayFast.packedGroup 6 0x18042c684810fde2262121c20904851fbe396888311720e2444846598f5611e429fc7ef17ce196429f47ef902e1c4c0a088548fd3322c3e846bd8196212440c868f8712202a31ec75301961fda265c0810c7910ae008808700962f6211bc13b106508a63de886b0276293a10ac4cb04520852075c68f065203ac35e421784fe08da10ac939042a10ac4f78216881303c474c84088fcb105c69d80b91d0d090e2c680f10812079c12147e1841a3ad23eec505039d11c624384708b9f0d6c1ae85ce89e71f642c5860d09e61f6e26d84d713311f6637e8a9f12b11f5e4f6842313c91e5623c87948f9f0a040418aaa8f8f003c0b48b6e8f7f2ad434588608f4b135c3d247af9dfe27d22ecc095053a1762108c211110211e4441421188fa08423d4c049004d1c2610a87088f4b136426d898c8dc3102c3704045808a073a370c4bb0dc11e7e08e8dd88f3735f47648ed1021d1e6620c8cc0880f0e6c2068407169a19923cac969132e05043a9479188fa03523c0c40b15c91dfe0d48ddc863b033c18e46a189b6082435046e1898e10c437081fc8efb10d404d4671882e14cc6e542ab84ce07cc33842a5854a0aaa3bcc27f17451dde20983690c910e061418ac0808b01140e9437987020de404d47699ba634023b2c8c909062a8a3afc83109061f3a3aec8b109062a323adc47d11851d6623d87888ea3120423c88ca8e9f1cac23e87b28e9b37d43a5c60d0b46180c2cb82891d3607644f9473f8816143239bc00d011d1c8e1cd83e28d7b05241b0868e8d4b3c340478e868d2314ec73b81488d1f0e742068ae50172101a332c4cf09f20e7426646619e162a8a325c04303ad10ae06f842a8c8f026c75583830c910d361a68b0106a1185626a84250bd116de23c89328b2b11e43ce45418416058474a43fd99120ff228ac5931a3510ae06c802683ff099c0ff81e287fb338444b43f3816e09721e4c90718990e5628a8c7719cd0b861be82f10cca08ec0268d18848302e4071423f81060bb20f0c2d7018e3a720bbc27701df03bc323866103c205da0fac27908e507860dc8df50c0618042cb81e10c960a342da8a410842190408687790a82298c1f2813d048107866fa86010ffe16d40f0864110450786386854107ca20820bbc6610c8e05dc6fa86030b2e3a8c10686010b1a136c146823e82ef03bc0bb86470cc207846fa86030b9a16144e289bf1b9e239c24088870a621d6c0668ee1076e270c1708f011379078629881b9104e1ffc14685b51b3e12141ca81f5104611fc40f8e0d081e07820fac67906fa07d2120c10b021a052453741f588fe207a0bbc0ef02ee06e426d81f5048237d430186010b2e16341e4820d047e3a8a1e4c9ab0ffe04ec3ad4241905a284c09d878082ef06e40fa897b12ee1fcc4b18615084204fc23f873f12e903be35e80ef02ee1984120864b0792252c1468df50c02366c6ab86410d2109064bb8241127e3b8a120c9751bea18046cd84d512e6109424e84810bd21214120887e87930a346fa86011b36180c2cb8a770b2a355c5328a7108220e8c71f424186d619e20bbc3ef01df1af40bb86470cc21d2c6fa86010b1a180c26d84170892046c30a84210bbe30bc1bd83e50b6e0834120868f07fa03bc3be87770e6e11741e48c6c81df08342cb84db0a8203bc534891108ba36a41f9842a8d1f1dec2a08a648b6f1d6c4e389bd138210242db82091386239c49680dd09c519860dc8735150505de35e86a50e9a1a3c3a785b5084230bc1fe8a531bea180c2cb828d09b605dc3308cfb188627cc0b08723034639923a7ca5d09b61dec33083fd12251a3e4e2874b0d1d1d360dc89c914c21e043a5820d07fa246464081cd019e29b453a82230aea160c0858ece8d4b1af40dc86a5129d1d2e1428201050d1a96352897a8e7f30bc4b746a589aa1a941fe88d4874332b41d0468f8c2a1084617868e8d7b191c26d81b903ea1cfc325874b0e9e282c2da84f302e210842128603140e28242cb84110d7a2f3a3a5c64b037207d4323873f0e9a1d2a3a7cd970c0618342cb85a31d46076474d474d8b6a108461783cc8e97283453f848b891611c239fc1b913922a0c6cb86030b2e120423f8a411142296c085873d85021cee044841d02691cd623c8a888c8f191c4bb46a592e219843a7464788f225e2320c28d1b36397c6f684211482042c0a442878a6631fa0f0c28d09aa37d430a86030c0210842cb858d1cf23a8c0858403070e303c22e80d503c2330a0fac1f512c607d478789aa83eb07d414389df12f508161028de08373191c32886410c8e13dc0dc852904f211cc1e6464789ee06e429486411bf2209c4e286470c8206e426784f708260f946bb8edb04f61cea327c4350c9d19062b6864104ef09dc54046418d4a19040dc873d0e6a1cfc4d588f90e8f032c346473f8a5213dc32883ed002e11cc23f813f14a91cf639a8651037214a427b8d7d08320f3439ac6a502762832320c6a50c8204ec50846418e7a190435281b907ca11e44e380d50e6a29a239ec1b9082614a427b8d7d0ca219060dc83e50d4a046c320873b138919060dc84130a5213dc6be86408d4b1a9476088268e772a044138a650ef6244c39ac4d91acd1cce12681a08e63106c2678dbe8e4f1c9c19a8333193d1c9e6b9833d19451c7627b8dfa8e370a4c76c809a8e2b))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c24081ac85171ecc0a08ae8848703341fe40f1819a136c05584ef0c1a168c30185970b0a03bc06a8209044203c4121828b0cea1d8c66689dc85171cb466688b284870f940d68c1f0cea27e20d6c8c102821cb2078c0d51132307c52240cd89b602ac277860d0b4618046cd86030b2e03bc00b80cd035a03c4268816d18221eac297824315b20df41ca8db084872ff411b847f02761eca11bc2370f1508563b480e2835b0334077801703ee136c05584ef0c1a168c301859701e205b41788c11035903c6077801709b602ac27786030b0a035454f81610485033626d80ab09de180c2e6877101e220645228215144e03341db82df141d0856055877109b613bc301858501e2206431680d50f361eaa078c0ab01de29140fb8017149603c40b682f1180503c606a82430412058472c40ab815603c423c828b07f903c605580f1042a11e41fe847d118611c44644215915205d6294864281e3136c27786030b0a02ac10a847908fa3094666872a815702ac0b6847901e2365c30685a30c06165c077801703ee304418d838907a604ec0ba43d390be11c4432438985e211ec551847115390c6e0778017015605b4764821507560b8418ac70903610b8627b801709a22e8c1f740ab88f203c46cb86030b0a08541d580ab0d62379c18d40ab88f203bc00b821503ee0eac121816117da02ac17083ee81e3136c23c84ef0c1217240788a42848709ac0f04215842a311c10a8243062a11e41c443a189ee14a46be43898f2604ec41d4315842a1b7a121c24304fa085426886df08f21e4c5598141155e3b742388ab8851711f4619813b0e55085612183151b2e180c2cb8215051603ba18ac3fd042b11e410a879b0a7d085e23d89d0842b11e410a84db09de18342d186030b2e05b413e8b81098a2cec6088529091627f210ac4790f3614fc362816d042e2e0410a8a188487090c623824301de0ff426d84ef0c06165c145c47907ca11bc236877f028222fa121c4db09de180c2c2824308f224a46f380c70d622f84609424381de136c27786030b0a09ac121828b08f20c5418dc7e702761d0218ac017153e05840f0428b848603bc1458479002e09ac26d84ef0c06165c0fb81e10cee05840d18bed1b2623ba145c4790eb203bc121847904d6005c0f0816117da05041f2893c848703bc00b84db09de180c2c2826b03c2058423c87d9120507860fb84f2835b27e423f89d481df03bc1f5417991ba31a43a9417588f21d820b4c4d10ef103c622f848902f103be07780f1035a05a422f898b091223ca0b4c1ad01e2090c0ba80d50d561e9427786030b0a17bc18d8e19133611fc4c087cf03ee0bc40b08169044e119c36181e0835b03c40d64243902608420d6c99908f22682078c0ef0f4a06b41e984ef0c0217542c683ed08f21db45218a2d01e2117c17c8c5107aa14bc2048485090e10841428527149106b61d082430952117c0d681750836046c3d284ef0c02163430485b30c06161425582f908f20e2454f8de705160b5c18a83ed0892042433343898e820e2447744ab88f212aa1d0c243095206b40ba83a101ba09fc74e830507da11e438884ab05f21bfc56044ab88fa22da254c243035a11e43ad4243835a1e9427787ef0c0216343d98acd071227e20d6c0ef02ea0a043d284ef0c02133c25583d31026090c22f84a905f231440d684870d7a1dd2254c4791459090e3d284ef0c0224143b78243145d0f4e3d284ef0c0217542c6877119e228c452582f908120f4c1ea82850952108462884850a22293c34d8526895705d414087a509de18042678623102609ac0fb84ab08be1a3c2db82f911e6121c0d687490d7b13dc2948b3a835b17542c680f107a610241c781ad17460fb2347c6030b0a2a7c0b0880507d912ae25587a509de18042c686bd07121a3c47846bd88f22b2a34dc52b07d91a3e12186008c4705d414087a509de180c2c281f7102609ac06a8a9f02c213ce0e781d712ce398a255c4790f610a2e30185850c02326c627417582ea08440ba828b187e1e942778603187a165c23c813b08df1cac374876088db11f4447428b82ea0ff43d284ef051604ec34d428b8c02163440c87170d1e21220bac3ed102607dc3d2817702ea0a2c236846f08f612ac23c8752895714bc3d28d671aca256c4a8895509560df461088f288df14bc46e88df11b6117423f88f3102a235a236c4790fed0a2e06a87f90eaa359c4ae417582ee204c13581f70f4a13bc300858d0d7a1ee40ba816108f213cc477893312060e243a0417589de180c2cb8175092e1fcc23c87610f3e1db20bac4ef08f607dc30485c90e86117c23681750342091c0e881a30c463774145446d8a5e11bc23682f9090a39ec48e480583ae2b0412381848e87241409d87428f7311e43898847102e0e2440446bd8a5e13bc300858d0c121724301858501aa201c24b88050f721af417c847f0f163c5c40ac37d1841204e1f6879b82da07dc13e81d7099e14bc2098ac11aee0a5c087879b1c3d201e43087b30c5a03523dcc86701961ee2402c8490f3b032c3ce480389f2379202ac28100a9193e218864e8b9714bc2e544c784f233e2169c4c705a51fc627f87f08fff0df46d947fd83722a0a07fc24f01fd0e7e1cf89388ff709e468f47f5861e394a3f9c4db1b990b4e1698ef48fe3141477247ef89ea) (q (ReplayFast.packedGroup 6 0x1ec13382630aaa0bfe240847f10e508d61f287a480f708044548e6504f21a0c4b3824705fe18c40dc82e9046a12543fd80251ab601440ed807a846b38ec33c85cb04690bfe2d08485134609e427783d10c06165c2c281a3003a367c24e84a308f227cc6d88ac105fe379c4b045a184f208042e585938f8e06c22c8c48f0a66147c5c1871a816b172c05a837b0e35161e4948de713090f4e20a83d28a3b133c65e42058a620812169c36305a5144628587f089c338b42c844a980ce191a251c01d191d12763db8865128a18b44cf44898dce04e2233cc1913c10c5632a85df070608d200cc8910032232a0d6c315182631a40d643158f6631a455a42439bea180c2cb8467127e090c40483d113e5090e6fa86030b2e161412184b316f6032c74f42438ec204f44fa40eb84861efa04bc39d01d6025c18a4467843e1ac44ab88090d16276a217c91f08131274611861487f7121436d43d590ee120c49143c98bce188a168cecd05a10e9e033806b08090e8613d8ce286a70e3c675434d8e6e09921a3c41704f61a9218ac0eb0a7509f621c867c84cb105c3f2871484b3102c217423586f6026a075cf0901d508c65f18dce845f035441989810c5a1e2a115c97d123e1fcc3c242158a5e19d20f0c2c902d906a623388c083030d741ad852682eb147428f84a282db054c59f416b89ee26920b4c41d07f5022e0238c1c80f72ab42888488803b007403d83470dc60fe203dc08b02ea01ea045c169068e1b8c045416989ee01ec045816d04fa14a47648473062904b60488062812f1a44412878080f7025c0f086e300f5037e34a8af881b306a457a40cd874e033204bc265068e025c04580d9032e066c11583a1025a075a06cc08b012e08ac0cd819704ca0d1c27b84d101be13a406c864b0429037e1f5808b012e0366132834707820e8204bc197011609f476484b70469022e00e83f880f722b400ec01d0dc61aaa016c02d1df1007e0dd8cb8803b1aac109864f0d5222a4045816900f6007400f809708c214542b3407b82d6036406f807b046213b410986a904b200941a98b2b030208ba12cc4ed04261aa4013817b045f0a6412c416b873e0f2203dc419046213b410984d109ee14a421e8627106a11cc380809b0dde0de41a88b631c9e01ec172802702d6161a0b4c6ab011622a432783ef09da084c354834d045e05a41dec593030209621a6c669082a0df410984d1069a1024254890f077a0f521a6c4ed042613442d083c909fe32cc1a643c989a2168411984ff106a05aa045c8a90d56193c1f5823107da0f2427080df0812022c3ff44e18d56193c1be83c90a5e08cc270877709211ba657b8af3072a2b421e4c4190462084c26884eb1aee0f240bd8353030208ca1a9c4d101be03641a9420384061baa045c08b013e1baa1e4c4eb09ee37146e983c88d8b22bc3b245058a0a2eea351c01f05de35521dec94108c21a8a1a9c50b09fe0d4c2308027099a0ef46aa435385ca0b441a9875716c51a1626c84d71595193e35482650155189e20686568c4b0df434243478d5218941a386a9052e134435586c502da09f40fb81d7048e11dc56c8bfe868f1aa40558627068e1aa405586c502da09f40fb81d70dd202240a0864e8dd302ac0a086e88d8b1aa436243478d520d1a374c13f0e311a6e34d86e90282216a375cd110b951ba63b9869b10350d1e0558346888f0da4223468f8d1e1c62312c0ab158910261e1840883c31aa40f080ab04fa18920d4c9fb0352231a348cc991cd21a420f0c6a903c21b1236fc47915f5189666d86248dab1d7423f848111450b7676581ce85b70b7416d8ab68c4b02ac66f41a58c4a069216dc2db05be2a8216ec2dd05be2a3a362c0ab07f11aae35480aa8d3704f409d8a3e8d1f1eb409f87728ceb13e439f41e182da0782333c0a303ad193e3c687b48c8711e43da462797ea2bba082c10519f9188e55782db1531179e16e82df15150cae27e84f9021e3a9c195432d8bce008c19645b78786363a255c5b709560c341888d868b6f361462f830f1b0516ce36480b48a230c441878d5e89e7008c17744ab98c20c2c631448b891630d21a9c41906a5122e6a0830f1a890146028848a86570d5419544a980460044071448b987630dc1858c3880a30144188830f1a9501460288d52891331241858c4a890f2b3c56f842915f111c6299862688df1fac2378c0118b109ce205827288df35c41858c5488cf11e445f4409809617c401180e287770eec26643d5966e36e461743d386fa193c32443b789d607f21cac4d919090e265e2811d09650c6e03480651dce074a170c4e91bed0af658a85511d66026a14ac6f10da9092622f80c88487304c3458bf8845311e44bf41ad88f21d620bcc4790e8103be14b8bb2815702ac077899b042202ac077896b0eaa2d9c0fb80ab01de05e40b682f1191905e605580ef12d61d5406a8c69130e1af44d3874d12b903be07780ab0dd611e43a9813b0fed03be05580ef02f206b4108852f07ca13440b680b303ee0b8427c82f1052e34ca0d6c0ab0f2905e605580ef0f2a0f9423c8179130903c615e87f4819b374c5f440ab815603bc066824301e206b426d84ef0c1a168c3008d9b115214bc1be839504520a5459341ad81561eac078c0ab019a03c412181ad04fe1344454817515b20a5c4f48248835b) (ReplayFast.packedGroup 6 0x324c313854f0bc210b428784908bcf191404a8d490bce191c6a380a71a8a0c4461a80a3013a34dc649833d0c62189a323c0a71a8a19141b28d3f062230d405185fe8c8b029c6a2848b1a82028c1858d371a7e1816302862983be3522302c6051a8e028c69b81dd196a34f2302c0a31a6e027464980a71a8a181431486318aae171c22583728c53029c6a2809506620cd460a8d428c0b010431383351a860b14302462780ea066469146238236047c68980b90695029e05384951a91186e083810907ba18562b28cbe8c0b0bb42f88331098632fa053c0a70bff077c69b45f9986a351424583110bcf36b469f45e5986a041c08482b7197d04de09b81a316e9167e1c580d10bed0a8e5f080c70966160c2c28e5f0b3e0a8c4f945d9851202242ec859f0b0a165c2598ac31b51176674d81ed0e760bc4085866e8b97099c5ee45b38dbe2bc22cdc6b1056a17922c9c01d01a9164615f83371b823374039458b87862b4a177c74108fe1ce20ddc3b905dd007e0dd801e8a7b003c74944dd9b0231741878d7e897734a429e44ad8b0a173425643898b9a16140d6412d825a0e2453244ad844612b46384389837229b426e89c1071229ac14489d303b214f21c4c9c1041606e453684dd140e29ac0bb84f119f6120430181611136099c2cb82790c361b94732412d803a2442005c00b02590916122826a84b7162c2cd838882b71fb4436880d02b6206a0c1c4bb0992060c12d4563899a054c06286d8846708cc569408b809a022a28ec151003a05ca285c52d074113ce1998eb68947157c71783cb18b62f2224ec00d09e50fce78480e10d960fca221c8971be622fa1bdc5031c4907fe0ff83ed04ce080429982b90a161bac1bd43a5874a0b541f1836108850dee04d837b0b661922241c3770b5d11c604080a888cb0de4356834e837731ec0dd81c1198d11761eb8ac688a71f4c065872e8877014c6e980fc884b3c241cf43d58836036c3228e9c87631214235423384262ce411941ff88a60a4c0ff86d0871f01240b9434d8852362a190c38300fe0c821a3c00b0d4501a603483b082f7008410c817b18990c560e78ea103410ad600c80aa85633aec02f42378b0a165c11a4019803a00620afc39d010b10ec6b0401982ae057c11b8019011209ec29881fb1c6a11ca00cc2b102ae08dc0af827b010a3b7c00c85310bb211cc0318201056a158c2de408581b60212158c2370e3a055a131c1970561097e25c86b2803311e406a8481003108de1f7815702be30bc1be8655040230c414386c900fe0e3211ac4b3198a36a20bac347069a384a0afc23702ae1c741f78157040208dc28782870cfe0a140ba86bd07ca08d427786030c021634003825f04121204455845d08fe057c2fc425f88fe23a439c8f191239001e23c800682eb0804143865504be05d418a425f882e164412f83ea846f08dc0ab8531040222a449f8b3b1a120a74087423787de22a40ab81fb053a0a1a117c4811115055e0ab80aa841b116c4794157803a11e411b822f041a055c26784191b7e035443584cf1b7e269c1048c951aca1ef20abc4f50c06083406a822f046e098c2c2838f02ae3a146f3438f8b9a161471d8279045e202c41f86fd02c211942658dc70e0e2122131cabd0d1621aa106c0d509021f444488883041a136c6b2872c800f001c4d3423788f200741c780d504c608bc11b8df50c02366c30185970b0a14c40fd81571b9e2fb40b08e6503463a8c4ee893f13ee10244f841578a6209e43458987127e11cc4ae815713250e3e1318237045e14cc06a82791bea180c2e685850a1e0df433c84851b3e0a142488363166e043c16b84731b1a261c316879684c71fe411b80d51bea180c2cb8bed02c239940d18ea3101508de00e8236848711e444842379bea180c2c2847901aa12043f4422b809217fc070407b803a08ac03d892300f608ac41889d10e8e1e2203dc01d045611ec4fc807b180a2b34430820b09b2381406587b281d7180c2c28597071101ee00e807b01d608ac23d886107ca04fc57440eb845603ac602407b803a01ec1158903102e1db4065868d136908ae23f807b08f208dc50e41ad81a2089c23283b482bf229c1c788a480f701ec11582431152007473284b7180a06b40d8815f0a3a0fb2121c8a9045624d4117c01d09ea180c2c2847f045d08b6432899f09b608246b287b6845708ac330822d045601ec1218a9904c624fc54a842518ea04a41b58e2684c7090c115883100f62a6409e87248487098c6fa86011b3639940d1822d127e0804298807b045600742aa826707aa1024121893687ab1e9c42a893d0fe6265a131c07b0456120c3af88bf027a1caa117c479045d08ae131822b07aa11fc41b878f0fe6260c217c2670aa90f56362822b9bea18046cd8263045a120423f83d5127e0804298801d00f61554133842f081208ac417442f89aa38543c38d67139d0f5626a859284c708b400e807b191e00746fa860108fe0bfc6cd85310402248449f842e845b0fbc03dc07b04c611c425183e50b9612741ea822d0e4a18a46b3875e8b97099c10085a18526078a24ec49d00f6128c1f28471045a12042c9c47f0e4a38a43e444a380f611c4133826301ca164c35882e919a6128c302459380f611c413184a3093911c610082671cca09e4238859289471c0c31a86d4893b))) (q (ReplayFast.packedGroup 6 0xa401a8d3f00da001420b811b0892000c0858ed5026a15e413f8e5100e60cc407340a7806a34fc02fc001012500d600280010bda00d408d8449000630d45928d45160e127c02f8d368147000c15840918002077c3648d4880ef30d400185f480270004198833d15c6324a002c3ef00ea351403b80751a8a0f0c69f80910756000c00085ed186a00bc23485450a8e157c2d3801305c6350400282bf1a860c041e383e101ea33ba048c001062217b461a407787860cec69f4075892a127c2ff8d4880bf06cc0db81c11a6a34ac691405d858617c2029ce9700e500ce22483e8800700040018c35006633bc08185ed197d00ce0018c350066014c6a28001012634fc05f83c70a8606640ce8d41048e348c69b8c930382129a029c03300ce000c61a8001033a34dc58586288067000c61a80010066014a02bc00100a721747528d47197e00040498d3f0072344c08e8b7116e6091c64985911a86067469b81dd1a7a03ec07e845d05a618a2019c003186a00042f6400380ae04240838cbf016e16b4001402d803a0392001c0571a82042465f8107016e03f41e3801d0b1634fc329802f0b022c3a000c091000212fc0198c93013a30d4016811b000604242f28cbf0426010c1f940038066324c04e8c350006351c0538d45060e3bc402f402d8006351c0538d4508960c1c0168ef30afd00b60198c93005a027c69b809d0006351c0538d45089600040a38145054234f412785e48067000c6a380a71a8a112c183807506de17042e28e510afa0bf40a38073006600a46918c35032234dc0f78076805b029c6a280031a8e112c04e8107028a15ec73382328007000418380a71a8a000c0518d3f017630d4029820f005e15142a3854b031239442be802d1a2601744f58143028a324c224809f196e34dc1f882a1022234f4058811480bb017407f402d814634fc18380a70176014c61a820f0a8a169407880011a8a031408b834b005901760518d3f060e029c05d8053186a083c2a285a501e200046a2811f00ba344c6a180c5022e0fc403840bb81e2000404e8c9304ba02ea078c11b014634fc0538d4501e230d40298b2501ff054464940f1823602ee0518d3f060e029c6a2809d19260cf474b89ea814703c461a80a3013a34dc05d81dd1a7a077c1c68d48817703c461a809d19260bf4051800300020c1c19380ff19de02ec38643279a6e34f40f1880e85fb000408d825d823e2d34689411581fe33ba02ec12100b903c6000805706ca350408a809f1a6e076425b8d3480a7000c00084c9097e2dc45b98053020d00b61f880711a85000e078800307b23502001c0031a7e02746498035014e351419e83c71dda16ac2dc8e51005903c61e380031a7e029c6a28c3507b2350401780f0846730d4183805e8007029c6a28233000630d2119c0a30c0a34da05dc001020632fc00e80bb0b15000e1ec80031a8101d6053833f1a8901763118cbe805b027464984c3197e01cc28e811b023e0fc457e8d12800301740518d3705fa324c0538d4500020cd46a181df085a3522000c2fd192601d46a0802d060e08cc0dc80a71a8a0c1c2228cab08920fc41b785c10ad616e4728851d0d76130c0008d43197e0ffc31181111a2508ce1ed83dd04ba05da02ec2fd192630d402e8331005a0bf464980a71a8a0cd46a1833d1cd234fa08acc93186a00a40538d45060e08cc00181150aa615ec2dd85c306ea34fc291836f1daa0cc419a8d13064e350a291c0a71a8a112465b83f1067e147626180730d76179a1bac33d06e10bf60a8802c80070f1c1ee800319dd054604f8d3703ba077c69e8cb51a91045630d8c3480eb2fac016c0a71a8a351c225802c80bb0c1c0538d451b5e0172016cd47022a35040168c9302a2029c6a2830705fa30d40518d3703b234d41ba85c30b8239342dc8e5100ea350c16083351c02370418f83cb1a260fc470e8cee80eb029c6a2842d00ea38c4691442d86620cf429182c51a7d0bf60538d45060e08cc2e1833f06dd08ce02b8307014e35140488b7116e639347338e83020e04242f28cbf016e15941e384ed07ae3bb417d8d3f0576012c1e186f3046505466a481df1a6e028c61a8307014e35144ca85c30b7e399c0a885e11d061234216810702120f1c30a4151860e393473382fd1dd63a0c1e38cef02121852016c1151a8205446a1809d186a029c6a283070a3a00b469f451d805e33b2016c09f1a6e00b41a2c1d91a6900b6023809d014e35141a2802d038e1472016cc35005a348a0a8c151068b189c2a64151813e34dc04a81d91a6a054419480250361054604e8c35014e0d146a24115814e35146a381151a860b2c0a88c93013a027c61a8d3703be0dd46a485c30a46399c1a2c3450bf105460a885570c4f171c1ba41519a8e04546a182cb0122189c61a80a31a6e077c0ec8d491a6a148c1988dc300ea130c2078d23197e02f40a887a88c4f0c1c1ba85c31cce017208ac0a71a8a0c1c1ba85c30b82399c2dc8e51022a34dc04f80a3192630d419a84c31d0632fc08383e10ac904560538d4503be189c64981150c6234fa08ac07113d60fc41fa811b022a344a318c0951b59189e04e8c351a92029c6a28ef70bf33bf469f4375860e029c1ba8d448bcf32fc3118d42860f19140538d45012a179c77b8307078e0f642fc8bcb1a8e028c04e87271a6e) (q (ReplayFast.packedGroup 6 0x133c1ce8149125a14ec3328563048a1cca048c5af0c6e13ac24186e1062610c4295807500e6102c27c865704b21c2c284845c811f16bc03984310816030c4968e810a7501de205843103fa12f420083b70b5e01d403980c3185e138a03ac43108160d5c1ae86be80e710c46178073081610c405e85af00ee07f41ae807504e501de2d78431081612f4200801d1e12302203ac431095101ce295840b00e612f472b812704bd01ce2d7840b086202f40fe835d00e612a472b40738a5612d4039812719c501ce2d781fd06ba10c4617827280d710c433e8637081619fc241801d012e030a02fc1ff148d01762da876080b711e43b14057890211e4396405388fe1e12025c2471d0d011e273859e807b325c0908cc88073111c5cc84a0806b20dc3ef880113a62042019c09f1a7100c61bf8c72805f03ec06080cc805b14a41bc84a0805705e406a402998d22ae200dc41d0502022409b862e801300940088172800b0a246cf4003882a105c03d40018006000400d80751a8a00242258c93005234fc015833116be046c0a2857b000a01d40048c93005234fc0158331008e1d12015c0750012324c0148d3f003635142258003005a33bc0188005006635240ef81e51a6e34d404c811b08ad001603a8009192635040028247091500160178d430582399c7268005197e000c17d802b1a2e30d2019c2c307c209b2018c0750036351422585c306e500b60028cbf015a00a469f807500363514225800306e6170c720898f17920f1c1828d40805301d40048c9300363514225802f1a86000c0148247186900ae00d8005005a0f2c02b401b9a8e2fac00d80750012017c245401b9a8e001465f80030002006c0188c350056016c2a38e5100660d6c228838506620d2401a40339a8e006c0048c93008e35140018005197e00c461a802b00b615342e380650002024404d8d3706d235240f28d3500e60dc2004c005001232fa018c0010126006e029835b0002006c032809a80370004018805306b6000c0028cbf1a7e00e40178d4317d63504160804b007a151c02d8c35003600cc6494053805e350c5f58d41058200c469f804b007a17047748d44809734fc0178d43000a32fc001844908a23514199802906de30d42e08e510986017a01ec5b9005e350c000804b1a8a0d6c1c28331007a0c7a025c5b900e200f61f881b9088100c65f58d41005e350c0028cbf078e0f7470080a319dd00be0178c93000a00c465f402f805e0d0c6a280531a8e112c198803d00960aba01ec03d00b9014e01e8eb11a8100f6035802f068635140298d3f06160cc40028cbf00060d841918d4700ee112c0a2836f023604742df8d1309461c7c677402f80a634fc001802f1a8a01ac1af83611a82351c03b830b0896051408d803d011e30d2051cdbb131d01ae03580010135023e051899480ef15dc025805d0aee012c03b800300a634fc2bd8e6708d230d47268d47000a3bb401684a300af015c677407780a634fc185805c80e70cc470d404b878e014c69f8e2f0abe3bb40258d4080bf091c649405d86023502029c005197e0ab46498031805e00260908d45000a32fc01880010012017402f8d4100a6024c69f405f800a32fc018800307c233bc02580ad0ac239442ac89eb00e6035c69f833107560104303405d9a8a001465f803100da01746a083011a860cd4039854f0aae16942e3837300be0d942258d4680bf0c046a18d45000634fc1a7807117d6351c211878280bb35140028cbf0062017469f8053867a0c2c029405d80be00266a28005197e00c40018c3500120cfc59040099a8a000c61a8b251a7e122c0048d431bde154c72083050097001465f8003078e0f846908cee8013012c1af80010011012e75882c506be388c1804033800a32fc0908031000633bc056804b078e01dc2ad80d707560174198803303850176677804b000a32fc001808f1a7e0cdc0e1844900b9023e1e38cef01e635046ff8d5880bb000402e40778096001465f8121000600042a9857b09860514198844900bb185c6868d748097001465f898f0ac2394419c84c2806b130c649402f80021b72016c3c7079602fc677402988d23aec2794013803a0382002c02f000a017469f4005800200142f68c350096324c0148003002635142288d47005a350c15f833700ee344c01a808f0b7500d605c8d43006a0c7c1f88116811f399c58e4077823e1642016c005005e00d418083e50059004e00085ed002630d2025c001000a00d45b88b731922012c6a28391039607241a28d3680970014000803515c61054017836b00960f941e18924809700042f68c350096004c69f404b808617cc017c001000a17b461a8449005e351424580131a7e0f0c025833106de01dc2e1404b802634fc01a80050892000c0008b5f05d6324c1628e831a86153419a8eee805f00bc69f8035122a324c1e1804b000a11446a38455000616dc12080e30682344c05e8d43023e0fd4387402f800a11446a380010bda30d46a08003061a00bc02d85451c5e128c5878cef078e1592009c035000a1124001801308d23aec75b403596e62dc4002803519260004021808f006a324c002812b16e22dcc56c408f8166023a01ac0050236112401a8d3f014e30d405b80bb00ba122a05dc003157e3a0a05bc0b71a26049c0028b7116e60e4205bc0a7186a) (ReplayFast.packedGroup 6 0x385c195405981a20cbc1124051837200ba025c20b0e0901261478936808b22ec021c47d15b901064f8847b139900fe04a85fc805f00bc570403d819e12b2017c47915cd008e03986388043149c36b8458803f2be40358aea802f022469d40138706020405c400d8c861eea005c0c7003500260058185040214c42e88b9717ba078c13d80090a7a1444789838f034205f4129824d077500260c28c07001a09441278255034210ec00483d702d9003608080fb005e00840068b31029d002e10085310332091c3418013001617445cb837b03c613fc13d82851c42008c03d8017007e00f4326801f10f6042c4498453175500fe7898571007e3a2c14e851b0941008e13d84ff00463c4c2f6803f1d160a7428d82048047091c011854905ea0a7432b803b80d60fb2011c2470ffe113a00fc673003e032c47a401790d21f4c76b880c8017004c0cc824700160254341820103c60a742478707016a0fb2009c1990402005c0068041007e008c123800b040211943418b97012e364403d80128047080400b80610016026a00bc00b1b56018c04a81e30da60a4c24840138c9a3102007c00f0836005c09980350022008c00982968047008c009c013004d008e1e183e5002e106c007839b07aa008c00980dd006a004426780b701562b146b48c5300760c441868d6d1ad6027c30b835907be0f641668ef50d6d00ee066856c8047018c04e81348027003c20d803500220e6c1f283c3002602dc0558ac501dd004e27c84c10972131c0258013053a043c1968169056e0e92009c613093213e408d82f307c20f646e189d70aba17ac35b8e890c2e15bc42981ab00e1003e0fb800f024a005c719400f8026003c011893f1c25003e1cd8e9d00760bb41cd841b002e003c0418c83183900ee00981f3002600d400882f1053a098a009c01116a200ec00880ab006a2b145f08011006a0a5c05b839b1d3a046c0d982ed0026010464e810500b100ee055839f17fd00d60088035015613dc00b852d08e600ec03d819717b900ee00880350e6202aa01ac6bd073613a401a803b099e05ac27b80170a5a11cc021807903e60112021c39b03e607447548c82807700d401d84f7002e14b423984e90736133c0b5819705b900ee2aa803587ca02fa008c033002200d4013c531167500460088197099e0e6c276802700220ef40f080330ace054c60686b7083605b4167801703321844043403381161aa4019803589f6172a019c011004e13b41cd84cf0ace0784789839b078a140c2e54013847e3a72008c017004e004c276839b099e07dc0e781d7048e00cc0b58010806713f40c283c504ce0ab4685401189da0e6c267856702ba118400882c9073e3a741e2808d0a06028401940138086009c276839b099e00d42b3803b0026056423040138076009c01a856708c2012400984ed004e098401a85670076005c1cd84cf02ba0c0c0e783c1018210f414c4049802613b40138261006a159c67f8017099e1c8c1e080490a1900ee01380350ace004c00b84ed099e0b3c39183c10a1a00ec67f826100930a9428c82988077133c01a83c1002e143475081f70fb900d6009801701860f0c11c83c70ad2184c2ae803b006a009415d8c1d1cfe126407b80b10ac214dc0a5814d0b523a842d84035830a13e401a8db91cba043a01ac4f909da0e6c1f18eb91b86043c73781a70b79004e1e18013006a08ec24f82f0806b03e400980db07c2005c06180351cda092c02485a903ce11da024cb3b093601441344035802e07dc18a4013806a004c05d84190855004e07c8012806b103462b4027806a0f941cd80271d3a0f1428185cb0cb1009e06382130432086c01a8077004e081c06240278832355402483b3004e038416586b6818b2ffc27a86030b0a088c5fb4077818a01dc0cd819701ad014625581e700a1035e276839b098a005c26789a5039d031601a821b0432084c26484191aaa01241d9802701c20b5439e8325018901de01a821b0426132426284ed002e0e6c26781f701ae091c18a8247002e0c6c0b782d500ee021a06bc1f7134a074a043c46f04d100d621782131256086c01a8065010e086436784c909da035c2068407086e01f404d40d7802e0314045841b0265022e1f28658806b08640438213002e0f0c60e8035073e1b2c65d8c78806b133c2628017077e0f0c09c82190436084c0898c1d0a1a058410385290a6207dc0e981a3006a065c32640878432005c0454049802e0e6c04389ef00923072066ca11028229ea021c043002e2aaa062c21b1c25030e123866700c500d60ad84f5006a180c23f858504421f9a060c2a7030502fe34d868e817b066c23740bb80f62ffa05ccb551b6902de00e826a815b121437c40a7876a031c02a81611d89016e02d8760814b123465040a3858e06ea04fc28119f10266207815e810b103c042409784f604ba049c281057902462978624811f0d743bb407580ea271203bc0a10db901d603b87fd1502255c03a882701961dea03ac7fd150213540bb84f10c06165c67d8161011e283432f85311cca068c4f9828500e9023e3fe8a8109aa13c430685a30c06165c67d81610512274c74d84bb034607b432d889c80ef0074489407584ce3b4a039c4750f5d01ae00e80770b5e01d4039806b0c6e10c427c808f09d60c4c24186d70dc2026c052809107d6)))) (q (q (ReplayFast.packedGroup 6 0xe603a84cf05d200e2012c075012e009404f8311061a2f7c5d084950161027e03a84cf0073025404f80a6804b025426780250072027e22883ee8073133c1f780970a0212842678507068e025401c809f17b500e604a844917be025c28084a11742133c24e8507068e0cc421084d106320dcc71b85c30b820aec72085b903ba0c7c5e383f10d92147c01c8321022e0f1c1ee80e916ae2d0c3198e90804b133c283834700ea025c280830f030e0df473d80a51c6e009404b8ba9012a1b240ec8471035e2e4a052c097012a027e5e080a90d91025604a80a5013d02c60ef8be4814b125405281db03be062c5c240a5892a025c5d7818b16d9027e04a8097173612540ef8bc2812b025458b80951d8e029458283e116462ca404f8b1f061601d204fc095014a2c14267849d1cda046458d81e71619025676380a5012e140425084cf016202dc03a830f062202d424e8ef7012a2e84736809e816f0f845ef8075177a133c1868bd7093a04647368b7f03ce2f3205ac3e1014d02c65a3831700ea3bdc1888b40814b029476340a797aa2f5c1878b1e814b03b418b8bcb014e029404b8ba9162617ec5d240a5814e01d405280a183b6028458640a5862202940ed8b7e814f025c28084a101da0c5c77b8b9f03b62ddc0c58bb4814b062c5de40a183162c5a04fc1dd178d025e0ce819b0a0e133c58b849f177a01d4188830f176a2edc1748bcb1d7e0d4204acbbd061e2eda043c4df051a378a03bc4790b2501d613b808700ea01dc15a408780ea09dc15a81b9003a13d430186011b360f34328847914f22a2406a808710520e2452f8011025a05c40f58946810f007406a84f50c0617342c285ef01120a0404a8a5f0c6a021c558409583722a2415a8011025a0294542408d8c6a2d4c043c3ad014d0216144823480ef01dc2b6407d80fa06e416f801d01aa004c4348f03140101f60098aba80cb04fc43440138026019202bc551009f0a0467b81f0802700740098c2d008f311c63480570e9d004e0098072807f0ddc3404013802600fc0038b2f00d60074140831b0bf900fe01f8669034900fe0038b2f00261b3404d88a9004701ac19040138026311c0098c33003a004c3458c2c8027007400986690045004e0038b2f00d6007404d801300472fdc03d816109ea180c2c28086800f13ac03285b3009e00fc03584e9155201f426984b10a1e0214011808d1cb6087406880470bee001a023c99d159e011c56f408d89d601941fc402380ca008a042c4eb00ca2ffa03ecb0909d6019601080aa809f116c22f8af4807f13a41f34023803a18aa010c0211152013c0468021002a025c31083790da230c200ac27b1ba201fc3738014804300fc010809700320234027852d010a008c03e85cf00ca026c04a86a680fb0dac00e81810a4a108421f800f183601f2011c08d012e008400e84d309de18042ea858d0c0613a4042803f06d6006413d804f0a5a008c0b081f304ae027c4cb87a70f5e3c64564409f8b2e17a43eb809f182e27ca011c4ef0c0217543018585004617a43eb86fd013f237449b89330d320bba04ac5cf1c6233d404d4085811a1074044804f00cd01f631c8ad715321e9c574831d0c7500fe0468065007e0254368867880df256447789ed13b61d8426d8b3480cf09ec2448e8680cb09ec03380651c8a04d201fc08d04f614b4037809b057201f405481950d4d0086046804f0caa008401f85df086a17f201fc08d012e008432a804f0a5a114401f80850a4a173c04d4085811a14b420b827b04bd0086046804f013e008413281750142177c28f8c308043105c32a852d050e021421a8020813f0234027865506ee09942ef807f0ef9025e046827b06110236027801d011a099c0cb801900f61f6c27786030b2e173404b88dd126e1f9c0158ee11252133c20c8dbf11de21dc08687e101a9025e00c87db09de180c2c2807b012e02763b089590c5a202204bc5970b0a006400e804f0966166c26784191b7e025c0658c32812f1d4c38987a10e5604343f087b2811b007410080090b420074015805b0416013c00c87db0e261e8408684ef0c06165c138828503c5013e02784390075021613d8c7f0566063c363404f809e021433e8019011a027c085809d0cd6025a04fc08d009e021433e8019013e12c4285809c813f023402780850cfa0064296852513c20274247866b08220a1400c809b00fa2cb40638bab12b2136c10484f10c0616143368224813b01ec0b08bed0452266a042c40f1b7e0e9c042408d809e19f400c801d0d2e02342078dbf010b12d40428403013607e45f7869d0c7d023633e8019003a3012027c8a90cfa0074046804f010a104413d8621185a084424b809b018e01fc09c40978822100c233840507520d8c1948dd101350236454852d012e023424285270a42081425e80850e35025e00e867d029230b41088c330462311a046c40f0cfa006400e810b169e0234274867a811b1f6c27786030b2e30b41088bed041201d4046847d037a09d44fc408d918a22dc1ca88c2810f1bf4113813108f6272c3458800810313141de8b6880ef0074147826900ee059400e8081113e021c045c2670011021e37c8479090a271c0028a0e810306e439a4077803a01dc03cc60309e901de2c2828f08f21bf44e3407387da00441f74071985e1b2473d4061812a) (q (ReplayFast.packedGroup 6 0x8dc2c7803d156e003404383e5159d00f600a801f148e022c00d80b113f60734006401f806a007c058403595d6003401e8015148e0fe4058800d15d627ec105800715f21bd4045801b1c962adc0078acf072607fc4ce402584f2017a00ac0b1000e02ec14f8af913f6037c1058015159e121c26f8e470a2e07b430c861d0b0a165c12d86fd1a0a218c0b081a3036a196c4634015960627ec05d801b001a0f940e68ab6800f001c006801510c604ec5234015802a27ea011c4eb0d5e2cbc011809a802b02dc00e8943041602e400d800d1c962adc05a83ec800f0fe457a8935133a012c00e894313f6082c00a8acf0a5201d400380251cca068c05583870b66117c66584af0b321084654826e800f001c20684130b66006c1248aea804b0094035893f07cd009637a8e31004a218c0fd827903a601b449a899d13f600744a1801b021a124c3da402583f6013a00ac6f509d210f4383802513f600d400a88ad00ae38c40494035803a250c431802500361bd4383820b021a027c219847d118e09e401a804b156e107c02c81610995027e00e89430416009400d867d05c226742d9828509ca117c6d4847d0b32231c2eb803507162ada012c43d09d2007427b80b9074610e413e809f1c7a009471140bb8172218c09d87b481730fe40458a4709f20294581408b89f2104413d805f8a62012200fc7b510c6022c00f89fb0036104c06584b3021a160c2c4813b0bb6397c2b98a4716f6048c1f281bf159e231c6f5804b090d007e04584490f6a218c06586f5003e27ec25985830c82267409d83e500bd022e3da886301962adc05c84f9081627ec2598cb10b0616245678e5f0ae615d409d810b148e2dec5be808b037e231a05cc7b5003627ec55b88630196034a021ca470556291c02180d904ce38845c540b789ee029466f40b5801e0fe2059c0d1175502c600e894280171bf425981610015009601282d0815b009410a40ab804a05aa053c0251cb5029601280b2813f0094270409d804a369a046c0250e01022e012869280df00940ae405d804a3682029c0250c1d012e0128dbe809300942864045804a1332020c0250d8100f609e8862805f02ac354802f0082011400c8021007a267c3db86a1157100f600c874f09aa006401080490c06161402586011b3600f400d8b35130a125c063805d00a618ea02ec019130a09ec01080490c06165c20b8133021639e4037404b8d6218d42c3403d804a008400c80490c0600f44c28531092e0e842cd404580320084020804511920064010808c808b022c022801b003201040178df50c0618042c285970baa084454f83e500962384214805c809722dc02589e4811701041088019005e0104022801b004201243008d9b0c06022c0298c64811b11f457b408b8b0a2a7c2cb8aed117e012c3d740538522355a022c019005e008402486030b0a0114259849712b1011601080190092011430140499bea1f2a022c02f003200842c28f1b045a01143008df4808b027431e86410459010e0128670802f009429980171b4e39c439e404180420a74707402f8d520064017879110ed00be35480210032251406a8df50c02366c0178639004a080413c853100422514204847b0036200c491402f8d5214c40108019128a23740fd8c051cf60fec477401b95b6012400d802f0026010435e80448083006c56d8049005e004c35e8cd88037010423e805313da014c021801b00a6007449b405388f20102021c88d008622541d78ada8083010456d84f50c1a168c0218a3513e222f40f78e9a80832b7402480410836010c637801d146a012414089f10bb20352020c053008227b400e8adb09ea180c2e685850bde0124475808d13b10106020805395b613d430685a305b228d4021cadb004200bc00e8053126e27b4021801b95b6012456e8df512ae33ec30180c702c2165c00d8c6a8087014c45d804300a72b6c24080530032099c00e80090e51014e03b8adb004200bc029816119f611e44f8405383e601241788a9680a30e6429c404b837a3a8a024c04900a20032024c0490116014402940498116012427a809f0902183402580510ed61c3c394805b04b60f4c01740a18c1a168c30185971d360764682409f803a0144015408b8f42014603a80510092022c09d8a368117012c22484a500a2022c06580491caa04ec4d8408b80a20074024813b11fd0146028884510a22134025884b090211fc10687cd015a20ba028c05107ca012a028c851003a1f8c04f86351071012e0258049146a11e4519404b9292012c4f8847913d9012e00e804b027e1f8a025c05102c2012c09f885080a32b6c03d813f00a2004c3a6802e80a3022c27a86011b36197442584810f9a00440fb88450c3e00bc028802d109a0256242820c8117012404a81571321012605280490116008401789ed109602844ab40a58092022c010802f09aa11e442789f11ace1e8a024c01d0091027e06580cf1071022e04f801d0116003204fc09f15b600840ab802f1322212c26a82091aca1e82050c0cb0f41027e00e893b02ae24da04bcf0b072e2a8a04ac239015500e600e8944804b00940cf818d012e2e6c0ed8000804b009404b80a1162500960128095099e00e41ec845107cd00e604a80970a023bec250402580ea025421084cf004a00e4188830d05b62f7c2288c1b0791) (ReplayFast.packedGroup 6 0xc00983ed001e0024221403185162912000c031004e004c017802b05ca071427584b905ce01d4560837d0406018c01b80910a0a13740f48000806f009c001802f09d613b403a8485185e108409486e8806300bc27683ec8057004c01380310766031c007800300561a3400c403187da009c03a802d0a5e0df43ff8b370062091c18080bd00e100b63348027804e004c27c88a90053003c05283ec804f006c00984f50012007400188a9180a003c35e8661004e11ec522874b13f1009e27a8003007a2a4a012c0030529008e022801182c200bc0048197010100260178011003a099c00480030e9d00861f2801280230044017401f803a01ec0b0801e8023004c0088021003a000c0118161004a1ad434b8cfb0ded0096009801103fd008e0f9806903fd004e016800300461db400987b7075e1d82011c029004e31a4012802d0072009c00180230502105c4ed876709ea08dc3014023805a0074009802309e900a60138013000600a2012c02d004e31a4012863a805b0fbc01c8015003a000c01b802d0f2500e60238026806f000c00e86b10c6a009a015c01d1859009e00e8027005600b60048267005d009e00e800311de004c0018039003a000c1d78902804b000c14d81410f25008e0018ab9053624a441d80eb13b5007e0018c05012e33ec10b89f8803311b44fc400b8cd2008a002c52f0009000e23f802d003e000c0058019004a0a0400780271442285450d8df50c02366c01b8ac1142e109c2898a1c806f13e450e801b0852144a013c017004d0096005847900060064016801f143a24fc00e89d50036055c27a86030bba000c00c801100160094493891d069a1f7a016c01f0006002c00c801d004223ec35e80251359007e00f800b04790096005807b0a8213d200fc0770416002c00180190e0a058403d86bd00160e5c6fa860d0b46002c23c82d913a9000e15a801d0006007c27a860302c211e42c280d518d2009200fc00302c2002c23f84f50c06161448d86fd1395000e00f84f50c061734009800b00ea00b400d859d0536000c31d847f152200dc4e54003803e13d430185cd00ea00b400d859d0536004c00e8019001601ec14085970b0a000c23f891b152202144e5402d8032002c03d8281015a01ca012c6fd00b5007e2178018801701d403b84f50c06165c2c28019005a11e400f800b13ce003c37d89dd05be2fca00fc01f08f200b403b821f056a13d430185850032202c42484b300223a3200fc479003e103c27c8077056a13d4301860d003200ec00880130712009455e403b80ee11e401684f50c0616144f3879d096500b623c803b00ee13d43018585003200b466784b3008100b601d84f50c06173403a8689003e01dc2c28019018e00b437e804a805b031c021803b0032058402a80750032198c43581f7005a02544334043807613d430185cd00ea1a2400f80770b2e161400c8043018e11e4025800b107e1d3449f881880972774020853b05ae2fca021c03b09ea180c03b85850032333c259847900831bec405403b89ea180c2e680750d12007c20784f900ee183400c803b08f20104012c9dd04b6009414d404180ee11e400f84f50c06161400c80410966016c49f813b136d010603b803b09ea007c23c860d0032032c02d825b127e1dc201dc01f007611e40208a03136e01ac09f87ae807711e41e3801f007601dc3a387bc8083103c27c80250031007e03b84f50c061614300801b003e1bf402184630081010e03b82b509ea180c2c2801f0b2e006400585cd00ea006c2ce804b008601dc15a84f50c06161425980cb003200442ca404b856a13d4301858500ee007c2cb80190016173403a801b0b3a012c27a860300ee007c00d85850966032c2e680750b3a1132025c019008711e441f80111091007e00c82b509ea182400f8011003601d42e484790d72279c26c803d03ee280c4ff802d08b60be41d8401f89ea180c2e680750036167423c89dc800b13d430685a31d3631dc0024019803e006423c8481003a099c004872c808313641a9401f803a013c021848100ae013c00f805108fe012c14184190082120402c87c50e9a1f5202cc04f09ea180c2c280510966010c24080cb027e1c82028c04f00861204442813f0f85007e02784f50c0617342c28481003e01443e181ad10dd0146027848109ea180c009801f0b0a01443ea8d8910f9014602780430902007c028805790e204fc3e04051809e13d4301848104160e2405087c4809f13d40278481003a322423c8c2d119e1d2c448404f8d0e120412182b51152008c240801300ea0eac00e84f50c12172430080790b0a06a423c8751185a135c22d820b0dfa12cc0b3816319d6031c1c380af073e2e54365804f07e20264377802d090a23cc23582f700a1013e03a84eb09ee006c06488b90e0e10f4046807f0f31010e27a860d00860074141804f014e30b423c848107fa30cc467825b1121013e00e847f009701ec0b084f50c061614240888905fd010e24081a8807b18046cd8367085207ac703403586aa393c237401f8536004c43a88b50e9a08ba00bc01704f607cc0eb80830186005c13d81f3039e3a8429a85bc802f06640c2826309fa13e403382a902fe071c73985bc802b14cc2e58017005e2ffa003c9fb000e2be401a8015003e010c4ce828d148e105c13d80b10416))) (q (q (ReplayFast.packedGroup 4 0x2ffa004c00100ca001600080070902233434f8bfe80070fe4000c0010012000c29f800100260014004801d0016342c1c0400b80260004005807b003a1094004800f0122023c00289e30701003e0098001001601ec010837d00ea1064002800f166e0c0401a400f801e004c000800b00f60b9c1be852f000a002400e8e4f00c60184141805c801f004c000801d000a0024007400b800a00040048013003a002c0cb8199001f06141c0400b805e0014000801d0456002c00e80050bc608640aa804d01460fb427680228017004c1e788a9000b004c017800f09d613dc000800b00f600940fb8529000a104c02981f107060664054400f8002007c005c013000200bc01983ed00061a1437c8485185e0f4c21081290006000400e886513fa25146b387b6800b004c017800100660fb2000c027000a0a0404480010cee064c0ea4001804e0014000800b0022182a005c001002600ac0d883b900dd0016009802f004e00ac17382e5005a1b2c00c800f000213d430185850016001425980c707ca00c43618039006e011201cc00f0a5e009c009802b05ca002427f87111a1614540c2819b181500de009802700560b9423040318a5e05ec0488b45007d0016013837d001200740018903000a2512016c02d001d00660018018801f0024001803108fa) (ReplayFast.packedGroup 3 0x380c0084023801204fc00b40218b260054007820b1c960032003c2a30b2500060008006801b0004006401f80022ffa00ec001154900660008868802f0004526401580022aea009c00115dd00460008ad4801f0004500400b80022bfa004c00100160024434400b8002001457f800b001e1bb4577853100ea006c0018017167602741b68aba80130004007800915dd003e00080030d520354500800b00360054434800f01960032007c10d07a22eaa005c00109f2000c13c85310092103c5ff4009800204f400640058002001c0048a4d0a5a001427b807d00020fe40fa8bfe801300040038c4500020024577800107a6)) (q (ReplayFast.packedGroup 2 0xf94009400d8012005c010801902760032010c01509f200a4001401f88fe0002009c023002500560018009002e0054009801f027e006200fc0210036002400b800500161044140801f001e17642c940158042006c27c80a5001e164c002800b0012005c14480190042006c00a8e8504b602cc2e9810b0aea) (ReplayFast.packedGroup 1 0xc23c80008007007c00e8003000a002400b800b001e0a24006800700310036006801b000a002c0048017001e0a2400a83f70022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23651 : (runProg 6 (evenMask 217) (s23651,get4 s23651 0) p23651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h3 h16 h23 h28 h30 h46 h54 h64 h76 h79 h84 h93 h108 h116 h117 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s23651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4968 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2342,Z6732,Z2342,Z2342⟩,Z3858⟩,⟨⟨Z289,(R Z5216 u114 114),Z289,Z289⟩,⟨(R u126 Z1546 126),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4228⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z5345,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1813 u100 100),Z5956,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z3200 126),(R Z7250 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4732 u124 124)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5460 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u120 Z2072 120),Z6432,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3547,(R Z7762 u28 28),Z3547,Z3547⟩,(R (R Z4848 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4993 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5607,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z6766,Z2401,Z2401⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z364 71),(R Z5257 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u16 Z1614 16),(R (R Z5741 u114 114) u124 124),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6994 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z4308 u124 124)⟩,⟨⟨(R u16 Z663 16),Z5366,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1898,Z6000,Z1898,Z1898⟩,⟨Z3258,Z7377,Z3258,Z3258⟩,(R Z4771 u76 76)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5499 u115 115) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2119 121),Z6506,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3616,(R (R Z4877 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5019 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1364 u28 28),Z5637,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2450 u79 79),Z6818,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R (R Z4030 u76 76) u115 115)⟩,⟨⟨(R u65 Z427 65),(R Z5294 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z5791 u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2958 121),Z7100,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4426⟩,⟨⟨(R u16 Z777 16),(R (R Z5404 u114 114) u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1951,Z6202,Z1951,Z1951⟩,⟨Z3339,(R Z7590 u28 28),Z3339,Z3339⟩,(R (R Z4793 u76 76) u114 114)⟩,⟨⟨Z1088,(R (R Z5523 u93 93) u100 100),Z1088,Z1088⟩,⟨(R u108 Z2175 108),(R Z6560 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3690,Z4921⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5043 u114 114) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1393,(R Z5671 u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6849,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,(R Z4106 u117 117)⟩,⟨⟨(R Z487 u76 76),(R Z5323 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1729,(R Z5827 u114 114),Z1729,Z1729⟩,⟨(R u57 Z3031 57),Z7149,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4616 u124 124)⟩,⟨⟨Z864,(R Z5430 u93 93),Z864,Z864⟩,⟨(R u71 Z2018 71),Z6292,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3424,Z7707,Z3424,Z3424⟩,(R (R (R Z4820 u76 76) u93 93) u114 114)⟩,⟨⟨(R u23 (R u7 Z1141 7) 23),(R Z5551 u93 93),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u108 Z2224 108),Z6636,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3750,Z4942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4973 u93 93) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1239 57),(R Z5590 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2347,Z6740,Z2347,Z2347⟩,Z3862⟩,⟨⟨Z293,(R Z5224 u93 93),Z293,Z293⟩,⟨Z1557,(R (R Z5704 u100 100) u117 117),Z1557,Z1557⟩,⟨(R u23 Z2838 23),(R Z6907 u28 28),(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R Z4246 u124 124)⟩,⟨⟨(R u16 Z557 16),(R Z5350 u124 124),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R Z1817 u115 115),Z5968,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u126 Z3206 126),Z7269,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u84 Z1004 84),Z5472,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2086 57),Z6452,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3569,Z7798,Z3569,Z3569⟩,(R (R Z4853 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4998 u100 100) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1317,(R Z5615 u124 124),Z1317,Z1317⟩,⟨Z2413,Z6794,Z2413,Z2413⟩,(R Z3988 u76 76)⟩,⟨⟨(R Z386 u80 80),(R Z5262 u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1637,(R Z5759 u124 124),Z1637,Z1637⟩,⟨(R u57 Z2945 57),Z7046,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4354 u117 117)⟩,⟨⟨Z686,(R Z5376 u114 114),Z686,Z686⟩,⟨(R Z1920 u117 117),Z6010,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7502 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R Z4776 u76 76)⟩,⟨⟨Z1032,(R Z5508 u124 124),Z1032,Z1032⟩,⟨(R u121 Z2126 121),Z6514,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3642,(R (R Z4884 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5025 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1373,(R Z5642 u114 114),Z1373,Z1373⟩,⟨Z2454,Z6831,Z2454,Z2454⟩,(R Z4046 u76 76)⟩,⟨⟨Z450,(R Z5302 u114 114),Z450,Z450⟩,⟨(R u65 Z1695 65),(R Z5796 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2962 121),(R Z7108 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u16 (R (R Z783 u8 8) u15 15) 16),(R (R Z5413 u117 117) u124 124),(R u16 (R (R Z783 u8 8) u15 15) 16),(R u16 (R (R Z783 u8 8) u15 15) 16)⟩,⟨Z1963,Z6216,Z1963,Z1963⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩,(R Z4798 u76 76)⟩,⟨⟨Z1110,(R (R Z5531 u93 93) u100 100),Z1110,Z1110⟩,⟨Z2202,Z6576,Z2202,Z2202⟩,Z3703,Z4926⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5052 u117 117) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1431 84),(R (R Z5676 u100 100) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2632,Z6860,Z2632,Z2632⟩,Z4192⟩,⟨⟨Z491,(R Z5329 u93 93),Z491,Z491⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5839 u114 114) u117 117),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z3056 121),Z7166,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4650 u114 114)⟩,⟨⟨(R u84 Z891 84),(R Z5437 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2023 71),(R Z6364 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3441,(R Z7733 u28 28),Z3441,Z3441⟩,(R Z4828 u76 76)⟩,⟨⟨(R u23 (R u7 Z1148 7) 23),(R Z5558 u93 93),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6656,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3760,(R Z4947 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4980,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1254 57),(R (R Z5596 u100 100) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2384 126),Z6751,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3868⟩,⟨⟨(R u71 Z318 71),(R (R Z5231 u93 93) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u23 Z1571 23),Z5716,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R (R (R Z2877 u87 87) u115 115) u117 117),Z6925,(R (R (R Z2877 u87 87) u115 115) u117 117),(R (R (R Z2877 u87 87) u115 115) u117 117)⟩,Z4274⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5354 u100 100),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1831,Z5984,Z1831,Z1831⟩,⟨Z3231,Z7313,Z3231,Z3231⟩,(R Z4744 u76 76)⟩,⟨⟨(R u84 Z1008 84),(R Z5482 u114 114),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2097 57),Z6472,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3575,(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5006 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1337,(R Z5621 u117 117),Z1337,Z1337⟩,⟨Z2430,Z6806,Z2430,Z2430⟩,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u1 Z398 1),(R Z5271 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1654,(R Z5770 u117 117),Z1654,Z1654⟩,⟨(R u121 Z2949 121),Z7056,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4384 u93 93)⟩,⟨⟨(R Z700 u80 80),Z5381,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1924,Z6052,Z1924,Z1924⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7547,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4784 u76 76)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5513 u93 93),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6532,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3651,(R (R (R Z4889 u76 76) u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5034 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1384,(R Z5652 u124 124),Z1384,Z1384⟩,⟨(R u108 Z2485 108),Z6838,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z4060⟩,⟨⟨Z459,(R Z5313 u93 93),Z459,Z459⟩,⟨(R u65 Z1703 65),(R Z5806 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5420 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1974 u118 118),Z6252,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3373,Z7611,Z3373,Z3373⟩,(R Z4806 u76 76)⟩,⟨⟨(R Z1125 u118 118),(R (R Z5536 u93 93) u114 114),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2212 u44 44),Z6592,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3713,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5195,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5681 u100 100) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u54 Z2725 54),Z6866,(R u54 Z2725 54),(R u54 Z2725 54)⟩,(R Z4206 u100 100)⟩,⟨⟨Z503,(R (R Z5335 u93 93) u115 115),Z503,Z503⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5855 u114 114) u115 115) u124 124),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7219,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4680 u114 114) u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z5444 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6410 u28 28),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z3454,(R Z7741 u28 28),Z3454,Z3454⟩,(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R Z5562 u93 93) u117 117),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨Z2295,Z6708,Z2295,Z2295⟩,Z3789,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4987 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1276 121),(R Z5602 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2391 126),Z6757,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3882⟩,⟨⟨(R u71 Z329 71),(R Z5243 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u93 93),(R Z5732 u114 114),(R (R (R Z1603 u79 79) u87 87) u93 93),(R (R (R Z1603 u79 79) u87 87) u93 93)⟩,⟨(R u120 Z2914 120),Z6984,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4294 u115 115)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5362 u100 100),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1871,(R Z5992 u28 28),Z1871,Z1871⟩,⟨Z3247,Z7346,Z3247,Z3247⟩,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5494 u114 114) u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2105,Z6492,Z2105,Z2105⟩,Z3593,(R (R Z4866 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5013,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,Z5631,Z1341,Z1341⟩,⟨Z2439,Z6811,Z2439,Z2439⟩,(R Z4014 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5281 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1658 u80 80),(R Z5778 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2954 121),Z7083,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z704 u80 80),(R Z5393 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u54 Z1934 54),Z6104,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3323,Z7580,Z3323,Z3323⟩,(R Z4788 u76 76)⟩,⟨⟨(R u54 Z1080 54),(R (R Z5519 u93 93) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u108 Z2164 108),(R Z6544 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3663,(R (R (R Z4894 u76 76) u115 115) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z5038 u117 117),(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1389,(R (R Z5659 u100 100) u117 117),Z1389,Z1389⟩,⟨(R Z2504 u80 80),(R Z6843 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z4082⟩,⟨⟨Z476,Z5317,Z476,Z476⟩,⟨Z1714,(R Z5818 u115 115),Z1714,Z1714⟩,⟨(R u57 Z3021 57),(R Z7136 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4562⟩,⟨⟨(R u65 Z851 65),(R (R Z5425 u93 93) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2010 71),Z6268,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3413,Z7635,Z3413,Z3413⟩,(R (R Z4813 u76 76) u93 93)⟩,⟨⟨(R u23 (R u7 Z1132 7) 23),(R Z5543 u93 93),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 Z2220 108),Z6618,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3722,(R Z4938 u93 93)⟩⟩,⟨⟨⟨Z285,(R Z5204 u117 117),Z285,Z285⟩,⟨(R u126 Z1541 126),(R (R Z5689 u100 100) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6885,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4218⟩,⟨⟨Z535,(R Z5340 u100 100),Z535,Z535⟩,⟨Z1773,(R (R Z5862 u114 114) u124 124),Z1773,Z1773⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7241,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4714 u117 117) u124 124)⟩,⟨⟨(R u23 Z935 23),(R (R Z5450 u100 100) u117 117),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u120 Z2059 120),Z6422,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3470,(R Z7747 u28 28),Z3470,Z3470⟩,(R (R Z4841 u76 76) u100 100)⟩,⟨⟨Z1222,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),Z6718,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3835,(R Z4962 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4969 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5583 u93 93) u117 117),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2344,Z6735,Z2344,Z2344⟩,Z3859⟩,⟨⟨Z290,(R Z5218 u117 117),Z290,Z290⟩,⟨(R Z1547 u93 93),(R (R Z5697 u100 100) u114 114),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6898,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4230 u114 114)⟩,⟨⟨(R u16 Z547 16),(R Z5346 u114 114),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5958,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u126 Z3202 126),(R Z7252 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4734 u76 76)⟩,⟨⟨(R u84 Z1001 84),Z5463,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u120 Z2076 120),Z6440,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3563,Z7769,Z3563,Z3563⟩,(R Z4850 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4994 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5609,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6772,Z2402,Z2402⟩,(R Z3982 u76 76)⟩,⟨⟨(R u71 Z366 71),Z5258,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5742 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2939 57),(R Z6995 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4316 u93 93)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5367 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1899,Z6002,Z1899,Z1899⟩,⟨Z3259,(R Z7491 u28 28),Z3259,Z3259⟩,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z1023,(R Z5502 u115 115),Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z6508,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3619,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5020,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1365 u28 28),(R (R Z5638 u114 114) u115 115),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2451 u79 79),Z6821,(R Z2451 u79 79),(R Z2451 u79 79)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z5298 u114 114) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1689 65),(R Z5792 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2959 121),Z7102,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4442⟩,⟨⟨(R u16 (R (R Z779 u8 8) u15 15) 16),(R (R Z5406 u114 114) u124 124),(R u16 (R (R Z779 u8 8) u15 15) 16),(R u16 (R (R Z779 u8 8) u15 15) 16)⟩,⟨Z1954,Z6206,Z1954,Z1954⟩,⟨Z3341,(R Z7591 u28 28),Z3341,Z3341⟩,(R (R Z4794 u76 76) u115 115)⟩,⟨⟨(R u54 Z1089 54),(R (R Z5524 u93 93) u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 Z2177 108),(R Z6566 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3691,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5045 u114 114) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1421,(R Z5672 u100 100),Z1421,Z1421⟩,⟨(R u54 Z2567 54),Z6851,(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z488 u76 76),Z5326,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1734,(R Z5831 u115 115),Z1734,Z1734⟩,⟨(R u57 Z3032 57),Z7153,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4630 u115 115)⟩,⟨⟨Z873,(R Z5431 u100 100),Z873,Z873⟩,⟨(R u71 Z2019 71),Z6352,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3425,Z7709,Z3425,Z3425⟩,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨(R u23 (R u7 Z1143 7) 23),(R Z5552 u93 93),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2241,Z6642,Z2241,Z2241⟩,Z3752,Z4944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4975 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1242 57),(R Z5591 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2377 126),Z6741,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3863⟩,⟨⟨Z294,(R Z5225 u93 93),Z294,Z294⟩,⟨Z1560,Z5710,Z1560,Z1560⟩,⟨(R u23 Z2840 23),Z6916,(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R Z4248 u124 124)⟩,⟨⟨Z599,Z5351,Z599,Z599⟩,⟨Z1819,Z5976,Z1819,Z1819⟩,⟨(R u126 Z3209 126),Z7271,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4738 u76 76)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5475 u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2089 57),(R Z6456 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3570,Z7800,Z3570,Z3570⟩,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5000 u100 100) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1326,Z5616,Z1326,Z1326⟩,⟨(R (R Z2423 u15 15) u39 39),Z6795,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨Z387,(R Z5264 u117 117),Z387,Z387⟩,⟨Z1639,(R Z5763 u115 115),Z1639,Z1639⟩,⟨(R u57 Z2946 57),Z7048,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4356 u117 117)⟩,⟨⟨Z695,(R Z5377 u115 115),Z695,Z695⟩,⟨(R Z1921 u117 117),Z6012,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3293 126),Z7514,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R (R Z4778 u76 76) u114 114)⟩,⟨⟨(R u23 Z1038 23),(R (R Z5509 u93 93) u100 100),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨Z2136,Z6516,Z2136,Z2136⟩,Z3644,(R (R Z4885 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5030 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1375,(R (R Z5643 u115 115) u117 117),Z1375,Z1375⟩,⟨(R u16 Z2463 16),Z6832,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z4054⟩,⟨⟨Z452,(R (R Z5303 u115 115) u117 117),Z452,Z452⟩,⟨(R u65 Z1698 65),(R (R Z5802 u114 114) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2963 121),Z7121,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5414 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1965,Z6224,Z1965,Z1965⟩,⟨Z3355,Z7605,Z3355,Z3355⟩,(R (R Z4799 u76 76) u93 93)⟩,⟨⟨Z1116,(R Z5532 u93 93),Z1116,Z1116⟩,⟨Z2207,Z6580,Z2207,Z2207⟩,Z3707,Z4927⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5053 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5678 u100 100) u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2634 u52 52),Z6862,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4196⟩,⟨⟨(R Z492 u76 76),(R Z5332 u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1760 u100 100),(R (R Z5841 u114 114) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z3057 121),(R Z7178 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4654 u115 115)⟩,⟨⟨(R u84 Z892 84),(R Z5439 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2030,Z6404,Z2030,Z2030⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩,(R Z4830 u76 76)⟩,⟨⟨(R u23 (R u7 Z1149 7) 23),(R Z5559 u93 93),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z6672,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3762,(R Z4948 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4981,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1265 121),(R Z5597 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2386 126),Z6752,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3875⟩,⟨⟨(R u71 Z319 71),(R (R Z5233 u93 93) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1586,(R Z5719 u114 114),Z1586,Z1586⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z4276⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5357 u100 100) u114 114),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5986,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4745 u76 76) u114 114)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5484 u117 117),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u57 Z2099 57),Z6474,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3579,(R (R Z4862 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5008 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1338,(R Z5626 u114 114),Z1338,Z1338⟩,⟨Z2433,Z6807,Z2433,Z2433⟩,(R Z4006 u76 76)⟩,⟨⟨(R u1 Z401 1),(R Z5273 u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1655 u80 80),(R (R Z5774 u114 114) u115 115),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2950 121),Z7057,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4394 u93 93)⟩,⟨⟨(R Z701 u80 80),(R Z5384 u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1925,Z6056,Z1925,Z1925⟩,⟨(R u126 Z3306 126),Z7549,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4785 u76 76) u93 93)⟩,⟨⟨Z1076,(R Z5514 u93 93),Z1076,Z1076⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6536 u28 28),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3656,(R (R (R Z4890 u76 76) u114 114) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5035,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1385,(R Z5653 u100 100),Z1385,Z1385⟩,⟨(R u108 Z2486 108),(R Z6839 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z4064⟩,⟨⟨Z460,Z5314,Z460,Z460⟩,⟨(R u65 Z1704 65),(R Z5810 u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z3018,(R Z7129 u28 28),Z3018,Z3018⟩,(R Z4510 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5421 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1975 u118 118),(R Z6256 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3375,Z7613,Z3375,Z3375⟩,(R (R Z4807 u76 76) u114 114)⟩,⟨⟨(R Z1126 u118 118),(R (R Z5537 u93 93) u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2213 u44 44),Z6600,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3715,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5197,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5683 u100 100) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u54 Z2726 54),Z6868,(R u54 Z2726 54),(R u54 Z2726 54)⟩,Z4212⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5336 u93 93) u117 117),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1765,(R (R Z5856 u114 114) u115 115),Z1765,Z1765⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7220,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R Z915 u114 114),(R Z5446 u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z6412 u28 28),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z3456,(R Z7742 u28 28),Z3456,Z3456⟩,(R (R Z4836 u76 76) u124 124)⟩,⟨⟨(R u84 Z1219 84),(R Z5565 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2308,Z6713,Z2308,Z2308⟩,Z3823,(R Z4954 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4989 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1277 121),(R Z5603 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2393 126),Z6758,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3883⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z5249 u100 100),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R (R Z1604 u79 79) u87 87),(R Z5736 u124 124),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6985,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R Z4298 u117 117)⟩,⟨⟨Z652,Z5363,Z652,Z652⟩,⟨Z1876,Z5994,Z1876,Z1876⟩,⟨Z3255,(R Z7355 u28 28),Z3255,Z3255⟩,(R Z4750 u76 76)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5495 u114 114) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u121 Z2112 121),(R Z6494 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3596,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5015 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1358,(R Z5632 u114 114),Z1358,Z1358⟩,⟨Z2441,Z6813,Z2441,Z2441⟩,(R Z4018 u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z5286 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1659,(R (R Z5784 u117 117) u124 124),Z1659,Z1659⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4414 u93 93) u124 124)⟩,⟨⟨(R u16 Z770 16),(R Z5395 u124 124),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u54 Z1936 54),Z6172,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3327,Z7581,Z3327,Z3327⟩,(R Z4789 u76 76)⟩,⟨⟨Z1082,(R Z5520 u93 93),Z1082,Z1082⟩,⟨(R u108 Z2166 108),(R Z6548 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3665,(R (R (R Z4899 u76 76) u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z5040 u124 124),(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨Z1390,(R Z5662 u100 100),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R Z6845 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4084⟩,⟨⟨Z484,Z5318,Z484,Z484⟩,⟨Z1723,(R Z5819 u117 117),Z1723,Z1723⟩,⟨(R u57 Z3022 57),Z7140,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4584 u124 124)⟩,⟨⟨(R u65 Z853 65),(R (R Z5426 u93 93) u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2012 71),Z6272,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3415,(R Z7646 u28 28),Z3415,Z3415⟩,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩,⟨⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5545 u93 93) u114 114),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u108 Z2221 108),Z6630,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3733,Z4939⟩⟩,⟨⟨⟨Z286,(R Z5206 u124 124),Z286,Z286⟩,⟨(R u126 Z1542 126),(R (R Z5691 u100 100) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6888,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4220⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5341,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R (R Z5864 u115 115) u117 117) u124 124),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u126 Z3195 126),Z7243,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u84 Z945 84),(R Z5453 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 Z2064 120),Z6424,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3471,(R Z7749 u28 28),Z3471,Z3471⟩,(R (R (R Z4843 u76 76) u100 100) u114 114)⟩,⟨⟨(R u120 Z1223 120),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6719,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3837,Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4971 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 Z1228 120),(R (R Z5586 u93 93) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2345,Z6737,Z2345,Z2345⟩,Z3860⟩,⟨⟨Z291,(R Z5222 u93 93),Z291,Z291⟩,⟨Z1553,(R (R (R Z5698 u100 100) u115 115) u117 117),Z1553,Z1553⟩,⟨Z2825,Z6904,Z2825,Z2825⟩,(R Z4238 u117 117)⟩,⟨⟨Z548,(R Z5347 u115 115),Z548,Z548⟩,⟨(R (R Z1815 u100 100) u115 115),Z5962,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u126 Z3203 126),Z7265,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4735 u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z5467 u114 114),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2078 u100 100),Z6446,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3564,Z7771,Z3564,Z3564⟩,(R Z4851 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4995 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5611 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2404,Z6778,Z2404,Z2404⟩,(R Z3984 u76 76)⟩,⟨⟨(R u71 Z367 71),Z5259,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1633,(R (R Z5748 u117 117) u124 124),Z1633,Z1633⟩,⟨(R u57 Z2940 57),Z7009,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4322 u100 100)⟩,⟨⟨Z683,(R Z5369 u117 117),Z683,Z683⟩,⟨Z1902,Z6004,Z1902,Z1902⟩,⟨Z3260,Z7493,Z3260,Z3260⟩,(R Z4773 u76 76)⟩,⟨⟨(R u23 Z1025 23),(R (R Z5504 u117 117) u124 124),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u121 Z2123 121),Z6510,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3620,(R (R Z4881 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5021,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1368,(R (R Z5639 u114 114) u117 117),Z1368,Z1368⟩,⟨(R Z2452 u79 79),Z6822,(R Z2452 u79 79),(R Z2452 u79 79)⟩,(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z5299 u114 114) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1692 65),(R Z5794 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2960 121),Z7106,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4448 u114 114)⟩,⟨⟨(R u16 (R (R Z780 u8 8) u15 15) 16),(R Z5407 u114 114),(R u16 (R (R Z780 u8 8) u15 15) 16),(R u16 (R (R Z780 u8 8) u15 15) 16)⟩,⟨Z1957,Z6212,Z1957,Z1957⟩,⟨Z3351,(R Z7592 u28 28),Z3351,Z3351⟩,(R (R Z4795 u76 76) u117 117)⟩,⟨⟨Z1105,(R (R (R Z5526 u93 93) u100 100) u114 114),Z1105,Z1105⟩,⟨Z2187,(R Z6568 u28 28),Z2187,Z2187⟩,Z3692,Z4924⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5046 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1422 84),(R (R Z5674 u100 100) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u54 Z2579 54),Z6853,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4116 u124 124)⟩,⟨⟨(R Z489 u76 76),(R Z5327 u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1743,(R (R Z5833 u117 117) u124 124),Z1743,Z1743⟩,⟨(R u57 Z3033 57),Z7155,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4632 u115 115)⟩,⟨⟨Z882,Z5433,Z882,Z882⟩,⟨(R u71 Z2021 71),Z6356,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3427,Z7712,Z3427,Z3427⟩,(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5553 u93 93) u114 114),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u108 Z2269 108),Z6650,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3757,Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4977 u93 93) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1248 57),(R (R Z5592 u100 100) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),Z6743,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3864⟩,⟨⟨Z295,(R Z5227 u93 93),Z295,Z295⟩,⟨Z1566,(R Z5711 u114 114),Z1566,Z1566⟩,⟨(R u23 Z2843 23),Z6920,(R u23 Z2843 23),(R u23 Z2843 23)⟩,(R Z4260 u93 93)⟩,⟨⟨Z609,(R Z5352 u100 100),Z609,Z609⟩,⟨Z1822,Z5978,Z1822,Z1822⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7273,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5476 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z2093 57),Z6460,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3572,Z7809,Z3572,Z3572⟩,(R (R Z4857 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5001 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1328,(R Z5619 u114 114),Z1328,Z1328⟩,⟨(R (R Z2426 u15 15) u39 39),Z6801,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R u1 Z389 1),(R Z5266 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1641,(R Z5766 u124 124),Z1641,Z1641⟩,⟨(R u57 Z2947 57),Z7050,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4364 u124 124)⟩,⟨⟨Z696,(R Z5378 u117 117),Z696,Z696⟩,⟨(R Z1922 u117 117),Z6020,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3294 126),Z7515,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5510 u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2145,Z6524,Z2145,Z2145⟩,Z3645,(R (R Z4887 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5031 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1378,(R (R Z5648 u117 117) u124 124),Z1378,Z1378⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6834,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z4056⟩,⟨⟨Z453,(R (R Z5308 u117 117) u124 124),Z453,Z453⟩,⟨(R u65 Z1700 65),(R (R Z5803 u114 114) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2964 121),Z7123,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z5418 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u118 118),Z6244,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3359,Z7607,Z3359,Z3359⟩,(R Z4800 u76 76)⟩,⟨⟨Z1119,(R Z5534 u93 93),Z1119,Z1119⟩,⟨Z2209,Z6582,Z2209,Z2209⟩,Z3708,Z4929⟩⟩,⟨⟨⟨Z247,(R Z5056 u124 124),Z247,Z247⟩,⟨Z1461,(R Z5679 u100 100),Z1461,Z1461⟩,⟨(R Z2635 u52 52),Z6863,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4198 u93 93)⟩,⟨⟨Z493,(R Z5333 u93 93),Z493,Z493⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5842 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z3060 121),Z7181,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4666 u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z5441 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z2041,Z6406,Z2041,Z2041⟩,⟨Z3445,(R Z7736 u28 28),Z3445,Z3445⟩,(R (R Z4832 u76 76) u114 114)⟩,⟨⟨Z1182,(R (R Z5560 u93 93) u114 114),Z1182,Z1182⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z6680,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,Z3763,(R Z4950 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4983,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1270 121),Z5599,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2388 126),Z6753,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3880⟩,⟨⟨(R u71 Z322 71),Z5239,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5726 u114 114),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6964,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4286⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z5359 u100 100) u117 117),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5988,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7325,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4746 u76 76) u115 115)⟩,⟨⟨(R u84 Z1010 84),Z5487,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u57 Z2100 57),Z6476,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3589,(R (R Z4863 u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5010 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1339,(R Z5628 u117 117),Z1339,Z1339⟩,⟨Z2435,(R Z6808 u28 28),Z2435,Z2435⟩,(R Z4010 u76 76)⟩,⟨⟨(R u1 Z402 1),Z5276,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1656 u80 80),(R (R Z5775 u114 114) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2952 121),(R Z7058 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4400 u93 93) u114 114)⟩,⟨⟨(R Z702 u80 80),(R Z5386 u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1928,Z6074,Z1928,Z1928⟩,⟨Z3317,(R Z7568 u28 28),Z3317,Z3317⟩,(R Z4786 u76 76)⟩,⟨⟨Z1077,(R (R Z5515 u93 93) u114 114),Z1077,Z1077⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6538 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3658,(R (R (R Z4892 u76 76) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5036 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1386,(R Z5656 u100 100),Z1386,Z1386⟩,⟨(R u108 Z2491 108),(R Z6840 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R Z4068 u93 93)⟩,⟨⟨Z461,(R Z5315 u100 100),Z461,Z461⟩,⟨Z1706,(R (R Z5812 u117 117) u124 124),Z1706,Z1706⟩,⟨(R u57 Z3019 57),(R Z7130 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4532 u114 114)⟩,⟨⟨(R u65 Z847 65),(R Z5422 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1976 u118 118),Z6260,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3376,Z7617,Z3376,Z3376⟩,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R Z1127 u118 118),(R (R Z5538 u93 93) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2214 u44 44),Z6602,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3716,Z4936⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5198,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5686 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2729 54),Z6877,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4214⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5338 u93 93) u124 124),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1767,(R (R (R Z5858 u114 114) u117 117) u124 124),Z1767,Z1767⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7222,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨Z917,(R Z5447 u100 100),Z917,Z917⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6416,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z3458,(R Z7743 u28 28),Z3458,Z3458⟩,(R Z4837 u76 76)⟩,⟨⟨(R u84 Z1220 84),(R (R Z5566 u93 93) u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2310,Z6715,Z2310,Z2310⟩,Z3830,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1282 u93 93),(R Z5604 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2394 126),Z6761,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3886⟩,⟨⟨(R u71 Z361 71),(R (R Z5252 u100 100) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R Z5738 u114 114) u115 115),(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6992 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u16 Z653 16),Z5364,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1879,Z5996,Z1879,Z1879⟩,⟨Z3256,(R Z7356 u28 28),Z3256,Z3256⟩,(R Z4768 u76 76)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5497 u114 114) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u121 Z2115 121),Z6500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3613,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5016 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1360,(R Z5634 u117 117),Z1360,Z1360⟩,⟨Z2444,Z6815,Z2444,Z2444⟩,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z5288 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),(R Z5785 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2956 121),Z7096,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R u16 Z771 16),(R Z5397 u114 114),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1937,Z6188,Z1937,Z1937⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩,(R Z4791 u76 76)⟩,⟨⟨(R u54 Z1083 54),(R (R Z5521 u93 93) u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2171,(R Z6550 u28 28),Z2171,Z2171⟩,Z3670,(R (R Z4900 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5041,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1391,(R (R Z5666 u100 100) u114 114),Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z6847 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4092⟩,⟨⟨Z485,(R Z5321 u114 114),Z485,Z485⟩,⟨Z1724,(R (R Z5824 u114 114) u117 117),Z1724,Z1724⟩,⟨(R u57 Z3029 57),Z7145,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4590⟩,⟨⟨(R u65 Z854 65),(R (R Z5427 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2013 71),Z6276,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3417,(R Z7689 u28 28),Z3417,Z3417⟩,(R (R Z4816 u76 76) u93 93)⟩,⟨⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5547 u93 93) u117 117),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u108 Z2222 108),Z6632,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3735,(R Z4940 u100 100)⟩⟩,⟨⟨⟨Z287,Z5207,Z287,Z287⟩,⟨(R u126 Z1544 126),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6889,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4224⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z5342,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5868 u115 115) u124 124),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u126 Z3198 126),(R Z7248 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4718 u117 117)⟩,⟨⟨(R (R Z969 u87 87) u115 115),Z5456,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u120 Z2070 120),Z6428,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3472,(R Z7751 u28 28),Z3472,Z3472⟩,(R (R (R Z4845 u76 76) u100 100) u117 117)⟩,⟨⟨(R u120 Z1224 120),(R (R Z5576 u93 93) u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6720,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3840,(R Z4966 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4972 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1235,(R Z5589 u100 100),Z1235,Z1235⟩,⟨Z2346,(R Z6738 u28 28),Z2346,Z2346⟩,Z3861⟩,⟨⟨Z292,(R (R Z5223 u93 93) u100 100),Z292,Z292⟩,⟨Z1554,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1554,Z1554⟩,⟨Z2836,Z6906,Z2836,Z2836⟩,(R Z4240 u117 117)⟩,⟨⟨(R u16 Z551 16),(R Z5348 u117 117),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R Z1816 u100 100) u115 115),Z5964,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u126 Z3205 126),Z7267,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5469 u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2083,Z6448,Z2083,Z2083⟩,⟨Z3566,Z7777,Z3566,Z3566⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4996 u100 100) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5613 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2407,Z6793,Z2407,Z2407⟩,(R Z3986 u76 76)⟩,⟨⟨(R u71 Z370 71),Z5260,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1634,(R Z5749 u117 117),Z1634,Z1634⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4350 u115 115)⟩,⟨⟨Z684,Z5372,Z684,Z684⟩,⟨Z1919,Z6008,Z1919,Z1919⟩,⟨Z3261,Z7494,Z3261,Z3261⟩,(R Z4774 u76 76)⟩,⟨⟨(R u23 Z1027 23),(R Z5505 u117 117),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u121 Z2125 121),Z6512,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3633,(R (R Z4883 u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5023 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1372,(R (R Z5641 u114 114) u124 124),Z1372,Z1372⟩,⟨(R Z2453 u79 79),(R Z6829 u28 28),(R Z2453 u79 79),(R Z2453 u79 79)⟩,(R (R Z4044 u76 76) u124 124)⟩,⟨⟨Z440,(R (R Z5301 u114 114) u124 124),Z440,Z440⟩,⟨(R u65 Z1694 65),Z5795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2961 121),Z7107,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u16 (R (R Z782 u8 8) u15 15) 16),(R (R Z5408 u115 115) u117 117),(R u16 (R (R Z782 u8 8) u15 15) 16),(R u16 (R (R Z782 u8 8) u15 15) 16)⟩,⟨Z1961,Z6214,Z1961,Z1961⟩,⟨Z3352,(R Z7594 u28 28),Z3352,Z3352⟩,(R (R Z4797 u76 76) u124 124)⟩,⟨⟨Z1108,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1108,Z1108⟩,⟨Z2189,Z6574,Z2189,Z2189⟩,Z3696,(R Z4925 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5047 u115 115) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1425 84),(R (R Z5675 u100 100) u115 115),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6856,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4190⟩,⟨⟨(R Z490 u76 76),(R (R Z5328 u93 93) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1756,(R Z5834 u117 117),Z1756,Z1756⟩,⟨(R u57 Z3034 57),Z7164,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4644 u124 124)⟩,⟨⟨Z884,Z5435,Z884,Z884⟩,⟨(R u71 Z2022 71),Z6360,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3430,Z7713,Z3430,Z3430⟩,(R (R Z4825 u76 76) u93 93)⟩,⟨⟨(R u23 (R u7 Z1146 7) 23),(R (R Z5555 u93 93) u117 117),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u124 124),Z6652,(R (R u108 (R Z2289 u100 100) 108) u124 124),(R (R u108 (R Z2289 u100 100) 108) u124 124)⟩,Z3759,(R Z4946 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4979 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1253 57),(R (R Z5594 u100 100) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2382 126),Z6747,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3866⟩,⟨⟨Z296,(R (R Z5229 u93 93) u114 114),Z296,Z296⟩,⟨(R u23 Z1568 23),(R Z5715 u124 124),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u120 Z2859 120),(R Z6922 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4266 u100 100)⟩,⟨⟨Z618,(R Z5353 u100 100),Z618,Z618⟩,⟨Z1825,Z5980,Z1825,Z1825⟩,⟨Z3211,Z7275,Z3211,Z3211⟩,(R Z4743 u76 76)⟩,⟨⟨(R u84 Z1007 84),(R Z5477 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2095 57),Z6468,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3574,Z7824,Z3574,Z3574⟩,(R Z4858 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5004,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1336,(R Z5620 u115 115),Z1336,Z1336⟩,⟨Z2428,Z6805,Z2428,Z2428⟩,(R Z3998 u76 76)⟩,⟨⟨(R u1 Z396 1),Z5267,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1653 u80 80),(R Z5768 u114 114),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7054,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R Z699 u80 80),(R Z5380 u124 124),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1923 u117 117),Z6028,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7541,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5511 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6530,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3647,(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5032 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1379,(R Z5649 u117 117),Z1379,Z1379⟩,⟨(R u108 Z2481 108),Z6836,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z4058⟩,⟨⟨Z456,(R Z5309 u117 117),Z456,Z456⟩,⟨(R u65 Z1701 65),(R (R Z5805 u114 114) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7127,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u1 Z823 1),(R (R Z5419 u93 93) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u118 118),Z6248,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3372,Z7609,Z3372,Z3372⟩,(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R Z1124 u118 118),(R Z5535 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2210 u44 44),Z6584,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3710,(R Z4931 u114 114)⟩⟩,⟨⟨⟨Z265,(R Z5194 u93 93),Z265,Z265⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5680 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z6864,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4200 u93 93)⟩,⟨⟨Z496,(R (R Z5334 u93 93) u114 114),Z496,Z496⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5848 u117 117) u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7217 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4670⟩,⟨⟨(R u84 Z902 84),(R Z5443 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6408,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3449,(R Z7738 u28 28),Z3449,Z3449⟩,(R (R Z4833 u76 76) u115 115)⟩,⟨⟨(R u23 Z1184 23),(R (R Z5561 u93 93) u115 115),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z6688,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,Z3776,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4985 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1271 121),Z5601,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2390 126),(R Z6754 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3881⟩,⟨⟨(R u71 Z326 71),(R Z5241 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5728 u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6972 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4292 u114 114)⟩,⟨⟨(R Z650 u93 93),(R (R Z5361 u100 100) u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5990 u28 28),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7336,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5488 u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u57 Z2102 57),Z6484,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3591,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5011,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1340,(R Z5630 u124 124),Z1340,Z1340⟩,⟨Z2438,Z6810,Z2438,Z2438⟩,(R Z4012 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5279 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1657 u80 80),(R (R Z5777 u114 114) u124 124),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2953 121),Z7065,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4402 u93 93) u115 115)⟩,⟨⟨Z703,(R Z5391 u114 114),Z703,Z703⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩,(R (R Z4787 u76 76) u100 100)⟩,⟨⟨Z1079,(R (R Z5517 u93 93) u117 117),Z1079,Z1079⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6542 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3661,(R (R Z4893 u76 76) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5037 u115 115),Z141,Z141⟩,⟨Z1388,(R (R Z5657 u100 100) u114 114),Z1388,Z1388⟩,⟨(R u108 Z2497 108),(R Z6841 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R Z4074 u100 100)⟩,⟨⟨Z462,Z5316,Z462,Z462⟩,⟨Z1712,(R Z5817 u114 114),Z1712,Z1712⟩,⟨(R u57 Z3020 57),(R Z7132 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4540 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5423 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2007 71),Z6266,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3380,(R Z7633 u28 28),Z3380,Z3380⟩,(R Z4812 u76 76)⟩,⟨⟨(R Z1128 u118 118),(R Z5541 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2219 108),Z6610,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3719,Z4937⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z5202 u114 114),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u126 Z1539 126),(R (R Z5687 u100 100) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2735,Z6882,Z2735,Z2735⟩,Z4216⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5339 u93 93),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1768,(R (R Z5859 u114 114) u117 117),Z1768,Z1768⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7240,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4692 u114 114)⟩,⟨⟨(R u23 Z928 23),(R (R Z5448 u100 100) u114 114),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z2058,Z6418,Z2058,Z2058⟩,⟨Z3469,(R Z7745 u28 28),Z3469,Z3469⟩,(R (R Z4840 u76 76) u100 100)⟩,⟨⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5568 u93 93) u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6717,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3833,(R Z4960 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4991 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,(R Z5606 u124 124),Z1288,Z1288⟩,⟨Z2396,Z6763,Z2396,Z2396⟩,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z363 71),(R (R Z5254 u100 100) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,(R (R Z5739 u114 114) u117 117),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6993 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R Z4306 u124 124)⟩,⟨⟨(R u16 Z654 16),Z5365,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5998,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z3257,Z7370,Z3257,Z3257⟩,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5498 u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3615,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5017 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1363 u28 28),(R Z5636 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u79 79),Z6817,(R Z2449 u79 79),(R Z2449 u79 79)⟩,(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R u65 Z424 65),(R Z5292 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1666 1),Z5789,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u16 Z774 16),(R Z5399 u117 117),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u54 Z1940 54),Z6192,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩,(R Z4792 u76 76)⟩,⟨⟨(R u54 Z1086 54),(R (R Z5522 u93 93) u100 100),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u108 Z2173 108),(R Z6552 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3689,(R (R Z4903 u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z5042 u114 114) u115 115),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1392,(R (R Z5668 u100 100) u117 117),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4098 u114 114)⟩,⟨⟨Z486,(R Z5322 u115 115),Z486,Z486⟩,⟨Z1726,(R (R Z5826 u114 114) u124 124),Z1726,Z1726⟩,⟨(R u57 Z3030 57),Z7147,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4594⟩,⟨⟨(R u65 Z856 65),(R (R Z5429 u93 93) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2016 71),Z6284,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3422,Z7705,Z3422,Z3422⟩,(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R u23 (R u7 Z1139 7) 23),(R Z5550 u93 93),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u108 Z2223 108),Z6634,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3737,Z4941⟩⟩,⟨⟨⟨Z288,(R Z5210 u100 100),Z288,Z288⟩,⟨(R u126 Z1545 126),(R (R (R Z5694 u100 100) u114 114) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6890,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4226⟩,⟨⟨(R Z543 u76 76),Z5344,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5871 u117 117) u124 124),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u126 Z3199 126),(R Z7249 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4720 u117 117)⟩,⟨⟨(R u84 Z998 84),(R Z5458 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2071,Z6430,Z2071,Z2071⟩,⟨Z3475,(R Z7753 u28 28),Z3475,Z3475⟩,(R (R (R Z4847 u76 76) u100 100) u124 124)⟩,⟨⟨(R u84 Z1225 84),(R (R (R Z5577 u93 93) u115 115) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,Z6724,Z2336,Z2336⟩,Z3854,(R (R Z4967 u93 93) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23651 ok23651)
