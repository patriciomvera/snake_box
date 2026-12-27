import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s18258 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864790089602433076) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 7674737328758622568468) (lf 15503646887) (lf 15503646887)) (lf 1712209) (lf 3309863)) (node (node (lf 81000833945388945089052676) (lf 131954280939584) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040583343) (lf 972886384317087812) (lf 16040583343) (lf 16040583343)) (lf 69825364451415) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 1103492968507588616) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16711688377) (lf 1071986469458690250) (lf 5771984907)) (node (node (lf 990878240020267148) (lf 7231916385199915925512) (lf 990878240020267148) (lf 990878240020267148)) (lf 5704884293) (lf 16712130791) (lf 1116991674103791644))) (node (node (node (lf 1597575) (lf 8043735278220454035508) (lf 1597575) (lf 1597575)) (node (lf 101166882259080) (lf 891813891624452122) (lf 101166882259080) (lf 101166882259080)) (lf 14698586323) (lf 3260743)) (node (node (lf 1433745) (lf 136353669611596) (lf 1433745) (lf 1433745)) (lf 132503030833297) (lf 53332689952801) (lf 126454307282972)) (node (node (lf 10805764245) (lf 1103469879971020826) (lf 10805764245) (lf 10805764245)) (lf 368669) (lf 132507192090799) (lf 136353670062164)) (node (node (lf 14966579355) (lf 8781541966586139164680) (lf 14966579355) (lf 14966579355)) (lf 663623) (lf 69826438225983) (lf 6715425585324827770924))) (node (node (node (lf 4630683653) (lf 8634085131775761973300) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 8191237164420267802660) (lf 26941055082509) (lf 26941055082509)) (lf 12618104422856248672278) (lf 3359067)) (node (node (lf 3288473609) (lf 136354072313942) (lf 3288473609) (lf 3288473609)) (lf 1482805) (lf 1013430876934635680) (lf 98961818288139)) (node (node (lf 828750302433935496) (lf 1103489673596534846) (lf 828750302433935496) (lf 828750302433935496)) (lf 17114325167) (lf 9372026984762365821102) (lf 126458870366219)) (node (node (lf 123708011454621) (lf 972858892767887372) (lf 123708011454621) (lf 123708011454621)) (lf 1053962173196812426) (lf 3211529) (lf 864785692227010604))) (node (node (node (lf 1368199) (lf 136355549462582) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 999903583229689918) (lf 4228259887) (lf 4228259887)) (lf 120410684874907) (lf 3359083)) (node (node (lf 1204243) (lf 1144046261780856928) (lf 1204243) (lf 1204243)) (lf 106115288719541) (lf 1108016365720846502) (lf 954863182198259723)) (node (node (lf 8043492070650799079562) (lf 7231790284410349322248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5033746499) (lf 2007219) (lf 6715389547731715719196)) (node (node (lf 15235113123) (lf 936849886958714892) (lf 15235113123) (lf 15235113123)) (lf 5302214727) (lf 3227927) (lf 1035951071141036076)))) (node (node (node (node (lf 286731) (lf 8265006135112823734324) (lf 286731) (lf 286731)) (node (lf 11208532105) (lf 972891878654083092) (lf 11208532105) (lf 11208532105)) (lf 132506252353743) (lf 3244331)) (node (node (lf 6346382602072256233604) (lf 1080983770221985856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1369129474381430800) (lf 140202833862875) (lf 3473791)) (node (node (lf 12147990677) (lf 1103466580496564236) (lf 12147990677) (lf 12147990677)) (lf 12819259547) (lf 1071985919098699946) (lf 128649974611979)) (node (node (lf 4228128799) (lf 936849886690279432) (lf 4228128799) (lf 4228128799)) (lf 13222035588) (lf 16577781943) (lf 8043645193033766928412))) (node (node (node (lf 1335443) (lf 1117009267900710964) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 7305649331493499338784) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 186922681647172) (lf 3342667)) (node (node (lf 1695883) (lf 16108011596) (lf 1695883) (lf 1695883)) (lf 132504104607889) (lf 123710025212065) (lf 1144000075715018763)) (node (node (lf 12416376969) (lf 1103490771094913056) (lf 12416376969) (lf 12416376969)) (lf 11732696719620923834398) (lf 140203907735759) (lf 15436144726)) (node (node (lf 10625612834976808796176) (lf 5682263784414951669772) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5436383241) (lf 1720444884026638398) (lf 810742496698466348))) (node (node (node (lf 11074117765) (lf 1053968768722354228) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 891813892429758502) (lf 95119232770189) (lf 95119232770189)) (lf 16711950553) (lf 3490139)) (node (node (lf 5436219409) (lf 16644964438) (lf 5436219409) (lf 5436219409)) (lf 1098977826827436180) (lf 15504007363) (lf 126455917895732)) (node (node (lf 972878685320429704) (lf 1103496271069052996) (lf 972878685320429704) (lf 972878685320429704)) (lf 4362592289) (lf 132507191877809) (lf 1144037459110920203)) (node (node (lf 123708011454609) (lf 7231817308207136849932) (lf 123708011454609) (lf 123708011454609)) (lf 42336231399437) (lf 3195149) (lf 8633941012189639344172))) (node (node (node (lf 1122437) (lf 981890277923455040) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 118760410644548) (lf 4228243495) (lf 4228243495)) (lf 990912328639266970) (lf 3506539)) (node (node (lf 10134659219) (lf 136355549888618) (lf 10134659219) (lf 10134659219)) (lf 12953526455) (lf 9076870067985174806694) (lf 105558217064459)) (node (node (lf 18143888187405) (lf 8191020976244990836744) (lf 18143888187405) (lf 18143888187405)) (lf 15235326147) (lf 1859795) (lf 8043555121041219354652)) (node (node (lf 12148056227) (lf 8191246158425383026700) (lf 12148056227) (lf 12148056227)) (lf 7449731143) (lf 3195163) (lf 1053968768185483308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371810779537410097204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589989) (lf 7674737329858134196246) (lf 12416589989) (lf 12416589989)) (lf 131955422773392) (lf 3309873)) (node (node (lf 385041) (lf 1117015865775882304) (lf 385041) (lf 385041)) (lf 12953460911) (lf 140202699612319) (lf 15436144651)) (node (node (lf 99516339626117) (lf 1103478675124649996) (lf 99516339626117) (lf 99516339626117)) (lf 12752076954) (lf 131957302050988) (lf 16644137036)) (node (node (lf 4228112407) (lf 7305793433487435923464) (lf 4228112407) (lf 4228112407)) (lf 127007486173379) (lf 1121531563521802424) (lf 136349911449628))) (node (node (node (lf 1089541) (lf 1053941275965440052) (lf 1089541) (lf 1089541)) (node (lf 15771984035) (lf 882806692772347936) (lf 15771984035) (lf 15771984035)) (lf 119311307415701) (lf 3457357)) (node (node (lf 1433759) (lf 136353669627988) (lf 1433759) (lf 1433759)) (lf 3691405347) (lf 123709890961617) (lf 126455380279307)) (node (node (lf 14563942549) (lf 134704671260708) (lf 14563942549) (lf 14563942549)) (lf 12953575599) (lf 131407411994799) (lf 16643702795)) (node (node (lf 123705863954589) (lf 6272559594774731063308) (lf 123705863954589) (lf 123705863954589)) (lf 58829979623499) (lf 140204243271870) (lf 8633886968994110799916))) (node (node (node (lf 13221798021) (lf 1080992565509832756) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 891813892698193962) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558297154224275530) (lf 3408225)) (node (node (lf 14026940557) (lf 1117015867520712794) (lf 14026940557) (lf 14026940557)) (lf 105015777091751) (lf 131407143526599) (lf 1053941278180196404)) (node (node (lf 10404368998033136959498) (lf 1103496271203270726) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 106115691389089) (lf 1085498367919390896) (lf 139653412872318)) (node (node (lf 2885984291) (lf 7305631306099873546252) (lf 2885984291) (lf 2885984291)) (lf 1495239061920104460) (lf 3244303) (lf 136350985191468))) (node (node (node (lf 221195) (lf 1035944475413348416) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 118760544862278) (lf 11879702695) (lf 11879702695)) (lf 15101305045) (lf 3342703)) (node (node (lf 12013723795) (lf 1103463281693196296) (lf 12013723795) (lf 12013723795)) (lf 16711622839) (lf 1630363545429098538) (lf 1008911876090232843)) (node (node (lf 88521223397525) (lf 828750301493461000) (lf 88521223397525) (lf 88521223397525)) (lf 14161633475) (lf 2040053) (lf 9371720694350722990108)) (node (node (lf 12148056197) (lf 882806691967041556) (lf 12148056197) (lf 12148056197)) (lf 14966989007) (lf 3178785) (lf 1117021361991925804)))) (node (node (node (node (lf 1335429) (lf 1053941275965358132) (lf 1335429) (lf 1335429)) (node (lf 101166882275492) (lf 7453250302382673575962) (lf 101166882275492) (lf 101166882275492)) (lf 1728595) (lf 3350935)) (node (node (lf 81605370723245044590002182) (lf 1117021363334103104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11879686289) (lf 9371954918371161129118) (lf 954848888546885643)) (node (node (lf 10256632915856606773254) (lf 1103489670777962516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 532525) (lf 1648386740299874350) (lf 126458065379412)) (node (node (lf 12819112095) (lf 7453376393276635529224) (lf 12819112095) (lf 12819112095)) (lf 1035941177349128326) (lf 2007261) (lf 131956831649820))) (node (node (node (lf 4630585349) (lf 1080983769416679476) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131661) (lf 7305793446681575456800) (lf 26941055131661) (lf 26941055131661)) (lf 9003002017000365523092) (lf 3424597)) (node (node (lf 1187857) (lf 131956832108628) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 1013431976714764496) (lf 136350984929291)) (node (node (lf 12416458889) (lf 1103489672657010736) (lf 12416458889) (lf 12416458889)) (lf 140200686117039) (lf 140203773452463) (lf 131956025802763)) (node (node (lf 12953329821) (lf 7231790286609372577804) (lf 12953329821) (lf 12953329821)) (lf 129207314768067) (lf 3195139) (lf 1035927981396508716))) (node (node (node (lf 319495) (lf 1144050656874577972) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 7305766433879904206896) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 12765570287405265141786) (lf 3375461)) (node (node (lf 11879587985) (lf 1144050659424714842) (lf 11879587985) (lf 11879587985)) (lf 135802505322663) (lf 135805726941351) (lf 136351521865739)) (node (node (lf 120407060603027) (lf 7231754255613330292744) (lf 120407060603027) (lf 120407060603027)) (lf 106115624272032) (lf 1666396739890462770) (lf 16644964363)) (node (node (lf 12013838499) (lf 7453277316283856453644) (lf 12013838499) (lf 12013838499)) (lf 5436465227) (lf 3195157) (lf 136350985273388))) (node (node (node (lf 1269899) (lf 9371900858127027437632) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 999913478834339920) (lf 12819226795) (lf 12819226795)) (lf 1826911) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 1103475376321282056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1515701) (lf 131407546245291) (lf 131954280759307)) (node (node (lf 121506840682637) (lf 7231862342004387381256) (lf 121506840682637) (lf 121506840682637)) (lf 5704818755) (lf 8523800663) (lf 810733700605444124)) (node (node (lf 1324083581831888902) (lf 7305793440084505690132) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 16040714443) (lf 3162407) (lf 819754093999734836))))) (node (node (node (node (node (lf 155653) (lf 7822284277342989189172) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 972886381095862292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510223439) (lf 3326247)) (node (node (lf 81000834017446539126980612) (lf 136352327450688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 8191264203610218119236) (lf 1450033) (lf 1450033)) (lf 105784551419033653416149022) (lf 3383707)) (node (node (lf 10537312403) (lf 1103496267042521096) (lf 10537312403) (lf 10537312403)) (lf 16711688377) (lf 1071986469458690218) (lf 119852807847947)) (node (node (lf 990879889489035404) (lf 7305703361494888349704) (lf 990879889489035404) (lf 990879889489035404)) (lf 5704818693) (lf 16712130743) (lf 864776895462899740))) (node (node (node (lf 1204363) (lf 8265096207105371308084) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 7674701303260138422298) (lf 1400875) (lf 1400875)) (lf 14698569923) (lf 3293511)) (node (node (lf 1695889) (lf 16643702860) (lf 1695889) (lf 1695889)) (lf 12953460881) (lf 193520556818512) (lf 126454306406411)) (node (node (lf 10134659209) (lf 1103489671180615706) (lf 10134659209) (lf 10134659209)) (lf 1564735) (lf 140203907735783) (lf 1144030862041055243)) (node (node (lf 12819095703) (lf 972891877848776712) (lf 12819095703) (lf 12819095703)) (lf 5436399625) (lf 1720444884563640414) (lf 7084360466799689891884))) (node (node (node (lf 9463472261) (lf 1080987067951611956) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 7674737337554715590692) (lf 3020201997) (lf 3020201997)) (lf 136904298930389) (lf 3391835)) (node (node (lf 5435957257) (lf 131956428505174) (lf 5435957257) (lf 5435957257)) (lf 99517816152213) (lf 1859683) (lf 981883680853491723)) (node (node (lf 972865490509791368) (lf 134704671473726) (lf 972865490509791368) (lf 972865490509791368)) (lf 17114325151) (lf 9372026984762097385646) (lf 131956428505099)) (node (node (lf 12953329809) (lf 8191020978444014092300) (lf 12953329809) (lf 12953329809)) (lf 8634058124478159274122) (lf 3227913) (lf 8043645201829859950636))) (node (node (node (lf 1630343) (lf 1144050657008795702) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 891820490707484740) (lf 7449485359) (lf 7449485359)) (lf 999920078253867210) (lf 3391851)) (node (node (lf 1543675923) (lf 1144050659827368032) (lf 1543675923) (lf 1543675923)) (lf 12416639157) (lf 1071983720075411622) (lf 126456052113462)) (node (node (lf 1286173) (lf 7305577260705321746440) (lf 1286173) (lf 1286173)) (lf 13356277955) (lf 2023651) (lf 7084324429206577840156)) (node (node (lf 1351717) (lf 7453340366678639755276) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 3277079) (lf 8634085127377715462188)))) (node (node (node (node (lf 548875) (lf 1035933479491600436) (lf 548875) (lf 548875)) (node (lf 12416589991) (lf 7305631311597431685142) (lf 12416589991) (lf 12416589991)) (lf 132506252353681) (lf 3178801)) (node (node (lf 702640716170477700) (lf 1117012567240949824) (lf 702640716170477700) (lf 702640716170477700)) (lf 11879702701) (lf 140202833862863) (lf 3506559)) (node (node (lf 14295474325) (lf 1103469879031496716) (lf 14295474325) (lf 14295474325)) (lf 12819194011) (lf 16175177963) (lf 16106749963)) (node (node (lf 6375612447) (lf 118759604944904) (lf 6375612447) (lf 6375612447)) (lf 116561454579844) (lf 1144050661371723958) (lf 1035933477880987676))) (node (node (node (lf 1597587) (lf 9371900851529957670964) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 7305658338692754096160) (lf 11745468587) (lf 11745468587)) (lf 186922681647124) (lf 3375437)) (node (node (lf 1302663) (lf 16644964428) (lf 1302663) (lf 1302663)) (lf 8855301943827497320592) (lf 123710025179345) (lf 810742494416699403)) (node (node (lf 14564139159) (lf 134704671227936) (lf 14564139159) (lf 14564139159)) (lf 96114251527134608588390430) (lf 140203907735727) (lf 15435743243)) (node (node (lf 10625756950164884652048) (lf 5903624713299868942348) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 565257) (lf 140204310257855) (lf 8043591158634331406380))) (node (node (node (lf 13221601413) (lf 131956831846452) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 7674737338654227218470) (lf 130303739125901) (lf 130303739125901)) (lf 136354476007636) (lf 3318163)) (node (node (lf 9731940489) (lf 139654083887190) (lf 9731940489) (lf 9731940489)) (lf 1098979476296204436) (lf 15772442819) (lf 126455917215755)) (node (node (lf 972878685320413320) (lf 134704671522884) (lf 972878685320413320) (lf 972878685320413320)) (lf 35738356162593) (lf 132507057660081) (lf 128658296356875)) (node (node (lf 8265006124671624773776) (lf 7305604284502109274124) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 44535388872717) (lf 3244301) (lf 1116998272247398444))) (node (node (node (lf 1187977) (lf 136352327368768) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 999906881764573252) (lf 7449468967) (lf 7449468967)) (lf 15101305051) (lf 3539307)) (node (node (lf 10403094675) (lf 1144050660498456682) (lf 10403094675) (lf 10403094675)) (lf 136902151184567) (lf 1925227) (lf 954868679756480523)) (node (node (lf 2214830101) (lf 7231799291609604079624) (lf 2214830101) (lf 2214830101)) (lf 13624729795) (lf 1859763) (lf 1035922482764546076)) (node (node (lf 99517413499043) (lf 7674755338759085572108) (lf 99517413499043) (lf 99517413499043)) (lf 7449862223) (lf 3244315) (lf 131956831780908)))) (node (node (node (node (lf 1106053) (lf 981883680853688372) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 8191246163922941165590) (lf 11879620745) (lf 11879620745)) (lf 1080987069898670224) (lf 3162431)) (node (node (lf 647185) (lf 131956831944768) (lf 647185) (lf 647185)) (lf 16174686383) (lf 1144037465621479630) (lf 810733698323546123)) (node (node (lf 117110136348821) (lf 1103472078591655956) (lf 117110136348821) (lf 117110136348821)) (lf 11946770586) (lf 1957999) (lf 139646433067019)) (node (node (lf 6375596055) (lf 7674728314962298044424) (lf 6375596055) (lf 6375596055)) (lf 113263053914246) (lf 1121531563521802424) (lf 1117009266290098204))) (node (node (node (lf 872488965) (lf 136351522144308) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 891813892027105312) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121510330671253) (lf 3490125)) (node (node (lf 1695903) (lf 1117012568583127124) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 123709890961569) (lf 1053936877918584843)) (node (node (lf 12416360585) (lf 1103489671985922086) (lf 12416360585) (lf 12416360585)) (lf 12953575583) (lf 140203773485263) (lf 1008926169741606923)) (node (node (lf 12953329823) (lf 6493920523659648335884) (lf 12953329823) (lf 12953329823)) (lf 99740291233317385788735498) (lf 140204243140798) (lf 1116991675177533484))) (node (node (node (lf 1105927) (lf 1117021362528796724) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 7674737340853250474026) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1558297154224275482) (lf 3473761)) (node (node (lf 10805715081) (lf 1144040763820064858) (lf 10805715081) (lf 10805715081)) (lf 105015777091735) (lf 131407143526567) (lf 131953475354635)) (node (node (lf 10671595675) (lf 134704671539270) (lf 10671595675) (lf 10671595675)) (lf 106115691323553) (lf 132507124760752) (lf 139653412798475)) (node (node (lf 2886000675) (lf 7453205258689818394636) (lf 2886000675) (lf 2886000675)) (lf 1495237412451287052) (lf 3260687) (lf 1117009267363840044))) (node (node (node (lf 352267) (lf 8634031095177303195712) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 999907981276201030) (lf 12819243183) (lf 12819243183)) (lf 15101304989) (lf 3482023)) (node (node (lf 14161207443) (lf 1103464381204840456) (lf 14161207443) (lf 14161207443)) (lf 12953526453) (lf 1630363545428901930) (lf 126456723202112)) (node (node (lf 121506840682651) (lf 7231844327605877866504) (lf 121506840682651) (lf 121506840682651)) (lf 15235375299) (lf 2007253) (lf 7084360458003596869660)) (node (node (lf 99517413499013) (lf 891813891221798932) (lf 99517413499013) (lf 99517413499013)) (lf 16040730831) (lf 3211553) (lf 136355549380652)))) (node (node (node (node (lf 1597573) (lf 136351522062388) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 7674611231267590848538) (lf 96768164659336) (lf 96768164659336)) (lf 5839167571) (lf 3547567)) (node (node (lf 1187979) (lf 136355549544512) (lf 1187979) (lf 1187979)) (lf 16174686381) (lf 1144037465621381278) (lf 85770967367708)) (node (node (lf 10256777031044682629126) (lf 134704671129620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 532509) (lf 132507192090855) (lf 126458064961547)) (node (node (lf 14966595743) (lf 7674737322161552801800) (lf 14966595743) (lf 14966595743)) (lf 5436399685) (lf 1941725) (lf 136354878160924))) (node (node (node (lf 1409392645) (lf 1117012566435643444) (lf 1409392645) (lf 1409392645)) (node (lf 3020251173) (lf 7674737335355692335136) (lf 3020251173) (lf 3020251173)) (lf 9003002018649834291348) (lf 3473749)) (node (node (lf 1140957193) (lf 136355549708372) (lf 1140957193) (lf 1140957193)) (lf 1499315) (lf 1013431976714764448) (lf 864790088797028363)) (node (node (lf 14563942537) (lf 134704671359024) (lf 14563942537) (lf 14563942537)) (lf 140200686117023) (lf 9372026984762366017742) (lf 136354072313867)) (node (node (lf 15100813469) (lf 7305577262904345001996) (lf 15100813469) (lf 15100813469)) (lf 981897982089117834) (lf 3260675) (lf 1116992774689177644))) (node (node (node (lf 581639) (lf 1116998272918487094) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 7674737344151785357360) (lf 1433647) (lf 1433647)) (lf 121510733373595) (lf 3424613)) (node (node (lf 14027071633) (lf 131956832206944) (lf 14027071633) (lf 14027071633)) (lf 135801968320663) (lf 131407143297191) (lf 136351522578484)) (node (node (lf 14698127515) (lf 972854494452875272) (lf 14698127515) (lf 14698127515)) (lf 106115624206496) (lf 2023669) (lf 139654083887115)) (node (node (lf 15235063971) (lf 882806691430170636) (lf 15235063971) (lf 15235063971)) (lf 5436465223) (lf 3227925) (lf 8265123224305089069100))) (node (node (node (lf 1400971) (lf 981890277923536960) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 122060287705182) (lf 16040452267) (lf 16040452267)) (lf 53332690034775) (lf 3449251)) (node (node (lf 1220629) (lf 134702523547656) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 131407411962059) (lf 136352327270411)) (node (node (lf 720662262378037388) (lf 7231871349203642138632) (lf 720662262378037388) (lf 720662262378037388)) (lf 5704884293) (lf 8523800631) (lf 8043591149838238384156)) (node (node (lf 1324087980348203014) (lf 7453367392674450538516) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14966972615) (lf 3211559) (lf 8043600170231632674868))))) (node (node (node (node (node (lf 286725) (lf 864790090273521716) (lf 286725) (lf 286725)) (node (lf 11879637157) (lf 8191246162823429537812) (lf 11879637157) (lf 11879637157)) (lf 6510223437) (lf 3162411)) (node (node (lf 95118293082253) (lf 1144019866924793920) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 972891881875308612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 105785658223678075989245982) (lf 3408255)) (node (node (lf 12147925139) (lf 134704671031304) (lf 12147925139) (lf 12147925139)) (lf 2039993) (lf 1071986469458493610) (lf 123151745384459)) (node (node (lf 2214846491) (lf 882806691161735176) (lf 2214846491) (lf 2214846491)) (lf 14228693186) (lf 17114783975) (lf 7822284264148849655836))) (node (node (node (lf 1335435) (lf 1035944474608042036) (lf 1335435) (lf 1335435)) (node (lf 10994466657705893576714) (lf 7674737332057157451802) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14698569875) (lf 3342663)) (node (node (lf 1302667) (lf 126458467663948) (lf 1302667) (lf 1302667)) (lf 16174817457) (lf 193520556818464) (lf 136349911056395)) (node (node (lf 12416458903) (lf 1103492969715548186) (lf 12416458903) (lf 12416458903)) (lf 69823350956087) (lf 132507192058063) (lf 119852807929867)) (node (node (lf 14966841503) (lf 999917873659625480) (lf 14966841503) (lf 14966841503)) (lf 581641) (lf 1720444884563640382) (lf 810742496027377708))) (node (node (node (lf 11074084997) (lf 1117015864970575924) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 8191246171619522560036) (lf 97318390292645) (lf 97318390292645)) (lf 15101272277) (lf 3440987)) (node (node (lf 3288604689) (lf 136354475016278) (lf 3288604689) (lf 3288604689)) (lf 1098979476296319140) (lf 876643) (lf 981883684142137396)) (node (node (lf 972878685320429716) (lf 1103490773510832196) (lf 972878685320429716) (lf 972878685320429716)) (lf 9371810785588483047582) (lf 9372022478413690945710) (lf 136354475335776)) (node (node (lf 15100813457) (lf 8781316788803793485836) (lf 15100813457) (lf 15100813457)) (lf 44535388921925) (lf 3260681) (lf 8265006130714777223212))) (node (node (node (lf 1122313) (lf 954868679756578880) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 909834889216999492) (lf 3154468903) (lf 3154468903)) (lf 999920078253867162) (lf 3441003)) (node (node (lf 1812111379) (lf 16644964582) (lf 1812111379) (lf 1812111379)) (lf 136901614297269) (lf 1108012517094375590) (lf 126456051449867)) (node (node (lf 18143888236565) (lf 7674512142180183867400) (lf 18143888236565) (lf 18143888236565)) (lf 13624713411) (lf 2023635) (lf 774704902915325980)) (node (node (lf 3557138469) (lf 7305793435686459179020) (lf 3557138469) (lf 3557138469)) (lf 7449731147) (lf 3293463) (lf 1117015864433705004)))) (node (node (node (node (lf 286739) (lf 8633941016587685855284) (lf 286739) (lf 286739)) (node (lf 11879637129) (lf 882806692101259286) (lf 11879637129) (lf 11879637129)) (lf 131956429430990) (lf 3211569)) (node (node (lf 774698310208405636) (lf 9371927879724791709760) (lf 774698310208405636) (lf 774698310208405636)) (lf 106114751783085) (lf 140202833862815) (lf 9060319243)) (node (node (lf 12147925125) (lf 1103472078054785036) (lf 12147925125) (lf 12147925125)) (lf 12752142506) (lf 15906726061) (lf 16643620871)) (node (node (lf 2080595991) (lf 999900281473581064) (lf 2080595991) (lf 2080595991)) (lf 14228693124) (lf 136905708437720) (lf 8633941003393546321948))) (node (node (node (lf 1597603) (lf 981883680853770292) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 7305676353091263610912) (lf 11611234467) (lf 11611234467)) (lf 1531270608053633044) (lf 3391821)) (node (node (lf 1433735) (lf 139654620758092) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 123710025179297) (lf 864785690750451723)) (node (node (lf 10805747849) (lf 1103475378200330276) (lf 10805747849) (lf 10805747849)) (lf 11732696719070564040734) (lf 140203773485287) (lf 16106831883)) (node (node (lf 10625756967207516225552) (lf 6051198665889813790732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 663561) (lf 140203773386943) (lf 8264952087519248678956))) (node (node (node (lf 11074183301) (lf 136354878357556) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 8191246172719034187814) (lf 97318390243469) (lf 97318390243469)) (lf 1794139) (lf 3342687)) (node (node (lf 10805715085) (lf 139654620758102) (lf 10805715085) (lf 10805715085)) (lf 1499191) (lf 15772442787) (lf 1053941277911760948)) (node (node (lf 1269787) (lf 1103503967650562116) (lf 1269787) (lf 1269787)) (lf 4362477601) (lf 132507124990160) (lf 16108011531)) (node (node (lf 1335331) (lf 7453178237092054122508) (lf 1335331) (lf 1335331)) (lf 1495239061920104516) (lf 3162383) (lf 9371810775139363586092))) (node (node (node (lf 1138699) (lf 8043735284817523802176) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 1071964475802632260) (lf 7449600047) (lf 7449600047)) (lf 14832853205) (lf 3285391)) (node (node (lf 14161191059) (lf 139654621692030) (lf 14161191059) (lf 14161191059)) (lf 1515703) (lf 61030076604459) (lf 954868683447631936)) (node (node (lf 1946329101) (lf 7305586267904576503816) (lf 1946329101) (lf 1946329101)) (lf 14161600707) (lf 1728691) (lf 8633850931400998748188)) (node (node (lf 12148121765) (lf 8191264172823892541452) (lf 12148121765) (lf 12148121765)) (lf 14027448523) (lf 3326235) (lf 136354878292012)))) (node (node (node (node (lf 1138821) (lf 1008905279020564532) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 7305631313796454940698) (lf 12416491657) (lf 12416491657)) (lf 1080987069898670224) (lf 3244351)) (node (node (lf 647199) (lf 136354878455872) (lf 647199) (lf 647199)) (lf 132504104607919) (lf 1008928926708908190) (lf 864776894657298443)) (node (node (lf 7822230220957683957892) (lf 1103475377126588436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465551409306) (lf 1648386740300103726) (lf 116554004594699)) (node (node (lf 6375858207) (lf 972885280778911752) (lf 6375858207) (lf 6375858207)) (lf 126457193447558) (lf 136905573990584) (lf 1035947771532361756))) (node (node (node (lf 1409359877) (lf 8265123228703135580212) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 936849888300892192) (lf 1417261) (lf 1417261)) (lf 9003002018649834406084) (lf 3375445)) (node (node (lf 1695919) (lf 1035951073825390676) (lf 1695919) (lf 1695919)) (lf 1482931) (lf 123709890896033) (lf 131952938418187)) (node (node (lf 14563844233) (lf 134704671277094) (lf 14563844233) (lf 14563844233)) (lf 17114341567) (lf 140203773485231) (lf 126458467663883)) (node (node (lf 15100813471) (lf 828743704692031500) (lf 15100813471) (lf 15100813471)) (lf 120410416439491) (lf 140203706269886) (lf 9371756731943835041836))) (node (node (node (lf 73735) (lf 9371999930721760002100) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 882806693846089776) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1558297154224209946) (lf 3490145)) (node (node (lf 11879456905) (lf 136355549757530) (lf 11879456905) (lf 11879456905)) (lf 105015642841239) (lf 127008828350631) (lf 136351521865735)) (node (node (lf 120407194837147) (lf 5460866824533992112136) (lf 120407194837147) (lf 120407194837147)) (lf 869299194036617376) (lf 132506990543024) (lf 131957099675659)) (node (node (lf 11208532131) (lf 828755799320117260) (lf 11208532131) (lf 11208532131)) (lf 1495239061920055308) (lf 3293455) (lf 981879282807259180))) (node (node (node (lf 614411) (lf 1080980471687053376) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 936859785516154954) (lf 16040468655) (lf 16040468655)) (lf 14832803997) (lf 3424627)) (node (node (lf 12013756563) (lf 1103469878763061256) (lf 12013756563) (lf 12013756563)) (lf 12953526453) (lf 1630361895557480490) (lf 126456722620427)) (node (node (lf 121506572230805) (lf 7305631303900850290696) (lf 121506572230805) (lf 121506572230805)) (lf 8338874188302428700867) (lf 2007221) (lf 810733699934355484)) (node (node (lf 810742502000967812) (lf 936849887495585812) (lf 810742502000967812) (lf 810742502000967812)) (lf 13893198023) (lf 3244321) (lf 1144050656337707052)))) (node (node (node (node (lf 1204359) (lf 1144013269854945332) (lf 1204359) (lf 1204359)) (node (lf 101166211170440) (lf 7453277323980437848090) (lf 101166211170440) (lf 101166211170440)) (lf 6107603027) (lf 3211591)) (node (node (lf 1187975) (lf 1144050657679884352) (lf 1187975) (lf 1187975)) (lf 106114751766673) (lf 1144036915530023070) (lf 85767678558219)) (node (node (lf 84023517546408279781031942) (lf 1103489670912180246) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 434221) (lf 140203907735787) (lf 1053958868151468043)) (node (node (lf 10671579287) (lf 972886380290555912) (lf 10671579287) (lf 10671579287)) (lf 581701) (lf 16376496348) (lf 1117021360918183964))) (node (node (node (lf 2483134469) (lf 9371927873127721943092) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 972886381901168672) (lf 24741897609229) (lf 24741897609229)) (lf 52232641372183) (lf 3490133)) (node (node (lf 2214731789) (lf 1144050659022061652) (lf 2214731789) (lf 2214731789)) (lf 1466531) (lf 1013431976714698912) (lf 98961147199499)) (node (node (lf 14564139169) (lf 134703329247300) (lf 14564139169) (lf 14564139169)) (lf 12819292319) (lf 9372026984762366017710) (lf 1144034160575987723)) (node (node (lf 106113677893777) (lf 7453151215494289850380) (lf 106113677893777) (lf 106113677893777)) (lf 1053955576127045770) (lf 3318163) (lf 864785691555921964))) (node (node (node (lf 1122439) (lf 136351656280118) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 8191246178216592326704) (lf 3288719403) (lf 3288719403)) (lf 122610245066907) (lf 3457381)) (node (node (lf 14027202705) (lf 1117021365481586784) (lf 14027202705) (lf 14027202705)) (lf 9076653869361651925158) (lf 135805189808295) (lf 1144013269854748683)) (node (node (lf 14698143899) (lf 5903624711100845686792) (lf 14698143899) (lf 14698143899)) (lf 106115221553312) (lf 2007267) (lf 139654620758027)) (node (node (lf 11476983971) (lf 891813890684928012) (lf 11476983971) (lf 11476983971)) (lf 6376005711) (lf 3277077) (lf 1035947772606103596))) (node (node (node (lf 1663115) (lf 1008911876090413120) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 7674737351848366751806) (lf 12819226791) (lf 12819226791)) (lf 69825498701915) (lf 3187075)) (node (node (lf 46732801187861) (lf 1103489669972656136) (lf 46732801187861) (lf 46732801187861)) (lf 16711622837) (lf 131407411765419) (lf 136352327884864)) (node (node (lf 990879889489084564) (lf 7305658325498614562824) (lf 990879889489084564) (lf 990879889489084564)) (lf 630853) (lf 7986667575) (lf 8264952078723155656732)) (node (node (lf 10846928735012479320070) (lf 7674728321559367811092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 16040714439) (lf 3227943) (lf 8633895980591412068404))))) (node (node (node (node (node (lf 155659) (lf 8043645206227906461748) (lf 155659) (lf 155659)) (node (lf 12416508069) (lf 7674755343157132083220) (lf 12416508069) (lf 12416508069)) (lf 6510223377) (lf 3195179)) (node (node (lf 95118293049477) (lf 8265123235300205346880) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879504) (lf 972891882009526342) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 123710025195727) (lf 3441023)) (node (node (lf 10537312389) (lf 1103463281961631756) (lf 10537312389) (lf 10537312389)) (lf 12819259563) (lf 1062978719843958954) (lf 15435661323)) (node (node (lf 2214846487) (lf 891813890416492552) (lf 2214846487) (lf 2214846487)) (lf 116561454579844) (lf 17114783927) (lf 864776896133988380))) (node (node (node (lf 1597579) (lf 8634031088580233429044) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 7674755346455666966554) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1744981) (lf 3195211)) (node (node (lf 1433739) (lf 136354475016268) (lf 1433739) (lf 1433739)) (lf 16174686353) (lf 123710025212113) (lf 136349911965724)) (node (node (lf 14563942551) (lf 1103489671583268896) (lf 14563942551) (lf 14563942551)) (lf 11732417495893667069982) (lf 132507192058031) (lf 123151745466379)) (node (node (lf 1318945) (lf 5534689831825006821388) (lf 1318945) (lf 1318945)) (lf 663621) (lf 1720444884563509310) (lf 7822230229749414133804))) (node (node (node (lf 10000375941) (lf 9371954894725486215220) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 7674755351953225105444) (lf 97318390292621) (lf 97318390292621)) (lf 16711885013) (lf 3473755)) (node (node (lf 5436088337) (lf 16108011606) (lf 5436088337) (lf 5436088337)) (lf 1098979476296319124) (lf 15772475619) (lf 1008905281906409524)) (node (node (lf 972878684649324680) (lf 1103492972534120516) (lf 972878684649324680) (lf 972878684649324680)) (lf 1581121) (lf 132507192107217) (lf 136354475016203)) (node (node (lf 15101075617) (lf 6272586616372495335436) (lf 15101075617) (lf 15101075617)) (lf 44535388921869) (lf 3293449) (lf 1035933478954729516))) (node (node (node (lf 1188959098322862084) (lf 105558888251456) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 936856486981271620) (lf 7449468971) (lf 7449468971)) (lf 999920078253801626) (lf 3457387)) (node (node (lf 1812127763) (lf 139654084739198) (lf 1812127763) (lf 1812127763)) (lf 12953526455) (lf 1108016365720617126) (lf 131953609588747)) (node (node (lf 15944730714125) (lf 972858892499451912) (lf 15944730714125) (lf 15944730714125)) (lf 14161584323) (lf 2023603) (lf 7822194192156302082076)) (node (node (lf 11611185315) (lf 7674737324360576057356) (lf 11611185315) (lf 11611185315)) (lf 6375989319) (lf 3326231) (lf 9371954890327439704108)))) (node (node (node (node (lf 548899) (lf 1116998272784269364) (lf 548899) (lf 548899)) (node (lf 12416508041) (lf 891813891356016662) (lf 12416508041) (lf 12416508041)) (lf 123159329751184) (lf 3244337)) (node (node (lf 774704907479523466) (lf 1035951072483213376) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030849709) (lf 140202699612367) (lf 116557292929035)) (node (node (lf 14295670933) (lf 1103475376589717516) (lf 14295670933) (lf 14295670933)) (lf 12752142490) (lf 16175177901) (lf 16643620875)) (node (node (lf 6375596059) (lf 7305766411889671651336) (lf 6375596059) (lf 6375596059)) (lf 12027664488512300269574) (lf 136905708437688) (lf 1116998271173656604))) (node (node (node (lf 7158066364012550996100) (lf 1008905279020646452) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 7305703374689027883040) (lf 15772000427) (lf 15772000427)) (lf 186922681532436) (lf 3440973)) (node (node (lf 1695879) (lf 981901273039814740) (lf 1695879) (lf 1695879)) (lf 3691421747) (lf 123710025113761) (lf 94563100622859)) (node (node (lf 12416458901) (lf 1103478676735262756) (lf 12416458901) (lf 12416458901)) (lf 12953575607) (lf 131407411994831) (lf 16644104278)) (node (node (lf 106113677910173) (lf 6124985642184786214924) (lf 106113677910173) (lf 106113677910173)) (lf 1663051) (lf 140204243271902) (lf 1035926881884864556))) (node (node (node (lf 13221666949) (lf 1144040761269927988) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 7305703380186586021930) (lf 130304007577765) (lf 130304007577765)) (lf 52232909840411) (lf 3375457)) (node (node (lf 11879456909) (lf 1080987070501748826) (lf 11879456909) (lf 11879456909)) (lf 34638307581975) (lf 195719646969892) (lf 1053941275965161483)) (node (node (lf 85232590831888008332066826) (lf 1103512763743715396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115691389105) (lf 132507124990128) (lf 16644882443)) (node (node (lf 2617548835) (lf 7674539165976971395084) (lf 2617548835) (lf 2617548835)) (lf 12248998395249496195084) (lf 3211535) (lf 1008900880974053420))) (node (node (node (lf 106507) (lf 8265096213702441074752) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 936857586492899398) (lf 11879702699) (lf 11879702699)) (lf 14832853149) (lf 3309935)) (node (node (lf 10403111059) (lf 1103458883646619656) (lf 10403111059) (lf 10403111059)) (lf 16711622839) (lf 1630363545429098570) (lf 981890277923356683)) (node (node (lf 10477894764999764770828) (lf 972862191034384392) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 15235342531) (lf 1108019663920054450) (lf 1116987276057215004)) (node (node (lf 11611185285) (lf 8781559983183671934988) (lf 11611185285) (lf 11611185285)) (lf 14027448519) (lf 3522845) (lf 1144040760733057068)))) (node (node (node (node (lf 1204357) (lf 126455917412404) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 7453205266386399789082) (lf 12416589961) (lf 12416589961)) (lf 131956429430928) (lf 3309887)) (node (node (lf 647215) (lf 1144040762075234368) (lf 647215) (lf 647215)) (lf 12953460909) (lf 1144037465621479582) (lf 85767007469579)) (node (node (lf 47832446984211) (lf 1103478675661520916) (lf 47832446984211) (lf 47832446984211)) (lf 532533) (lf 1648378493627121710) (lf 981901273039798283)) (node (node (lf 10805829787) (lf 8191237149027105013768) (lf 10805829787) (lf 10805829787)) (lf 126457663250566) (lf 2007277) (lf 1117012564825030684))) (node (node (node (lf 2483101701) (lf 8634058110177997701172) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 7305766425083811184672) (lf 26941055131685) (lf 26941055131685)) (lf 9003002018649834406036) (lf 3391829)) (node (node (lf 7600842271574581133446) (lf 1117015867118059604) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 12148170915) (lf 123709622460577) (lf 136350985674796)) (node (node (lf 14564139157) (lf 1103478677137915946) (lf 14564139157) (lf 14564139157)) (lf 140200686117047) (lf 140203773452495) (lf 1053962166686400523)) (node (node (lf 10805813393) (lf 7010429357724455305228) (lf 10805813393) (lf 10805813393)) (lf 129206509461699) (lf 1148553160883421374) (lf 8264961094718503436332))) (node (node (node (lf 188423) (lf 136355549446196) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 891813893100847152) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1558295504352788506) (lf 3514795)) (node (node (lf 14026940553) (lf 1144046261378203738) (lf 14026940553) (lf 14026940553)) (lf 105015642742935) (lf 135805726941383) (lf 136351522545716)) (node (node (lf 10537361555) (lf 828739306377019400) (lf 10537361555) (lf 10537361555)) (lf 106115624272048) (lf 679987) (lf 136355146186763)) (node (node (lf 11476967587) (lf 7453250294686092181516) (lf 11476967587) (lf 11476967587)) (lf 1695823) (lf 3326223) (lf 1008900880974135340))) (node (node (node (lf 1155211) (lf 1117009268706017344) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 118761215950928) (lf 11745452199) (lf 11745452199)) (lf 1008927827197329564) (lf 3506547)) (node (node (lf 14161240211) (lf 1103473177297993736) (lf 14161240211) (lf 14161240211)) (lf 136902151184565) (lf 131407546245323) (lf 1053947873035026443)) (node (node (lf 121506572230797) (lf 828752500516749320) (lf 121506572230797) (lf 121506572230797)) (lf 5167947843) (lf 2023543) (lf 7822230220953321111580)) (node (node (lf 10846928735012479320070) (lf 118759605043220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14966972619) (lf 3277089) (lf 7822239241346715402292)))) (node (node (node (node (lf 1335431) (lf 954862082821095476) (lf 1335431) (lf 1335431)) (node (lf 101166882275464) (lf 882806692369694746) (lf 101166882275464) (lf 101166882275464)) (lf 6107619411) (lf 3227975)) (node (node (lf 1302673) (lf 131955623100492) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 1843297) (lf 1008892084880637963)) (node (node (lf 819742003734659206) (lf 134704671146006) (lf 819742003734659206) (lf 819742003734659206)) (lf 434205) (lf 132507192090831) (lf 136353669611531)) (node (node (lf 12819095707) (lf 8191246156226359771144) (lf 12819095707) (lf 12819095707)) (lf 4765294601) (lf 2089087) (lf 136355549249564))) (node (node (node (lf 4630618117) (lf 1035951071677906996) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 8191246169420499304480) (lf 3020251149) (lf 3020251149)) (lf 12618104422856248672326) (lf 3424599)) (node (node (lf 2214731785) (lf 131956025802838) (lf 2214731785) (lf 2214731785)) (lf 1466515) (lf 1013431976446263456) (lf 954862082686615563)) (node (node (lf 14564139145) (lf 134704134553680) (lf 14564139145) (lf 14564139145)) (lf 17114325175) (lf 8855513644349823500462) (lf 126458870685792)) (node (node (lf 123705863938193) (lf 7674512144379207122956) (lf 123705863938193) (lf 123705863938193)) (lf 1053962173398212746) (lf 3178761) (lf 7822284272944942678060))) (node (node (node (lf 1237127) (lf 136351656362038) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 891817192172601406) (lf 3288719399) (lf 3288719399)) (lf 122610245001371) (lf 3506533)) (node (node (lf 7674638256168252833928) (lf 136355549806688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076626847213796245654) (lf 1108016365720846534) (lf 100060658843659)) (node (node (lf 14698111123) (lf 828743704423596040) (lf 14698111123) (lf 14698111123)) (lf 1597507) (lf 2007251) (lf 6641602571436743295004)) (node (node (lf 12013887651) (lf 909828289194442764) (lf 12013887651) (lf 12013887651)) (lf 7449747535) (lf 3162391) (lf 1117012565898772524))) (node (node (node (lf 1155085) (lf 1053947873035206720) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 7674737355146901635140) (lf 16040452263) (lf 16040452263)) (lf 69825498701911) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 1103490769484300296) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1581241) (lf 129207851638955) (lf 116557292929100)) (node (node (lf 990879889489084556) (lf 7305676339897124077576) (lf 990879889489084556) (lf 990879889489084556)) (lf 696389) (lf 17114800375) (lf 8633886960198017777692)) (node (node (lf 15503581351) (lf 972885281584218132) (lf 15503581351) (lf 15503581351)) (lf 16040845519) (lf 3260711) (lf 1116992775226048564))))))
set_option maxRecDepth 524288 in
private def p18258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c25b4c3f1081602da5b1c07500e6144c28e8b6296cf01d4039850b0e962d9626284f496c713cc3a54b61883a115a30fc0590c46187c56a85d1001207e25afc077019a02da5aec19b01b62c2a193c26106960c9a5adc4c70a012d66239818296af0d2c0c481a8844f0644167811883a308dc0e8822696ab12c42ce44158a921052591c4cd1645135e226849489a3134426b856e96a715cc2ce4b5188ea16725a7c36f06da15ba0bcc1790b392d3632b8b4b8c8a11425a4c5290b5d2d1e1b18a92968b142c5a1c51d0a092d0605a840e967f0d1415d8312967b143c12b4b3b866602da59cc273034a2c3259bc1a5153d2cd62a185411667131c283451f8a3e02da598c0e9023d2cbe01583928be706ac04085c90be52cb61b3838a8d070ffc3414a9f85022a7a595c3fb072d176e2ed85ca9653131c2724b278a16141a576caed03552c3e1b18afd87f60e4a341c5ad0d052b9e1f7840e95c30d8c1c94ad18ae21672567c43d02391a0e14085428023177400846078b5a12720ecc1d903e9089e12e8607044d1a062d68281068919fe2e180668cfb0344046467b86c60e2a1b4c60900cd0d9e1b483670add19e632a84a28cef11d40bf467581b6103a114c5fb15ce08a2339c235011919c602c8ad08133016404c428984c20a22308c0750c2119be02d8ace8cdb0f8c570466780c62c3a32dc18715f918060c38600810701bc041406780aa019a113c073044d053e038814e82a301c40a8438f80b60e3a0fec05903f907ee02c81fa823b015c08e411b80ae046a08cc057023102060378080845301cc11443b380ea0eca32bc67b0ce918fe33d863e8c5b19ec32d461b8d0218b22edc6790bb5173633e85cc8bdf186c2f746558cae1952324c6570c9118f632b863c8c67195c31946618ce6199a318c6730c611976339865c8c9b1a0c33046198c3219c2325c6190c9917de325866e8b7719b42fb45b98cfe16e22acc6770ab100462dd80108b7316e400841a9817e01540d44b0780b22c1a55dc4751575105e03d84168b2715c42c94a9380c62a4a54dc0db15350eee03e83ba811b01dc04642c98aea0b22547c061151d0ef603e83bc878301f41e0420380c2080a119c07b046510de2b98436823f017c08f408980ee0222047c077011d10ee2b9843a886b15cc21a44398ae610e2163c575058d0b2e2ba82ca858b15d416245918ae216420b0c07902c10e560318394872f018c1cb4b258b021632551c57515452a861b58aa09517018454541a98352019a591c4cb005d2bae0608aea9643142c2aa408b80ee022a58fc261018a0d2c142439980c60e6258ec5e10c292c6e2568b198336126a58bc50d04a92c5628e85b48c2f192c30b4b138aca16ca314c6190c512c4613d854483f301640fc4b0f81ba0fbc05b4b0d81ba2c2e1f880b696130a4405b4afb852602da2eec66d0bb918762f4861c8c230d8457d40998c220262583c265159d2c1606e8b028c4f19fc3134b0380f609bc05b43bf80fa0efa150c2a1016d2b6e04c8adb02350f0e03e83c29603018413880b695ff0b3c0fb40838066020a304c5c30c11175e2eb8098865b16841964afd80aa046a57dc4ed076517362e6809895a32b440fc4ad980aa2b6257cc5c30c1d2b6601b80668c0302fc12f81f68bcb0154565428986960a220fbc0550006192c30081f7001a001456c400380aa171c2f280028c2318440fd46258c3218922e7c5cf013106a657681a895d3107c23d8452844b01cc112424d80ee033c1268ae895ef06e40be4af58d0a190e34086428bab175404c46378d0218da579c1c106b52bc62bc847f0b4d2bbe1f980b68c0b19f430245fd8cf217f2576c5f50b8719e42e14aeb80b22baa306c05701322b6c08e46078c0e18341434aeb806a019a2e4c67f0b912b36566828695d301240444ae78cfe181a308c6110bf92b960e0835c95c7016457145d18ba2026230fc6790c3d2b8e0e981f895c30d8421e838e8007019c00181188c1b19fc3064adf80fa2b761f680b68ba7174c04c45e18cf2178256dc5e10c2319e42e845d38ba62a9408c45bd8b7a18422efc67d0bbd2b2e0338099159616fa2fcc67d0bf117a633f85e88bc7178c33685fe95b304640338ad78bbe19f42df45d98cfe176256ac5bd0c012b4e34286638d02198a568c601013216f42ea4acf83a607da566c0990c162b2e33e85cc9593148c2d84ac58aea2b12563c0db03952b1615982c68b1f15c42c7458d8ae21632561c57b0b4d2b060848abf8ae20ad417e82c6957b128c31b86810ca12aee0db810b02f9043e2b982b5021e0b1a33ac6750ab118e633d8638957315fc2d84ab78c6a19063418640956b1564322867b0ce90aa61878311057a08ca14ac2a9052a02da20bc2770465103620680a3082d2ace20d842895630c3c1898aaf80f6075c13c8232955b0cd41874a9586d62a52555c07d07ea0dac1e14aa98aea0bcc1624aa793460e844ce46138cfa184a1c9c06307252a9633685e295470ad416241db815202bc01741d983b2076c2b74aa180c60fd41c94a9f87fe02da54ec19b0929164e2c085928b2b15c42ca4a9b895e2a661f88414952f09d42a14a9580fa0fd41dd4497894e1672249c4970166124a549c3ef07252a461d88456951f136c5454a8d8aca157c17884490b212a2e0ee827704052a2623d841f08a1) (ReplayFast.packedGroup 6 0x2b262c28ac897c711bc0bf4be180fa01e4237846697bf16042c74bdd838e0d725a1c50b16852f6e2ac863d08512f66152855497af146c2a74bd188d62f425eac07700f60a7c5e34bd38b3609525e7c07700f22f3a5e8c07d00f212242334bcf88e607040bf4bcd876211425e5c3b109e92f262cd817e978f143c12a4b4380fa01ec5a14bc584260d725e1c47d08a52f060dc8358977f195c343404b809602320f0c56f03c20c4a5dec0e70e992eee03a83e30b992ee613481950ba12ede17a810d821a0b2a5dac199016d2ece06c819b016d2ec61fe8396972b0c6444c4b93883a114a5c8c31911392e1e3e9831910ed2dfe26284ce96db1d4c05b807906252d9e1e383c513712b6e57a8452951b036c06689be8ea701ec13c80b68e9f038c07389a88e9b015c56d46098c1208923a5c2390e83074c1124735899216242b7419d814602842d6854081df0674077811e87a30fd41e8472b8646088c186471b86122cfa383c32f05760c32372c6e506b91bd61918b6c8dcb2ce426046cb883610aa358c41b0d61195623f8af1094a195434546b195e210ac351c6390d0d1a4614b835c8cd70bec16345ef860216521e7c109058d07b60f682c486a304240f5c2f9058d06fe238859c82df01bc038874f037e1a8c0f5866b0bde0c6c190831f0dea1ac436582f7056a0b1c07d816f034e0d7414f874c83d70d445c981bf0d461d3c348806d06360c8418f86f50d621b2c17b8b87056a08bc16382c506660c4c02681eb01d600bc0b084cb0772141a1a8c1bf0d462ddc3a5850d06421ac20dfc3cf06a21cd43a781bf08921d020dfc1bf0ea61d3c038807508fa13cc32286430c7218fc32884a3088e1c6c395841d156615e41cd843e8c5f09e41a243518e9a0d44237862e86a311bc3a785710e9a167428783508c5f1d3c2b8807500de2d9c2ce44578a1616721e8c36b07310f3e0df875300e201d4037862f0e82115c1e7871b08da1c1c1e8873488af115c37286b088af2e4422b462f8e9e1a44036862f151a1ac41908319063a1a8c37a86cb03820bdc26084bb06ba2ce41ac4a8d8c5e1b963a785710b3a143c3a6462f88e20f3c38d438d809e0e221c2c38500360e3222bc4570e3601d4037870706f618bc1e9435186a21ac21e7c3cf0e822e5432287070c720dec37243cf80ea01bc383840506f60f3c317c62f0c721b96559872a88af06fc3a9807100ea01bc5d6873508ae11c4383874107a3101427986470c620f4222bcbad0e6a06fc3a9843708ae1cac32486430af2120434586510b4e1b943a084a3080a1c1a372c5650e9e16443a781bf0ea62a341818b7f0dc92ebe23e84a4975b11b4210843697570ad41894459890211625d4c2b505910d4618c831d06421bd436586a3056a056c163817d06a20c3a5d3c5130b452e9630d865097470a942a74ba18c7210a25cfc66109e92e46190831d0d4604243654b6796ce143c33487070d6218cc5c84b99856a2e5e117831297230f4c190831d07021a8c36581130e352e362b0859c96ff0c9437a4b7b83820d625b8c46f09ed2dbe326862a96c718dc23f84f98ca2128a27bc15b08c913ce23e845488af01c403a84190842115a253c50d0b391186152835c852b108423141bf96fe1d0414a873508d612240df86470cc2129c5b384f708c615942d784f90a2611843a544a796fe1d0414a873508d606fc323866117222e4a14ac2950e99118603a807309e50a56230829485430a3c150429596c606fc323866116ce0a545af8295037e191c3308b6716f616c214acb7f0e82122c24681bf0c8e19845b3869100da11cc25386a30aa20a545c64b63837e19145bf874116c611c4383871b083a2dba5b1c1bf0c8e19845b384610b5e2d7e2ad859c88c306fc323866116c506fe0388075037e1064230845788ae1cd2230c74d16fe1d045b881bf0aca16bc28e8529172a1a44036807500de01cc2118461077a119a230c5650b5e14a429585b308c2067c05b840b061612f45af89d6837f01c403a81bf0e362d8439a8b990d461d345bf874116e22e54348806d08ca05545cf85af0ab62e5a5cfc52b0a5202dc0d8840b09792e7629580b697332e5c2ba831f0d9506fe2b98b96836306fc0d880b6972f1d345bf874116e22e542ce8b970a1e1cd435884650642056c3514b7180e201d423c84890e6a1cac20f845889ef2dfc3a0848917322dc42d784f717212e6e1c083d297332e641fc853f05022dc42d94b9996e216ba5cbc07100ea115c20f872a972b01c403a846b08e21cd45b0871a971f08bc2814b7f96fe19a4319807500de2e3c3834b7f96fe2e4e5bb874a971704dc0be4b7f97162dfc5c8cb7b0b3a15d42b086cb063a1ac4117830c96f716742ba86cb062e2dea5c5c07100ea01bc5c586a308ea11bc38d87350e0e2d843238631171f10141e84b8b97162e3618d86f497172dc419a85b10a3a1d325c4c6310c8d2e1e190831f0d621b2c5c2c22f17070ad41864b81853e15425bfcb7100ea01bc3a68b670a16143c33487070c660f4c1c0871b0d620c64190831d0dea1a8c36582b5066a044c2d8830d059209ec5bec1d704652dee19a86f496f30bcc55144f98a1a1ac418c831d0dea1b2c15a83350b6213e41864b7780ea01cc5b24b75852e0d5a5b9c5ab061d2dc62bf874e96df18e41c0842896db069c1ac4b6b866a)) (q (ReplayFast.packedGroup 6 0x3084031805d01b2261c4c2839b13110366610843301b10e2e031805d015b1724056899081b3258c39440ad874e266a00fc4331842018c02e801f0862261a00fc97d086630841c580d900c601744d189650886264402e8063074e266c2ce80ad00c6017400f867d0a96142c287854714c2260c11989a11332097c4bf83eb0c05110e1c58c21086603644b0844312d610f439745dd815e02742ee841092c33084219805d12c61bfc4b04965896204dc39445c987421722394c05d0e5225924d1c05d026e23c24b5c05f00ba0e744b5497d88663084031806100ba25f41ce897a933f0b3c300496795da019a219c3ab0865258e09b838a92bf12dc3504433874a30841c5806314c604dc4fc438b8716258c031805d13ee262c5388433073e29a21c5c96300420074009838b08e611c41c3895f05f204521c5c6a10715257e031805d12ce280c1cf89fe8717258c03180210026267c313895f150e0ea41c58a8092c701744b1896712c60e940318a02933f018c4cf8a03074628224cfc05d12cd258e02e896312db25b44c54993984226124b6c06314e20e7c6108a688c4f0e94313496392c603624b4c3ab1501258e23c812f09761a84339495f80c601744ce46738c4e0e94339462780c6017455340d98c4e0e9406c461983a619c206cc0d90c4e018c1d5861892bb0994571467d813a02bc208467380c6139a313c0d900ba018c4ce8c21073a26522eec0130cfa1636287859c89c715fc2c644338042004c1c5c433070d03662ee80d900c6017401080130ce6138c255899f073a0e2c4cb44e381b21774339862700ba138c1cd8137088a1b8c4c244e38ce6017427180d88dff0dfc1be86fe8c4f017433980630c4e0362339c3ab0bba03640318673095604dc22286e30de6299a339c063074a04dc5394431873a26121c5c4310715189e09b898689cf0eb454340d980c60084009862701b228041c4872881b3189c06c8063140a280c25584e68c4f0e9402e895f0c4e257409e89668c4f01744b4805f034e050c2ee84ab088a259437187288bbb0364273c5770e890366057809d00ba127c04180d909ce103c4b244e7893e139a2e4c39d1325139e057809d01b2103c041805d1346017404184e3826e2622203c6270bf50a1e1348afe81b30a1c06c8083015e027403183a5026e103c543440389ce158c2714287810602bc04e8063050e103c500428781060084009839f0d420e244fe40d9810602bc04e80d9081e27d206cc0d90262020c057809d050d036602f805d01b20522143c40f14ed03662bb844b0862018c04186a11825020e2bb806300ba308c20189870de629c404189f30862112a041c40300c6308c02e898714e229cc02f8a0f00c2292420284070aee02ac07d803501c617742df85c10b8e177c2e485d90b7a089c52f808313ba0a1c0a080d902c60404213844a850f018c0308a49013a004c52b825f0ce60a1a041c05d00c6261c01a80fb0156017c040808302c605a40b38a3314420c2c06c8a510472295a2eec05d00c6261c01a80668807308c031805f08062854509440392da100c61087288bb70274009808a880715dc20384051846100c4b1844b084e04f404e8063002600d40718a15147e176c4f485dd02c6022a2eec06100c6293401a81010bba171456c8aeb148a084452e45db82d2176a50ac4030aee308c4b68963089602bc0558495084211b46108438931f263c50a816713a1263e0b48165139525b620181371846258e03183a90c3330845404403880a308c02e8063133e1a34030897d00be25b42018407015e02ac029899d026e04f44b1897501c6061c24d859f184a174c2eb82cf0c32263c2d6851913413096030806300ba25f41358269134216b44c74c0d839e303260cc5851831308e1cd83a30aee02bc055805d184226544c2899718461254210846d026e10e2530c0af00422982611c05d07360e8c2258994977b06345de46d788da167235bc6b703ca1b5a610c02100260e222edc0810bb60402530c50b07791d46379898685df0bbc60e4577860a15da39fc29f06b91ca6031872907460ea44fc472980c601744b1839b12c11c6615a82c68de70e8c1d48a628dc70084009838a8d93160c175858e8aef15dc2c786c9074230822bbc3050aed1b2605780ab0d9115de2bb80af015629ec2c886c98afe126a350c09d015e103a2bbc305183a2f7c3718c1517be307405580af093602b42bb834514c21bcc19287508aef3054223858f0ace16042bb87290e7e1c64251865106b218dc0dc81310d961a8433580fd0d9115de19187510aee1cfa610c06314e515de2bb8c1f8b4e19e633c868a983b160c2c74c1b88de056c0be4c1980c6018429184e6982f11bc2ce4c15860a303a609ca6f18230e7c5334c0f8afe163a193c189064d303612f867098170aec1874c09839e301e13581f8980b0ff41cc4353814602842d6854481b303641a981cb095a051a196c44f02a104760ca826d0659039e0c680e70239300e1b9856e8c0713b40e981f90c06186428b4c0187f213ec1b983bc97ff19843234bfd85ce0d625fdc52317f316142d74bf788e612f2171c2e315892fd62c383370b652fce2778ad30b452fc6180858e97df166c5f6c17f02fa011c0464beb8c66197a5f4c47d08a12cce03e807b16652f9e223859097cb01dc03c81b902f5) (ReplayFast.packedGroup 6 0x161c2d9442f8dc61ad421782230dc60ebc3478317063e1e0c5b283810cca19a4316863308860f4c0f1807f12e51a6e14d8554885f0ebc37182230d6a1a3c217831b10021a6c402442f8eea1a6c3bc416d885e05b41e9473585761cd24cdc801100a203434dc38116ca106c34d499986d60fd41de49978ada0c3a371c46f02b61b8a4c9c161167d26462b383128bb7176c2d9498f956a256a4c1c29b04a91a4e349831b0d751a5618b869493030fb425c497f890211424b3c96912cd25f614d855292f702cc1a244f98c8613e2444c317111125d618b888a92e70a6c12c496f8af60c942d2472f90b21cbc422496d81b605fa4b5c58509d125a618f83170f1d259e3c0831b101d25961978c0a92c70fe42a04961863e1e72397c72f12b51ace0a6830e8d1f1a3c359421d843e091410e495f8b02137a4adc41d17d125662bf8b488e9710743a58b60925320dc42088550f1b10745f4874b956e10a23a2cb5f16911d0619f8c0a8c9f1904327472f898a2e7c32344e789ce0522394c29d04b11bfe1bf8ab28dc711942af859c82d721043bf882710aa20c4358816b0ca91b3e0e384bc8d6f2d7c2d946b58d6a0c7c18b87848d6b1ddc18d88028d671dfc18d880c8d5f15fc2d946a1832e072a34dcba10cc91a3e18b831f0f191a3613d85408cdf004c05b438980a20e2201dc0bd007519b602c8bb8871701dc1c540538a1a014a06cc05901b10cb61d28968831f063c1964459883e1162144c0c5051118461f0861084cf099c337405b80b619b2304c46f0c11176623685d8844b0684112401f8342007a340c30317cd19fe1928ac28b93069434042e382120b8a2a5c5f50cfa02322a3c54b0a8e142c28685c889ef0efc1de837109ed19f600c801b0ce708cc05a83bc8c4f166c2d785b50aca0c2c232460982b6119a302c59b0c07056c232856d062517d605080a3046600b41de45478a8e152a2f3c3ff0b8f09ec05b4547863a179c2e3807500de151a2f3c7550a1e1aca2eec317063a1ab22edc567061917660ad82fc8b97159c55645c9863a1ad22e3c5c7063a1aba2e3c50f0e1516e615d82dc8aef0c142ca454b8da601d4037850b0d9e1af42a3cb770cd218cc1be83d28a7b16045f8453b856a0c3a273cb310295135e1fc827b09fa14fa25bc3ff034a16b424c4483809a0452221c38116fd10ce18f83210f65105e20b8aa688630c4c1228ab0882f0e94273438b80ba032c54f43778eca0e043b342fd884211920eec1dd082d08961fb845f093106ae17e858e820311cc2c640bb83aa080a057c53b016a14f2029c22f04a5004e02983a50026014c610896a81571074214403b807610c2041c5fb03f1017e25584d680273084009401f88be0582009c101002602ec00f8053015e027402f8083081e04f405581ab01c612ac22286ff030e018402e897b1302265c12f80c5087a0f9c3a641ab80ba0e744b941438ae615c422540ab815602bc04e805d081e1a3422284430d1e0dec47e40ab80de01741ce8958810704041c5405f820202ec029838b0cfa0c1414d821105f201741ce86b712f1004e080801f01f6017c02e814300a6189c029801f015e027420780e30156027402e801d0026127c25789a503260f9c21e80830bce06ec325869b090611340b0896f02ce022c4ad40bb80ba040405d898900a60e6c4c94101874a014a05dc101015e027405d805d12d9040600f80fb00be01740a04083832610f408d40539842014c041806312d2257c04440bb896e103a044c3ab075a29fa040c3ab1289014e041801f00c606ac5198089145e014c0318929015e02741d68a3d1476110c207405380c6017c50580e300c228ac01a80530042004c4e8806f0176089421985cb010208445148ad9039e17042dc85d906ee040451c8427070d10ce03189d1017610ca112c06313a202ec02f8a0b00c228ac01a898f044a28dc1b4c191050d0896031830b145a089411e82111451089603080631456074c13280bb06d20892044c01f00c6017c0d58a0b01c60184515808315d6097c2df86050bbe089c51b8547011227444c7830b0e9628b2044c01f010606ac031854702c601845158aeb0b8e16f412f80c1013a004c044823506360a122a3c06300be282c071806114562bac2e085d9006a040421386e3075628e20d5c54b0a8e06ac041801f00c629bc02f80631422061c07180bf006a19cc03389670b82127c2ec8101084e0c1422545478356020c00f80bf013a018c030805f0026058c0b481650a96292c50889e7144a061c04482350a8e09341238a4314a62b640e782650c11151e02f8063142201845258a5b0a8e2bac57f85bf14fa1814185874114a5152e1d680828a8f018c12f826904ca29641858a4e835706ac0c3805f00c6062c509801f00ba03ec35084ab028506ae057809d0356103a219c0350cfd06ae041801f017e00d421981aa888712c42ee44338cfe17d20d5c49f010602fc0d58063003e020c219816918420eac4f2443382c6176a06cc07303a616e2041c05d00c62674041844501b200840098387071510c60b485f281b3020c02e8063003e03ec010801301b211141c386ff1321036606c805d00be050a06cc05d00c612dc4ce40838d4201740318987060a0174031899b130e267409e8975010612843a240838aee020c3a2401f815e027400f840f0866))) (q (q (ReplayFast.packedGroup 6 0x2e023c9c021047e1e4c3d183bf063a205c3df47a3862e1e4a18ac2bb06291e4e11f88288ee70c643d3476d862e152e2a587b08e8b11cc0b083128e5f106c46041df83be0c5c18f877283bf077c3a2423f847e2fec01083bf07f225642da83350f260efc40788170ce5156618e831f0ed908fe01087a30b36143c2ac83bf07da12f405a83c1005a08cc01580b3038e06ec11f45598f46143c01083bf07820dcc1fc8aab0ab2257c3978849063a1fa2397c0210f460f041b983bf07f22aac2ac895f0a1e0fb41d7872f112a131449482dd063a1f7420e87b90fc20abc2bd898e92530c7418b87c6912b0bac40ec80b06321eba397c3c106e60efc1fc8aab12be143c397884e8fdf06e40c1472f87820dcc1df83f91556257c18e87ee8ab300843d1850f075e1564415837f125115661d780210f46143c1df83f907820d9400d802d03ea02d440e872f0166165c2ac802d04660dcc1b88aab0f421cd41a2830d0ace137a397c84510361ecc41d872f08fa0e0411d8a40903b0ebc3ba881d0f6a20f41c0841d0852090c31d8b650cba08ec221482b863a1fc240bc3ed07f225f23edc37f08511e8e01087a30f9b0fb41df47a392e60efa3d0c7931099189e31388088f270c5c44a45598f2610742ac831d09ed156626286470c9219845b2831d04461c1c3dd82af0af615623c9c31d0fbd1dde18e87da8eeb0c743fa47718ec61d9e18b831d0f951ad618e87c28ce70c643d9462786321eb2302c80706321eaa295c317063a1f3227bc7df12b61f9211fc16113260c42010c0210b3608fc302815d09ee14ac19a86b48c0b1814010850f0ee208fc313850f0ecd189e18f86058042143c3b8823f0f4e0c843bb423f804208fc2cd815d0a560cd42cb86730eea0c743c944f78b36181427b83f90c4d1e4e28783170f951dd62cd815d0a560cd42cb86730a1e1d8e3d985f58632203a295ca610a1e01f42da85db07f214ac2fa80b68ce715fc35789590b5e0ef4600837108ca0c242b7423f8042143c3b8823f13ce143c3d0423f847e0c7411f80210a1e1dc433987750042143c18b87630a7a1dba3bac31f047d19ce287831f0ed50bae152855285bb0aec383832f0b060bac0ee82dc847f00842878771075e19cc3ba838104862d9411f823b0f25090e1c082428eeb0c843ba475f86322002339c0210a1e1dc43af867306361e8c29e87b28ee3166c09786048ce7143c3d7415d82ba0d0c58984648b4b1f2c18e880e8a970c644064377854e2bea0b6c57f0b5d008601083770a961dc40b686730b491dce18e87628ee319cc0b687458ebe0c643b9467388de1d1427b44cf87a62fac267454b80420ddc18f816d03bd0dde1bb86030042152c33987670eed152e1bb8603004219cc40b854b13c91d8618e876e8b4b0c7418b87628a9700841bb86030ce6205c4cc831d075e1dbc3b8831715a21d8c22d87070a960c4c18887610d0a15ac191857b0b4a144c4af876a8a971314331854b09dd205e3af83af0efe1dd41c084c506321dcc1528ba30aaa144c20084ef16de0f32301c46f0c0519ce01086730f430c7c4e8476586e2300a33ec403040a154a339c31f06ee266401083af0cfa116c1888313064615ac15d84c5064210cc3da87a10af619cc289895f0f5d19f60108ad1086519ce2d28ad309dd152e2898ba283bf0c6c40b412f8ce619f42a581dd00fa13dc0ad817f016a02cc1da81db08ca060415481df0aca048409781b905be0d121bbc02106ee1d9441586e30ecf0c743b349a1862e266e18e87be90571ddc2378ad110511d9618f802106ee0c843d343778042088c1d7882b13421b8c4f386e313d22d94334831d0c661d941bb899a93d31dd43af838116ca090e33286690c5a18cc221824307a5279e3bf89e5863a1db24d0c82b0042088c1d7831f1342274619087b093430c843d2838116ca19a4319899b879a10045ec482b905600842a58223075e27444cd89a113bb0c743e449a1863a1ef44d0876293a320ac010854b04460c5c1d789d106321ec24e8c3190f4a1d7c4d0c38116ca11bc0ad81810cca119407d8639083210b24c1c3ed12e70fe42a6482b80420c6c18f881786421e8a339c029005619ca0b5c0490115008603e86e302d6268440b8ad108b60c4418982bb130625cc4ac83bd00420a8405b882b04a925ce4d089730689260e04f80b3077a006c0458982934b0a6c12948178dc605ac4b988169343028405a828f077a095400d808a92e70a7c3ce482b81a2155240fc3170ef9205e37189668f3b094c12a855503de0344045479388862fac1e94791862e21aa35bc46b0b3910be212815f08c905ae217829f02da1e4435b842f02da05ac371831f0f251ade217816d053e1adc3c8c53d12e51ade217816d02d60a7c11186e3075e1adc3ce842f02da0c7c0b546b796ca0c7c33286690c5a18cc4d0879082db0cd435b85b308b6172a0b5c42f053e088c1d7816b104e20ac5b286610d1220a4568846b08b6208c4b2816d0fef144c2a7416d8fee15ec2d1847f103d05ae371881710320e044298ad108d6210440c88550efe0a7c1d7816d0ca205ac1ad81a7094a11fc418416b864605aa4d1c3ed077905b630d863702d9205e14f8223075e2d9433286690c5a18cc40b89a18702110c1e981e300fe096240bc81b0a7a205a4b9c5550a9e0fb45884783867e) (ReplayFast.packedGroup 6 0x2112121c31d0fb1045e08b84c51055045e18e897d079a1eea008c83310761b6436a88530ffe106c23d8ae9098a15f417d82430c8a0de41c181170c72195c00886ca879b10dc322438d856a0f3a17bc2f7142600643b3867285ef284c00c85a485d728f45bf42dd902e02da121c38d08a504be5c483cc8033006409787e305ee0c74420423b857622542dc412f85d60064278896905ee14ac2a5812f0fae0c74417412f85ba131420f8481048604bc11d4243883e0c743e787b7076210dc5a5423b8f5a205441183b107021144121864516ca18b411d8b7e85ef0bdc278454b8eee20d2295c7e7063a211a27cc579083e120456d85a689e3006456084a489c71abc21c8494894b1e4c31342eb88de056c2b884a50552282c2ce82eb0a21129625280190f2512960ad80191476189a175c15b088215b418783330ae211bc2ce82eb146e1822097c475025d10de157857d0cad006600c84a5037227fc29e8436825f1a042b2812e894b006417bc571056a0bdc50582c702ea05c42ce89ff0a2110de425831d0fd503fe0908ad30b51006607f8ac1003210dc27884e308fa0c5c2a5899307622a2432486430d1619445788349094913c63af8437886e11f451f84f10f821f241d88a890c8619443f044f1863a152c4c984c5076215e420f8a890c8a191c32486570cc21a2c15684f50e562bc200ccac100321ad2271c3190a561ed221bc52b10210b7e23e847f117d04be0858447086d048626284f0803303fc237815b088215942b687e9062600640ee89f5025e1e8c24d862f01460bc404682df024205fa0f0c1e10fd104be237815b025e119a220c46f02b62dc423487a3131d10ee1bf80aa88732ae41ff86ae871b10ec22040ff81fe0aa40ad896885f728045c940ff85f610e427182fb01fe13e43af831706fa101418c86050f4e056c2378421071a176227cc76d13420c7423a87c309f21ef23b6c803100e200423a84f9884217640ad840506fa0e362348479075e207207fc0ff0ebe10141be83b1079a18ac320831915120c5c3d440ff81fe268418e838d13ba1ef43e0814d080a13e2329c3b1079903fe2b88803100211d4202837d076216741e68511101618c45fd865301fd138e17d84e3101910e621c854a89c71db418b84e30c0920363b6880d063a138c3e1480d900e138e0ad846f09c51ad635a8319062e1eaa35ac6b5100d1db6406875f08521db2406ca390872203251cca3908520c743de4a41862e18123afc3170ebd28fe3de831d10010bee17d8c0e947b190432c4a3b856a2ac417d8aa294170ad417b8a0a947310a44004a378936028c0dc8bee945b28b444e4a33863228be3fa86b10fb128b6358888294572ac4514c10905912896059840e9443144c23c816c942b088c5c14a13856a0d421e7c2f5079d28461fb83be91231f9418c8890941f0c644454a0b95620b12504cb631565281623e837b080a280e55e80aa9403191431c80aa93ff0c0423044e3981e27fc271462f862618bc18749ff827a2e2a251c0a309350aa619a82a885630fdc1de40ff88f2128a008c2b1002203fa4fcc33513ef0bfc5e04429883a0ec41bd840508520f34318863a93cf229c4f388d1152223724fac17d0302033404649f3883a2f0a4f4c877062e20a23b9c9a10ee6200a4f3c8d1083a22da4f2caf11586217a3d1c0a50f450bae4c782ea93bb11d40858abb009606024b4c57f066a256c55c83ff092a02944b444f995d211ec27c49d1877e1e961fb83f902d91d7e3af87a48c9f128c327845493271ea418c8804931f0fdc24d49838fd205f40c08019037a02324bfc07900f60c424bec7df15d21f6215ec2bd057e00ba154c311061e01ec2b382a88b97172c4ad4973866a0d624b4c1a10f450aa619a82a90622257e13d85b092b70cd42d9436586ca0ef2494c31d0fc90e3623a838c8cf319e42d1481d879a2e942514817837a0d6a3f7c10b0fdd1f5619782e90b711f161fe83928f4702c40d282a88f270c7418b87c48e6b107c4bf438d888e0e320d3c1a702f915661b283c0887718fc3224021847e008417583c106e60efc1fc8aab10a6257c424402185d60efc40b823f05d600844ad855888730c5c4ee438d821610ea175c02108da176411f85730b3a143c17589d10efd0bae2b9846d0b3a143c2ec8558847f0bac11f83bf0782006c1b8802d07f2260c28781f5016a0dcc555895f0f72080c3c9838c886b0c743ea438d92522072175c021047e111c175423f804210d41c684710f9a08fa1c6c43917f60e344264439886a0f041b98371077e0fe455580210ae60ebc1c6883b108a216423e884d0e6a137c3ff856710662a2432386490cc21a2c5b2872b15850e3621a83c106ca0dc40108439086a0efc1fc83ed071a1e8c4b4438d886a00841c6895b87820dc41b2843892b3120423e88c4912b077418647e986260c3c13c8232887311d408584388fc3101425147dd8ad60c3221ac0210ae611b42ec859d0a1e10d43dfc4330f0110d6010846d0ae6167428785d9071b0c7c3b042eb88da108421a8bad06ca0e3211fc44509710146028804d0871008601082eb047d1e4e18082a504310bae1df83f907da0baa11fc021077e1e4c1e0837307f22aac4af823f102e268441247b98ae20aec2c1856e8f271e4c11f8021077e0fb41fc88290f460c743e947a38a1e)) (q (ReplayFast.packedGroup 6 0x1e4a3efc5730709045e1d8811688730cd421c86af15721f7c4b94981810a09624bec57316a1248619a83568faf08b4189477787fe1f5a0d0c1a10eed0a161428ad88daf15cc36b40cb88d611cc0b040438086032a3d1c41f1799131e26387a281db03ac07684649217146c5ad49098b3205f20b4c0af0a7e0ffc2d9416782ce24840b4890882cf059c0b2890a8a831504594854292eb11c45a9428595f20a124b4c0dd0821257e04f80b308210d961f6836481b301cc03889c681070994041400b8016003e00786708107036404149298a1e094a475c46b0912119246ec4871302118a468c60517062c0c1ab48c18a46137a45fc2b7005e041416348b38ad2119423483730561169e5df85a6912b11bc568489187ee0eea445c3b908c5217e15282ff06ad211e0cb807901b62b720a7c0d700ba069458540e581ca06140a7482f83262b3a415c51d0a050bf623682fc903b131c3ea481782b6265a408c5670aca056c5b98b70901b0bfc0a448018a1e0a7c2a747e38faa08bc3ee47d58a1a2e3a3d1c50b0f4514ae237852a871706941c5465788de195a2ffc58305e21f8a2e9c0570ba50a762ff85c500ce00140fc428d853a0a3405b435b88d61f52154c33506b60a7415447ed879e2b223f5c0d708211f9e2bf87e38892164215cc11f05720b1a3f0c52917390cee19d85b10b660d643efc3570faf09d45d9433b86760ce405b47d5891212f23afc47d15851ca60428728865b0cb43af89948f9f0a4c293855281f315942b380f88197032c04646fd862e1bf23e4c17b01de05022e0c5e90b811f0e052849a89b313642b7442d883a10b23dec137026a087a3ddc3ed081d1ad64ac86b511a11ede3b684988f6b208c05588348f530c2c0bd47a7833218ba3d1c51b0a051e4e03c807b06251dde0d2830e8caf056432b47758936119a3b6c09f14491d9e45e88e311d622b421488d886f3027c1bc4763887a2ef23afc39d13391a06237842502b21a0415884688d0311bc3408465077a05640ed472f85ee1cbc459415582aa1192365c5550d96153a395c3a1075a261a15bc2b7057200ba36ac0a101461512365c3f3081d1ad623f88c08d6311bc0aa84688d0f11cc568468188de118a32ac4050ca919ce042817e8caf1094232465586f62a1231bc3250b51189e04282548c0b0cc459d45f582a60c422ecc4730b3916e6042829d04a916ae5be8b82847f284411f45a581de05f2295c15b08d113061758a90837706ec26044f786c60e5227ac40908162db2278c4c509dd07860e081e088ab0bcc230445384e60d12221c2e9058911061bf8bda8843112459243cd89122dc21c6c5790af6217a1c1c22302410de6051849c86a30d0c0a9830e85ef107420f88b082270d044af830c80330c9427c40118032004408982b506f1004617b8011003220aa17bc01102260ad400c8852848706e421d411789de2ffc22a4011802211d4262811305760ab42b6801905ee045c1a887bb0fb21f7c2be841f0cae1914121897c86a3006408982ad056a0aec262801105ee15b408b831d08ea1ffc419857d1076107c32b864515d2090e0a6810b15ed045e0ad82a90881044e0898117003224a20f5c15b061d044e08b8019108a004408981ea83c30cbc5fe411780320d441c181170e0e07743ea8589109a0c743f6411783c200641a88243079a053408b883309f22ba41918647061a1984111838c879b11f418783130646088c4f286850d0e198c1c6831d0fe21eec3ec84c5083e152a1c6c853098a14ac27a42438706078400c8351071a0f340a681178486113420f8116879b27e442c438d955a1dd442c438380320d443b380190ec50786008801906a2078427887de85f725d441d41e182b60c3c2b984210bb211042d581e085d307a40f8802e8477078c55441a7868a0a0413e84028023006400887e5071a0bea008c38d00320f341c1844300221fd43d987f1098a069c2b682bb0f7611043ef841d0a96191427b83b10fa1069e00c87f5034e1f7c20e847d08a605344f986450fda152c3dd832f05d2162411d454b855e15ec32b445392ca0c3c3dd8323055e15ec5df8ac2834f00640ad846f061e0c8c3fa8a2f0fb203ec0d3865480230f341c6838300220aec156856d0032114c18e801910a61ffc262857b088220ec20e847d0cae1914228852b8762206a21dc2ff08c1004622183cd071a00641c1852b0032004438381dd063a21342c487d480230064229831d0032058c3ff883b08760534008443b88fa0c3c1918ac30d0a18dc21d452b88a60c740ad830f064611bc4c180fb0d6220ca229c31d10b1110e00c838d08a600641c687670be90e3615a83cd00320e3446e852b0a962de40f18ab1029a229c4f38a3d088514ae00c8891071b0e34295454b856a1692295c2e3056a0f341c180190a9614ac3fa87df0f961eec19285a9029a28aa295c01907060f34295831910b514ae5ca854b056a14ac29d814d17220c6444589f30c8a18b408482c903c60dfc5bf452b8a960ad4191852b156205345c88a0f0b5311f44f98af51585152e15a815b0a762ac419182c901f628cc51643cd80321f4c1e6838d0a9516960ad8ab11551152e00c8b868a570ad451444f1863a20ea229c7670f650f3e2918bfb0a9e2ce42a640c98192098c56643cd863a20a21c1c9f905ed0de63f282fb863a) (ReplayFast.packedGroup 6 0x634070805d0ba503d602c89bb136a083c1b04059946e269c02b84d3120e0ecc02c89af01ea26a40c6805d00e203dc2ea85f70b9e17a426d89c501c200ac00b801d0046086415e8091084a054428c851704d213ac555859f093a067207bc3b300b226bc0ff801d0046086405c80c3016e0fbc4df40f581ea03dc0484059946e269c015805903262bf44e140598056008c51b89a704d60b3c4db805d09a613541668219136a01644d9834f0cce26fc061834500ae18644d8830b135201c433885d5039e17dc4d685150725016602c83fd165d016602e8ab909a618644d88a37134e09ac16789b7138a016403881cc89ab09cc13c89b313622ae430c44d380560f5c1c944d1946e269c00e802304322ce406e89b716020b3c4d743f5861626c21d9c02b072909ae59783fb138628dc4d383d703260fbc4df80c301c201741fa89bd00ea174a134c3fb07ea270c22789bc84cb17ac2fe81d303fb0b3c0fe40d59572303406a425b803a008c10c80b9018602dc1f989be801f003c1c7409189aa13742b7405d8046096c00e8219012209944e2802900ba09ac101852f016e09a44dd83a1137e035c1b0c3a512a909ae02e8a9f1366098455a426980ba09a413289c484d300ac543426584ca0172048c05d01222714132c263154d06764e1818f831e26f2048c09107e60ff44df80f3874226ea048c02304b6007410c80b700ba00ac00b8029120e0af404880f3040614fc2a282a7067e295c4d940f389a61362048c02b0046007400b82bd00ba096c0708029043203cc21280f7134e0f0c4d489bd0122136c4dd830f0c3a181c4e1409184061d042a2405d8122096c070802b002e00740118029043226bc135826904be09944e289b7136626c451f80b700ba255415e830b13520d841198431054226b40ce853f13860ecc21283c3137a2b642e0818e8767241c268862086c326bc13289b104d226dc1858a3f04d6271410c8361138607e62d681f9084a12721b0c9af04ca26c413589c509fa26f42758269136e0c2c4d4809701c200ac227818f0bda18a41d983610f8a26ea51fc9af04d627141fe89bb003a0cac2f1c3a1137d0cae13589c504320fcc53942d38b5e158c2804125832a049416989b681cf09ac21e80e685a30f7c1f483e5137e26ec4de807d0ccd09b62cf89ab030e0b3405c809b1366086403280df136a0b444db826d06960cac30a85c3040e2a92141c27515dd031e1d48a908187030c0638a4e843308644d98ab714a6255210ccab712aa28fc2f1828304322adc4aa813f13812ae606280c1149f293c4d545e38bc62ade05983ab13720e9457089ba956b292c4db4a5f87d20f9452f45e38bc62552553ca9f13650a164aa89b70696098405f8a39135a0a1411b89b1151e1882552cad913592a7e10589b48237046c2f24a93875626e2548cae113712a1e26d8c0494ff068c08f411b806e046a136c26104da26cc4e280dd07e62c022f1c20f13690e661d5839906c626e2073c1fd0bc6039a16bc1870312269c16b89b693cf136c31043a3874626fa311c34f0b9118861d289ba83f306942d684fd13ce127208dc9b5040e26b206aca3f135900363108623154a2b5408d800d03f1017602e80d5016d29f60c482610b990f66049809507b60f641ee83df137626f44e189c500fa0f443bb80d3136529ce12f826513662c144d84a6187e616b4255849a94bf28f44dd4a5d86d62a4a1b3c061120e2b6403389ad0062075401c802f06ce26e252dca51151929161f38a451385296600681fc94af09844db4a53842e26d2528c3a3149f2554526c13b1381135e13d83f909fa135c1de83bf005a116c2c6823294970b444da4515860e167c21884eb0a6614544e2461980e61862524c9c1027e26d2522c3e107b626f44df807d029d1fa603980711362073618589a880b3097c02c86710baa2b340e681d30bee08d44d88517061613ac18387e8947f08544da419b954226ea069c19b07f6018c37e8a3f16ba02dc4df80d314870eb44aa4a3f89b626bc12f827b0a4e26c403981d30ce22a6c4df83d9147b2a844de4a3b95fe269a51cc207136928de4da812b138128ce1f48c01138904965198125135528ce0c280ef135128be05b87e116920fc42a8415588de05524fecb6713f9281e5178a07079226fa517c3cb078a26f2516c04702290096012825694570c4c0cf830c836b06d425f40a58932029405b4a298342126a351c6a3015528961d38a86941f0a941104a0b8402087a500c07d00f62c9a460c5690aca230233bc07700f219da3bac07700f62cf2012c015004a0a6c0fa40a58152029403e80790ee927e614d854e93cb143459949918ace15ac26f46fd93ba264436d89e50df927d603b807b178d27964c886db13ca029e17f897f0152029c03e807700f601e45e781b908c22f241ae8297066a004459a850493cb0c7c35349919322305405380a500f601e44f28345062102261d28088932301ec03c899117e119ae2ca81350b1e159c33549e7893611ac23449e585761e4a3e1c0a90f85277603d80791755187602d861d031d13be2878ad0886f107c1d884370cca13ba045c22f00a6095c067808a890f121c25e49c7831606a24d0c45f15390b7614682dc933b070425d4997845e1c1a4a2c385128926562b983851279263e1c288fc8877071c21d49838ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x26c413f89c500b22ae45248955147226b40e884eb09da26f41b28a9280c3018404b89ba80c3024c4df806104320fbc37e80b6812f29241b0405f80be26d2049ca491485017e0928193134d01664d98a4912aa0164031862080b3024c4e286fd1492086404b8a9f135e100c02f8b03016e26c402c827300e625744db85fd149225541d589b9161e297c33689c2812f29244aa805f0c4229241cc895480bf1bf45248955043202d41d289bb0cce017a049c6fd1492255410c801d00bf0eb44df405d9366292c4db805d00f20c5202ec2d7059a2ae400582bb064e185430b85c300060d9c16d89a680b7269c0c88a3a80b325543108955018626fc1d58b471371015e0c58bba803b0374141400d80260032007c287135d003637e8219001a09d4586400d935625544d9800d07ae086405b800f135e0074142826d00ae2da44f3854280af0f5c10c849a803b26ac4aa800f135e0f5c10c800d0b5a126c4aa821916d2279c341400f8126025404b82190c02267c16689b70b920d1c007849f035a16ec14e400f8b5a0f5c24d400d84fe0a044d7899f136d002e01580591376003c4d4800b07ae0f9c1f089c301aa26f2005c05b135e002c4e18219138200740618ab9001a26fc4d980b50956134413a826f092a27144d88b07080e038200ec059137628dc4d389c10016270c00789a9003a008c02b8187032226ac4db8a4d12aa01745ae83a280bb12b405080b516362a7419c81590d41015e02b89b700b626bc00789a900ba18641fa4057946e269c02d89af059e035c4e2805f00ad035e06b805b135e017404c805900b6144c00589c3001e26a4015801d00460864039807502de26c44de83f708be0f0c05b837909fe25aa06bc05b0016270c00789a900b200ac10c80b500ae01cc03a89b1137a09ec22f83c3093a13fc4b5816e80af016c4d78a37134e015c02e85d10bfa01740fd405b8016270c02d8277136209fc4e2807300ba09c44d98ab9146e269c02b827d136e06442eb862901c217342f880b50432035c4d5834b0322125424f81ac81c3003c4d480591376113422f86111379035e02d8277136201cc02e827113662ae451b89a700ae09f44db81910bae18a413f89c5016a002c4e1800f135201644dd89c1095a035c54e89bd089a184202dc05b00b203ca06bc3f71341035622f83ba80b7002c4e1800d001e26a451b89a700ba00ac00e8023043226fc5ae83f1135602dc0c380d712aa2704255849508be26f403a85e5007200dc4dc83891359003600e8023043202e406180b707e226fa005c00b01ea26ba005c00d1356039c4d98059137628dc4d3805d136a002c05f80f68017064c21e800a801b03e44e280e7136601644dd8a37134e03840068273136e0b3c08e8b1d105d003602c89bb146e269c0c9843d001e26a402e801d01aa030c4df8847137a003402d40f981ce26cc51b89a7032601644dd843d00ba038413a825b0e9a017e00789a90056017a07bc21712a9039e55c80d5946e269c0c98059137610f402e800a80bf01cc03a89b1137a0fe427e815f0785002e30f800b071d003e02c89bb146e269c02b805d00e2063407a89af033a26cc55c805f138610f41f385d70c4a003a02fc19d01ee03d451b814d01f201644dd805f07c226f451984e480bf017c4e280e7136e16b4011819d1366035400e82191572063c05b8a37134e0634038805700ba03842e785e902a211341bc40e7833a26cc07a89af146e269c16780e6833b017c4e280f5135e28dc4d3818d00e201644dd805d01c20074011821904ea096c0c780b701ba26fc1ed89b50ec6174c4e182cd059e188c4db418f80be271402c818f137503de02f89c500b226ec07b818f87e6178a07bc14d0056005c00e8023033a01644dd8a37134e08640a6805f138a26cc06a80f701ea26bc16789b7039e270c21e8023003a02dc55c818d00ba01c402b81cd0bae192c2e785e901c200ac0c7859f090a113422789bd09fa0f0a0c7c6d509fa063a0e7c023003a02dc015801706a60af40fc8312839b28dc4d380f5135e03dc16789b71366035402f89c5029a01644dd802b002e0074011821907ae0f9c1f080b7138626f41a984fd033b0af418940f79366035407a89af00b226ec51b89a7003a008c10c80e7136e03dc1eb83db148a02dc54689550c0226aa07bc9b301ce26dc55c805f138a28dc4d3818d00e201644dd805d01c2007401182190c1a10f44e189c1166e1a0c1a98a611641039e06a8ab901ea26bc07b8059137628dc4d3801d004608641eb83db016e26fc06b8a8d12aa267c4d540d59572017c4e280f5135e28dc4d3818d00b226ec02e80e10056086405a828104f626dc4d882cf04ca03dc0a883e707c211344e189bd078614d424e405f81ea26bc51b89a7031a01644dd805d07d2035402f89b31572067416784d5136d017e06a80b500b226ec07a89af146e269c0c680e1043209bc13989b1136e074c16780e704ce06744e189c10bf6030c2f489bf00be054206ac059137628dc4d380e1003a008c10c80d50172030c05b89bf07e20fb44e1861d1379035602c89bb07d203d44d78a37134e0634038805700ba175456a81cd136603546038955000b001456541cd946e269c07a89af136a01644dd83e9031a017403880570baa2b541088c091359067602c89bb07d203de51b89a700e2) (ReplayFast.packedGroup 6 0x8bc3ee80068657205c29543298ada14aa193c0130452222c017431588d612242b4856308c613ec16942e580262c8a170c01309122f4410182d285b7108c23142d7820a0b42169c4890b5d0b460098442859f004c0f482e90996096a164c4cb11210b164ad855b0aca0cd405785b50bb6172c23584d708c50a7624484ba817f055c05f42958026180c5b8822d04510a1e2968bf8850b0bd40e38358850706e41ae427f85ea1c64098897284f725c44c684a1131109de22b801083a70ad40e94271889a0eea136c1090e3109ae23884b884d306f433942678a1a2e345cb40d7866a25fc06b40d585fe0352132c2f5021d037e07780de84c30e74512425d80de01d44e6425b8ade08a62128423005d089e2d8849c84330bd41aa42038b6612ec08884b883fb001c1fc87d483a31f540e8800683f7102c2a8412f859e2c7c130812f0c1d039607285c1006907e6255840c83ef08bc58b41e7831e12f20eac07b0bcd074e19a830c817f040c0bd406789122fe201ac035017e019a01fcbf5066e0b8401f41d187f20eea0e7c02b003604520e6c1e703de00ba078c0f114fd06b620f8481087d06761c6857d10c5003623d84050019065635a88d88223036c088419188d623720b2c029032903ce0c88ac881bb037407940e582ca03920cdc50b105505c62368294813305c404c41978a16242a06cc06f01b103261ef80c8832b005c340419198320f3a0c7c46b0e890576248815c831b140428383fd0b8d04be2f085fd14b2089a07cc75114dd03de4298849025e1a3c07c80f710821b3436888510a1e225440c87ed12fa20dc42a8a05104d062623f8c1e82df143c4be412f825e21420a8c56d0aca256c22e8aac825f03e407b812f02a2003a097c83101f203dc420832f066a1ff442a857d08fe04ba0acc48f169105461818852825f200402d8513080219e2092c3050fcd047623986e516f5046e17f8b74823311cc4ce411187e6001207cc85308922c9442440f78f620c84008877e81eb03ac545830c81e70fcc20a40b7816e123c29980f30b360b4a079c46708c615942b485b706161422075c27d0405039e0cf83448107074c04140e1858a159c2c840df8086050206bc335007e256a06ac1c30199034e1bf837d113d0336151835c818f06942d680c702fe0ffc0ad849c818f11bc23984b68187161424585370b5d00fe1ac83570eee16c2019c033007a00fc4bc40b9969e0e4a027c04f1659023e066808e815f16142d9409d81d6058204cc0eb032e058204bc2e515890256179871881271ad44714063834a2b22030c50d045e095a02fc3730781017628d881c80b7143c14f855480b3148428f404582220b2201bc04d008a051a018c47b1195007e46782df11ad003e14f8356801b0ec409787a2801702340bd40098b4a0502003c50d045e141a002c2811769000e057854307f2141a000c001135e2a7c52489551366000c31040018002016404e832b0125000e0008261136e09744d88263138a097c4d78a4b151d000602c809d0002000c1ec8a8c80070004524800300b2037c00289bd000e066a002ca37134e29241f283e30009000e0018001012a28dc4d380590172028452489550432037416889bf138a0f7400489c3135e26d43118287136d000e0008095146e269c02c80b914922554166800303ee26ba001c2cd012a28dc4d38059017229244aa8a39135a00244df8a8d01ba26ac02d800300ba1d3c2de8059001226fc06e89b3151a26ac144830b136d002600389bb07ba0f7c4e189c509b62caa003ca37134e016452483db07d20f9c4df8a8d000b271400689c28003001c0008005135e1fa402c80b91492046c4aa400580021fa4002800780b228dc4d3818713562a340c989c3149225541d489b914a22c3c4dd400580b202e4524800512a9000651b89a700b202e45248955136e06440078aa700b202e451b89a7136e06440008007135e0b3c04c4007946e269c4db81911492255402a8059017200042e685bf000e26e40048031006e26b40ea8059013a026c5248955001600bc1b18620801328dc4d389b7032229244aa805500b202e40008aca800f29244aa8039003d00064db8a37134e00040048007135a007c2df85f903fa28e44d7401f80b202e4524806712a9001e03a89bd136e016400389ab14b6066a003ca4912aa01c44d48075137a001c0008a37134e064402c80b900160d2c5ab8ad902c616fc2e2801f0c26177c2dd89c30cb606b423f832880b7046456b8ad880b3025c4dd80d500b20fec02f89c280b301644df809713762924063895480b3016c04b89bb00c6016403089af04be2ae410c83ef01861bf405b827b1362186406180971376018c1f782190dfa02dc14080d28187030c4de89c5012e26ec1f7821900c603540698753136213b403089af03a6016412f822912b9035606189bd00ea016c02c8061135e097c52489551572001602a800481a726dc1f78219032a06244e189ab16562a6c2578ac90935030e04b819a80b7025c4dd805b138a0f9451e405b80b6030c4e1405b80b201844d7825f157229244aa8a3700b626dc04b89bb00c608641ee83eb07c626fc4e289bd05022b7a061ca37134e025404b89bb00b22ae45248b0f1372030c4df800d01a62ec2061ca4907522552002c0050ce101860308093812626fa030c06104ee)) (q (ReplayFast.packedGroup 6 0x3742c08593070a10345a78135011103761aa80dc81e307c408640eb86fa0dfc45040b18162027c15540e982c218ba070c493012629ea06ec24f0f3d024e35a8093032a035623d88cc812b281c4fe89fa806f0254084803681a70dfc504403784ca00da027c95f01e1003e007873e806f0bcc551804f05e62a8c01b80d30a160a9421d80d50d95034e0f482e105e600dc069821f01ba038410c89dd038606cc15b8357099609f4075866f04fe0e441db84df0aca0a2a070c2f303d2037450588e481bb1b2429e823a81a70b8406980e101d2071c0d989dd056e0a8c06e88e481d30bcc0708359078e03a2078c41107e60f6c054820281c3034c148820505460b842258285070a277415b88e501c202241c8839881c310444af866707e6100a069c0e1081a0bcc29e80f909ee117a05cc8ab1176195446f40998a1615343dd85008007013454b80030996076a026c5030a0a01f41724037806e0bd4026812d009f0bd42518718809b0bd401b8a0f006e034c08282f5009a0b0c42f8455054a07a4098821f013208ec16c80b9009e0cb204cc85f05ea0a9410f827d08aa06cc0f480d5058607b4026810513ba0ba43378ab10722149404c867d07ca08a2069c2f5058e159c0d580f10366071c22580d281e30bd40788358801f2f54007412d859604b423040d3958a051a04ecbb106e900de04e80d3006e23a2069c2f50cd502761798aa301a60bcc14281c701e20414066814b155e0f1c0d182c30aea1174558818f07120934243809c828f0ae40a3421985ea2f7410c844b01d109362888b5481bb0a44102866f0722100c06e841681730acc2ba80b9169e076a078c2c701e2050211dc21f01d60d5a07cc495075a0e9c4c2403181f212b46088988803f00c400f41d3893a29a201bc0d301c20bd446488bb0e32106c07d842b0c76197401b88ed0af20dfc0e98b7f055a08ea070c2f517ba17fc22480e10426068a069c2f501a600dc22588ed11be232423f8a7b07d22a641268a76849f0c843f9424d880a22aa0e9c4c50881034e06982f50b29034e29e80d2803f230c4708481003d00c616f8031003d034e01b88db05ea2afc15a8aa3020a04c4221835d066610c4126816106ba034c22d8ad1049e1442069c0d3070a22e447388c71152074c50444ad8de60e6c4c244a3825a2f1224ec98b073e29c224ac9890756299a14ec46b05391216237815b116511c6403831f0f110096287807b00ee009412a44078eea0a844c0866e87870c6c40f43b5862e208a16bc865076221b216ac2b505ad0a565f08294835b15e40d641bb88e606ea0b2c02b02c90976038825c81e30b54078438993ba0f0a062c0c514f9022e286808a86f3143c4ba433b8a6e0cea114c229076a0de4231404f8aea2cb402781f117510b461a1834107110ade17c82b705a102fe0dc80be80130bfc0dc8008876706e43e480d501190b461d9802905a105265bb875481d305240748a7e85af0be416b871883470be40e3828509ce068c40642e183e22eda146c58505c1052e14b828c81d3052c074814887eb0084233422184421dac18c878a84430c6c20340bb854a088410f80bb04fa0d5a0bec1a506b1039e15a8aa302fa039c558417d856a2a8c5be830c81bf0f941ab83f50aa9016e02d8252815b0bfc23a810b0372060c06f817c81130224056445f8e5626241d28a6e88bb02c419985aa82d7143c515825304aa1584080816a86c71bf41b14443826204dc1ac443f8562008221cc76d158d016e0b58254801f200402d8111001d105618b884e880f0c843e343f582220d721f4c09f09450f9e2cb855487cb166c2a743e18042118a1efc4e10806132457e43cf834a19ba1e5c1c500090b8623582e0878f0cbc1ac42dd87fe0b720e4c5390a6e19ba066c1c901990a0e17f8282878b0bfc08c428d85fe2f7208ec81d0a5e14c41cc85f50cdd04660e08bcf023a0462145c38506e909fe29785310cdd09de5ff87a284df05bc2b9847504ed035e2bf830101ad046e19a811a82d305a42d8424585160a643374233888a072a0dec153051906be0de81af153a004c0ad831084070b9428440ef81de074e0e983c7078a276a0e9ca650796277a077c9e114ea0f2453340b78afe080c0b6403f86020f7201bc27f066a25fc15a803f03a614ec17a8aa901de24844b98719048a00dc0eb826f0366070c0828099005e08cc1dc80b6858b0a8c1e741df89120b120eac01103bd004e00981d48677004c19d425b8026096a114c0130451035e00980d68407004c10141cd802607320c6c013031902de00980b687bb004c21c41118026044208ec01302390dde009837680b3004c02c43db80262b7a00ec01300390016009800487b3004c51742dd80260b72052c01301490f3e0098b08851b004c14643c3802623421d9c013117d0e8e00987e08733004c30242b780260ada1c9c01309e90ba600982e8857b004c15e438f80261d4a1c4c01316d90a8600982a08363004c0d8437980262d721b3c013166d0d960098b38805f004c01743618a3a08bc1b043638a1e03ca1b0c2c90b5d0d5615a82f903d90d4e17287d4862b147424482d3062a2c542b2819b061623aa05cc575056602e20ddc44903750d3e28789f885932d14164819a86730ec41c0841d015618ec31a86610c8213c45108450807f004c2c3803e866f) (ReplayFast.packedGroup 6 0x18ec318865308021a6a00ec843003a142c42286c7094a019e2b8859d054a0c0406f401d802204b2002c0b700d600140ef8966800b0074002858517a2030c0848c1a803b11ac24480ed00d600140338539050e02bc14680c317f62f44098844506b603c42338463033e0c2c2af866f003a03440ad848304a20932078c005051a04c41ad8489050e1614078855f0ada07b2078c06b000a1224143828d079a0412002c0f1000a112414e40f188d60574078800506b62f440ac88e481e3122400285b505a61594475830b033e11ac2b3842f068203c40b688e4820b268c22281ce816f11ac2448bd1089202da002c005020a05c40c78004820b01ac18a848908d60414169418f97a214a41e5417180d6001418a848908d616cc082c56507c1001600284890d5e2392002c1c517a21224235810502e20012082c199068211ac24482d30aca118c1e881df17a219bc1ed8811032208cc0824171822205c41fe84b9020b04ec0824171891e0fe40b8410d821a0d4a0acc40b0745005625a84a9002a1542087c50f02b611bc2c687411022158414d81590dc607ac16885c9021e15420bec329062505ae10c8254828b09fc40e412380d61fe208fc22b06620c4208ac02d003607d2085c8b7021621bc29e88b4821701ac1da40a788de029a084c1b109120b4c14085b280770f2401d40c58512031430540c78a92257a053c15b04cd023e1c78013044d008e04782c10f4201ac42680230486239204ac6a30ebd023e035884c80470c7c3cd401580d615dc25c8473097e008c14d808f04d60e14235810907fa2a5400a81b506ed008e25c859b0aa9005600a80230d4e1c4436d8721022a03f404a402787e20f3a005c2a505220a8c17f81b902fa065408f8069041a029c013800b07fe06f4063816b0a820b145bd85650d62124a005c2a505460bfc0be811f014e0a5c00581090086063c1c2400b823e0a9415182ff02fa01a40538297032a002c0dc80910b3611cc1ac801106161412005c1b90246042c09a800a821706e40a2810b0211009e0dc80270cee2f941c381350211047e05389f7065e0bfc15282a3037205f401889f7034a0a5c08f81410217042c1c2417d82fa2dec54c417d86ca2f3c11440a7814e05f2063c38b018d093e1b38077018d06f63418bc082fb06e417f83fb02f9047e08f8b31002e06f20cac1b905fe01f41fb817d82fa0b12091c123032908ee1108010845302a4209422185ce0cbc1ac81b900d6265c36481e6839b07343d941e783ce1efa10cc30b02fd082620f848116990816180800e840717bc4ff813b017507fe24b87b683af075c03581f483f72e5c2b5800683f3158418941f185fe1a420f6c765134507a63d3830e83531d941dd40a181422d0201cc0390351079e2198760839b1f4c07e876e80c3132c0ab82e5039a021c03041d9883e2d320e8c89b062e215a0e3c405141102f64568381117900f601e80bd0be5044e19a83510226256c16e85b0838716e41cc4161852e0a0a015c2b5045e2e5c0e88a2b005605820dfc50b17ad02ce18280b2837b0bfc1d941af87fe06ba0b5c5850675027e04f816a836701ac0ec41898af206220a3c147063a0c7c3b441ab870603da029c50d00a601843948077010e06ac1cc81fd0ad60b940ab8b96833715cc0cd41ab845e0cdc18887e307f206f20d1c3070725066e28681be832f1bd45d74195808605ea0c7c4750fdd06360e0847317d9024609a809082ab208c40a837b0f69051e3d583210ef504b63be8321063e1eb2087c08512d9011e0238ba881bb08bc06e8360821b14d4299866e81f3143c20340f58762133a02dc50f01420a3c13c805a816b0a9c0fd406b94260be405a80f505de01aa07ac2f9181e02d617c82b503da02d205cc3850896103405c40f1861a0e4c0f340e98702130206ec563033502d601b80b4811712440aa40478116011c03040b5816a0c6406e40e78a262fca06ec78f06421f2a065c3ef12d102d63b7831b0f9502ce223859480d709b403540b182b611bc21183b908d1027605a897a813315942b183748123010c09d818280d7043c0358595011303ac1c28a6880d7026403582b50aea277416a8b4f06da0dac38c810f06aa00dc09a80890122087c04e81970526039a04ec385005602c431780e90196118c0fc80f8811311242c5406b86aa00dc0358221154600dc06e8403040a07fc2a7850b01cd01ae087838501321c6407889dd05aa00ac0168355056a00dc2ba8089065a01ac084895f082218bc07483ed07e2032c16d4089826a02242588b5512be12ac288832701d102664ee82d5005a1c640878355056a00dc2ba80b3021a163c2bb85650ac6160409a838501ea087c14982a701ce115c23b809907720272086c0b313ba0b5415a8575021a04b408783850e32051c09a810900d602cc08689dd05aa00ac5518355056a03c401b85750eda103c074858b016a0b3c0734147821e0e14225832c825b162c5a7410d9546277416a810f06aa00dc22580dd021a0dac1c8819701ce028420787ce821b100c33e820908721db427340dd8a36149c07340b386aa03c44ee82d5005600b438c810f056a00dc06e810d06de0f441cb8b2b016a028c05980e701d206342cd8326821b10341c28105026a1034084c261150a0e845404105870a022206ec10f0e32277416a82b50aea))) (q (q (ReplayFast.packedGroup 6 0x37623e80dc81fb199406fc41d0a95037620e85a6812f064c21e809680ef08bc286807704ae07dc14c81ef01ba07ec03e80de81bb08bc286807704ae07bc0fb829900f2037203bc077010a021c06f80dd82ae054c08640a7814e037206cc29b0a1e189c1ec40d78afe03262c280228017002c14140c590ea21c443b842100d61bb406280f30a1e1dca062c803018a21cc02e899a818b1dcc43b850f09d621e4401810b0ae204641a783f3063e1e1444a810910ca0e1443682d703fe0df423e8a828027004c06240b18026032204bc0130c19023e245808e8117111c2f7407597be082c03a406380c62fea03ac57f17f6148c1ef40738b3e01c2036c06b107201b44444071982a014a037c34700d62902036c0d700a5017e18b847080a72364469853d111a0c5c035883c807f00fc11e8241126d00fe4968239125d00ae03582fa803f08bc08e401997fe2f2a009c01f0032004c0358692803f0c7c00980190d290076224857680330064045801300320c5c37d4019802600740358019003e0c642ee86aa803f0064356806b063a1aea00cc02b00de01d400c807313ae0974185815302e2007c2718492803f00ac0378075003201cc4eb825d06161abc4f6803f08ea007a01fc01900ea01bc01589ed00e6275c12e830b0d5e00fc00fc4ef003d00fe00c807500de00ac4f6807313ae097418586af13c605c40b980b1012e03f44e9401f82e2007a00ccac102e200ac038806f152a00fc1178a110f9a017c2ac83c100420dc43dc8019139627241cd89ce803305c44e88018807f2b040b8802b01b2054c0a4806d00a6274450880210033006401f406d861201b43d2809c829301bc03982f113a901b62b883bf035207dc2c1857f08a5014e03681f7045e1f8c06c83f900a503f603a806f0b4227bc1f989eb09420d243784097805601bc03a825d00e6275c18589e302a608bc0b8806d0932025c4f6816f09de0a84058817313b2274c1a586ef08fa1bc204bc06f00ea01cc4eb868d093227bc4f685a10eb500660b8817509de00643ad405382a60912015c06d0ae200ac0298097010a021c237815d182e0a54125848f06220d04337409780da021c04280df0ae201c403a807313a22864125897d02f2025a06fcb97045e0afc18883430219025e038807500e6274450c8a17048e28741a686e90dde1bac19c86f680a700ac038807500a6143c0b788950162025c38286e90e0613cc23e86470c9219843458b770cfe1c2436f82bb172d025e038807500de037c39980970215037e03a806f01be1bbc38b838107a618ac3268b77062e1cdc5cc86c281bf01c403a806f09e611f432386490c62198434583d316ee0e04375871d0cfe2e5c15d86e0816301c403a806f0e7a1c4c391809796c2191c3188b9a80a700ac029807100ea1d0c37c875b0e7213cc23e86470c921984345867f0dce0aec5cb814880a700ac3a186f90e161d6c202805306460c9460586e680a711bc2068085010e01c403a8073144e286c5118279052a0fdc0d280a4807f1d6c00c86f9012e0c5c36940198df201c439c86e700321cb2015c177007d0076035802a8027004c00e8047889217ba015c5470d0d0076029801d0eae004c5bb8669016225d438f401d803a1a9401583210d7100ae00e86a5002601bc039819b0a1a1c7c117802b0d6e15d40fc890f0db2057c51680fd122900ae38786a500ea01bc18f86d90056011c26181e30702133a058c01d0d4a004c03880750c920c7c5b086d90e7615d435b404983fa143411781c2803b063c00e801308e6070419983310eb21634287829f0ac205ac1c9808517ee093c2a8401d8116004c579829702a1004e009801d009202c403583350db20c7c4fb86a48163004c00e80490eba1cc400e80130092037c03a80710e7602c438f8b610c8a18fc31c8ab30c9e0e6c0d640df80260074024873b08f61cc2058c013003a012413286d90a8e25f418f86a4809301b4181804907ba17bc22387170e4a1cf40768702809317bc223807100ea012438a80df0e95012603683030bde111c02483dd0c86194403880b10e46065c27c40b1883e17bc22380490c8a18e43ed404980e201d45b08a890e2900760098747003a1cca01fc06b0a8e2b4200ec06d007e1d2439385ef00e201d422c86450c72111c37f810a8027004c024857100d602c400e8547182e05f2058c06b0ae202c40298ad1182e0644354869701da1a720c8c46f08da1a62058c5470dae0c7c05840df86f61c02058c6dd0d7e1af407686c080a701ac2a34049809201ac06f86a508de004c03880750022056c08f82690eb216341fa8561124a06841fb80a4809301ac36c80df0d4a01b4058815b063a1ae41178053172e036402482bc831f01ac36c8151863a1ae206fc31f011701ac36c401381ae01ac19a8151031e1a940ad852b10222dc404583110b62004c06f84fd0551063e18f86d882fb0c7c34f41718ae201ac2a38c1682db01ac40240f1862e03c20acc02f057a1f5a0aac38d033a2332096c2110aa50466287869a821313bc010846f142104160ad817c81e301ac412401589660052076c37b038d037e0e081ae81870c0c2248118816f0c0c5e040af908a00760578843040a0072057c843003a20fc02e884510120f0c00e850f112a02bc4be810a815f03dc40a8835003a143c213837b02aa) (ReplayFast.packedGroup 6 0x24c17b81550b4d013e26288ad017a03d200ac29b001e01ac4b38055002601ac185801508de013c0bf4055845e01ac013800f00e60c2c226823f12ce09bc075838500b60154011820105da09e403d805f029e087202ac015045e009c007805500d61134191822300e6259c137805b070a03ac11f830b046a0bb45328a6700be29545188a1f076211e40c2870d016203fa02dc00f004e01542cf8279068a1db4287855480ab01ac02a830b002a003c02d8967009f08bc183822d061609e403d8027001e1214087846f02ca0214043826f07ea05640278385034a02941fb83fb0131016e0078be312cd0156035800f12ce004c1178073098a09e41118027002a143c02d834302de015407580a3010a03e403281e301f62dfc32c865f0c9a18f45e5842d1141016e137876680ab0d0c05340278536009c287803f00b61e740d18554804f0a6c287805500260de401d800f06860cf404f8223045e01cc2aa840101d60f9428981210cd2198431986890ca621ac42e896f1159005614d802705da003c0138097002a06640db80a7068a02741408279125219d40964027804e025e035800f12cd022618b889c804f0054013808904de03ac1c28a67075a2612044c015027609bc0444027802a066400780db039627d405380970276028401383db0c12038204bc09704fa087a04bc199002a036c00781cb014e27d408880270cde0d141eb82cd04de036c57380eb070a29545318a6d14d6074c4c28263024e04c40608a0d13e2038c04b40a793ea143c1a080d707b1005628780150075003e17f800e812313141118bca811f09bc1a38966810723143d188a681031e4440d407380d603dc4b0806b01ee0c7418b87f102c22262038c31d0fe501be32b801280db078411d406785fa004a032c7a904a9001e030800680bf29ac532844f143d015e002848d011d01460b6805f10fe220c44080570a1e219c18f878700a200fc0b7801310fa03141d8838106721e34442405f9102015c287886700d6201418f878700a200fc053816f002621f44428a050189015e3e0831d02d9000600084a680ab000435b405380021d92028c001182d013e000825a8083000422b403f8002176201dc0010b1900de000859c805714742d7401d800201440d940098002090c17f83c515ca2dec23980cd0016024413986cf031a00241858107020617640278510802700ac01b803b0026007420081bb110e1014434401d805601cc029803700760074059888710f6034c0624037808200fc0158013006e022c05b810b115e0c8c202818900e100de01b80130372015441681f10869015600981b9008200fc015805501da27fc4674055805627fc03640418056030c009403f80560c0c5ef88a4807701ac18b803b0ff60bbc015403b862e00ec0358838807700ac009806f09de143c4be807300a60c5c0358119069e0a6c41088130802144c1c0896f0d0a186c33183d500fe2f4c0fb81aa806b0004080402b91aa00ac121801380d6004c18f883900260c7c41d8147063e1b1418d88070a1e019a009c77b00be1e5c29e8794800300d4009803b0b2e019400082ff041e094c11a8133025204fc02085710aea24ac49d891f126a04bc4a1830b1212259a01dc215002500060098043002600d4099813f008216640c18055007e00044988013006a04cc0208599030604fc02a85710aea079417f8781101e059c185803a8003019448989170482000202ac5710ae615d40e6891a808300d409c8012807701944a1893b069624aa01ac5710ae60e140a440138026020401d8035161e252a01ac013006a01940a184ab07cd00ee2b9857101d5004e2b980cb002600ec00980cb02ba2d1c02b40138ae60e1402b80c70082032c01a83ab0ae215cc225815f00260fac1f1894f128e0f4428d8998802704f4493815f0812102c032893900aa020c4a786fd00262504140866f033e248c52e8947089e039409b8918810701942cb87f68083032c2b983ab008102062b983850101015e01a806507cd00d602b80350ae605441d6810c80af00d42b98151131d00d601a806504361f7c040857111ca136c1f780650aba165c20880d11542096428081dd0fe600fe032803f1222243411b890e80830e144a6403b92a60e7c1c2894a806b1f7c0408035018e01941d58057040e241447b812b11e61ef409e88f111ea038c0c3840d008215d424f87c515420d7c08a8901010600ec47c824911dd00d606388fd00ae0bfc01a40578aba156c2b888e5040e138201ac94b040e04ac48e8065127224cc12f894b00aa030417687bd027a0da448c8927128200d42e485bf129a2a8402b8946818f26541d588fa80cb260c032817104ea04741fe8ae1021223f40a880c70ccd04260b8811d07fa04242a487ea8213085c49f8171023a085c1fe8ae1021104760b581710aba156c2b884e511ca152408e81710ae223942a480650742055c481417182e215c401141718aba156c0b584e0819715c42b980ca82d701942b88573041a032e1c280eb11f901962b9838502d601940b880cb075a05444a441718ae215d414d82a50ee105ae2b9838502bf0194040415d8756252a040c15d010223fa0aec39d074a23f20abc217127d05461d583a712050526075893c823b15cc4a883a7128904361c2894882130e9c49e404583e6011200cc01913e5)) (q (ReplayFast.packedGroup 6 0x32004c3a507422622000c00103cd001e014802d099a0022000c001063a001a004c02f0462013428383f904e10006000801d000b0004036800900021f9400284050fa1001600087d1000200143fa8019002a1f4c3f2847d06f6280a00cc0010022016402087f2802b00040088013044202b2009c0010039001e03588570002090c00e4005800200140384001800200543a08061029a161c15d8021067e001c262806b0032004c3c140158002005419a806b0032001418b889a802b000408d8007000201ac00c8015003e018418785670b61007e00f80c90b6d007e23c84c5062e216c4358051055e0ec42be81d8802b001c262806b0032144c00a801f00c1005600380150a2608ac4bf84eb000201ac00c830f0ace16cc02a802300b2018c01b81c9049606dc5e44023898a007e18b885b011e21aa00ac007098a0004035801906220c340a680610ace16cc009c5b108f2144c04b4007800201dc0394001800200d4035807e80030004039800700b2018403d801f001e00541888c0b061e088c2b685670ad6019400983af133211e45b280990046198442d84df0d1215ec5d3401f800201cc262800700b2018403d802512ca0e3400f8323004e01d403284790f8610642b6805f00b6169c0ac804500320abc4304027803e001c0308059004a09a403e839907ee019c05c401f804a001c030897f061e15b400f8022804b001c02c8061006e0094188830f049615b40bf806500260fdc58c40258002001c02c8061004a08b4125830702fe06040f48199005601d4032849b00be016c013402b8046162402982b1077a01bc013c10703b5009602c8061062615b42b3856b0576019400989990126172413e84e90045000600380590001001e0038025045e07ec5cb831100fa15ac15a801500920742012c00700f601cc012800f002a14ec00c816f012214ec00c83110446302c262809916ca216c07e80c4804b01cc003807b11be22ac1d8802510c20aec189822316ca19a43248084804b22ac1d884c50056155c1568be9061e1924191868b0ebd001e01288df004a01ec003806b0032009c03984c500e62184157802b91560ec402b88c8804f01ac00c800700f611f40a9814d0a1a08bc01383370fc60ebc28984f30c920c5c34585a30af6008c42d85b9009d009e012806b03a201e40158048800f01ac01380070c8e198402e802503a101763838221010d001e013814d00f201ec2798089075e001c0394027915600960a6807b001e0094435802710ba0c5c1718018804f0c9427c88a2804b003c00a807b004a009c03984c50112191432386611796088c5c1830d003205bc15d89e901be216a013c05d0045009603d809b00e6009c18b80248137005426280890c8e198418b8bcb142a0062044c3b109e61cd4462407b804622b4476801500ba01cc262809b011200645c18223179601ec13b88cc8113003c044409b91da018404d401f80b2047c134801f00ca004c4cc896307ee2644514409b801e005444e80998a760c5c00c4097822e1e42049c3130622069438d409187621e42047c43700a101d6030805900e900260a58008810f0244039407f90ae01fc0e8407180d601c442b408591be2a244644083860202ea040c06b082901fe0b0831f0f3d01ee4ac80d511c5004e232801280eb119c009406588d2004a031c491002501860ad801280bf108c009405b884a004a02cc46f0025015e2bc8208807f0bfc01f4055800a05a2027c9e5028900fe29e8202805701e403040218f26044a00cc857004a003c4b3800f101e001442c850f002a00fc057808f10520084195801300320c44186814d057618dc3ff4019802a00841958013000a003c407850f007e023c41480af00e6131442c822300321ffc2bd832501ba16a415686b280330054010832b00260014007880f0a1e00fc0478829015e01cc26288591816053400c881a80430054287803f00e613140028859075e10fc010837306d611e4112830f1816008c2b387ff09be15ec07340258db608bc42b800f002a259c19b87e306220fe46008153054200940428bc6804f00545c240259402016200ec06b0ee100360358966800b001460a8022800b2b2419a8523001a0014287854e800b0034002806b037e0752006c06317f60094006848f06ed0036012806306ee2fec013850b1422143c2cd8ac9004a0d9423c8585000a01ac1fd88c1054a01d4009807301020df41d8802b0852003420288b110661f6400e81e5148d00ae05787e501060794175402781e600962918005013602a4207854d16860014564806b0a1e0cd40ea4005824a01ac002881b004a0c743e84025824a01ac007803512cd0016012802701ae0494002801300e613141d8872f005616bc23c84510c8a191c31686390c6219845e580eb07a62dfc011823d06c602ac3e9402b824a00aa013c125004e00ae2918022804f049403589750a1e1dc45b581250191009628e850b000a035c01582c9016a015a00ac015004e01ac007826f12cd005600a850f134a01ac00a800f009e0d0c1a080d712ce009406c404f802a013c2638022809f008c007806b12ce0054027815b020a180c1898999034a0aec0d3404f801e01ac0f180730026013c0a689e901021074074404f802a0c4c0098073098a009c0f180150646143c15682bb0536095403f804f0026) (q (ReplayFast.packedGroup 4 0xc6408c87ae8017002400c8012800f001c00580190101002e00c800700150026004801a803b007400d401381e2004a00fc37f0025000660e80008007000c4c9401d8892000200dc5950001005e001888e802b000c028401380060312008c0031015003e0018892801b000c3e3400b8006225a004c4470001001e60780008007000418080070042000c3cc831f0039001e00a8000800706e4121801f081a007c000835d0006084c009853d052e163c0048563002e001c33d800c800f00c40eb8aa117621424008400386ba0a5c000835906ba09cc12185ef0016010c09a8b59030605ec29e859b00b201e46078069061602fc00880070005002e000800b0486007c206853d06ba003c0b18013068e0e1401883d101de008c00d89db146229ac01989c680370ea400d4023931a25dc4b8827b12ae062c01e401b931229e40118a34802f000400b8359020e05043648a7e801f0004067808d0096006c29e801f081a003a011c18b00710076011801d000100562f782a5002a04ec1ae4023800201ac29e884a804314f4000401f808e000200ec2ef007d00665ef8000802b000417780010a7a020a006c98700120032009c08b0001003e1ca8030801b0eb45374005860a0006035800d000a003c0004005801a01ac42b831f063a00143cf400d8026) (ReplayFast.packedGroup 2 0xa00040018019001e01ac18b884a8007002c00c8007003a002400180150022005c00f8a0908020c7408c800c802301ac008400380160064003801d00d60dfc18b80af0026048c192809500060c6c01d80590ef1004e0358a090802))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18258 : (runProg 6 (evenMask 217) (s18258,get4 s18258 0) p18258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h50 h52 h64 h76 h84 h93 h100 h102 h107 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u52 (R u50 (R u36 Z2669 36) 50) 52)
  have u56 := (R u52 (R u50 (R u36 Z2678 36) 50) 52)
  have u60 := (R u52 (R u50 (R u36 Z2680 36) 50) 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18258 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5341 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),Z7153,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2030,Z3505⟩,⟨⟨Z269,(R (R Z5622 u56 56) u107 107),Z269,Z269⟩,⟨(R u71 Z1175 71),(R Z7799 u44 44),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2413,Z3875⟩,⟨⟨(R Z462 u12 12),Z6006,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u84 Z1438 84),(R Z2766 u125 125),(R (R Z4519 u102 102) u107 107)⟩,⟨⟨(R Z703 u94 94),Z6831,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u50 Z1729 50),(R u121 Z3046 121),(R Z4950 u60 60)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5374,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z7355 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u121 Z2115 121),Z3647⟩,⟨⟨(R u71 Z321 71),(R (R Z5715 u60 60) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1224,Z2463,(R Z4102 u51 51)⟩,⟨⟨(R u76 Z573 76),Z6234,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u62 (R u30 Z1520 30) 62),Z2855,(R Z4584 u60 60)⟩,⟨⟨(R u71 Z746 71),Z6868,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u52 (R u36 Z1824 36) 52),Z3231,Z5193⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z7543,Z1088,Z1088⟩,(R Z2212 u44 44),Z3733⟩,⟨⟨(R u7 Z340 7),(R (R Z5794 u60 60) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1288,(R Z2506 u128 128),(R Z4279 u107 107)⟩,⟨⟨(R u76 Z593 76),Z6570,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u93 Z1594 93),Z2875,(R Z4655 u51 51)⟩,⟨⟨Z800,(R Z6897 u44 44),Z800,Z800⟩,(R Z1922 u102 102),Z3352,(R Z5238 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5506 u56 56) u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z7738 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2339,Z3801⟩,⟨⟨Z387,(R Z5851 u56 56),Z387,Z387⟩,Z1421,(R Z2661 u116 116),Z4331⟩,⟨⟨Z647,Z6740,Z647,Z647⟩,(R u1 Z1672 1),(R u121 Z2953 121),Z4922⟩,⟨⟨(R u65 Z856 65),(R Z6996 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1990 7),Z3425,(R Z5293 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5345,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z999 84),(R Z7163 u44 44),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2064,Z3521⟩,⟨⟨Z294,(R Z5629 u56 56),Z294,Z294⟩,(R (R Z1207 u20 20) u56 56),Z2430,Z3884⟩,⟨⟨(R u76 Z478 76),Z6038,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u93 Z1485 93),(R Z2771 u125 125),(R Z4539 u102 102)⟩,⟨⟨(R u7 Z713 7),(R Z6843 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1761 u100 100) u102 102) u114 114),(R u121 Z3059 121),Z4983⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5380 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u29 29),Z7404,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3670⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5744 u51 51) u56 56) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1228,Z2484,Z4119⟩,⟨⟨(R u76 Z580 76),Z6322,(R u76 Z580 76),(R u76 Z580 76)⟩,(R Z1577 u29 29),Z2859,(R (R Z4602 u51 51) u107 107)⟩,⟨⟨(R Z779 u12 12),Z6885,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u36 Z1831 36),(R (R Z3235 u61 61) u64 64),(R Z5199 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5408 u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z7590 u28 28),Z1108,Z1108⟩,(R u76 Z2287 76),Z3739⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5814 u56 56) u60 60) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1339 u94 94),(R u121 Z2547 121),(R Z4294 u51 51)⟩,⟨⟨(R u76 Z597 76),Z6610,(R u76 Z597 76),(R u76 Z597 76)⟩,(R u30 Z1609 30),Z2914,Z4671⟩,⟨⟨Z804,Z6924,Z804,Z804⟩,Z1931,Z3373,Z5243⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5600 u102 102),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u7 Z1146 7),(R (R Z7744 u28 28) u44 44),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2346 u125 125),Z3808⟩,⟨⟨(R u65 Z415 65),(R (R Z5869 u56 56) u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u76 Z1426 76),Z2665,(R Z4427 u102 102)⟩,⟨⟨Z663,Z6745,Z663,Z663⟩,(R u65 Z1695 65),(R u121 Z2961 121),Z4929⟩,⟨⟨(R u84 Z892 84),Z7019,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u7 Z1996 7),Z3443,(R Z5303 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5351,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1007 84),Z7273,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R Z2079 u100 100) u102 102),Z3550⟩,⟨⟨(R u7 Z305 7),(R Z5636 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1213 84),Z2443,(R Z3955 u51 51)⟩,⟨⟨Z483,Z6058,Z483,Z483⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z2821 u102 102) u114 114),(R (R Z4548 u60 60) u102 102)⟩,⟨⟨(R u7 Z722 7),Z6856,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1803,(R Z3120 u128 128),(R (R Z5010 u60 60) u102 102)⟩⟩,⟨⟨⟨Z35,(R Z5386 u107 107),Z35,Z35⟩,⟨(R u93 Z1067 93),(R Z7445 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2177,Z3675⟩,⟨⟨(R u71 Z330 71),(R (R Z5759 u60 60) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1250 57),Z2491,(R Z4235 u51 51)⟩,⟨⟨(R u76 Z585 76),(R Z6386 u44 44),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u93 Z1581 93),Z2864,(R (R Z4615 u60 60) u107 107)⟩,⟨⟨Z788,Z6889,Z788,Z788⟩,Z1879,(R (R Z3259 u125 125) u128 128),Z5204⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5412 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),(R Z7645 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2316 u46 46) u61 61),Z3759⟩,⟨⟨(R u71 Z364 71),(R Z5821 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1372,Z2651,Z4300⟩,⟨⟨(R Z625 u29 29),Z6634,(R Z625 u29 29),(R Z625 u29 29)⟩,Z1638,(R Z2928 u128 128),(R Z4706 u51 51)⟩,⟨⟨(R u1 Z817 1),Z6939,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1948 u46 46) u54 54),Z3385,(R (R Z5266 u60 60) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5612 u51 51),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z7750 u28 28) u44 44),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u126 Z2386 126),Z3825⟩,⟨⟨(R u65 Z427 65),Z5958,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u76 Z1430 76),(R (R Z2741 u54 54) u61 61),Z4443⟩,⟨⟨Z679,(R Z6783 u28 28),Z679,Z679⟩,(R u65 Z1703 65),(R u126 (R u121 Z2992 121) 126),Z4936⟩,⟨⟨(R u84 Z904 84),(R Z7129 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u71 Z2012 71),Z3469,(R Z5308 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5369 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z7337,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2083,Z3613⟩,⟨⟨(R u7 Z317 7),(R Z5648 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u84 Z1220 84),Z2451,Z4083⟩,⟨⟨(R Z514 u12 12),Z6138,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u62 (R u30 Z1515 30) 62),(R (R Z2850 u51 51) u56 56),(R Z4570 u51 51)⟩,⟨⟨(R u71 Z739 71),Z6863,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1817 u107 107),(R u126 Z3205 126),(R (R Z5048 u51 51) u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5394 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1079,Z7461,Z1079,Z1079⟩,Z2187,Z3710⟩,⟨⟨Z334,(R (R Z5780 u51 51) u56 56),Z334,Z334⟩,(R u121 Z1271 121),(R Z2501 u128 128),(R Z4247 u60 60)⟩,⟨⟨(R u76 Z589 76),Z6502,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1588,Z2869,(R Z4639 u56 56)⟩,⟨⟨(R u76 Z796 76),Z6893,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1914,Z3319,(R Z5217 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5417 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z7698,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2321 u61 61),Z3775⟩,⟨⟨(R u71 Z368 71),(R Z5837 u60 60),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1385,Z2657,(R Z4307 u60 60)⟩,⟨⟨Z632,Z6723,Z632,Z632⟩,(R (R Z1655 u94 94) u128 128),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4723 u56 56) u60 60)⟩,⟨⟨(R u65 Z845 65),Z6986,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1981 7),Z3413,(R (R Z5283 u60 60) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5616,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7760 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2401,Z3854⟩,⟨⟨Z436,Z5982,Z436,Z436⟩,(R u84 (R u76 Z1434 76) 84),Z2749,(R Z4459 u56 56)⟩,⟨⟨Z693,Z6798,Z693,Z693⟩,(R u50 Z1720 50),(R u57 Z3030 57),(R Z4943 u107 107)⟩,⟨⟨(R (R Z940 u20 20) u51 51),Z7145,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,(R u71 Z2019 71),Z3498,(R Z5318 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5342,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z7154 u44 44),Z969,Z969⟩,(R u36 Z2035 36),Z3506⟩,⟨⟨Z270,(R (R Z5623 u60 60) u107 107),Z270,Z270⟩,⟨Z1182,Z7805,Z1182,Z1182⟩,Z2423,Z3881⟩,⟨⟨(R u76 Z467 76),Z6010,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u76 Z1439 76),(R Z2767 u125 125),(R Z4523 u102 102)⟩,⟨⟨(R Z704 u94 94),Z6832,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u50 Z1732 50),(R u121 Z3048 121),(R Z4980 u102 102)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z7365,Z1023,Z1023⟩,(R u121 Z2126 121),Z3649⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5723 u60 60) u102 102) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1225 84),(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4103 u51 51)⟩,⟨⟨(R u76 Z574 76),Z6262,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1553,Z2856,Z4587⟩,⟨⟨(R u71 Z748 71),(R Z6874 u44 44),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u36 Z1825 36),(R (R Z3232 u61 61) u64 64),Z5195⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5400 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1093 30),Z7547,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2280,Z3735⟩,⟨⟨(R u7 Z341 7),(R (R Z5799 u56 56) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1322,Z2507,Z4283⟩,⟨⟨(R u76 Z594 76),(R Z6586 u44 44),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u93 Z1595 93),Z2876,(R Z4663 u56 56)⟩,⟨⟨(R u76 Z801 76),Z6898,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1923,Z3353,Z5239⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5508 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z7741 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2342 u125 125),Z3803⟩,⟨⟨(R u1 Z389 1),(R Z5852 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u76 Z1423 76),(R Z2662 u116 116),(R Z4350 u51 51)⟩,⟨⟨Z652,Z6741,Z652,Z652⟩,(R u65 Z1689 65),(R u121 Z2955 121),Z4924⟩,⟨⟨Z864,Z7003,Z864,Z864⟩,(R u7 Z1992 7),Z3427,Z5294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5347 u51 51),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1001 84),Z7195,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2076,Z3545⟩,⟨⟨(R Z295 u102 102),(R Z5630 u60 60),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u84 Z1209 84),Z2435,Z3885⟩,⟨⟨(R u76 Z479 76),Z6042,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u93 Z1487 93),(R u126 Z2800 126),(R (R Z4543 u56 56) u102 102)⟩,⟨⟨(R u7 Z714 7),(R (R Z6844 u28 28) u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1762 u100 100) u114 114),(R Z3069 u107 107),(R Z4986 u51 51)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5381,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1051 93),Z7416,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3671⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5750 u56 56) u60 60) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1232,Z2485,Z4191⟩,⟨⟨(R u76 Z582 76),(R Z6334 u44 44),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1578,Z2860,(R (R Z4603 u51 51) u107 107)⟩,⟨⟨(R Z780 u12 12),Z6886,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u52 (R u36 Z1834 36) 52),Z3256,Z5200⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5409 u51 51) u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,Z7613,Z1112,Z1112⟩,(R (R Z2289 u100 100) u107 107),Z3756⟩,⟨⟨(R u71 Z361 71),(R (R Z5815 u56 56) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1340 u94 94),(R u121 Z2550 121),(R Z4295 u51 51)⟩,⟨⟨(R u76 Z598 76),(R Z6614 u44 44),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1614,Z2920,(R Z4695 u51 51)⟩,⟨⟨Z808,Z6925,Z808,Z808⟩,Z1937,Z3375,(R Z5245 u60 60)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5606 u60 60) u102 102),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1148 7),(R Z7745 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2377 126),Z3809⟩,⟨⟨(R u65 Z418 65),(R Z5871 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1427,Z2719,Z4431⟩,⟨⟨(R u30 Z664 30),Z6756,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u65 Z1698 65),(R u121 Z2962 121),(R Z4932 u51 51)⟩,⟨⟨Z895,Z7022,Z895,Z895⟩,(R u7 Z1997 7),Z3445,(R (R Z5304 u51 51) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5365 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),Z7275,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2080 u102 102),Z3606⟩,⟨⟨(R u7 Z306 7),(R (R Z5644 u51 51) u56 56),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1215 84),(R Z2448 u107 107),Z4059⟩,⟨⟨Z485,Z6114,Z485,Z485⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2825,(R Z4551 u102 102)⟩,⟨⟨(R u7 Z723 7),Z6858,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1813 u100 100) u107 107),(R Z3121 u116 116),(R Z5019 u60 60)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5388 u60 60) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1072,(R Z7446 u28 28),Z1072,Z1072⟩,Z2180,Z3677⟩,⟨⟨(R u71 Z331 71),(R Z5766 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1265 121),Z2493,Z4239⟩,⟨⟨(R u76 Z586 76),Z6418,(R u76 Z586 76),(R u76 Z586 76)⟩,(R u93 Z1582 93),Z2865,Z4623⟩,⟨⟨(R u76 Z790 76),Z6890,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1897,(R (R Z3260 u125 125) u128 128),(R Z5206 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z5413 u60 60),Z88,Z88⟩,⟨(R Z1124 u94 94),Z7668,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2318 u46 46) u61 61),Z3761⟩,⟨⟨(R u71 Z365 71),(R Z5831 u51 51),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1373,Z2652,(R Z4303 u56 56)⟩,⟨⟨(R u93 Z628 93),(R Z6638 u44 44),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1640,(R (R Z2929 u116 116) u128 128),(R Z4707 u51 51)⟩,⟨⟨(R u1 Z823 1),Z6940,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1949 u46 46) u54 54),Z3386,(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5613,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z7751 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z2390 126),Z3830⟩,⟨⟨(R u65 Z428 65),Z5962,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1431 84),(R (R Z2743 u54 54) u61 61),(R Z4450 u51 51)⟩,⟨⟨Z682,Z6785,Z682,Z682⟩,(R u65 Z1704 65),(R u126 (R u121 Z2997 121) 126),Z4939⟩,⟨⟨Z907,(R Z7130 u28 28),Z907,Z907⟩,(R u71 Z2013 71),Z3470,(R (R Z5310 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5371 u60 60) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z7338,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u57 Z2086 57),Z3620⟩,⟨⟨(R u71 Z318 71),(R (R Z5650 u56 56) u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u84 Z1221 84),(R Z2452 u107 107),(R Z4086 u107 107)⟩,⟨⟨(R Z515 u12 12),(R Z6154 u44 44),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u62 (R u30 Z1516 30) 62),Z2852,(R Z4571 u51 51)⟩,⟨⟨(R u71 Z740 71),Z6864,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u36 Z1819 36),(R u126 Z3207 126),(R (R Z5049 u51 51) u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5395 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1081 30),Z7469,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2188,Z3712⟩,⟨⟨(R u7 Z335 7),(R (R Z5786 u56 56) u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2503 u128 128),Z4263⟩,⟨⟨(R u76 Z590 76),(R Z6518 u44 44),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1589,Z2872,(R Z4643 u60 60)⟩,⟨⟨(R u76 Z797 76),Z6894,(R u76 Z797 76),(R u76 Z797 76)⟩,(R Z1919 u102 102),Z3323,(R Z5220 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5441 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z7713,Z1129,Z1129⟩,Z2330,Z3778⟩,⟨⟨(R u71 Z369 71),(R (R Z5844 u51 51) u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1387,Z2658,(R Z4308 u60 60)⟩,⟨⟨(R u93 Z635 93),(R Z6727 u44 44),(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R Z1656 u94 94) u128 128),(R u121 Z2949 121),(R Z4727 u56 56)⟩,⟨⟨(R u65 Z847 65),(R Z6993 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1984 7),Z3415,Z5285⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5617 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z7763 u28 28) u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2402,Z3861⟩,⟨⟨Z440,(R Z5990 u28 28),Z440,Z440⟩,(R u84 Z1435 84),Z2757,(R Z4463 u60 60)⟩,⟨⟨(R Z699 u94 94),Z6810,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u36 Z1723 36),(R u57 Z3031 57),Z4944⟩,⟨⟨(R (R Z942 u20 20) u51 51),Z7146,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,(R u71 Z2021 71),Z3500,Z5319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5343 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z997 84),Z7155,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u36 Z2041 36),Z3517⟩,⟨⟨Z287,(R Z5624 u107 107),Z287,Z287⟩,⟨(R Z1203 u20 20),(R Z7808 u44 44),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2427,Z3882⟩,⟨⟨(R u76 Z469 76),(R Z6014 u44 44),(R u76 Z469 76),(R u76 Z469 76)⟩,(R u84 (R u76 Z1440 76) 84),(R Z2769 u125 125),(R Z4527 u102 102)⟩,⟨⟨(R u7 Z707 7),(R Z6840 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1759 u100 100) u102 102) u114 114),(R u121 Z3055 121),Z4981⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5377 u51 51),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1044 u29 29),Z7378,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u121 Z2128 121),Z3651⟩,⟨⟨(R u71 Z324 71),(R (R Z5727 u51 51) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u84 Z1226 84),(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4115 u60 60)⟩,⟨⟨(R u76 Z578 76),Z6270,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1560,Z2857,(R Z4591 u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z6878 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u52 (R u36 Z1828 36) 52),(R (R Z3233 u61 61) u64 64),(R Z5197 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5401 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z7549,Z1103,Z1103⟩,(R u76 Z2281 76),Z3737⟩,⟨⟨(R u7 Z342 7),(R (R Z5800 u60 60) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1336 u94 94),(R u57 (R u50 Z2512 50) 57),Z4284⟩,⟨⟨(R u76 Z595 76),Z6602,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1604,Z2877,(R Z4666 u60 60)⟩,⟨⟨(R u76 Z802 76),Z6900,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1925,Z3355,Z5240⟩⟩,⟨⟨⟨Z141,(R Z5598 u102 102),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z7742 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2344 u125 125),Z3805⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5866 u51 51) u56 56) u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1424,(R Z2663 u116 116),(R Z4351 u51 51)⟩,⟨⟨Z653,Z6743,Z653,Z653⟩,(R u65 Z1692 65),(R u121 Z2956 121),(R Z4926 u102 102)⟩,⟨⟨(R u50 Z882 50),Z7009,(R u50 Z882 50),(R u50 Z882 50)⟩,(R u7 Z1993 7),Z3428,(R Z5296 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5348,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),(R Z7249 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2077 u100 100) u102 102),Z3546⟩,⟨⟨(R Z296 u102 102),Z5631,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1210,Z2437,(R Z3931 u102 102)⟩,⟨⟨(R u76 Z480 76),Z6046,(R u76 Z480 76),(R u76 Z480 76)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u126 Z2807 126),(R (R Z4545 u60 60) u102 102)⟩,⟨⟨(R u7 Z716 7),(R Z6845 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z3118 u116 116) u128 128),Z4987⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5382 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1054 93),Z7427,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R Z2161 u46 46) u58 58),Z3672⟩,⟨⟨(R u71 Z328 71),(R (R Z5752 u60 60) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1235,Z2487,Z4203⟩,⟨⟨(R u76 Z583 76),Z6354,(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1579 u29 29),Z2862,(R (R Z4611 u56 56) u107 107)⟩,⟨⟨(R Z783 u12 12),Z6887,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u52 (R u36 Z1837 36) 52),Z3257,Z5201⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5410 u51 51) u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z7615,Z1114,Z1114⟩,Z2295,Z3757⟩,⟨⟨(R u71 Z362 71),(R (R Z5816 u60 60) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1341,(R u121 Z2551 121),Z4298⟩,⟨⟨Z599,Z6618,Z599,Z599⟩,(R u30 Z1620 30),(R (R Z2925 u116 116) u128 128),(R (R Z4699 u51 51) u56 56)⟩,⟨⟨Z811,Z6926,Z811,Z811⟩,(R (R Z1945 u46 46) u54 54),Z3382,Z5246⟩⟩,⟨⟨⟨Z194,Z5609,Z194,Z194⟩,⟨(R u7 Z1149 7),(R Z7747 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2380 126),Z3823⟩,⟨⟨(R u65 Z422 65),(R (R Z5872 u56 56) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 (R u76 Z1428 76) 84),Z2735,Z4432⟩,⟨⟨(R u30 Z669 30),Z6757,(R u30 Z669 30),(R u30 Z669 30)⟩,(R u65 Z1700 65),(R u121 Z2963 121),Z4933⟩,⟨⟨(R u84 Z901 84),Z7024,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2007 71),Z3449,(R (R Z5305 u51 51) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5366 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),Z7300,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2081 u100 100),Z3609⟩,⟨⟨(R u7 Z315 7),(R (R Z5645 u51 51) u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1217,(R Z2449 u107 107),Z4071⟩,⟨⟨Z491,Z6122,Z491,Z491⟩,(R (R u93 Z1499 93) u125 125),(R (R Z2847 u51 51) u56 56),(R Z4555 u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z6859 u44 44),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1815 u100 100) u107 107),(R (R Z3123 u116 116) u128 128),(R Z5031 u51 51)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5390,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z7448 u28 28),Z1076,Z1076⟩,Z2183,Z3707⟩,⟨⟨(R u71 Z332 71),(R Z5769 u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 (R u93 Z1268 93) 121),Z2495,(R Z4243 u56 56)⟩,⟨⟨(R u76 Z587 76),(R Z6434 u44 44),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u93 Z1583 93),Z2866,(R Z4631 u51 51)⟩,⟨⟨(R u76 Z791 76),(R Z6891 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1908,(R (R Z3261 u125 125) u128 128),Z5207⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5414,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R Z7689 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2319 u46 46) u61 61),Z3762⟩,⟨⟨(R u71 Z366 71),(R (R Z5835 u56 56) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1379,Z2655,(R Z4305 u60 60)⟩,⟨⟨Z629,Z6713,Z629,Z629⟩,(R Z1653 u94 94),(R (R Z2930 u116 116) u128 128),(R Z4711 u56 56)⟩,⟨⟨(R u65 Z840 65),(R Z6972 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1950 u46 46) u54 54),Z3388,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5614 u56 56),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z7754 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u126 Z2393 126),Z3837⟩,⟨⟨(R u65 Z430 65),Z5970,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u76 Z1432 76),(R (R Z2744 u54 54) u61 61),(R Z4451 u51 51)⟩,⟨⟨Z685,Z6786,Z685,Z685⟩,Z1706,(R u126 (R u121 Z2998 121) 126),(R Z4941 u102 102)⟩,⟨⟨(R Z915 u114 114),(R Z7132 u28 28),(R Z915 u114 114),(R Z915 u114 114)⟩,(R u71 Z2016 71),Z3471,(R Z5312 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5372 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z7347,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u57 Z2089 57),Z3644⟩,⟨⟨(R u71 Z319 71),(R Z5652 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1222,(R Z2453 u107 107),(R Z4087 u107 107)⟩,⟨⟨Z519,Z6202,Z519,Z519⟩,(R u62 (R u30 Z1518 30) 62),Z2853,Z4575⟩,⟨⟨(R u71 Z742 71),(R Z6865 u44 44),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u52 (R u36 Z1821 36) 52),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5052 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5396,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z7470 u44 44),Z1082,Z1082⟩,Z2207,Z3713⟩,⟨⟨(R u7 Z336 7),(R Z5788 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 (R u93 Z1279 93) 121),(R Z2504 u128 128),(R Z4271 u102 102)⟩,⟨⟨(R u76 Z591 76),(R Z6538 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u93 Z1591 93),Z2873,Z4647⟩,⟨⟨Z798,Z6895,Z798,Z798⟩,(R Z1920 u102 102),Z3326,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5462 u60 60) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z7715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2334,Z3780⟩,⟨⟨(R u71 Z370 71),(R Z5848 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1389,Z2659,Z4311⟩,⟨⟨(R u93 Z641 93),Z6733,(R u93 Z641 93),(R u93 Z641 93)⟩,(R (R Z1658 u94 94) u128 128),(R u121 Z2951 121),(R Z4731 u60 60)⟩,⟨⟨(R u65 Z849 65),(R Z6994 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1986 7),Z3417,(R Z5287 u51 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5618 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z7777,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2404,Z3866⟩,⟨⟨Z459,Z5998,Z459,Z459⟩,(R u76 Z1436 76),Z2761,(R Z4464 u60 60)⟩,⟨⟨(R Z701 u94 94),Z6811,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u50 (R u36 Z1724 36) 50),(R u57 Z3034 57),Z4945⟩,⟨⟨(R Z943 u51 51),Z7147,(R Z943 u51 51),(R Z943 u51 51)⟩,(R u71 Z2022 71),Z3501,Z5323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5344,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z998 84),Z7158,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u36 Z2048 36),Z3519⟩,⟨⟨Z290,Z5625,Z290,Z290⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z7823 u44 44),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2429,Z3883⟩,⟨⟨(R u76 Z477 76),Z6030,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u93 Z1484 93),(R Z2770 u125 125),(R (R Z4535 u51 51) u102 102)⟩,⟨⟨(R u7 Z710 7),(R Z6841 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1760 u100 100) u102 102),(R u121 Z3057 121),(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,Z7383,Z1046,Z1046⟩,Z2136,Z3663⟩,⟨⟨(R u71 Z325 71),(R (R Z5736 u60 60) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u84 Z1227 84),Z2482,(R Z4116 u60 60)⟩,⟨⟨(R u76 Z579 76),Z6318,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1574 u29 29),Z2858,(R Z4595 u107 107)⟩,⟨⟨Z758,Z6884,Z758,Z758⟩,(R u52 (R u36 Z1830 36) 52),(R (R Z3234 u61 61) u64 64),Z5198⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5402,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z7552,Z1105,Z1105⟩,(R u76 Z2284 76),Z3738⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5808 u51 51) u56 56) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1337 u94 94),(R u121 Z2544 121),Z4288⟩,⟨⟨(R u76 Z596 76),Z6606,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1606,Z2907,(R Z4667 u60 60)⟩,⟨⟨(R u76 Z803 76),Z6920,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1928,Z3357,(R Z5242 u51 51)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5599 u102 102) u107 107),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),(R Z7743 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2345 u125 125),Z3806⟩,⟨⟨(R u1 Z398 1),(R (R Z5867 u51 51) u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1425 84),(R Z2664 u116 116),(R Z4359 u56 56)⟩,⟨⟨Z657,(R Z6744 u44 44),Z657,Z657⟩,(R u65 Z1694 65),(R u121 Z2957 121),Z4927⟩,⟨⟨(R u84 Z891 84),Z7017,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u7 Z1995 7),Z3430,Z5297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5350 u60 60),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1004 84),(R Z7250 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R (R Z2078 u100 100) u102 102),Z3547⟩,⟨⟨(R Z297 u102 102),(R Z5633 u51 51),(R Z297 u102 102),(R Z297 u102 102)⟩,Z1212,Z2441,Z3935⟩,⟨⟨(R u76 Z482 76),Z6054,(R u76 Z482 76),(R u76 Z482 76)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u126 Z2813 126),(R (R Z4547 u60 60) u102 102)⟩,⟨⟨(R u7 Z720 7),Z6849,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1791 u51 51),(R (R Z3119 u116 116) u128 128),(R Z4989 u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5383 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1058 93),Z7437,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3674⟩,⟨⟨(R u71 Z329 71),(R Z5753 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u57 Z1239 57),Z2489,(R Z4211 u102 102)⟩,⟨⟨(R u76 Z584 76),Z6358,(R u76 Z584 76),(R u76 Z584 76)⟩,(R u93 Z1580 93),Z2863,(R (R Z4614 u60 60) u107 107)⟩,⟨⟨Z787,Z6888,Z787,Z787⟩,Z1871,(R (R Z3258 u125 125) u128 128),(R Z5203 u51 51)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5411 u51 51),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,Z7636,Z1115,Z1115⟩,Z2310,Z3758⟩,⟨⟨(R u71 Z363 71),(R Z5820 u56 56),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1358,(R (R (R u50 Z2585 50) u54 54) u58 58),Z4299⟩,⟨⟨Z621,Z6626,Z621,Z621⟩,Z1637,(R (R Z2926 u116 116) u128 128),(R (R Z4703 u51 51) u60 60)⟩,⟨⟨(R u1 Z814 1),Z6927,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1946 u46 46),Z3384,(R Z5261 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5610,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z7749 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z2384 126),Z3824⟩,⟨⟨(R u65 Z424 65),Z5954,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1429 84),(R (R Z2740 u54 54) u61 61),Z4439⟩,⟨⟨(R Z674 u46 46),(R Z6775 u44 44),(R Z674 u46 46),(R Z674 u46 46)⟩,(R u65 Z1701 65),(R (R u121 Z2964 121) u125 125),(R Z4935 u60 60)⟩,⟨⟨(R u84 Z902 84),Z7026,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u71 Z2010 71),Z3458,(R Z5306 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5368 u51 51) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),Z7301,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z2082 u100 100) u102 102),Z3611⟩,⟨⟨(R u7 Z316 7),(R Z5646 u51 51),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1219 84),(R Z2450 u107 107),(R Z4079 u102 102)⟩,⟨⟨Z509,Z6126,Z509,Z509⟩,(R u62 (R u30 Z1513 30) 62),(R (R Z2848 u51 51) u56 56),Z4559⟩,⟨⟨(R u71 Z733 71),Z6860,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1816 u100 100) u107 107),(R u126 Z3204 126),(R Z5034 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5393,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z7454,Z1077,Z1077⟩,Z2185,Z3708⟩,⟨⟨(R u71 Z333 71),(R Z5772 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u121 Z1270 121),Z2498,(R Z4246 u60 60)⟩,⟨⟨(R u76 Z588 76),Z6450,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1586,Z2868,Z4635⟩,⟨⟨(R u76 Z795 76),Z6892,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1909,(R Z3263 u125 125),Z5215⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5415 u56 56) u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R Z7690 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2320 u46 46) u61 61),Z3763⟩,⟨⟨(R u71 Z367 71),(R Z5836 u56 56),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1384,Z2656,(R Z4306 u60 60)⟩,⟨⟨(R u93 Z631 93),(R Z6721 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,(R (R Z1654 u94 94) u128 128),(R u57 Z2947 57),(R Z4715 u60 60)⟩,⟨⟨(R u65 Z843 65),Z6976,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1977,Z3390,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5615 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z7759 u28 28) u44 44),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2396 u102 102),Z3840⟩,⟨⟨(R u65 Z431 65),Z5978,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1433,Z2748,Z4455⟩,⟨⟨Z687,(R Z6796 u28 28),Z687,Z687⟩,(R u36 Z1713 36),Z3018,Z4942⟩,⟨⟨(R Z938 u20 20),(R (R Z7133 u28 28) u44 44),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u71 Z2018 71),Z3472,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5373 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z7354 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u57 Z2095 57),Z3645⟩,⟨⟨(R u71 Z320 71),(R (R Z5714 u56 56) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1223,Z2454,Z4095⟩,⟨⟨(R Z545 u107 107),(R Z6218 u44 44),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u62 (R u30 Z1519 30) 62),Z2854,(R Z4583 u60 60)⟩,⟨⟨(R u71 Z745 71),Z6866,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u36 Z1822 36),Z3211,(R (R Z5054 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5398 u51 51),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1084 30),Z7471,(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R Z2210 u44 44),Z3719⟩,⟨⟨(R u7 Z339 7),(R (R Z5793 u56 56) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u93 Z1280 93) 121),(R Z2505 u128 128),Z4275⟩,⟨⟨(R u76 Z592 76),(R Z6550 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,(R u93 Z1592 93),Z2874,(R Z4654 u51 51)⟩,⟨⟨Z799,Z6896,Z799,Z799⟩,(R Z1921 u102 102),Z3351,Z5237⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5479 u60 60) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z7734 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2336,Z3782⟩,⟨⟨Z386,(R (R Z5850 u56 56) u60 60),Z386,Z386⟩,Z1391,(R Z2660 u116 116),(R Z4327 u102 102)⟩,⟨⟨(R u93 Z644 93),(R Z6738 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1659,(R u121 Z2952 121),Z4921⟩,⟨⟨(R u65 Z854 65),(R Z6995 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1987 7),Z3422,(R Z5290 u60 60)⟩⟩,⟨⟨⟨Z247,(R Z5621 u107 107),Z247,Z247⟩,⟨(R u71 Z1174 71),Z7798,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2407,Z3868⟩,⟨⟨(R Z461 u12 12),Z6002,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u84 (R u76 Z1437 76) 84),Z2764,(R Z4514 u102 102)⟩,⟨⟨(R Z702 u94 94),Z6822,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u50 (R u36 Z1726 36) 50),(R u121 Z3045 121),Z4948⟩,⟨⟨(R u84 Z950 84),(R Z7148 u44 44),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2023 71),Z3503,(R Z5325 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18258 ok18258)
