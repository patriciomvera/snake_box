import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s38813 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342703) (lf 7969876220142187741192) (lf 155653)) (node (lf 6641602578041397330052) (lf 7895963154052764991516) (lf 7969885242734605287460) (lf 6641602578041397330052)) (node (lf 129207314784459) (lf 1008905279020531764) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 8855491115348650704982) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 98960878764043) (lf 891789696731185164) (lf 81000834017446539126980612)) (node (lf 1053944578930204834) (lf 8486511165991677591580) (lf 8781541996272953114686) (lf 1053944578930204834)) (node (lf 14698569875) (lf 1035930175722291258) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 1130514566540247052) (lf 811059) (lf 811059))) (node (node (lf 117110136348821) (lf 119855223881739) (lf 8560081965106489327636) (lf 117110136348821)) (node (lf 516119) (lf 92367433039912) (lf 516119) (lf 516119)) (node (lf 15101272279) (lf 8486466149786613104704) (lf 15101272279) (lf 15101272279)) (node (lf 3195157) (lf 1130512369261789222) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 8043618169236979400728) (lf 765696601867157530) (lf 18143888187405)) (node (lf 15235375299) (lf 8633941012189639344172) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062288) (lf 963882477154910284) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227975) (lf 7674512142180183867400) (lf 3227975) (lf 3227975)))) (node (node (node (lf 106663500726404) (lf 3408255) (lf 8781587002582412951560) (lf 106663500726404)) (node (lf 2751782949) (lf 7084360458003596869660) (lf 8781505954281794551846) (lf 2751782949)) (node (lf 112713566560397) (lf 8043735278220454035508) (lf 112713566560397) (lf 112713566560397)) (node (lf 925803) (lf 1053962168028708954) (lf 925803) (lf 925803))) (node (node (lf 9961448981879765155846) (lf 1080966172666970123) (lf 8560081960708442816524) (lf 9961448981879765155846)) (node (lf 96768634421388) (lf 7822194198753371848744) (lf 8191291225207982391364) (lf 96768634421388)) (node (lf 990910679573217476) (lf 8265123232001670463546) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800663) (lf 137998775877654) (lf 8523800663) (lf 8523800663))) (node (node (lf 14362534034) (lf 6346382606463792283672) (lf 792716001010778134) (lf 14362534034)) (node (lf 34638576050203) (lf 8043744278822639026216) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 1053947873035321408) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211553) (lf 1130507971886301232) (lf 3211553) (lf 3211553))) (node (node (lf 4228128799) (lf 963853888912949272) (lf 7674701303260138422298) (lf 4228128799)) (node (lf 1630279) (lf 8486457131592242069548) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8634112166567665778764) (lf 6778560549) (lf 6778560549)) (node (lf 3293521) (lf 8781325793804024987656) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221601413) (lf 1035911484024225803) (lf 7453151215494289850380) (lf 13221601413)) (node (lf 57727649128457) (lf 8633913981795782049820) (lf 8560226090190170095654) (lf 57727649128457)) (node (lf 1827019) (lf 8486484157588052852788) (lf 1827019) (lf 1827019)) (node (lf 69826572574767) (lf 131949851967588) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 123151745351687) (lf 7969903243938975268876) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 8486313014205142695976) (lf 8781650087062056714310) (lf 91882494649641645491159056)) (node (lf 103367511432038939215052822) (lf 1035930177333149754) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056379) (lf 1130500273828397082) (lf 2056379) (lf 2056379))) (node (node (lf 48930482233353) (lf 7822176175558769311768) (lf 7305658333195195957270) (lf 48930482233353)) (node (lf 69823350956091) (lf 8855446054063609479208) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304989) (lf 1053958868151468104) (lf 15101304989) (lf 15101304989)) (node (lf 3244331) (lf 1130534361507938372) (lf 3244331) (lf 3244331))) (node (node (lf 87046200935750735069642768) (lf 8634031073187070640152) (lf 891817184522125344) (lf 87046200935750735069642768)) (node (lf 48933703852103) (lf 1053936877919043628) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777095) (lf 981901275455766612) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440987) (lf 6125057697579801018376) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869320014209030) (lf 1035913683047514123) (lf 6051225687487578062860) (lf 79791760605869320014209030)) (node (lf 1044931881915957384) (lf 8486421093999130017820) (lf 7969849220534656024624) (lf 1044931881915957384)) (node (lf 15101206733) (lf 8855491096656953032756) (lf 15101206733) (lf 15101206733)) (node (lf 7584161873) (lf 1130512367248523272) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801122309) (lf 1035944469373550603) (lf 7231817312605183361044) (lf 46732801122309)) (node (lf 12148170899) (lf 8043645199630836695080) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 8043699256020504772672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178761) (lf 138002668584992) (lf 3178761) (lf 3178761))) (node (node (lf 50031738707987) (lf 8264916047727113371672) (lf 8191237156723686408214) (lf 50031738707987)) (node (lf 12953567408) (lf 8043591158634331406380) (lf 12953567408) (lf 12953567408)) (node (lf 12913288357382577635358) (lf 123153758814280) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3211577) (lf 5460866824533992112136) (lf 3211577) (lf 3211577))) (node (node (lf 12013887651) (lf 8634085116382599184408) (lf 999917870841004064) (lf 12013887651)) (node (lf 99135754527527676485877828) (lf 8855274923874838855732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454243941) (lf 8486484176279750525014) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359079) (lf 7305676339897124077576) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286731) (lf 3391859) (lf 7453376393276635529224) (lf 286731)) (node (lf 810742502000967812) (lf 8486258964412544385052) (lf 8560289139485441769508) (lf 810742502000967812)) (node (lf 1053962173263995074) (lf 1080962874132201524) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 7181262891) (lf 8486511200076538052698) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552966797) (lf 981883680853491723) (lf 1044912086343483404) (lf 112711552966797)) (node (lf 26941055131661) (lf 1080949679992897564) (lf 8781587032269226901566) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 8043699252721969889338) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023651) (lf 1130488178797658132) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957885309074) (lf 1080987063388209163) (lf 7969876226739257507860) (lf 7822230220957885309074)) (node (lf 11437512784544167936022) (lf 8265060171711282511912) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 123709622493337) (lf 8265123235300205346880) (lf 123709622493337) (lf 123709622493337)) (node (lf 3277079) (lf 1130525563401519142) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305586188) (lf 7527136356769936703512) (lf 972862187813208090) (lf 1279039888305586188)) (node (lf 55530505183301) (lf 1053936877918814252) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 8486484170782192386124) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 675614713043927048) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 8781650052977196253192) (lf 2483101701)) (node (lf 57727649128487) (lf 7896017197248293535772) (lf 8191237165519779430438) (lf 57727649128487)) (node (lf 121510062301325) (lf 8634031088580233429044) (lf 121510062301325) (lf 121510062301325)) (node (lf 925797) (lf 1080987063388242016) (lf 925797) (lf 925797))) (node (node (lf 5435957261) (lf 963875879145439243) (lf 7305793435686459179020) (lf 5435957261)) (node (lf 7449485359) (lf 774711501595705384) (lf 8781623064364780814404) (lf 7449485359)) (node (lf 990910679573102740) (lf 8855419042361449857082) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974935) (lf 1130500273559961622) (lf 974935) (lf 974935))) (node (node (lf 1677910037) (lf 7895909108658213191704) (lf 936831191234117654) (lf 1677910037)) (node (lf 1414162721943142426) (lf 8634040089182418419752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 8855473088855513284672) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326241) (lf 1130525564072607792) (lf 3326241) (lf 3326241))) (node (node (lf 6375596059) (lf 1053925882802536472) (lf 8560226083593100328986) (lf 6375596059)) (node (lf 12027736542807803314182) (lf 8043744281021662281772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616103) (lf 1053954471447314508) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 7453178234893030866952) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 756690501989793803) (lf 8559955859918876213260) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 8043645193033766928412) (lf 8781650069469870669862) (lf 128104447402149)) (node (lf 1958111) (lf 1008905279289163828) (lf 1958111) (lf 1958111)) (node (lf 13503584177088541573166) (lf 1080992561886003306) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10403111059) (lf 954875276826345483) (lf 8191291194421656813580) (lf 10403111059)) (node (lf 132504104607917) (lf 7084387486198430908456) (lf 8560262142076933308496) (lf 132504104607917)) (node (lf 122610110881943) (lf 918839882200711232) (lf 122610110881943) (lf 122610110881943)) (node (lf 1720444884563640414) (lf 1130514567479771162) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119307280507029) (lf 756688306993168408) (lf 8560036930209727168534) (lf 119307280507029)) (node (lf 96114251527134608856825886) (lf 1080956277062664232) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8265136760400524181660) (lf 1008923970718318664) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211569) (lf 1130534361642156102) (lf 3211569) (lf 3211569))) (node (node (lf 87046201075363972785569808) (lf 8265105198911463276568) (lf 891820483057057824) (lf 87046201075363972785569808)) (node (lf 48933166964745) (lf 1035922480751755308) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608413863) (lf 1035944469373681748) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277151) (lf 6272640657369000624136) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11275411588) (lf 1008898681950502923) (lf 7231817308207136849932) (lf 11275411588)) (node (lf 58827831894059) (lf 8634031075386093895708) (lf 7969885249331675054128) (lf 58827831894059)) (node (lf 1728595) (lf 7822284280641524072506) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 1130531058946473992) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516071190675) (lf 1008923970718318603) (lf 738671705165398036) (lf 99516071190675)) (node (lf 3557187621) (lf 8633941009990616088616) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603545) (lf 8855355995265201438784) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293449) (lf 1130496975964553252) (lf 3293449) (lf 3293449))) (node (node (lf 85232590957989897410068490) (lf 7084360455804573614104) (lf 8560181045397803286550) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8633886968994110799916) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1053968763756265544) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 6124949611188743929864) (lf 3359035) (lf 3359035))) (node (node (lf 55528357437477) (lf 1053925882802765848) (lf 7231871364596804927524) (lf 55528357437477)) (node (lf 1663051) (lf 7896071253637961613364) (lf 1663051) (lf 1663051)) (node (lf 57731273269289) (lf 1008923970986836054) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506535) (lf 7305703361494888349704) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 548899) (lf 3539315) (lf 8560181037701221892104) (lf 548899)) (node (lf 88859811084653856798556166) (lf 6641602571436743295004) (lf 8191147093527231856678) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 8043699249423435006004) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 1035947767908565082) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112161730035853) (lf 864793387331960843) (lf 8191102043237306908684) (lf 112161730035853)) (node (lf 97318390292645) (lf 1035913684658733084) (lf 7674737355146901635140) (lf 97318390292645)) (node (lf 121510599237843) (lf 918836587021303866) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056403) (lf 1130496974890811412) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 131948912345099) (lf 7969885233938512265236) (lf 1237015)) (node (lf 532521) (lf 7896161319033439420456) (lf 532521) (lf 532521)) (node (lf 1794139) (lf 8855419045659984740416) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 1130511270018580522) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 8265006119719660945432) (lf 7010528444612839030810) (lf 121506572181645)) (node (lf 117111747289283) (lf 918828888695078956) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 1008918473428697164) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 7010438362724686807048) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 837753097467133963) (lf 666609712812425228) (lf 4630618117)) (node (lf 3288670245) (lf 8633886960198017777692) (lf 7969885243834116915238) (lf 3288670245)) (node (lf 990906280989769868) (lf 8265105214304626065460) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 827437) (lf 8855491120846208843872) (lf 827437) (lf 827437))) (node (node (lf 3288604689) (lf 105559827677195) (lf 8560172032700990390284) (lf 3288604689)) (node (lf 4228243495) (lf 7084360464600666636328) (lf 8560199086184591867974) (lf 4228243495)) (node (lf 52232775721031) (lf 8855446063959214129210) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577798361) (lf 1130517865746268182) (lf 16577798361) (lf 16577798361))) (node (node (lf 1677910025) (lf 8855139800492854706200) (lf 6125057705276382412822) (lf 1677910025)) (node (lf 102816351084699) (lf 981877084455125032) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 1080969472141819968) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162407) (lf 1130514569895690302) (lf 3162407) (lf 3162407))) (node (node (lf 18143888220177) (lf 8265060162915189489688) (lf 891803990382395424) (lf 18143888220177)) (node (lf 15503777987) (lf 963864886713696300) (lf 15503777987) (lf 15503777987)) (node (lf 65427854647335) (lf 963886875201421396) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359063) (lf 747672307484590088) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 85766739034123) (lf 7010438364923710062604) (lf 581639)) (node (lf 97318121808009) (lf 864776898818342940) (lf 7305793452179133595690) (lf 97318121808009)) (node (lf 62127843418185) (lf 1008905281033994292) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 1130488177992351752) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 112156897542155) (lf 7010438369321756573716) (lf 14161240211)) (node (lf 131954281685164) (lf 837761896379007016) (lf 8560289168072744091736) (lf 131954281685164)) (node (lf 122609976631495) (lf 1008911876090298432) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 1130534358689366042) (lf 3187075) (lf 3187075))) (node (node (lf 118757524684948) (lf 756688308737998872) (lf 7305766419586253045782) (lf 118757524684948)) (node (lf 1573055) (lf 1035920281728499752) (lf 1573055) (lf 1573055)) (node (lf 69825498701911) (lf 117656200593480) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 1130534361910591562) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 963853891597418520) (lf 1044942872669356064) (lf 2886000675)) (node (lf 44535120437257) (lf 7084387492795500675124) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 8634112170965712289876) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 7305658325498614562824) (lf 3440993) (lf 3440993)))) (node (node (node (lf 106507) (lf 92367432777739) (lf 8191048000041778364428) (lf 106507)) (node (lf 90068884532267569981440010) (lf 963856088875843612) (lf 7969876249829001691198) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 864793389747929146) (lf 14430150867) (lf 14430150867)) (node (lf 132507124957360) (lf 1130488178260787212) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 86321931657349) (lf 117656200593419) (lf 891794094777696276) (lf 86321931657349)) (node (lf 12148162724) (lf 954855485617012776) (lf 12148162724) (lf 12148162724)) (node (lf 53332287332425) (lf 954868680830386240) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 1130514568150859812) (lf 3244301) (lf 3244301))) (node (node (lf 119857237680274) (lf 7896017195049270280216) (lf 8191291199919214952470) (lf 119857237680274)) (node (lf 13356277955) (lf 8043618180232095678508) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 128651317035080) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506491) (lf 7674476113383164837896) (lf 3506491) (lf 3506491))) (node (node (lf 88255274378863047984037892) (lf 1035911485635477528) (lf 8191102056431446442020) (lf 88255274378863047984037892)) (node (lf 12175256454401242972170) (lf 8486367063997741006900) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 108807456308923179341512744) (lf 1008923972731666518) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391851) (lf 7674701293364533772296) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 8560199052099731406856) (lf 1597573)) (node (lf 15436415143) (lf 7895981168451274506268) (lf 7674701309857208188966) (lf 15436415143)) (node (lf 114912724082885) (lf 8633995059783214399540) (lf 114912724082885) (lf 114912724082885)) (node (lf 1126030764498763946) (lf 8634112174264247173210) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 253963) (lf 963872580610506763) (lf 7453250294686092181516) (lf 253963)) (node (lf 792728653582860428) (lf 6641602578033813061672) (lf 8781541999571487998020) (lf 792728653582860428)) (node (lf 121510599237829) (lf 8043744288718243676218) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 1130514567077117972) (lf 1728691) (lf 1728691))) (node (node (lf 10201784466) (lf 1080992560946429963) (lf 8191291198819703324692) (lf 10201784466)) (node (lf 4362510361) (lf 8486457129393218813992) (lf 4362510361) (lf 4362510361)) (node (lf 1558297154224209946) (lf 8634085138372831739968) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 1130522265135022122) (lf 3440925) (lf 3440925))) (node (node (lf 990878240020267148) (lf 8855301930079440338968) (lf 7674638252865355120666) (lf 990878240020267148)) (node (lf 112163408068740) (lf 918828890439909420) (lf 112163408068740) (lf 112163408068740)) (node (lf 1053968771877191842) (lf 1035940071327170636) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3457357) (lf 7674521149379438624776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 963853888912556043) (lf 6493920523659648335884) (lf 11074084997)) (node (lf 7046766629) (lf 7527109337371195686940) (lf 8191264187117543702566) (lf 7046766629)) (node (lf 1712327) (lf 8855401024664405458996) (lf 1712327) (lf 1712327)) (node (lf 69826572574827) (lf 1080990361923141732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 1080969471201902599) (lf 8191246158425383026700) (lf 1543675923)) (node (lf 62125695672361) (lf 7896017203845363302440) (lf 8191327255104513048646) (lf 62125695672361)) (node (lf 52232641372183) (lf 1080966172667314234) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510681304) (lf 137999044313114) (lf 16510681304) (lf 16510681304))) (node (node (lf 48930482233365) (lf 6862945483724127797272) (lf 8191093041535610290198) (lf 48930482233365)) (node (lf 1126002723126591642) (lf 981877086199955496) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 1080976068271767624) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 1130531062570352702) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 7896161310237346398232) (lf 972874282441244704) (lf 53330676293661)) (node (lf 44535120453701) (lf 1008900881242652716) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 8265123246295321624660) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490135) (lf 936823494652723208) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79790579942186610048679940) (lf 981870486713761799) (lf 7674521151578461880332) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 1053928081825792028) (lf 8560181056392919564330) (lf 792726454291169416)) (node (lf 12396644407632368042000) (lf 98964503035956) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7584210993) (lf 1130496974085505032) (lf 7584210993) (lf 7584210993))) (node (node (lf 29139004497941) (lf 112158642372619) (lf 7969669061156398088212) (lf 29139004497941)) (node (lf 3959857203) (lf 837761898123837480) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1080969471201968192) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 138000520839200) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 774702703623634968) (lf 7305793441184017317910) (lf 1269787)) (node (lf 4362592289) (lf 810742495758942252) (lf 4362592289) (lf 4362592289)) (node (lf 69825364451359) (lf 119855223881800) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 1130525566756962392) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 8855419023669752184856) (lf 1044943972181000224) (lf 15235063971)) (node (lf 57730333810761) (lf 7896044232040197341236) (lf 57730333810761) (lf 57730333810761)) (node (lf 8781695141208057757862) (lf 1053958869493825620) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375461) (lf 8191102041038283653128) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1155085) (lf 981879282806915083) (lf 747674506507845644) (lf 1155085)) (node (lf 129205167022243) (lf 981870487385358364) (lf 7674737351848366751806) (lf 129205167022243)) (node (lf 14698602707) (lf 864793391492759610) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 1130496974353940492) (lf 974947) (lf 974947))) (node (node (lf 117108257235077) (lf 1035947767908483083) (lf 7305658332095684329492) (lf 117108257235077)) (node (lf 516147) (lf 92365688209448) (lf 516147) (lf 516147)) (node (lf 12691792317210438467608) (lf 954868682575216704) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3260687) (lf 1130496976098770982) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 8633886957998994522136) (lf 8781623039076013375510) (lf 1286173)) (node (lf 13624729795) (lf 7527136367765052981292) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961617) (lf 8486457149184428113996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3547567) (lf 5682263782215928414216) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 6641584557038233780252) (lf 7674728330355460833316) (lf 99517413531813)) (node (lf 13758980291) (lf 918833285130944564) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404841) (lf 117656200708182) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162479) (lf 8781505937789120135176) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 8191237149027105013768) (lf 286725)) (node (lf 810742502202319010) (lf 8043537106642709839900) (lf 8560181053094384680996) (lf 810742502202319010)) (node (lf 15772246211) (lf 98962757976116) (lf 15772246211) (lf 15772246211)) (node (lf 7449960547) (lf 1053959969005453398) (lf 7449960547) (lf 7449960547))) (node (node (lf 81000834017453136398098442) (lf 918833285130780683) (lf 909804095509102604) (lf 81000834017453136398098442)) (node (lf 128655344099490) (lf 8855446047466539712540) (lf 7969930293024530235454) (lf 128655344099490)) (node (lf 8043744303020015894674) (lf 1053944574500208698) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 1130517865075179532) (lf 679987) (lf 679987))) (node (node (lf 117110136283269) (lf 123152013983755) (lf 7231979442191768993812) (lf 117110136283269)) (node (lf 319511) (lf 7822338313941447966760) (lf 319511) (lf 319511)) (node (lf 123709622509721) (lf 8634040102376557953088) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227925) (lf 1130514568285077542) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635348) (lf 8264979098121896673304) (lf 882790193923620890) (lf 1279039888305635348)) (node (lf 8338874188302428700867) (lf 8855301941074556616748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844560) (lf 8634040108973627719756) (lf 123709823844560) (lf 123709823844560)) (node (lf 3260743) (lf 7969660047360073564168) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3441023) (lf 8560262102494514708488) (lf 1089541)) (node (lf 22542605918217) (lf 810733699665920028) (lf 7305793449980110340134) (lf 22542605918217)) (node (lf 121509793849485) (lf 8265096207105371308084) (lf 121509793849485) (lf 121509793849485)) (node (lf 876645) (lf 1080983765792981082) (lf 876645) (lf 876645))) (node (node (lf 1140957193) (lf 102263037575179) (lf 7305766414088694906892) (lf 1140957193)) (node (lf 3288719403) (lf 7895981175048344272936) (lf 8560226106682844512324) (lf 3288719403)) (node (lf 990910679573217428) (lf 981886980059775034) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1040503) (lf 1130493676490096662) (lf 1040503) (lf 1040503))) (node (node (lf 1253401) (lf 6641530511643681980440) (lf 855766396733489174) (lf 1253401)) (node (lf 1414164371814629418) (lf 8265105207707556298792) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 121510733373595) (lf 1080969471202197568) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 1130512369932877872) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 1008889885857742872) (lf 7674728324857902694426) (lf 6375612447)) (node (lf 47833655337027) (lf 8634031084182186917932) (lf 47833655337027) (lf 47833655337027)) (node (lf 13134550210374361710628) (lf 8855473095452583051340) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342673) (lf 693629111553441800) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 1053925882802143243) (lf 7674512144379207122956) (lf 11074183301)) (node (lf 7046766601) (lf 837755301054070812) (lf 8191327237512327004198) (lf 7046766601)) (node (lf 1958091) (lf 8634058110177997701172) (lf 1958091) (lf 1958091)) (node (lf 69826438324327) (lf 8855491124144743727206) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403094675) (lf 123151745351691) (lf 8191264172823892541452) (lf 10403094675)) (node (lf 91882494649641645356941328) (lf 8633886966795087544360) (lf 8781695123058330501190) (lf 91882494649641645356941328)) (node (lf 103367511432038389123694614) (lf 8855491099955487916090) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056413) (lf 1130507970409906202) (lf 2056413) (lf 2056413))) (node (node (lf 5972959257) (lf 7895963151853741735960) (lf 7674593214670058078230) (lf 5972959257)) (node (lf 8523358271) (lf 1008898683964227624) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 1080980466318344264) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 1130514570432561222) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919820312) (lf 8855392002071987912728) (lf 936853181466918944) (lf 87046201075363972919820312)) (node (lf 57729796874311) (lf 1080958476085919788) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 1008922871475208276) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473755) (lf 6493992579054663139336) (lf 3473755) (lf 3473755)))) (node (node (node (lf 92919001325701) (lf 1053928081825431563) (lf 6125012663782550487052) (lf 92919001325701)) (node (lf 1044931881915941000) (lf 8633995046589074866204) (lf 8560145030894435418160) (lf 1044931881915941000)) (node (lf 16174948557) (lf 1053941277307781172) (lf 16174948557) (lf 16174948557)) (node (lf 62129454063665) (lf 1130514566271811592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 1053958868151468043) (lf 7305604288900155785236) (lf 83417800140907063963435012)) (node (lf 12550824099) (lf 8265006128515753967656) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 8265060184905422045248) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 138003608223776) (lf 3211529) (lf 3211529))) (node (node (lf 85231410240267290920763402) (lf 774702705502683160) (lf 8781532967083465801750) (lf 85231410240267290920763402)) (node (lf 1581246) (lf 8264952087519248678956) (lf 1581246) (lf 1581246)) (node (lf 123710025195735) (lf 128649974808648) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227961) (lf 5534653800828964536328) (lf 3227961) (lf 3227961))) (node (node (lf 15235113123) (lf 8855446045267516456984) (lf 1044953867785797664) (lf 15235113123)) (node (lf 99135164195684672269221896) (lf 864790089333997620) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 57731273498697) (lf 8634058128869695373398) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408231) (lf 7453250292487068925960) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548875) (lf 3424627) (lf 7674737322161552801800) (lf 548875)) (node (lf 810742502202318980) (lf 8633832917002489233436) (lf 7305676356389798494246) (lf 810742502202318980)) (node (lf 1679437) (lf 98964502806580) (lf 1679437) (lf 1679437)) (node (lf 61030076801067) (lf 8634085152666482901082) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 94568470126724) (lf 98962757812235) (lf 6272640659568023879692) (lf 94568470126724)) (node (lf 24741897609229) (lf 85770363502620) (lf 8191327250706466537534) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 8486421110491804434490) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023635) (lf 137998641659924) (lf 2023635) (lf 2023635))) (node (node (lf 7822230218758660702340) (lf 123153758814219) (lf 8191237155624174780436) (lf 7822230218758660702340)) (node (lf 532533) (lf 918826689671823400) (lf 532533) (lf 532533)) (node (lf 14564368537) (lf 981890278594658368) (lf 14564368537) (lf 14564368537)) (node (lf 3162395) (lf 1130534359494672422) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 7822284261949826400280) (lf 1044919782924877850) (lf 86322065875085)) (node (lf 55531042054213) (lf 1080958476085690412) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 8634058123372137234508) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 6051207670890045292552) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 702645106632753163) (lf 8781695088973470040072) (lf 4630585349)) (node (lf 2751782921) (lf 8043591149838238384156) (lf 8560172046994641551398) (lf 2751782921)) (node (lf 121509793800333) (lf 8855392017465150701620) (lf 121509793800333) (lf 121509793800333)) (node (lf 925773) (lf 123153758847072) (lf 925773) (lf 925773))) (node (node (lf 2214731785) (lf 981890277923356679) (lf 7453367388276404027404) (lf 2214731785)) (node (lf 3154468903) (lf 8486276985408123666472) (lf 8560289157077627813956) (lf 3154468903)) (node (lf 1761367) (lf 981886981804605498) (lf 1761367) (lf 1761367)) (node (lf 2023655) (lf 1130507970141470742) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768329) (lf 702645111464624152) (lf 972859988789952534) (lf 18143619768329)) (node (lf 11584834533905444192282) (lf 8855401018067335692328) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029675210) (lf 1035933475868033088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178789) (lf 1130534360165761072) (lf 3178789) (lf 3178789))) (node (node (lf 4228112407) (lf 1080947480969412632) (lf 8781650062872800903194) (lf 4228112407)) (node (lf 12027736550504451858438) (lf 963864884968865836) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731273252903) (lf 1080976069211586636) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 7674539163777948139528) (lf 3473749) (lf 3473749)))) (node (node (node (lf 73735) (lf 810733698323546123) (lf 8781316788803793485836) (lf 73735)) (node (lf 97318121824393) (lf 8265006121918684200988) (lf 8781695105466144456742) (lf 97318121824393)) (node (lf 1071978771065159878) (lf 8486511179185817124916) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13503584177088541540398) (lf 1130480481410842632) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 12013723795) (lf 963882476215304203) (lf 8560226075896518934540) (lf 12013723795)) (node (lf 132504104607913) (lf 837761894499958824) (lf 8781623070961850581072) (lf 132504104607913)) (node (lf 135804250415303) (lf 954868679756546112) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640382) (lf 1130517866014703642) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307280507017) (lf 8486258962213521129496) (lf 7010555464011580047382) (lf 119307280507017)) (node (lf 12886466746) (lf 92367433269288) (lf 12886466746) (lf 12886466746)) (node (lf 1826911) (lf 117654455763016) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 1130517869235929162) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 963853889852588056) (lf 936856480001851424) (lf 1335331)) (node (lf 57729259986953) (lf 8855491092258906521644) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526567) (lf 1053958868151599188) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 6494001586253917896712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92369178402948) (lf 92365687947271) (lf 7305604284502109274124) (lf 92369178402948)) (node (lf 90067113590792198824411146) (lf 8855392004271011168284) (lf 8560289146082511536176) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 7896071256936496496698) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 1130534357481406472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235091) (lf 1035945568885194763) (lf 747678904554356756) (lf 117108257235091)) (node (lf 3557072917) (lf 8855301938875533361192) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 7896161332227578953792) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 1130500274499485732) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 810731500642664472) (lf 8781541974282720559126) (lf 102814874558611)) (node (lf 4765294659) (lf 8855247897879028072492) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 1080990361923141704) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391803) (lf 7231754255613330292744) (lf 3391803) (lf 3391803))) (node (node (lf 55528894308389) (lf 1080947480969642008) (lf 7305658340891777351716) (lf 55528894308389)) (node (lf 50032947060803) (lf 8043645206227906461748) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129454227529) (lf 8486511197877514797142) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539303) (lf 8560081958509419560968) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8781541966586139164680) (lf 77978150488493595035746308)) (node (lf 127004935774371) (lf 7084324429206577840156) (lf 8560081975002093977638) (lf 127004935774371)) (node (lf 42336231399437) (lf 8265060178308352278580) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 1053962166686482522) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918828892453707908) (lf 102259413696523) (lf 8560036924712169029644) (lf 918828892453707908)) (node (lf 97318390292621) (lf 8855491083462813499420) (lf 7969885260326791331908) (lf 97318390292621)) (node (lf 119311307530437) (lf 954865382295502906) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056371) (lf 1130500273425743892) (lf 2056371) (lf 2056371))) (node (node (lf 5838675991) (lf 8456536075) (lf 8191246162823429537812) (lf 5838675991)) (node (lf 532505) (lf 8043735271623384268840) (lf 532505) (lf 532505)) (node (lf 52232909840411) (lf 981890280339488832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 1130512369530224682) (lf 3326235) (lf 3326235))) (node (node (lf 86321998758028) (lf 864774698050256920) (lf 7674611231267590848538) (lf 86321998758028)) (node (lf 117111747289221) (lf 8486421102795223040044) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 8486511192379956658252) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 7231799291609604079624) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 864774695634010123) (lf 6051198665889813790732) (lf 4630683653)) (node (lf 26940786647049) (lf 8855247889082935050268) (lf 8191246172719034187814) (lf 26940786647049)) (node (lf 990904631520952460) (lf 963869283015376948) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 630829) (lf 1053965466563592288) (lf 630829) (lf 630829))) (node (node (lf 5436088337) (lf 1035933474257109003) (lf 7453376395475658784780) (lf 5436088337)) (node (lf 7449468967) (lf 810740296735686696) (lf 7969930297422576746566) (lf 7449468967)) (node (lf 52232775720983) (lf 1008908579568877626) (lf 52232775720983) (lf 52232775720983)) (node (lf 16510681304) (lf 1130525562327777302) (lf 16510681304) (lf 16510681304))) (node (node (lf 5972893719) (lf 702645113209454616) (lf 7010501420816051503126) (lf 5972893719)) (node (lf 1126004372998078634) (lf 8486484150990983086120) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224371956382669815962) (lf 112156897542216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211559) (lf 1130517868430622782) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732825) (lf 918817893578801176) (lf 1044926379994693664) (lf 35736342732825)) (node (lf 127008023044291) (lf 981879283478380588) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 8486466160781729382484) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 855758700152094728) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 918820090991050763) (lf 7231799293808627335180) (lf 1122313)) (node (lf 128104984289445) (lf 954848888547246108) (lf 7969876238833885413418) (lf 128104984289445)) (node (lf 62128917192781) (lf 1035926877187637300) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943847) (lf 137997836353544) (lf 16040943847) (lf 16040943847))) (node (node (lf 7748434236364146507923) (lf 1035940071326973963) (lf 7231799298206673846292) (lf 7748434236364146507923)) (node (lf 131954281685160) (lf 8486340035802906968104) (lf 8781695136252470034526) (lf 131954281685160)) (node (lf 118211661586583) (lf 105559827742784) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 137999715434528) (lf 3195139) (lf 3195139))) (node (node (lf 972861642219094152) (lf 6641602569237720039448) (lf 7969849206241004863510) (lf 972861642219094152)) (node (lf 1564858) (lf 8855491090059883266088) (lf 1564858) (lf 1564858)) (node (lf 53332690001951) (lf 1008926169741606984) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424565) (lf 1130525566220091472) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 8265123213309972791320) (lf 936857579513495584) (lf 11208532131)) (node (lf 57730333745221) (lf 837768491569725492) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805189808295) (lf 8855473099850629562452) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490145) (lf 7453232278088559411208) (lf 3490145) (lf 3490145)))) (node (node (node (lf 221195) (lf 810742494416699403) (lf 8559982881516640485388) (lf 221195)) (node (lf 102815948431523) (lf 8486466129995403804700) (lf 8191237178713918963774) (lf 102815948431523)) (node (lf 14698586323) (lf 8486367067296275890234) (lf 14698586323) (lf 14698586323)) (node (lf 132507124760752) (lf 137998104789004) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 99516339658901) (lf 1008926169741606923) (lf 972858889278324756) (lf 99516339658901)) (node (lf 12148162708) (lf 963862685005971496) (lf 12148162708) (lf 12148162708)) (node (lf 53332287332377) (lf 8486457142587358347328) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162383) (lf 1130517866685792292) (lf 3162383) (lf 3162383))) (node (node (lf 119859250954395) (lf 8264952076524132401176) (lf 8560226081394077073430) (lf 119859250954395)) (node (lf 13624713411) (lf 837764095402262572) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 131949851967560) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 8559919828922833928200) (lf 3522875) (lf 3522875))) (node (node (lf 95119098552483) (lf 1053925884144992280) (lf 8560036937906308562980) (lf 95119098552483)) (node (lf 12175328511995280900106) (lf 8633941016587685855284) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 13282160193960348811304) (lf 1035945568885309526) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3441003) (lf 7969849198544423469064) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 7969930263337716285448) (lf 1335443)) (node (lf 15436406946) (lf 774704904525938716) (lf 7969849215037097885734) (lf 15436406946)) (node (lf 121510062301387) (lf 8855355988668131672116) (lf 121510062301387) (lf 121510062301387)) (node (lf 1126030764498567338) (lf 8855473103149164445786) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 385035) (lf 981886979388424203) (lf 8191120057635816423436) (lf 385035)) (node (lf 96768634470564) (lf 7084324435803647606824) (lf 7674755369545411149892) (lf 96768634470564)) (node (lf 121510599237781) (lf 8265105217603160948794) (lf 121510599237781) (lf 121510599237781)) (node (lf 1126035161941164210) (lf 1130517865612050452) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 117657945956498) (lf 128651317035019) (lf 7010456384819777716246) (lf 117657945956498)) (node (lf 4362412057) (lf 8634031081983163662376) (lf 4362412057) (lf 4362412057)) (node (lf 1558295504352788506) (lf 8855446067257749012544) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 1130525563669954602) (lf 3490077) (lf 3490077))) (node (node (lf 120956816359564) (lf 864774699795087384) (lf 8191147086930162090010) (lf 120956816359564)) (node (lf 116561454579844) (lf 7896161321232462676012) (lf 116561454579844) (lf 116561454579844)) (node (lf 6778806341) (lf 1053954470105088076) (lf 6778806341) (lf 6778806341)) (node (lf 3178833) (lf 7969669054559328321544) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 981868287690473483) (lf 7010429357724455305228) (lf 13221568645)) (node (lf 57727112224777) (lf 8043618171436002656284) (lf 8560199068592405823526) (lf 57727112224777)) (node (lf 1827025) (lf 963869284760207412) (lf 1827025) (lf 1827025)) (node (lf 62129856929839) (lf 126452293746788) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812111379) (lf 1080969471201902603) (lf 8560181039900245147660) (lf 1812111379)) (node (lf 91880723694654925561987088) (lf 8043591156435308150824) (lf 8560262136579375169606) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151174) (lf 102263037919290) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1900760) (lf 1130493676758532122) (lf 1900760) (lf 1900760))) (node (node (lf 1677893641) (lf 7084306412609045069848) (lf 8560027923010472411158) (lf 1677893641)) (node (lf 9224227823600260169882) (lf 1008898682219397160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 963886874261880904) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 1130534361105285182) (lf 3326247) (lf 3326247))) (node (node (lf 53328528744465) (lf 8265096191712208519192) (lf 999895880608120864) (lf 53328528744465)) (node (lf 48933166964805) (lf 8634085127377715462188) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777123) (lf 981901273710936148) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277145) (lf 972852292208558088) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760533807327459983364) (lf 981870486713761803) (lf 8191029985643268849676) (lf 79791760533807327459983364)) (node (lf 1044931881915957412) (lf 1080949679992668188) (lf 8781541985277836836906) (lf 1044931881915957412)) (node (lf 12396716465226405969936) (lf 8634112153373526245428) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 1130500272620437512) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 963886874261880843) (lf 8559964871516177481748) (lf 46731190542357)) (node (lf 483379) (lf 864783492264230952) (lf 483379) (lf 483379)) (node (lf 9076798002144061571270) (lf 105561572573248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 138001460477984) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 7527046284777389129752) (lf 7453367393773962166294) (lf 50029725442067)) (node (lf 35738356162593) (lf 7527082324569524437036) (lf 35738356162593) (lf 35738356162593)) (node (lf 12913153249393756520478) (lf 123152013983816) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3424567) (lf 1130531064717836382) (lf 3424567) (lf 3424567))) (node (node (lf 11476983971) (lf 981868290106933272) (lf 972891874627551264) (lf 11476983971)) (node (lf 48933703852041) (lf 8264979113515059462196) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 1080980467258097748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391845) (lf 8560036922513145774088) (lf 3391845) (lf 3391845)))) (node (node (node (lf 42334217805837) (lf 1008900880973791243) (lf 765688905285763084) (lf 42334217805837)) (node (lf 102266125508770) (lf 8486484144393913319452) (lf 7969885257028256448574) (lf 102266125508770)) (node (lf 14430134467) (lf 981886979388538938) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 1130500272888872972) (lf 974931) (lf 974931))) (node (node (lf 117110136316053) (lf 1053962166686400519) (lf 8560036929110215540756) (lf 117110136316053)) (node (lf 417831) (lf 1035920280117641256) (lf 417831) (lf 417831)) (node (lf 123709622509781) (lf 8043744292016778559552) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293455) (lf 1130500274633703462) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 8855247886883911794712) (lf 8781695096670051434518) (lf 18143888236565)) (node (lf 14161600707) (lf 7896071249239915102252) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764496) (lf 8634031101774372962380) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178821) (lf 666607513789169672) (lf 3178821) (lf 3178821))) (node (node (lf 95119098552453) (lf 7084306414808068325404) (lf 7969876235535350530084) (lf 95119098552453)) (node (lf 15772262603) (lf 954862082686779444) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 8634112172065223917654) (lf 15638257833) (lf 15638257833)) (node (lf 3244399) (lf 7305793433487435923464) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 8560172030501967134728) (lf 548869)) (node (lf 774711505958748292) (lf 8264898035527627112476) (lf 8191291207615796346916) (lf 774711505958748292)) (node (lf 15772377291) (lf 1035926877187407924) (lf 15772377291) (lf 15772377291)) (node (lf 7449960523) (lf 1080981566769725526) (lf 7449960523) (lf 7449960523))) (node (node (lf 95118293049477) (lf 954862082686615563) (lf 936825693675978764) (lf 95118293049477)) (node (lf 1417261) (lf 1035913683048103964) (lf 8191291221909447508030) (lf 1417261)) (node (lf 1744981) (lf 1080966172667084858) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 1130525561656688652) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6641530511650192507012) (lf 1035951066443415563) (lf 7305793440084505690132) (lf 6641530511650192507012)) (node (lf 974871) (lf 7896125290236420390952) (lf 974871) (lf 974871)) (node (lf 14564384921) (lf 8855401031261475225664) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 1130517866820010022) (lf 3162391) (lf 3162391))) (node (node (lf 1279039888305635340) (lf 837753102030815256) (lf 891797393312579610) (lf 1279039888305635340)) (node (lf 1613893) (lf 918828887084433452) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 8265123241897275113548) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 8191020976244990836744) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3473791) (lf 8781623031379431981064) (lf 872488965)) (node (lf 3288670247) (lf 7527082315773431414812) (lf 7674728331454972461094) (lf 3288670247)) (node (lf 121510062301381) (lf 954862083760619572) (lf 121510062301381) (lf 121510062301381)) (node (lf 876621) (lf 1035951066443448416) (lf 876621) (lf 876621))) (node (node (lf 2214731789) (lf 918839882200645643) (lf 7453340366678639755276) (lf 2214731789)) (node (lf 3288719399) (lf 8043555127638289121320) (lf 8191327254005001420868) (lf 3288719399)) (node (lf 972894631594852500) (lf 8486484160886587736122) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798679) (lf 1130494776001740822) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 702645109585575960) (lf 882787994900365334) (lf 18143619768341)) (node (lf 1414164371814629402) (lf 963862685945610280) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066907) (lf 105561572802624) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 1130514568956166192) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 83569595187224) (lf 8560172040397571784730) (lf 2080595991)) (node (lf 56630687899719) (lf 8855392013067104190508) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 1035940072937799756) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 7231817306008113594376) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 1080947480969019403) (lf 7969660049559096819724) (lf 13221666949)) (node (lf 97318121824421) (lf 864776895194464284) (lf 8560262118987189125158) (lf 97318121824421)) (node (lf 1827015) (lf 8855419039062914973748) (lf 1827015) (lf 1827015)) (node (lf 69826438291503) (lf 1053968765098475622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 126450682888203) (lf 8560199054298754662412) (lf 12013707411)) (node (lf 106114751766697) (lf 8855247895680004816936) (lf 8560226109981379395658) (lf 106114751766697)) (node (lf 119311441748167) (lf 1053944575842664506) (lf 119311441748167) (lf 119311441748167)) (node (lf 2048220) (lf 1130511268944838682) (lf 2048220) (lf 2048220))) (node (node (lf 5972893705) (lf 8043537104443686584344) (lf 7969741119849947774998) (lf 5972893705)) (node (lf 8523341883) (lf 1035920280117870632) (lf 8523341883) (lf 8523341883)) (node (lf 14832803997) (lf 116556688949320) (lf 14832803997) (lf 14832803997)) (node (lf 3326251) (lf 1130517868967493702) (lf 3326251) (lf 3326251))) (node (node (lf 87046201075363972919820304) (lf 954846692342661144) (lf 972881979022753824) (lf 87046201075363972919820304)) (node (lf 44535120453641) (lf 94566456524844) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 8634085149367948017748) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490139) (lf 7305649318299359805448) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92369178402948) (lf 85770362912779) (lf 6272586616372495335436) (lf 92369178402948)) (node (lf 1400875) (lf 954848889621086236) (lf 7305793455477668479024) (lf 1400875)) (node (lf 132506252353741) (lf 1080962875072053300) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 1130517864806744072) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83418980732527781374738436) (lf 116556688949259) (lf 7969687075554907602964) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 864783494143279144) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 918839883811356736) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 138004682096672) (lf 3227913) (lf 3227913))) (node (node (lf 85232590831888008332066826) (lf 8855211858086892765208) (lf 7674737329858134196246) (lf 85232590831888008332066826)) (node (lf 12953567408) (lf 810742497637990444) (lf 12953567408) (lf 12953567408)) (node (lf 15101321431) (lf 131948912345160) (lf 15101321431) (lf 15101321431)) (node (lf 3277113) (lf 5682227753418909384712) (lf 3277113) (lf 3277113))) (node (node (lf 1351717) (lf 1008889887871205400) (lf 6494001601647080685604) (lf 1351717)) (node (lf 99135754527523827993837576) (lf 7527136372163099492404) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498665) (lf 8855419057754612645974) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424615) (lf 7674611221371986198536) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286739) (lf 3473779) (lf 7969885227341442498568) (lf 286739)) (node (lf 1368103) (lf 8855193845887406506012) (lf 8191120071929467584550) (lf 1368103)) (node (lf 44535388921925) (lf 7822338320538517733428) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 8855446081551400173658) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112160656171140) (lf 1080962874132037643) (lf 7453232280287582666764) (lf 112160656171140)) (node (lf 26941055082509) (lf 8634112140179386712092) (lf 8781650082664010203198) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 8633995063081749282874) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 1130493676355878932) (lf 2023603) (lf 2023603))) (node (node (lf 7822230220957683957892) (lf 126450683117579) (lf 8560172037099036901396) (lf 7822230220957683957892)) (node (lf 434217) (lf 8633995053186144632872) (lf 434217) (lf 434217)) (node (lf 15101272217) (lf 8486484164185122619456) (lf 15101272217) (lf 15101272217)) (node (lf 3195163) (lf 1130500274902138922) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230805) (lf 7896071238244798824472) (lf 7010510430214329516058) (lf 121506572230805)) (node (lf 55531042086981) (lf 7896125292435443646508) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 8855419052257054507084) (lf 6913024035) (lf 6913024035)) (node (lf 3162443) (lf 6124994647185017716744) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 756688302966505483) (lf 5534689831825006821388) (lf 1409392645)) (node (lf 7046766631) (lf 810733701544968220) (lf 7453376409769309945894) (lf 7046766631)) (node (lf 990906280989769924) (lf 954862085505450036) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 925741) (lf 8855473106447699329120) (lf 925741) (lf 925741))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 7674728317161321299980) (lf 3288473609)) (node (lf 4228243499) (lf 8633850937998068514856) (lf 8781650085962545086532) (lf 4228243499)) (node (lf 52232775721043) (lf 1008908577824047162) (lf 52232775721043) (lf 52232775721043)) (node (lf 2023639) (lf 1130512368188047382) (lf 2023639) (lf 2023639))) (node (node (lf 2214797335) (lf 8486204919017992585240) (lf 999881586956828694) (lf 2214797335)) (node (lf 105015911276715) (lf 963862687690440744) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 8855491103254022799424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195173) (lf 1130511271360757822) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 83571340017688) (lf 882795691481792544) (lf 6375596055)) (node (lf 12027736550504384708614) (lf 8486466138791496826924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 56631493189671) (lf 8043744303011894837332) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 8191047997842755108872) (lf 3490133) (lf 3490133)))) (node (node (node (lf 188423) (lf 837755296490422283) (lf 675616912067182604) (lf 188423)) (node (lf 128104984289447) (lf 864776897073512476) (lf 7674701312056231444522) (lf 128104984289447)) (node (lf 1712209) (lf 8634085131775761973300) (lf 1712209) (lf 1712209)) (node (lf 13503584176538450182190) (lf 1130484879457419272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14161207443) (lf 981896874993221643) (lf 8781650055176219508748) (lf 14161207443)) (node (lf 105564995944616) (lf 8043618178033072422952) (lf 8560289163674697580624) (lf 105564995944616)) (node (lf 119311441649815) (lf 963875879145504832) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884563509310) (lf 1130525562596212762) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119307280490633) (lf 8633832914803465977880) (lf 8560081966206000955414) (lf 119307280490633)) (node (lf 12886466746) (lf 8634112146776456478760) (lf 12886466746) (lf 12886466746)) (node (lf 53332690034775) (lf 1053959967663112264) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 1130525565817438282) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 8486466127796380549144) (lf 972885277557686304) (lf 2617548835)) (node (lf 48933703852101) (lf 1053936879261270060) (lf 48933703852101) (lf 48933703852101)) (node (lf 127008828350631) (lf 1080980466318475348) (lf 127008828350631) (lf 127008828350631)) (node (lf 3375457) (lf 7010510420318724866056) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11275534473) (lf 92365687947275) (lf 7453178237092054122508) (lf 11275534473)) (node (lf 90068884478223274941366282) (lf 954848891365916700) (lf 7305793463174249873470) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 8043645209526441345082) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 1130484879725854732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626131) (lf 1053959967663112203) (lf 855765297221861396) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 864783495888109608) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 8043735284817523802176) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 1130507971080994852) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 7527082313574408159256) (lf 7674755344256643710998) (lf 120409073885339)) (node (lf 5033730115) (lf 810742499382820908) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 126452293746760) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440955) (lf 7305541231908302716936) (lf 3440955) (lf 3440955))) (node (node (lf 55528894341157) (lf 83571340247064) (lf 7674593222366639472676) (lf 55528894341157)) (node (lf 58829979623499) (lf 8265006135112823734324) (lf 58829979623499) (lf 58829979623499)) (node (lf 57731139051561) (lf 8634085150467459645526) (lf 57731139051561) (lf 57731139051561)) (node (lf 3228009) (lf 7231979435594699227144) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 7674755336560062316552) (lf 1204357)) (node (lf 11275657378) (lf 7527046286976412385308) (lf 7231979452087373643814) (lf 11275657378)) (node (lf 44535388872717) (lf 918833286741590068) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207851638955) (lf 1080983764853358682) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 253969) (lf 918836583665713163) (lf 7010528436916257636364) (lf 253969)) (node (lf 95119232770189) (lf 1053928083168247836) (lf 8191246189211708604484) (lf 95119232770189)) (node (lf 119311307530389) (lf 8634031091878768312378) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859795) (lf 1130507970007253012) (lf 1859795) (lf 1859795))) (node (node (lf 84023517438318590189256710) (lf 1053968763756265483) (lf 8560181044298291658772) (lf 84023517438318590189256710)) (node (lf 335897) (lf 8265096200508301541416) (lf 335897) (lf 335897)) (node (lf 1558297154224275530) (lf 1008911876358930496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3375389) (lf 1130514568553513002) (lf 3375389) (lf 3375389))) (node (node (lf 120956816408724) (lf 8486367048604578218008) (lf 8191120065332397817882) (lf 120956816408724)) (node (lf 116561924366530) (lf 8633995055385167888428) (lf 116561924366530) (lf 116561924366530)) (node (lf 15772442819) (lf 8634085144969901506636) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 7305586267904576503816) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 918817891967762443) (lf 6124985642184786214924) (lf 9463472261)) (node (lf 57727649128485) (lf 810733703289798684) (lf 8560181054193896308774) (lf 57727649128485)) (node (lf 990906280989720716) (lf 8486466143189543338036) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1957999) (lf 1080987064327864416) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 1053947873035026439) (lf 7674737324360576057356) (lf 5436219409)) (node (lf 7449600047) (lf 7527082322370501181480) (lf 8191291226307494019142) (lf 7449600047)) (node (lf 48934106488855) (lf 1035930175722520634) (lf 48934106488855) (lf 48934106488855)) (node (lf 2015464) (lf 1130531059885998102) (lf 2015464) (lf 2015464))) (node (node (lf 18143619751945) (lf 6346436649659320827928) (lf 7305649325995941199894) (lf 18143619751945)) (node (lf 1126004372998078618) (lf 8634058103580927934504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305051) (lf 1035940071326974024) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 1130522266477199422) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777241) (lf 8486421091800106762264) (lf 855777391849848864) (lf 53328528777241)) (node (lf 15503909063) (lf 8634058105779951190060) (lf 15503909063) (lf 15503909063)) (node (lf 108203214782563847118798886) (lf 8855401042256591503444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424599) (lf 882780298318970888) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40134926016521) (lf 954848888546885643) (lf 7305586270103599759372) (lf 40134926016521)) (node (lf 128104447385737) (lf 85768618442780) (lf 8560172049193664806954) (lf 128104447385737)) (node (lf 62128917192777) (lf 1053941275965554740) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268774) (lf 1130493675550572552) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1220629) (lf 1053954470104891403) (lf 7305586274501646270484) (lf 1220629)) (node (lf 1466419) (lf 8633913988392851816488) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 1035933474257174592) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227907) (lf 137999849668640) (lf 3227907) (lf 3227907))) (node (node (lf 118757524684936) (lf 6862963498122637312024) (lf 8191210135125922136086) (lf 118757524684936)) (node (lf 1581121) (lf 1053934680238014504) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 1053962166686400584) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473717) (lf 1130531063778312272) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 981868288362102808) (lf 972886377069330464) (lf 11476967587)) (node (lf 48933166948361) (lf 7527109350565335220276) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394310) (lf 1035944470984310868) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795)))) (node (node (node (lf 352267) (lf 864785690750451723) (lf 8781343810401557757964) (lf 352267)) (node (lf 129204227498147) (lf 8855401011470265925660) (lf 8560172060188781084734) (lf 129204227498147)) (node (lf 14295916739) (lf 8633941019886220738618) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367650955440) (lf 1130493675819008012) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108525703317) (lf 119853479051271) (lf 1044916484389994516) (lf 117108525703317)) (node (lf 99517749035156) (lf 981877083783888936) (lf 99517749035156) (lf 99517749035156)) (node (lf 48933972287513) (lf 8634031095177303195712) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 1130525563267301412) (lf 3211535) (lf 3211535))) (node (node (lf 981886983818403986) (lf 810731502521712664) (lf 8781587010278994346006) (lf 981886983818403986)) (node (lf 14161584323) (lf 8633913990591875072044) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 8043735291414593568844) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277119) (lf 8781280757807751200776) (lf 3277119) (lf 3277119))) (node (node (lf 99517145063587) (lf 1080947481909264408) (lf 8560081973902582349860) (lf 99517145063587)) (node (lf 12175328519691929477130) (lf 8855301945472603127860) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 13282160193960214593576) (lf 1053959967663226966) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457387) (lf 8191210127429340741640) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 8191291192222633558024) (lf 1597587)) (node (lf 1384489) (lf 8486276978811053899804) (lf 8191210143922015158310) (lf 1384489)) (node (lf 114912724082829) (lf 918833288486420532) (lf 114912724082829) (lf 114912724082829)) (node (lf 1126029114627145898) (lf 1035947769519194202) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 385031) (lf 1008908577555300359) (lf 8781415867995595816972) (lf 385031)) (node (lf 96768634470540) (lf 774711499716657192) (lf 8560199085085080240196) (lf 96768634470540)) (node (lf 119311307415701) (lf 8855401027962940342330) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 1130534358286712852) (lf 2023543) (lf 2023543))) (node (node (lf 117657945956498) (lf 131949851967499) (lf 7305604289999667413014) (lf 117657945956498)) (node (lf 1405158271601672216) (lf 8855392010868080934952) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 12765570287405265141786) (lf 1008911878103760960) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 1130531061228175402) (lf 3522845) (lf 3522845))) (node (node (lf 2214846491) (lf 918817891968155672) (lf 8560081968405024210970) (lf 2214846491)) (node (lf 954875284410613892) (lf 8043735273822407524396) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778806309) (lf 1080976068271964236) (lf 6778806309) (lf 6778806309)) (node (lf 3211601) (lf 8191029983444245594120) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 1008889885857349639) (lf 7231790286609372577804) (lf 10000375941)) (node (lf 3288670217) (lf 8264979100320919928860) (lf 7969930279830390702118) (lf 3288670217)) (node (lf 1958097) (lf 8265123228703135580212) (lf 1958097) (lf 1958097)) (node (lf 69826572574823) (lf 1080992560946430052) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 105561572507659) (lf 8781541968785162420236) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 8264952085320225423400) (lf 8781623065464292442182) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 8634112156672061128762) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 1130494776270176282) (lf 2056427) (lf 2056427))) (node (node (lf 5972893717) (lf 756688305114120216) (lf 7010510428015306260502) (lf 5972893717)) (node (lf 1564735) (lf 8486511172588747358248) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1008922871206674504) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 1130512371275055172) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 954846690597830680) (lf 1044931877552914464) (lf 53330676293657)) (node (lf 57729259987013) (lf 8855446056262632734764) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608643271) (lf 8634058127770183745620) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359067) (lf 999873890375434248) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760605864921497911300) (lf 1008892084880637963) (lf 8559964867118130970636) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 8265060165114212745244) (lf 7231979457584931782704) (lf 8560081976655523119240)) (node (lf 12396716473473078755344) (lf 8855473082258443518004) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856913457) (lf 1130507969201946632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 981901273039798283) (lf 6051225691885624573972) (lf 46732801155093)) (node (lf 12550840499) (lf 7822284270745919422504) (lf 12550840499) (lf 12550840499)) (node (lf 9076798002144061571222) (lf 7822338327135587500096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 138001997414432) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 7822194189957278826520) (lf 7674728322658879438870) (lf 50031738724379)) (node (lf 4362477601) (lf 7822230229749414133804) (lf 4362477601) (lf 4362477601)) (node (lf 12913288357932669026334) (lf 1053965465221333064) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3522871) (lf 1130534363252768862) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1008889886126374936) (lf 999913472794427424) (lf 12013854883)) (node (lf 57729796874249) (lf 837768493448773684) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 8265123247394833252438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457381) (lf 8781397851398063046664) (lf 3457381) (lf 3457381)))) (node (node (node (lf 80999653353768227677749252) (lf 94566456066059) (lf 855760899175350284) (lf 80999653353768227677749252)) (node (lf 128654404575394) (lf 8634058096983858167836) (lf 8191246185913173721150) (lf 128654404575394)) (node (lf 14430134419) (lf 1008908577555415098) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 1130507969470382092) (lf 974899) (lf 974899))) (node (node (lf 99516339626117) (lf 1053962166686400523) (lf 7010528441314304147476) (lf 99516339626117)) (node (lf 417815) (lf 1053934678895558696) (lf 417815) (lf 417815)) (node (lf 14564384981) (lf 8265105220901695832128) (lf 14564384981) (lf 14564384981)) (node (lf 3326223) (lf 1130507971215212582) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 810731504266543128) (lf 738675003700281370) (lf 18143888236557)) (node (lf 15235342531) (lf 8043645201829859950636) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095064) (lf 8855392030659290234956) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162439) (lf 7010429355525432049672) (lf 3162439) (lf 3162439))) (node (node (lf 99517145063557) (lf 756690504137375772) (lf 8191237164420267802660) (lf 99517145063557)) (node (lf 120410282221763) (lf 963869282075738164) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145129) (lf 8855473100950141190230) (lf 16175145129) (lf 16175145129)) (node (lf 3285391) (lf 7453367386077380771848) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 8781532959386884407304) (lf 155659)) (node (lf 810740302977712260) (lf 756690506016423964) (lf 8560226089090658467876) (lf 810740302977712260)) (node (lf 129207314768067) (lf 1053941275965325364) (lf 129207314768067) (lf 129207314768067)) (node (lf 7449960491) (lf 1008926170010091610) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835717) (lf 963869282075574283) (lf 972854491231813644) (lf 112711552835717)) (node (lf 26941055131685) (lf 1053928081826021404) (lf 8560226103384309628990) (lf 26941055131685)) (node (lf 48933972254741) (lf 102263037689914) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 1130534357749841932) (lf 2056439) (lf 2056439))) (node (node (lf 7822122132367603810436) (lf 1053965465221333003) (lf 7674728321559367811092) (lf 7822122132367603810436)) (node (lf 4228177943) (lf 8043699242826365239336) (lf 4228177943) (lf 4228177943)) (node (lf 15101272277) (lf 963875881829974080) (lf 15101272277) (lf 15101272277)) (node (lf 3227927) (lf 1130522264866586662) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 864774696171208728) (lf 936833390257373210) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 94564711465004) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 981896875664425036) (lf 6913040483) (lf 6913040483)) (node (lf 3342663) (lf 5682272789415183171592) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 8560289124092278980616) (lf 1409359877)) (node (lf 26940786663433) (lf 7822230220953321111580) (lf 7969876236634862157862) (lf 26940786663433)) (node (lf 114912724033677) (lf 8486457135990288580660) (lf 114912724033677) (lf 114912724033677)) (node (lf 876589) (lf 1053965465221365856) (lf 876589) (lf 876589))) (node (node (lf 3288473613) (lf 954868679756480523) (lf 8191210129628363997196) (lf 3288473613)) (node (lf 4228259887) (lf 8264916056523206393896) (lf 8560262135479863541828) (lf 4228259887)) (node (lf 990909030104334484) (lf 8634058113476532584506) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974951) (lf 1130496975025029142) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 7526974227183351070744) (lf 891795194289324054) (lf 13745439023113)) (node (lf 1414164371814563866) (lf 8486466136592473571368) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245001371) (lf 8634112159970596012096) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293473) (lf 1130517867491098672) (lf 3293473) (lf 3293473))) (node (node (lf 4228112411) (lf 1035911484024619032) (lf 8191291202118238208026) (lf 4228112411)) (node (lf 12027664485213765386246) (lf 954857687458938924) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 61029942616135) (lf 8855491109851092566092) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 7305604282303086018568) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 83571339624459) (lf 8191020978444014092300) (lf 13221798021)) (node (lf 92919941079177) (lf 7896071240443822080028) (lf 8560289140584953397286) (lf 92919941079177)) (node (lf 1958087) (lf 981883683269722164) (lf 1958087) (lf 1958087)) (node (lf 13503521126143666995246) (lf 1080990362862747750) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 8456306699) (lf 8781559983183671934988) (lf 14161191059)) (node (lf 132503030833321) (lf 810740300359565352) (lf 8191327260602071187536) (lf 132503030833321)) (node (lf 119311441748119) (lf 1080966173606936634) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826438225983) (lf 1130512368456482842) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84122774184073) (lf 8264898033328603856920) (lf 8191102048734865047574) (lf 84122774184073)) (node (lf 69823216705583) (lf 1053934678895788072) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832738461) (lf 981902372551442504) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 1130525565549002822) (lf 3178801) (lf 3178801))) (node (node (lf 87046201075363972919787536) (lf 8043744270026546003992) (lf 999903577189629984) (lf 87046201075363972919787536)) (node (lf 57730333745223) (lf 8855473077860397006892) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805324288167) (lf 8855446078252865290324) (lf 135805324288167) (lf 135805324288167)) (node (lf 3539291) (lf 8560027915313891016712) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10201669764) (lf 774711497837576203) (lf 7010456379322219577356) (lf 10201669764)) (node (lf 58827831877675) (lf 8486457122796149047324) (lf 7969876242132420296752) (lf 58827831877675)) (node (lf 131956429430988) (lf 864793387868880954) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074449) (lf 1130525561388253192) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86321931657363) (lf 981902372551442443) (lf 8559982885914686996500) (lf 86321931657363)) (node (lf 1482805) (lf 8486367057400671240232) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 8633995066380284166208) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260681) (lf 1130494776941264932) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897477251082) (lf 774702707247513624) (lf 7969885235038023893014) (lf 85232590957989897477251082)) (node (lf 1581232) (lf 8486313016404165951532) (lf 1581232) (lf 1581232)) (node (lf 123160269373654) (lf 8456536136) (lf 123160269373654) (lf 123160269373654)) (node (lf 3309881) (lf 630578716770140168) (lf 3309881) (lf 3309881))) (node (node (lf 29140078370853) (lf 1035911484024848408) (lf 7010510435711887654948) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 7822284277342989189172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454243913) (lf 981902374967394390) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457383) (lf 8560054936911655288840) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 8191246156226359771144) (lf 548883)) (node (lf 6912548903) (lf 756690507761254428) (lf 8560054953404329705510) (lf 6912548903)) (node (lf 5436448843) (lf 7896125296833490157620) (lf 5436448843) (lf 5436448843)) (node (lf 13355938164155175485482) (lf 1008926171754922074) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112161729912964) (lf 98964502642699) (lf 7674593209172499939340) (lf 112161729912964)) (node (lf 3288703013) (lf 8855473069064303984668) (lf 8781695118660283990078) (lf 3288703013)) (node (lf 1531272257522401300) (lf 8855355991966666555450) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056419) (lf 1130494775867523092) (lf 2056419) (lf 2056419))) (node (node (lf 7822230220957885309060) (lf 128649974808587) (lf 8781532965983954173972) (lf 7822230220957885309060)) (node (lf 434201) (lf 8855355982071061905448) (lf 434201) (lf 434201)) (node (lf 1008925627905638552) (lf 8634058116775067467840) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244315) (lf 1130507971483648042) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 8043645190834743672856) (lf 8560036932408750424090) (lf 121506572230797)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 981896877409255500) (lf 15772475619) (lf 15772475619)) (node (lf 3195211) (lf 6493929528659879837704) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 774702701744422923) (lf 5682263784414951669772) (lf 2483134469)) (node (lf 57727112241161) (lf 8486313007608072929308) (lf 7674737338654227218470) (lf 57727112241161)) (node (lf 936861435992506508) (lf 8043744285419708792884) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 827469) (lf 1035951068054077536) (lf 827469) (lf 827469))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 7969876222341210996748) (lf 5435957257)) (node (lf 7449468971) (lf 8855211866882985787432) (lf 8781695121958818873412) (lf 7449468971)) (node (lf 48934106587159) (lf 8486511182484352008250) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 1130514567211335702) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233367) (lf 8633778871607937433624) (lf 1044917583901622294) (lf 48930482233367)) (node (lf 105015911211163) (lf 8265123222106065813544) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 1053947874377547840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309861) (lf 1130512370872401982) (lf 3309861) (lf 3309861))) (node (node (lf 6375858207) (lf 8043699234030272217112) (lf 855775192826560544) (lf 6375858207)) (node (lf 14430036163) (lf 8855401020266358947884) (lf 14430036163) (lf 14430036163)) (node (lf 61029808136231) (lf 8265105231896812109908) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 8559982879317617229832) (lf 3539285) (lf 3539285)))) (node (node (node (lf 319495) (lf 864776894657298443) (lf 6272568601973985820684) (lf 319495)) (node (lf 128104447402121) (lf 8633941003393546321948) (lf 8191210146121038413866) (lf 128104447402121)) (node (lf 53331750395977) (lf 8855446060660679245876) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090855) (lf 1130485978969063432) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013756563) (lf 1008918473160097803) (lf 675621310113693716) (lf 12013756563)) (node (lf 131953275011240) (lf 8264979106917989695528) (lf 8781650092559614853200) (lf 131953275011240)) (node (lf 135804250415255) (lf 981890277923422272) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162371) (lf 1130531060154433562) (lf 3162371) (lf 3162371))) (node (node (lf 84122707067016) (lf 8855193843688383250456) (lf 7231979443291280621590) (lf 84122707067016)) (node (lf 12886466746) (lf 8855473075661373751336) (lf 12886466746) (lf 12886466746)) (node (lf 69825498701915) (lf 1080981565829988424) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326257) (lf 1130531063375659082) (lf 3326257) (lf 3326257))) (node (node (lf 2885984291) (lf 8855401009271242670104) (lf 999906875724562464) (lf 2885984291)) (node (lf 57729796874309) (lf 1080958477025542188) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805726941351) (lf 116556689080404) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408225) (lf 7231871349203642138632) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92369178402948) (lf 1080956277062172679) (lf 7969687071156861091852) (lf 92369178402948)) (node (lf 90068884532267570048622602) (lf 8043744272225569259548) (lf 7674728344649111994430) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 8265006138411358617658) (lf 6107619411) (lf 6107619411)) (node (lf 132507124957392) (lf 1130485979237498892) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 117110136283283) (lf 1080981565829988363) (lf 882786895388737556) (lf 117110136283283)) (node (lf 99517816152213) (lf 918826688061177896) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106505241) (lf 8265096213702441074752) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 1130512369127571492) (lf 3195149) (lf 3195149))) (node (node (lf 102265051635858) (lf 7822230218754297856024) (lf 7969930271034297679894) (lf 102265051635858)) (node (lf 5033746499) (lf 7084387488397454164012) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 1080992560946430024) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473723) (lf 7453115184498247565320) (lf 3473723) (lf 3473723))) (node (node (lf 88253503491431971867082756) (lf 8634112137980363456536) (lf 7969741127546529169444) (lf 88253503491431971867082756)) (node (lf 58829979607107) (lf 864790091213045812) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129453998121) (lf 8855446079352376918102) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309929) (lf 7305766411889671651336) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 8191264170624869285896) (lf 1335429)) (node (lf 126455112851618) (lf 7822194192156302082076) (lf 7305766428382346068006) (lf 126455112851618)) (node (lf 12248998395249496195084) (lf 8486421107193269551156) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1126030764498763978) (lf 119855223963738) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 385041) (lf 954865381221548043) (lf 7305676342096147333132) (lf 385041)) (node (lf 97318390243469) (lf 1080949680932519964) (lf 8560181070686570725444) (lf 97318390243469)) (node (lf 121510330785989) (lf 954865384040333370) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 1130512368053829652) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 126452293746699) (lf 7969930269934786052116) (lf 118207768879251)) (node (lf 4362510377) (lf 954855486690852904) (lf 4362510377) (lf 4362510377)) (node (lf 1558297154224275482) (lf 8486511185782886891584) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391773) (lf 1130517867088445482) (lf 3391773) (lf 3391773))) (node (node (lf 120956816408716) (lf 8633941001194523066392) (lf 8781415875692177211418) (lf 120956816408716)) (node (lf 954875284410613892) (lf 8855355984270085161004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 8855446073854818779212) (lf 15772442787) (lf 15772442787)) (node (lf 3440973) (lf 7453160220494521352200) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 954846689523597323) (lf 6272559594774731063308) (lf 10000343173)) (node (lf 2751766537) (lf 7084387479601361141788) (lf 8781541983078813581350) (lf 2751766537)) (node (lf 1712331) (lf 8634040095779488186420) (lf 1712331) (lf 1712331)) (node (lf 62129856929895) (lf 1053968763756265572) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 1053947873035026443) (lf 7969885229540465754124) (lf 1204243)) (node (lf 1450033) (lf 7822230227550390878248) (lf 8560226107782356140102) (lf 1450033)) (node (lf 52232641470535) (lf 1053944574500438074) (lf 52232641470535) (lf 52232641470535)) (node (lf 2015448) (lf 1130534358420930582) (lf 2015448) (lf 2015448))) (node (node (lf 2214797333) (lf 6641584554839210524696) (lf 7674584207470803320854) (lf 2214797333)) (node (lf 1126004372998013082) (lf 8855419032465845207080) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14832853205) (lf 1053954470104891464) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 1130525565012131902) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 8855355973274968883224) (lf 891809487940616224) (lf 53328528777233)) (node (lf 126458200121538) (lf 8855419034664868462636) (lf 126458200121538) (lf 126458200121538)) (node (lf 108203214755541699262988326) (lf 963886876946251860) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473751) (lf 891787497707929608) (lf 3473751) (lf 3473751)))) (node (node (node (lf 40134926082057) (lf 963856087935844363) (lf 7453160222693544607756) (lf 40134926082057)) (node (lf 128104984289417) (lf 1035913683047874588) (lf 7969885246033140170794) (lf 128104984289417)) (node (lf 53331750363153) (lf 1080962874132430900) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 1130494775062216712) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122323) (lf 1080976068271767563) (lf 7674521155976508391444) (lf 46732801122323)) (node (lf 434227) (lf 8855274917277769089064) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 1053947873035092032) (lf 122609976533143) (lf 122609976533143)) (node (lf 3252619) (lf 138000118136864) (lf 3252619) (lf 3252619))) (node (node (lf 118757524668552) (lf 7084324427007554584600) (lf 8560145016600784257046) (lf 118757524668552)) (node (lf 4362592305) (lf 1080956278002286632) (lf 4362592305) (lf 4362592305)) (node (lf 69825364451415) (lf 1080983764853276744) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 1130534362313244752) (lf 3506485) (lf 3506485))) (node (node (lf 12013838499) (lf 8486484142194890063896) (lf 999907975236206624) (lf 12013838499)) (node (lf 57729259970569) (lf 7822257255745224917044) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394278) (lf 8855491114249139077204) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3539297) (lf 7969741112153366380552) (lf 3539297) (lf 3539297)))) (node (node (node (lf 614411) (lf 918828887084204043) (lf 738667307118886924) (lf 614411)) (node (lf 129205167038635) (lf 8265123215508996046876) (lf 8781532989073698357310) (lf 129205167038635)) (node (lf 14295916691) (lf 8855301948771138011194) (lf 14295916691) (lf 14295916691)) (node (lf 132506722107568) (lf 1130494775330652172) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 99516071190661) (lf 119853479051275) (lf 7969732111551181389844) (lf 99516071190661)) (node (lf 12148048020) (lf 1008898681950765096) (lf 12148048020) (lf 12148048020)) (node (lf 53332287234073) (lf 8855392024062220468288) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244303) (lf 1130534359360454692) (lf 3244303) (lf 3244303))) (node (node (lf 119859250946194) (lf 8486313005409049673752) (lf 8560262110191096102934) (lf 119859250946194)) (node (lf 15235326147) (lf 864785691287486508) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 954875277900152908) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499043) (lf 6346436651858344083484) (lf 7305793448880598712356) (lf 99517413499043)) (node (lf 12175328519691862294538) (lf 864790092957876276) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175145191) (lf 1080981565830103126) (lf 16175145191) (lf 16175145191)) (node (lf 3506539) (lf 8560145008904202862600) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 8560226073697495678984) (lf 1597603)) (node (lf 26940786663461) (lf 8633850931400998748188) (lf 8560145025396877279270) (lf 26940786663461)) (node (lf 121509793849541) (lf 7896161325630509187124) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224444022773874507946) (lf 8855491117547673960538) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 385055) (lf 102261292744715) (lf 7674638245168773726220) (lf 385055)) (node (lf 95119165653132) (lf 7527046293573482151976) (lf 7969930296323065118788) (lf 95119165653132)) (node (lf 121510330671253) (lf 963872583295090746) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 1130488178931875862) (lf 8523800679) (lf 8523800679))) (node (node (lf 14362542231) (lf 6198808653873847435288) (lf 747680004065984534) (lf 14362542231)) (node (lf 1531963) (lf 954855488435683368) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 1035933474257403968) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 1130534359763107882) (lf 3178785) (lf 3178785))) (node (node (lf 2214846487) (lf 954846689523990552) (lf 7453340374375221149722) (lf 2214846487)) (node (lf 116561924366468) (lf 954857685714108460) (lf 116561924366468) (lf 116561924366468)) (node (lf 57731139018789) (lf 112158642569292) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244369) (lf 8559964864919107715080) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074117765) (lf 1008889885857349643) (lf 7305577262904345001996) (lf 11074117765)) (node (lf 7046832169) (lf 837755299309240348) (lf 8191291208715307974694) (lf 7046832169)) (node (lf 1663175) (lf 981883681524891700) (lf 1663175) (lf 1663175)) (node (lf 62129856897071) (lf 128651317035108) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 82814444134824463330082835) (lf 119852807815179) (lf 7674755338759085572108) (lf 82814444134824463330082835)) (node (lf 91882494649641645491191824) (lf 810740298614734888) (lf 8560289158177139441734) (lf 91882494649641645491191824)) (node (lf 103367511405016791359471638) (lf 8855473085556978401338) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056411) (lf 1130496975293464602) (lf 2056411) (lf 2056411))) (node (node (lf 2214797321) (lf 7527028270378879615000) (lf 7231871356900223533078) (lf 2214797321)) (node (lf 4362592315) (lf 8634085125178692206632) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 116554944118856) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 1130525565414785092) (lf 3195179) (lf 3195179))) (node (node (lf 87045020344130017658339344) (lf 8486457120597125791768) (lf 882809985133166624) (lf 87045020344130017658339344)) (node (lf 40136939708425) (lf 1035922479141126188) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643239) (lf 8855419056655101018196) (lf 128108608643239) (lf 128108608643239)) (node (lf 3391835) (lf 1044909887320227848) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605869319544422404) (lf 85768618082315) (lf 8781325796003048243212) (lf 79791760605869319544422404)) (node (lf 1044928033423917192) (lf 918820092602056732) (lf 7305766433879904206896) (lf 1044928033423917192)) (node (lf 12396716473473078722576) (lf 1035926878798266420) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856716849) (lf 1130511267736879112) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801187861) (lf 116554944118795) (lf 6125012668180596998164) (lf 46732801187861)) (node (lf 12148170915) (lf 7896071247040891846696) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 7896125303430559924288) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 138002265882656) (lf 3547567) (lf 3547567))) (node (node (lf 50031738740763) (lf 8043555118842196099096) (lf 7969876227838769135638) (lf 50031738740763)) (node (lf 12953567408) (lf 7896017206044386557996) (lf 12953567408) (lf 12953567408)) (node (lf 12913288357932668993566) (lf 1080987063388209224) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3178809) (lf 1130534363923857512) (lf 3178809) (lf 3178809))) (node (node (lf 15235080355) (lf 8486511163792654336024) (lf 1044949469739221024) (lf 15235080355)) (node (lf 57730333745161) (lf 8633913994989921583156) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 981902373222563926) (lf 1908841) (lf 1908841)) (node (lf 3506533) (lf 7231889363602151653384) (lf 3506533) (lf 3506533)))) (node (node (node (lf 81000833945388945089052676) (lf 864790088797028363) (lf 882782497342226444) (lf 81000833945388945089052676)) (node (lf 128655344107691) (lf 1008892085149630492) (lf 8560181067388035842110) (lf 128655344107691)) (node (lf 14698569923) (lf 102261292859450) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 1130512367516958732) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 1080983764853276683) (lf 7969786154746709934100) (lf 117108525670533)) (node (lf 516135) (lf 1080956277062434856) (lf 516135) (lf 516135)) (node (lf 119311441764505) (lf 963875880085143616) (lf 119311441764505) (lf 119311441764505)) (node (lf 3522835) (lf 1130511269750145062) (lf 3522835) (lf 3522835))) (node (node (lf 15944730714125) (lf 7084387477402337886232) (lf 747682203089240090) (lf 15944730714125)) (node (lf 14161633475) (lf 864785693166534700) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095056) (lf 8043744298613848326220) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211591) (lf 7305577260705321746440) (lf 3211591) (lf 3211591))) (node (node (lf 99517413499013) (lf 7822176177757792567324) (lf 8781532974780047196196) (lf 99517413499013)) (node (lf 129206375243971) (lf 981883680853655604) (lf 129206375243971) (lf 129206375243971)) (node (lf 131957033582760) (lf 1035945570495938646) (lf 131957033582760) (lf 131957033582760)) (node (lf 3309935) (lf 7674728314962298044424) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p38813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1af43609443284a34bc7615425a6ce4be6a19938525f25094761943b058a34baa1dd4251d864be435e8345179934be35e833f068a34baa12d38106c61a1c97c86bd287634bc1a294251d5550ee97c833f1d561a1ca12c303287e3bf297cc6930d7a1b0497c8b75058a31d4a12943b27020d0c755830306163bf45ef824505e150eea248ec2a8674e14a1994411d861af43608693289231d4a1d8ebb05e250f45ef544986864be2a20d2f90d261a1c35e86c127020d8c63a83431d560c2c1818bdf1dfa5104178544386ae31d2a1bc6a10aa21b32a19d437288650cc9c29447a70251161818eaaa8674e143438efd286651047765433a7024e1475582850d261af436081e505e209fc76d8f0f025a0a1c1458f211cfa092ca19814f1d2a0bac4bc5443a86e1b041a98ec2a883092435a543f849a1ad2a1ec6bd03da0d8c690543b867a0d84122943985fe3af2a1bc33d0d7a0d1419f83631a5d50ce35f86c1286550d635f86c1004a009c73e8e952867030c0c58174a8630b6c1a283249d1704ac0938e8aa85f1dcc3bc87c70a2d50b675f860d1d9150ae9768e50a8530adc9b3542786de004aa12c6c10699508e01b806aa843030c9b14e89a8423a24736817b1ce13a260c0817d1d1150867458eb902fe39ca746ce8d024a3a8a9dfc6bd0caa195c9df541f9dae06740cf8ebf27023a9aa0ec6f901414e7e050939f0e7d505e40b873ca81b505ca068e78a62700e4989541b9e2a10fc789541990261cd2a0bc28d05123ba2a0ac7230dcb204c37254139cc610fc730540b809e089ca0554118c1a3c0aa07c0b501411da640f87689bf712e46fd47498e7e1d2415e540d850e39d2a05c02700b1502678185af1e85501e40c86eea80b4ddc15e54039d7a3b242d7843f1d8d4e2e7a284451ea51f66342938b0fb1500601f808aa7ff1df49f853fd90321cfa9fdc04f27bd4fe631c8e1ca7ef1bcc40b86eca7eb010404753f3814e0a3415e53f1806a022a9f7ca1d145e07b454253bd8d821af4660863919794e5636086bf1c3632fc0ae8a8e8efb1b0c9ca87398d8600d401b81988da3009436c805d04221b8400886d10efa0ea2398c7870db7028436d86fc8db31cc439c86d10db21b843c293bca7db1bdc05053b9a7720aa436086bf27763afc7898f171cb2197c70d8cbf02be1b5e05086f30dee1b4436b86e10f024ef69de805ca7d70dac9f4c0a107521bdc9f3c8130f014f9614a827ea7c71ce43e58784a7c3013c0288f00a7bf074410853dd81663b629edc0ab1db14f660918066a7af0dbc25c83aca7ab006c14153d39e4a10fc79153d1887e3d1a9e7c03925e14f0605a93c0a77f4efc05053cd8dde1d2640c8748a797204c38353c98d7a34c469686431a514f1e058835d26f14f161ae8ee2a7871c1c40986f6a783028432f93bf8df60afc3a6c6d90e994ef600283a8a77701cc03a8ebea77302d40568e648e0b205c38253b780b202849bed37d0dc11c463fe8710a76b1b0435e93b383b60a0a9d8c2c500d14ebe10e8214a71f4e3c39853ad902e1cc29b3c6c126cd4eae40c870ca7531b0435e829d274f0a849d2c1d505054e86205843f084210747a48f411eae0dac1dc93a108823d729d1c8170ef94e8602881a901421bcc37b86d10dae1e6c3c084590a9a0e9a9cfc8190de94e76360834f06aa4e6e0df939981424e5e9be871ea72b06540a38066a72700d403453918d821afc0b9538f902e1b829c6c1bf01c61c0639088190e014e2e40f8806a7131b6439c47f190361fc29c3c0b3037d4e163608352a7071ce405086d90df54e0636086bf26fd082e36086bd04fd080e101801704154dfe0648176a6fb205c379537b816a4de615d93778e8e4dd636886f301414dce1298366a6e305e40bd817d1d3a3a1c9b7c03d01154db67a4843f1ea14dae0e98214a6d31a1c35a4803893a042a36ec6dd10054d9e1b3834ea6cb00ec03453638d821afc0bb475d8a86128236fc6df0eb94d8627e86b6a6bf07740ef869aa6bb17ec35a535b836a15d29acc15d03054d5e2fe82cca6ab1a941d284baa6a715d423587d126a31ea4245534f8d5a4d3628286b6a6971a8c366534981e64d1e16e82f2a68b15cc9a1c7a710361f3a9a0c47109fe151407a84a2a67f0b7499ec0fb05e54cee236848aa67311ac24553378a721b12405c80b0d094cd638c87a9902a1ea23dec7bd103e1c52999c5f726631aac35a532f8f8a1f543b8532d8f4a4cae40f87bc8d6717dc359532989764c9e3d287b1903e1ec23a9c8150ea54c9635484ed2647044c25e53218a721004216531f89ce4c762358488a63742bc1469266a6330ce498bc1d504f94c561288064a62709540355311a62247541e191daa6230f641e391d2a61f4c3c80d83c320194c3e985901f078e402a986c8170e8d0ce63608338a6170f641e09010a6131ff4384530785ba0bc20ebc1d703b21a6a982c6ad0acd4c0e29f8430a6031aac35c52ff803a0dd41bb810d05de1a6a97ec0c1020d4bee29f8434a5f31af43608cc4a5ef17fc97ac6ab0d6d4bce1288068a5e3095403452ef81d207dc01052ed9cc6144c73352eb8d224ba62a386c4a5cf076c13d47db90361f6a972c53f0d894b8e2e892da903b207c40e52e181a205c296fc47508ee008296ec2db067e0c8a96dc1db04354b662a692d788de145296ac3a507c1) (ReplayFast.packedGroup 6 0x541c78a82af01421be43fe877529e2144c7a882af1e9606a419086c706920d54a85950d0ce619bc126944aaa1b1b04663865f0cb63c947a7824d05a5542e289950985fe3c0aa83c1610a263d440d4807300961af436093b505063c0c00d81d505663bc4050822300521bcc40b86e100b2048c08c835329a60c1c7984161888610f40b054a9815a52a2a74c04b06de53a2a82c04b29d30f141d44161a9d23d347a981612a074e1479b4161a9d2111c7a383c506de02bc0b0807300961af40d394e51e360ab405086f30dea1bdc40b881910261e6c39f87810752169432a865708b6102c1f6840d082209bc79f8e8527eb0a149fa54e580961af436093b505063c240ea82b129ca3bd2a71d4e3014153ee3cd845aa9df089c9c154eb8c4e09c2a74d4e90a26110ca7754e9887a110ca7482ad29f6144c0d4816100e6012ca698f4b017a02bc05086f30dea1bdc40b881910261b843cd870d0e7e1e040b18f4b015e111c7a183c5296a53ac13554fb887a53eaa80ce81053a53fe1448b6ea9f70584a7482ad088653eaa7ec0af00960f1422f854d075553ee03985131e9602bc0d4804b01421bdc40987810dea206439f870d0de6205c3cd86e1088e3d0c1e294b504d653ac0b180b7001e00041d3805b29f312aca7bc123023552d602581cb0022000c0e883a900ba52d478154eb82f21b0c14294eb01160244020842ca9d73d2c36186c108623a0403d8c910a9e11629b7c17902f605f474c936f1d0153a628981a900e6110ca13d4e729d505860af816129d21b04a1394f4a9d3110ca74851329dd53d61a98f36a84f01cc35e86c106423c6c9da844305063c247a681cb03aa0ac477a8029284e53ce21e8f52a84f012c05780a10dea206422386d3284e3d1aa78c353299d53be36094ed86a63cc2a74c51329d2110ca75c4471e8553a6190815f087a144c039844329cf012c35e86c11dbe3c547a580ab276a0a0c1e28f0303aa0ac477894e58142088c01494e38dee1b9402e54e19eba12e475b54df8d221a1c1d084e10d7e3c3c7538f1b1e3e12e43638de6a9bb10dc7a954ab8d8252aaa6dc4371ead536678d8f170a2610dc78a54d78d8e181471046fd8dfa0282a6ac321295f1834a5694aea9a73acc2898eaea9a3204c36a54cba8fa532aa67cf2f1e6e10fc2898f30a99b506c2898f1aa9973c3c1578f3aa8934eec35f86c1299632ac0b480bd2891532ea3683211d4e3c6c36384b90ac15326126866ea98f3b5c0bd8e90a98b0f14093805aa987102c22c54c1824e0452a5fc04b02560452a5ec05d0b4a087410c54b38096005c01194b2a97727cca168ed0a9733a047438513296f18341fb547d855a51f2a5ac21d28ed52ce02e821d042d52c61568ed6a95f09bc31983f2a95b0ab4190800f002205a41f78270a95712e43638c9ea95309041e586d780961b5a5b7c35b06422dbaa53d47f054e3c3aa52c0a1280a1bcc40b874728f63c3c1438eeca947028437988170e8e0d7416054a1a7763afc0e89382a93f05f42b78a04a93b527415982b51df9527678582b11e754f469e88f4ca9370d6c68954998d7e3c3c78a86c70a263872a4ac60d2929525e3068ca6a7074e0c108549584da18cc1fa549384560842404c81b10121a12a48c1d106420a14135548f8cda0b4aa46c6bf0d820cfc1a18caaa9171afc3608d13068a31b2a44c04b044600a402c54878dca1d2aa42c4ab0ad2159aa41cf1f28be3bdaa00d4011d81520636186870d2201d403b8ed71e2a506c21f8437097213842bf8f170ade23a2a3fc2ad05463c82a3ec2b51e3d51ee1ad82c0a8f30c0479854778b4a085aa3ac56f08bd4e5e0509397038d51ce14282cca8e33c841838ea89a5f34bc63a47438f961d0a9d2c6690ca93bae35e86c11dd64e94786546da8da3b42a2fc1d528bd51be264811aa8db0c8478f546b840e075414e47878eee1e1aa34c6bd0d820a4c13f5467a7ee0282a32c81928c71bd405054619e1a0c84790545f8d7a1b041488280a8bb50540df545b8096028c03e805b28b31b94378545788de153428b54558a9a38aaa29c8210ed7206c3b55451806e01a2a27c025005239c4a00cebb052e0b324e0c29728011b6e36d87a2925f24bc06c80dd14d124be4e080df125d512675986c71d6d510e1e2937d81424df402d543b802a00d40cd817493e727cc697943d261b0cf41b149f3a8761b044f9944d069a3b0c35e930d0d7e1a4c36083152886265ca2482f2a89b4e141b1544b8b920862a24c0e901e605d2a21d30d0d7e1a1c35e8315061a25e462186b70a0a143461b8c4d08de155ca1b94418a2e380e41087bf90361efa4f9c6bd0d7e388498686930d0e1b0418a830d0d6e27cc63185050a1a0bcc70185671c6603a4079854d02ea3b32a1dc3112619509637d80a0a69b3b0c9c08eaaa61b1af4360930d15aa2d549a6833d068250929a6d385269950ce3dc87d5104d1e9e40d87a6a69b4d3476d542586c62ba29a6cec327021af4360930d15aa2d54a1886bd16aa3aac35f8b350d0e1dcc3bc8829025a25349a58557269a2ca2986d43325f25094a1d9381261a3aac76d819f009a3c8435f86c102ee006ca208f0f054601d49e354418d7a1b04141530da61a34be1aa8d2f28914c361b0943c8e7b1cf498682baa87b1af43608d2f18e950ee97c942506c24be476094251d86)) (q (ReplayFast.packedGroup 6 0xea41d58307000a12ac759805b2897048c08f4e4581060fac0398f1b1c8a4e1479b81a72895391672283ea998b10fc6628f46a89710fc7a394e5198b10dc1e28f5287d7020c1f580ab1dc519667848f5d0d1e1a1c35e86c11e8e19262ee84358b5e32f21f5c0831e9a1b04a7a816101063d74039804b034e0ad405086f510321c3439f878f07d64ed4a6a8f1a87d705840418f5d00e6069c02582b501421bd440c873f1e120fac78d860d0642074413843eb81063c240b08f5d00e6069c02582b501420fac79482270cb20a3e15a86bd0d825014142828103aa0a3c77a43eb8dea206436986f3102e1bb4041807300961af4360946904fe0a0c7428285039600941a4d51b00fa0fac0adc15b0025020ea2595230105071621a865f29861922041c16100e606a4041944b2a2e0d2479d82af0096028437b88130f021bcc40b879b0e3e1b0421b81c52a4210dc35e843f0d861b04a958cc529e2530e02586bf0d7a0f14326863729b519361e2804b0d7e1af4a6141c5886e01cc0d482af0096028437988170e3e1b040ae81c51e660d3ca8c83552a4d071602580a10de6205c38f843f2a3e012c05086f3102e1c7c3cd86f710261e040e286bf0d7a0f1432694c929b7117c22d854d08160e9c1b48408a9931af43bac6371ae1193602580a10de6205c38f879b0dee204c3c081c50df61f2c3ff864c838b10dc360854f2a563ccc1a7951906aa07121a4c1a900e60c8421f8349015a02bca6d84370d8e3c9c3ba80af086e10fc7a280ad1e4e1b042d285a71eaa093410b8ad903a608dc77947758d1e1a1c3608cc10baa093456c8055190d0d26156804b01421bcc37b86f9102e204c3fe879b0f021dd4a6494fd0d8e0d24a83843706ae3c9aa83c6bd0d82331435f843f009611343398cc70c6e197c79183c5298754141d583690a9a530c20454fd855a012c05086f90ffa1dd437b88130f021bcc40b879b087e3d2479594db086a541aa64c04b01421bec3e587ff0df21ff43ba86bd087e1b0421b94fd0d8e33141a483552a22169431b82192992331aa88c64b0cae5442a7ec4370096028437c87fd0eea1bdc40987810de6205c3cd86e1087e3d247ab8435078a0d241aa94fd0b4a086c10c81d3043a3bdc014805ca9fb0f1402580a10dee204c3c086f3102e1e6ca7e86d70cae08741695517a896545ca91c0ab015e546621b8ee0aa2f058403981a90106546479d82af0096028437b88130f021bcc40b879b0e3e1a1c35e944b087e1a3c2ee86c30d8210dca91952b2a4a330466286372a2e53c676e857f29e1549603981a9055e012c05086f3102e1c7c0ae95252a5154ae21f86c10a9e10d4797834f06aa3b7409f81c6aa4b1bcc40b871f2a4a547ea8f856f1db954a63608efd069e0d5476a9527827e06faa92c6fb0f961ffc15785af0c99548e360952186a63ccaa8fc6c11e5e0d3c1aa81c51db954660b08687289610fc34785dd010606a403986c106420ab4a4f86c7198210dca8c80af2a41546602580a10de6205c3cd86c70d821a1c21f868f0bba330421b951f0b5e5464782551f85fe3c02a8cc6bd0d82331431b95178b5e0f14a3a8ed4a93f0bfc785443580960f1435f86bd0aae153c1d3845906d2102c20440838d82020c21a9395a76a0d4c7874435aa3205840418f3b2896056436186bd0d82391413f828303aa10dc21a949d05520acc1a78efb1dce3c1416294691cee15fc0cb8ed5046e527a21ac6bf0d7a1b04141801f0812102c21b81d504fe0a14343843f0d1e17740d480730096028437988170dda1e6ca8d9517084251a40448673086a153ca8f939508ba548678285af1e89547e35e86390c7a4ef40ae8a8c9e774e1479d551981064e1478744358d861af436084350ce60224a8c815d198a330431b8cc6aa331af4a8c54cd80963c2c7a48f2b1e82089c01583bf00b9020ea2581611c8a020c9da94cd086e5452a8ec6c1190d54569da8f17078a01cc0d4804b28fa028437d87cb0ffe1bcc40b879b1e3e1b1c35e864d0b4a169c78e93a10ce63c3432f8e4929b3189422d53a1849a0862326d5150c99391605680a3015e536421b8f2728d23a0a041c161067a527434386bd0d7e512c21f868f0bba06a4039804b0d82028437988170dda4e843638e4504fe0a0c142801f03aa102421b840b010605746628cc10c6e331c33994692a2e546e01280808107102c142804b01421bcc40b86ed0d0e1a3c2ee86bd0106545ca3480890ce6546654b8a950c6e2a42a8bce831cee39fc73a83c50b5e088c36b4e458d8e058403981a9067a527402580a10df61f2c3ff86870d7a512c21f868f0bba533477c85af1c8a5456310864aa74301cc35f86bd0d823c7c13f8283050a007c0ea84091dee102c9d0802901023a1aa83c3570691512e0b085131ea2541c78a82af035201cc025944b014202ac76f544b82c2144ca838f1528961b04a7695138df61f2c3ff86f90ffa1dd47a882af03520c84363834906aa544c1ab8f24aa2710e4a878f431ea2544432b866d0c96169c7a755118d7a1b04662868f0d0e0b4c663824d0c6e1754660550f9ea21a3c34386c12a1d541e2899507015a028c79294691d01543e2ee9409198154367a883210d8e542e7a586c30d8215fc76f94f18ade32caa75d4eb04d5512e2898f4b015e05847a881a900e6012c360844b0742) (q (ReplayFast.packedGroup 6 0x1bdc40c88130e1a1e040ad83a72a0a12ac2d286550cd24ef475aceb50b563c2425c8ea49d6b3d6c25c8eb4a77b04840d380730d7a1b0400d80b701820a0c0b481650642531a0adc1a7010601cc007836f02d20c840b040838106056c05580af08763b829dcc0a1278604529cec6c1033a0d4c76d4b4f89f60e5a1f5cb4f16a6190c5ab415b8d820fac041844502b60d4c797415b8d820fac041843b02b654829cac40f08b5331e37b88130f021bcc40b879b078a012c35f836f29d20e9c2d784ab1df6159c32f94da82b70fac04184410d8253b49ca83eb0106112479d815b078a331a9cac08308820fac36094ed00e60fac04184491e76056c157804b02be028437b88130f021bcc40b879b078a1afc1b794e9074e12ac2b3856908be18f4a644cc78d7a1b043068c8282b70fac0ad8cc7276a4d9c7874cc78106112421d815b0ce60f141f58f3b088211140ac868f0d0e1af436085dd0dde09fc142834902be32442d78cc71df5324636093bd197d0d26648807300960d247928f03044e197ca024c9185520acc77d46ef8096014c7868ef9044e16bc9dc415b87d61b049ca83eb0106112479d8441088a10ec039804b0d1e1a1c2ee86ef192232340ad94691df20acca6e941f0e61056e0ad819d1ce532363618079082210c46464c918d7a1b0478a94091e6209fc9de834f059232fa646c6bd0d823234648864319151bbe1f5808308923cec039804b02be0574a5a86ef02b651a47878ef905663b5c09f939c82b70fac04184491e76110473c815b1ced52d61f5808308923cec2208f151e06056e159815a8ddf00941b7841100fe1bc4377881310321e043ce8e8e87d7020c1f580af296a540e21d84451e8952d60418441296919267a58f570c1a1922a7eced728d239caa77ce8328d23c5aa6ccf1f28d23a1aa5ac3eb015e028c05680830d7a1b0421d84491dce3d2c7938e8328d23c5c190860d0c92320c05680af1e4e1af4360805507962b541268f54a90b1c3439f878f290919261d0868f0d0e1af436086491e090fae041844107d552be313826a9dff0d6c63a43eb87d60ab40d3808300e6012c05086f510321c3439f878f1dfe52bca4284451e8552be77f808326df11142248f489dff0fac1568073034e012c05086f510321c3439f878f1dfe5214a5786f710261e0437988170f361b84190808308763d2c1e294b504e209ac142936f1e4a197ca6c536f80e6069c02580a10dee204c3c086f510321c349b795050b4a169c10c824d1e9d4dbe039800f02c64dbc76f54db8ad2117aa57ceff07420fac1568073034e012c05086f510321e3c39f870d290a3c0ca0481d104564e0aa42c321055a069c03994ae9dff020c77f948507d60ab403981a70096028437b88130f021bd440c873f0e1a1bcc40b879b0dc20c8404194ad1dce0f14a748e8f0b4a102c1f68411296609bc1428449011e3a1a77fc0831dfe52162248f509dff0fac1568073034e012c05086f710261e0437a88190e7e1c3437988170f360c8404194ad1dce3a3c1f6827103a211247854ee7887611247ab4e8f80961afc1e283a7290a11621f5c0830882536c15a81a7010601cc02580a10de61bdc40b88130f361e041f593b51e2a539c73ad3b500961afc1b7843b1cea3c5c786865f078a117ca4283a69ceb4ed421d8f1729d216942d393a11e390faea6d82b5034e020ca78815b07d6020c0d380731cea11147804e75856a012c05086bd0d8209fc14182850396075422286f3102e1d1c39582b51e463bbc113802903e218a415e43eb856a01cc0d3804b01421bdc40987350d7a1b041d083491e0650241f58f24869301cc02580a106de0d2477d88038dea206436986f3102e1cac370807300961af4360827f05060a1400b801b0396075477380290466004c02c81ef00ba02ec09182e707920efc7478f0710063bfa1a4c04b01421bdc40987810d7a1b042d794e908760a0c79381cb29dd056e039804b0142020c35e86c128be51a413f8283050a072c0ad84451e861bd440c86d30de6205c376807300963bbc73f80290691056e039804b01421bd440c86d30de6205c3768e75005253d47818e7706de056aa7ac04b0b5e088c9c14e758dea206436986f3102e1bb4039804b1de239d41b7802502b7056c03e54f1856a01cc0d3804b01421bdc40987811e2a3be4a6e94e7888a3c4aa6ec5af29d210ec78b54db8106112478f93b51e160cf4a4e81a700e6012c05086f3102e1b84a6a8f2b044e4f942228f48a7cb4f941e2843b1ead4f9602586bd0d82017401280291d0e4f9477b54d58de6205c3708f1f276a3c2c35e86c129065224141812300360c1c08c8eb69e7f0a9c1588efa9c8b012c35e86c11e023c4c79183eb8506089c0e5821082c310f4a73408382c2020c1f58e452a06331679f8073034e0c846624f3f815e5372662cf5d055e331421f8f470096028437986f7102e204c370878129aa536c7948f3f29ba331e35e86c1089a197c3398cc70c86330a79fc04b01421bdc40987810dea206439f86d707520874119801106d63bd41358f3f03a6011c1428204a9b710fc6628f5d1e8e0abc02580a10de6205c37086f710261e04a6a86f510321cfc3cd84371ea6536ca8285a50b4e4e847ad54db855e1afc35e836900221024138840b2a3a18e422d54d59eba3d1c0258f090b5e) (ReplayFast.packedGroup 6 0x1af434884e11d5612e46f183ab0c86379a7adc3c501061afc3609449089a54540b0434782c24ed404186bf0d7a1b042248443088e1bb41a3872b9e5e3c4ca4a8f428ddb069c0d48f36868f11240b093b500e6012c39580a1068e01cc025872b014211240b093b501061bb4134c44d0d8615bc2bf82688e570f14221844902c24ed4041807300961af437986f502b6205c40c85a50dc21e6c38686552966195c334845b08be1cac79b8f1b1eb60c84121816900020172395c40b0d7a110c0ad85a50caa19a437b88130f020f14041804b0d7e509ca498f311e720dbc2088243074e39f42a8872aa927020c35f86c127860c842a88caaa84f102c35e844302b6169432a8669078a113404180730d7e3c3ca138f1d2786104412185511cf21cae59c82c7011d1bb6a588eda868f3cdc1568f1a84d31afc35e86c11942383c7058269068e3c3a0adc6f710261e0437a88190e1a53a4a82815b1e610586360835302c21bb4799872b1ddf10ec79b472b835205843768f331dfa020c039804b0d7e1a3c34386bd086e10e421e8f311e5e1774a4e8f3b06de16bc0508e191c3a1bdc31c88131c361e0433683a907963ce2376c1610dda020c35f868f0d0e1af4360843b088a11242208ee72a063c147a585dd0b5e38646528e1d0c1a0d0431c94f11a1a386c164827e8ddb069c0b0808300e6012c35f86bd0d82524ca4e80a10de6205c37686e10e56531c77784391ea63c147ab86c719560c8478b94ef28be0a0c13f80251de6005c00d81cb050a088ca4481ef00fa048c17380d902f2041474d54c7834e01cc02580a10df21ff43e480830d7e1a3c34383a10bba531c7848f0b0d8e537470e83a51ab1531e04186bf0d82531c2d78ca5068a3872a63c1a700e6012c05080830d7e1af43608f5d1eae535421b9513292b0c843048ca6a927069c0b0808300e6012c221843d088e3d2c7a98f051e8a0dbc15880a10dea1bdc40c88130e1a1e0473f93d7075a3ac4a48c4ab277939fe35e85a50b5619543348f5482c339fc77e8161010601cc222844908823cbc79d8f310b5e0dbca748f591e7b1dfc747c8190f1d39fe0d38161010601cc025844508921104a4e80a10de61bd437b88171032204c3cd878f0f0239fc7808f031e160dbca638e8e9cff01cc0d3804b01421bd440c878f0e7e1bcc40b86ed0882111404186bd0d8252441e2936f1e863cf41fa83f10c1a001473f549180e6069c02580a10dea20643c7873f0e1a1bcc40b86e10d0e112434784450bba110404194911e863cf4a6483f0a92301cc0d3804b01421bdc40987810dea206438686f3102e1b8404186bf0d8252441908169194a02dc0078001017a16bc1d3805b29f23adaa48c073034e012c05086f710261e04a6a94f10b5e517c36b94e904463bc22aec04b01421bcc40b86e100ba000c9c1416182c2020c039804b0aba3cdc79781a9087e111c798949d1e76028437986f5102e2064376873f0f1e3d6400280112922525478754918d7a1b04a34827f1cfa0a1420880809eb352dc1f88f0f082251a473e455d82c2020c039804b0d7e1b040d39491293a028437a86f910321ff43c787c91dde10fca6b94db1e823d642ae8321296e32ac3638f4c8abb113436186bf29261b1c2ae844f07e2363ca0d94690861524e7a68f1b07e251a42088e849eb305840258083292201cc0d3949d01423d0477786f510321c3437c87fd0f9210fca6b94db07b61bdc409873506d200447ac84ab076e1694a494f59834e0c1ca6e8eb31eb213349de4f418dea206439f870d034e01cc9b694d5295a3d02a6bc6bf0d7a3c2478194d71e15536e35f843f0dea20643c7808329b63d04a7686c71ab153b60d3808300e653b27a0c6f510321e3c38681a7010601cc9b694d507e20c84205840d0822059c7a08e8702f2541e020808ca9db53947a694b71e3553763638560a9b71bcc40b86e100960014115805c9ddf020c35f868f0d0e1af43608f471e023d242ee86c71956388470e83210c6e3c4c711945f04fe0b1c7778223167152460d380730d7a1b0422184471e863c0415880a10de61bd440b88190dda1c3439f878f1e7a0fc400294ad1cff3c4ca34827f1cfe0a140404f3d856201cc205840d08223cf473f946900823c4ca48808ea993069c039804b000a52b402e8f130446517c77754c7a96e1044a5acef928d239daa24c32118f5507e3638e1c82c30f141d0808300e6012c35f868f0d0e1af40b08f371dfa06a4a0f8f3b293a17742d780a11c3a386437986f70c72205c409879b0f02117c2a883aaa83f020c039804b0d7a110c798836f283e53a42d285ab0caa19a479c541f8efe1e0440c88130f1e1bdc1f880a108220aac0b2ce7d28d23c3a0b0c3c507421134039804b034e0584a4e844b01421bd440c870d02ca12aca0f80832779507e03981a70096028437c87fd0f921bd440c870d0106056435e86c128925384a72945f050612e475181cb29ea3a920b2c6f710261e0437a88190e1a1bcc40b879b0dc2069c1e2808300e6012c35f86bd074e0eac1b48005001e102402d816902ca102c190845929aa06d42d78ed4a787012c37a86f71032204c386878102b60e9a0b0c443034e1134041807300961b0c35f857f2786028415682b102c23c2477c8ed528d215bc2188e77082236129e1c443078a020c02586bd0dea)))) (q (q (ReplayFast.packedGroup 6 0x11340b086731c8a39d421f949d00e6012c36083471e763bf4798865f044e387ca02860d050a4fd613f8f0e868f020c0ad872b089a05843398e75088a1af4360834704fe0a149f28f0b1dd63c229f2c0730096020c113948d26f10d1e039804b01421bd440c878f0e7e1c3422681610e5619cc0ad808302b21afc36094491dd64db478f946d295a0d1c9decca908a20fc2775c6bf0cbe1b1c7114e758d1e1a1c7a485dd2779391622681610e5619cc0ad80831e423c8c7958e7502c24ed477d8265056a069c041807300961afc35e86c1088a0a0c7758f290396088c36393831c4218dc711472b8d820d4c0ad80830d7e1af43608e45276a110c223872a9c8b056c9f28161010601cc02586bd0892111c3768f011e5e0ac411380a10de61bdc40b88130e8e1cd472285a50caa195ca4682c09c8b3c0402593df1c894f960b084471e454f0e9fc8e18a77b197c2104f5b87421a1c34785dd0d7e3c8477d8f2b1e52324636385af1c390d1e04186bf0d8231ea0adc44d02c2020c35f86bd068e4ed40ad93670ce639d464881a70dda3cec78784410cbe3d66798860d1c3d32460418161068e4ed40ad9367089a19cc73a94cb078a01cc02586bf0d7a028437986f50dee205c40c88130dc21c3439f878119220ae41908f3b0cbe181c70f42b9810601cc02586bf0d8205a46548001001a017415c826a9ceb1afc35e86c128c23cac6538cab198f18e46544c91889a19cc35f86bd1e1e3c3478f865f1c46387c36386431e3653a42208f1482b71b042248e750d820d4c0ad43499e5212e4754415b888611241a383c502c2020c039804b0d7a0d24a3f80a10de61bd40ad881710321694370879b0e1a1954a59865708be116c2058c911e9a3cdc20883211d0a059c0bc808c99231bdc4098781078a020c02586bf29263cc41b78f5b074d0d262218449068e4ed41e28161010601cc02586bf0d7a3c3c78d8f0d054e4ef21a3c3a1089a0584041868f0d0e0d1c33985dd0692069c79d84210cbe4e1479044218d7e1af47118e1f0c86386a1a4c16126ce05841a3842106920994039804b01420e84343868f0bba113433983c501064f0c9f28f591e123bf478584410642331ca048c90a7cb0e84343868f0bba1afc3608efb28c23cac2d78ca4a78709940b0842101061bbc7ac8efd297a3c2a7acc0730096028437a88190e1a1bcc40b86e101060564113855d00ba16bc0008f3b28da05a2377cf21297a3caa210d38529390d260b086bd0d82056422683c5068e1bbc13f828303aa0a84142801f074201cc02580a10de6205c370879b1eb2108422583491e16089c9f24421878a0e8435f86bd0812102c210845b0cbe5332377c3a10d0e1a3c2ee86730dde3c7a7accefb1dd63cac0e694f4868f1b0422483471ceb0d4c37643478d820d4c22483c5010601cc35f86c1068e3cdca728f58868f110c1e2816100e6012c35e86c11cea0d1c14181d527863bf47908eed054a089c01494e2a7870f140b0808300e6012c35f86bd1e7e4ef605086f302b64f0c40b85a50f36195432b845f1eb715446ac4e7588860f140b0807300961af4a3f80a10de6056c40b85a50f36195432b845f08b6524c2058efd1e623c84208840d044e501473e93f51e590d1e2218161010601cc0258f0d1e1e0a9c05086f52786206425584b90e1a4ef475341619eb61b041a98e75068e05849da8083292b540ca4a94b1296e531ca5e9448a98f3ccc21c8f2ea97b1afc36083210d8e32aaa5bd4951eae10e47a454b19e2e10e47895495887a111c7a24e758d820d4c73a4eef81423a3c37a4e75868e05849da807300965254a4b94cb014239d47778f329ceb1bd440c878f068e525c0b093b5010601cc73a8cc5087611047738f411e95525e22494f2a92b0d1c0b093b5010601cc02594952996028437a88190f1e525c78794af9e663cec21b8f411e61525e039804b01421bd440c873f0e1a020c35f86bd0d82525c1908ca702d20034a575497868e05849da80830d7e1af4a6a8f170d8e10dc71086051e29525635f86bd0d82110c21e8f4b1e66525478b54498d7e1af43608f471e363d7421f8321292e3d32662c08300e63d7478d8cc51e823d327acd4491e350d1e3608353068d3d061b794b69bc7388470585511bc5103e35f86c1195632842a88c98868f3d641a381a70dda111479743479eb205849da83472996020c039804b01421bd440c878f1e823c3c7978f3b087e3cc4306840f07e93d060b093b5068e532c039804b01423d6422680830d7e1af43608f41273a509c1908ca71956183431c86431952329433785c91e8e11047a15427a9ce3c6a9ced3b50d7e1af436086c719563884190860528353d667ac8f5b834e4e727acc161276a0d1ca65808300e6012c0508f5b0dea20643c794271e6e3cec2208f3106de3d62a13c161276a0d1ca6580730096028437b88130f021bd440c870d0de6205c3708f5b078a020c73a832102d2003c00094bd2a0939d69da8f1b08821bdc40987810de6205c3cd93b529aa39d478a4f5b878a0d1c0b0808300e6012c05086f30dee205c40986e10f023d6c79d9427296216942d38f39049a085c0e98eed005208dc02e54b18096028437b88130f021bcc40b86e1078a1b5ca82823706d200141b58eed00b63cb40e98047027600840608e94a84f152c1d086bf0d0e) (q (ReplayFast.packedGroup 6 0x1c2663d93b500aa1124395843d0e62012c35f86c11d064e040bb801b016e030c10d85a529d2020c3c182ad0ffa3c6c7538e910e123b3e25c94c09d0701dc63d93b5078a0154224872b087a1cc415b804b0d7a3afc156815b01060284205840d082216943798ec51ce2195440b8041011e19a437082c705923b3ca2794010476017263dc05508863d6402a84490e561afc35e86c118f64e040bb801b05063a0c1568eb585623be2741c36f00ee0f1421e873100961af404180a10b4a1bdc32a88130cd21e0475a83a698f70154224872b087a1cc435e8ebd0562020c2d285ab0caa19a476743ef887a1cc41f78f3300aa4d3476186bf0d8205dc0618e95024e50d44f9804b088611242238f311e6e3a0c79743ef887a0fbc398c0ab015e3b821f7c05508921cac223844318f60ab403a843d00961afc36080a10de61bdc40b88130dc21c1c1f793bd0e623b2ca4b938102ee3ac405b80c3278712e4a608e9aa77b015402586bf0d823b1c9c081771d5a006c0618e97273b009c0938cc7a75e0162398c05500961afc36087311d923d349c081771d5e02dc06184b929823a621f7cc7b00ea0ab402a84490e56012c05086f510321b4c2238443087a0fbc7ad8f05198e3d2a1f7c07500aa27cc02586bf0d823b1c7808f4302ee07441f780b70186004c0138e969eb70154224872b08861cc47accec91e064e0470cc3071d5d31ee21e8e1918f64ed478b80551d7e4e0475386bf0d8205dc0618e91024e009c4f9804b088611242238acd1e363314741c3ef1cff0f1425c805b074e39d69d186e09c8b015435f86bd0d823b0c4018f0e98f7386402a84430892111c63d8cc5159a1cac1588cc69c33028c05794ee998f01dc02a804b01421bdc40987810e623b2ca4b8e7f27024f5c7584cc580aa1afc35e86c11d8e200c7894c7b80aa1afc35e86c11d7a200c77c4acd80aa1afc35e86c11d923c54401d3d502ed1cc602a89f307da056a395c1ab035e3acc9c08ecc82b701dc1e2804b0d7a020c05085a50de6195440b865729f5020e02580770e6253a202ad38502b602b40558ed902b601540558eda80ab2b3419080830e561b0435f868700a91cae566808302b602b405180af0e56200c63d8f3b086e3cc4306843919533bf479d86bf0d1e1a1c35e85dd1e5e16bc70c4c7b82b6020c5668321015e1cac05680a310061b0435f8cab0d7a329c3478687087217746528643293d2b360ad80ad27b6056c05180ab29f9200e35f86bd0d823c9c7998f5729de0c84a5e8ca71ea618342208f4a8e5710f40ad80af014602b404186bf0d0e1b047938f3329de0c84395805580aa50fc566405582b6020c35f86c100aa31ea395cf3305fe3c121a3c35b18d90ae61b28161a91a522a0adc16126ce056c0418347276a5254654880302b61cac039804b057205841a393b5294e028437a88190f1e020ca578ca91006056c395807300960ae40b08347276a529c05086f510321e3c39f870d01060c840b48167001e003405d817904d60a141448287198e1b0435f8083064232ac039843b086e3314a5c86c701163a740218ef6998f1b0435f8cab0d7a329c3398cc71ead32a6401872b00e6012c15c8161068e4ed4a5380a10de6205c3a380831e3e3c3ca5386bf0d7a0d841ab823d1a1e344c31c82c09007056c395807300960ae40b08347276a529c05086f510321cfc3868803195210f47994ca982b6020c039832102d2059c00680bb02f209ac1428289050e10f474d8e831de6010c0454803a76a10f478b434790060d1c041815b04ca5252377d4111e150d1e401815b298e200c0ad83471e0210e478243478e561bbca4e834710061bbc15c816101061afc78f941b07d253c4a2486c706ca526c76b434785721af4360834690071cac039804b0dde527405086f710261cd437a88190e7e1c3437988170dc20ae41d0880319520c8477e8f3b044e16bc9ef4ca98d0e1a3c2ee8161010601cc35f86bd0d82329c655816902ce329400680bb02f2190c1358e9d299a0a14144804501163a1a401c6870dde1a3c1d085dd293a1cac15c808300e6012c35f86bd0d82200c77e8f0f1e76089c2d78e19270638740e5863905020a14a024803810605840ad86ef19521cac039804b293a028415c8e451df210dc401836f1e053916041816102b61bbc65486870d1e0e842ee872b00e6012ca4e80a10dea20643c782b90d7a1b0421d84371c8a0d1e1a3827e9c8b3c7c66285af293132a6343868f0742177435f86bd1e0a19cc7ab85af2786386a395c1a7033a3b6a377c6ef087a05840ad80830d7e1b04799832106c2523463646ef887a0ae40ad86bd0d823c1478b8f33056209fc0d38347850a4f9215cc2b902c24d9a15cc15b02c23c9c15c84391e450ae60b08f21034e01cc02582b91e560ad405086f510321e3c0ad8f2701060d1c9da8f0d0dde10ec66243479e4e10ec7ad42b982c2056c21e8f2682b705849b38e45089a0584395867302b6020c1a393b5299632a40d382b899531afc35e8f3b1e5e3c3c32f843f1eb10ae6039804b01421bd440c878f0e7e1c3437988170dc24ed422681610e5619cc0ad808302b21afc3608ca9088a51249ce936d1e3e51b4a5693bd057132a635f86c11e923c4c32f832119510d1e722844d02c21cac339815b010639d422286ed0d7a1afc041815b0e56) (ReplayFast.packedGroup 6 0x3b1c7809381277919361f7815b08861b449c0864d086e3ac41838f048da33cfc22183e900aa012c7688ec11d7a500c05682272942015476883e928063af435f843f0d0e1a3c2ee843708823a5c765870911f1056e02a89f302b63a6c9da8c9927023a0c0ad8e9b276a326435f86c102ee030c00d83ef0c0e4e04a3e804b0da23abc74c8f15004e049c03a8cc78142012c37988170dc2331a368c15b1d364ed464c86bf0d8205dc06180b7003a006c1f78607270201544f98eb328fa1b440258077014201544f993b51cfe012c37988170dc23a7c306939d1d213a7e37b88130e0e1bcc40b86e100963a747a48027024e016408a824109563d7c2e483b69d170c1c74f4e7182460462368c15b07de01544f98e9b276a32649c086071d663a0c64c86bf0d8205dc061938128fa012c75d86d11e2a3abc74c8075004e049c05086f3102e1b84738805a8da351f4025807701421bcc40b871f0dc201544f993811cfe1afc360817701864e440bc843b0da218347458ee51d8b0d6c0df4ebb99321afc3608177018602dc9c0805513e6012c75d807701421bdc40987071cfe3b1430694e129823a72762c04b1d223b3c78d4e7f9cfe3ada75dc04b1e2a3abc74c8f4d00ea049c25c93b89d673c94786860d1e553a6e0ad8e9b0d7e1b040bb801b27021af43608eba9d370154a1c4e9780aa012c35e86c10506072c9c182110e561b64738c3c51e9d2b3675f860913e51cc60d581a11d41181e05580ad1db1056e1f7805500961afc35e86c1087a112422387310e56056c9c081770036030c1418cc50c0e3c8c7a18ead1d2e01dc013812701421bcc40b86e1281601649d78f008c0f0fbc36086bd0d7e056c0bb801b05063314061938100aa1124395843d0c0e086c2d285c315993316a3f94a71e192b365668f551e2e3c9c03a94a88da31cc40258e911d4e3c5c01394c48c0f1b0435e86bf07de056c0bb801b0506030c9c0805508921cac21e873100963cfc368807501421bcc40b86e10c0e1cc47828eb11d363c9c093940a8c0f0fbc79f843d0e623d6c15c415b80aa1124395843d0e62111c0258ec11d923b2c76382a700ee056c041840b081a10442d28ec51ce20104047828506ae4efa1f7c05513e6012c35f86c107de181c761934d1e7605dca1a80c31d2a049c6628075055e1834798843f1e5e10dc22087311e663cdc1e281ad26f933163038e4499330154a5d460780aa27cc3038c99276a3314a5b94b10c1a4dbc7a184391e9533161f793b5198a1afc36081770036086c347868707423aca662c05513e63b2c76884372859326602a86071e9e0fbc35f86bd0d8233147ac938102ee006c1418c9926df10fc21b8f449eb33b2c21c8ec69e9f01544f986bf0d7a1b0421d8ee708823b2c7a581770c1a006c1418f16998b1a1c1f7868f0742177430380550d22331421b8f571d963c147a985af27021b1c75884e1097237fa662c0550e560fbca4e86bf0d7a1b04662938102ee006c75dc2831931331602a89f30d7a1b047688ebd1d9250b403b945f28d20a0c75d8e710396028ca7a460787de015435f868f0d0e1b043038cc50e564dbc9da947d1eb24e040bb801b0186086c7a7843f1d653d3e2d293b528fa015439580af089a27cc025844b0b924f6c03a80a10de61bec40b87cb0dc21ffc9f2860d27a23d3c363865b0c954f96057804b1d6e3a747af8027024e0f7402d53db889a19bc78f8f1b1e3a1b1c32d83dd1ae54dbe02a8607198a1cac1f7949d27b5331602a89f326de11142208cc50c1a3d0a9edc6bf0d7a1b047ac938102ee006c1418c99087e3c049dec3071d59326602a89f30da232643068e189eb302bc02a89f300961af43608ec71da210fca168ec928be51a413f80771d7639c414280a1005210449fb8080959b0f14057804b01062b347578e9900ea009c093937c8c0f1a1c1f786070c9a1afc360817700361a3c1d0821b1d671754377c24d0429193636086bd0d7e05dc00d8283270201544f9864d08821bbc741c1ab1d6e3abc73fc60d1d4d1bbea3e805513e639fc63d86ef0b5e0c1c75b4e7f815e020c70cce191e0519369c0868707421a3c2ee86c10d7a1afc0bb801b050651f400e83c5015e113402a89f300961a44395844b09c210242058e7f0c9a537c03a80a10de6205c3cd845b08b215bc74186371dc93a0e35f8e1d0aa2378273fcf09060e3aca326d47d015e01544f9804b0c9a31ec03a80a10de61bdc40b88130f361e04a618c999d6e0c1c7854c7b9e3e16bc77c464da8fa02bc02586d100ea1932368cef9060e3a9a303c05513e63b4436893b50c0e3afa368c0551da20ad41e283a1015e27cc35f868f0d0e177475e85af0da250b42208ecd0e12507a368c0550096517ca348ebb1ce2088c368470980aa3b4475e85af07421a1c34785dd056a02bc226804b0e56112c76686c7122e193605086f30dee205c409879b0f0219321f7c43d0e620fbc7998055269a3b0c35f86c102ee030c74a8127286a012c2218449088e3cc479b8f2f06de39fa1f7c3ef087a015435f86870d821a44224844719321c247659497270231ec7584c9980aa11243958447087a1cc40258cc51d8e01d4156938101423ab437988170dc24ef41838f008e130154224844708860fbc35f86870d821a443848ec91e9a4e047578c7b89c212e46f383451931))) (q (ReplayFast.packedGroup 6 0x1b0413f828505061a1c34785dd27c2072c13287350e0e1b0c21883071d6239bc7568411191a16bc1a28da48e6b01cc75b8f5729b2520c7a480bd1761049e03981a70aca3864360800d0d7a0a0ca2f946904fe0a142078073034e1cd42b28017024e326239ad3e100aa398c39a843b159915969f086c1001a1af4141801b04fe0a14a34945f04ca1b0c63d843b086228dc08c8121028e052c2b281991d120bfca5a8f071e0a3b542b88a5d0822542263dc40f0d82003435e828313022b36343868f0bba015435f8e571cd63984a158c911ccd103e360800d0d7a0a0c02a8449088e103c7618e511d7a2604745440f801a111c22486c328d210f421886c10d7a0a0c13280550d7e1a1c348840f1cba3cc479981651e6e3cbc4c084110a263aac27084b91afd103e039840f087a1af400686c104fe0a14141946928be4f842248a371302386422493e100e651a421e86c10d7a0a0c0e5801704fe0a14a2f8acd017a31ec2898c99a762058263dcf531e8e3bd47428bb186de00bc20880a90102004ca6886f0959b1b0c21886bf0d82534c7588e6f082232241a28d8e946f015439a8e629303006c3438691023204840a584da8e6b015472b8e651caa392c158802f082202a4395d4670101003634786870d7a1b04006840f2976069c3768f311dfa3c3c79d84450c1a17747978ca90b5e057c65e440f881e3b0c224872a881f1124376400d801a1cd4207478180aa39741d086bf0d7a533c0348037006a1ce47448a7c8efb0874034473585fe1c1a398c343146d1c1e1808ea48df7095c034465980aa395c1838e4e8ac301a412b85d6886b2b34764440fa88a3bf2093c51329a60c1c784400d801a049ca5d415b9e6e3b6c36186bf0d7a15fc799856f1c15049e09395091e61049e343800d0d1e4eec2b08127081e11142ee843b0a96056c35e86c1086a3bf47978f3b0b5e18346548cbd02ba1df45464435864210d4324938a886b0c84343868f0bba4f8435e86c1086a1834a428cbd10321bd405080b31daa16bc76e44359e163b940e880b301421bd440c870d0e7e09ac142937102c602dc05d8e9d028e0462207c40f074210e421a8f312a1a3d3221ac6c30afe056c21a8f371e123d747718f53009e02cca329484886b1afc35e8513292a10d476d8f3b0ade183470544358d7e1b0419094bd194215bc772440f8d1e1a1c2ee844b089a0fbc2078f311e9a3d4419086c72a1d103e2078f371eba0c843068658881f1a1c34785dd0a2652542078ca90c1a3cea207c6bf0d820c84a5e8ca51e1616ac7af43ef84ae06ee33685fe824f015435f868f0d0e1af43608e571cba398c73583210c1a329ca1584450bba10d4730400d887a056c0068ecb07de3ae2006c43d0ac2056c9dd8449088e049c37b81bb001a3b8c059949683773d2c0598ede801b0c8430393e10d8615fc35f86870d821a44289800d1956328420788190aa2136c3bf814b130206ec76e8ee106de115c1d346f79e6602cc76d400d8e7e1c34190800d29d5181e02a8e53016639922b0c6071d7e4eec2b046d1828e01922b0ced71e2a3c7c77c804f02b61a3c3438561014202cc78b94b1087610e463d8f1b0bba52622b0cf1f1df2013c02a8e590dee204c3c085611e36509c21d836f18f63c5c1d483b907860f047888f1d1e3200ec12b806f829601ba2b0c6f90ffa1f2437a88190e1a3c3c363851329221582303c43d1e2e056c76b83ef8166049a0adc15b055a0aac77e415b9d6a3c3a093c44727c2112421e93bb0142049c1b1815b069350e4761415b888e4f8405086f710261cd4224805502b608740e28e5d1dfa3cbc12b93df0b563ce20e2c1612a12144c17f8f0882b7111c9f080a10dea206439f870d0de6205c3cd8449087a0b4c16686570cd20a140ad83211e663b6c79b8f2f1e720f0ca3a415b84d6003600681d102d23c0c2898f08824f1be43fe87c90dea20643868f0f1e2a3afc78b8f1b1dae144c2b794910ab501569c2805500961afc35e86c107de056c7618f21269a4e040bb86070036007405b80c3024e3cc421f84091e5e110c21b84410816391414194cb1e763cdc03a81ad0e0e0282093c05502b64d3476186bf0d8205dc0618e95024e006c1f78607286a01dc0e28efd276a33141a4864d8096331a0e2c05502b64d340e28349833e3b6a0e2c3ef02b63c8402a934d1d861afc360817701863a54093860728161b8440b86f3054a01dc02580a082b70fbc02a815b0c9a4ed46628443038a068439893811d71071635e86bf087e0fa402a804b0d0e1b0434881c526da4f4c763941b015a4e040bb8075003a102421b8441081602847a2867327a21384379865f1dd61b1c40b8e050f36153422e41c58d7a1afc21f804b0d0e1b0434886d1038a4e440bb8607003a02dc0618409086e110420584e106921bec38380a100ea3a9ca408f1a8e0f012c37986f7102e204c3cd870717623ac49e18f5297630f14384c65f08b51bee0258f1f1d6e3a747ab8075004e049ca21434982f201544f98f291d520d247498f0d1e563c9c36394ab004e049c03a83c504ce516c5d880891cf5071602a804b03891b4602a804b2702071676093bb015a028437986f70df6205c40987cb0f361e043ff80551da23b04056843708823b2c3398ecd038a3baa326c15b00aa1934220872a8c9b056c21f80550c9a) (q (ReplayFast.packedGroup 6 0x4e4c73e406f9e6e015472e824b1db64ed421e84471e661bdc79782690ade01441b780a10dea1be440c87fd0f1e1f241f8855b081a12e42588f2d1d563cd401d806e80cb00349da86c102ca3b7c7a68f15064201947a886c706c60d6463c406580aa398c1258f4d1dbe1b0c35f86870d821a4421e84470afe3d2ca85856f1942155c64d84db09c2052c0328037006a1ce47448a3c82cb00349da816506c60a247718f1b06420d640cc42898a260a2419094bd03320d6477242898d7e3c7c76b86c706b2344a138d39f04dd059600693b50d0e10f40b2824b06c60b4c33486b484d71afc3608ee11ea63c5c289832106b231b2133c6c30afe1b040288f131e8e3d1476e83210ade2272093c6bf0d823ba477a8ed30642144c093416580aa39641908164801b00341a441638076019a006c1631dfa003479082a5009e3cc40398edb033a02c41338f3b01421bcc40b874704d60d7411282c10cbe10ec799426b9db606740398f2101623bf402782a501421bcc40b87471e760d9479880551cba1afc35e8f370a2609c49e7826b1dda07341ae9383058218dc68742719e763c8434786870ce2175c79c865d0841099e7908edb016206741b28efd054a013c1ae822504ce112479b426780e61afc35e86c10a264de46368d0f050a099c9fa426b80aa397410e821f00d200e477641c58d7a1b0419081c483331afc35e86c118da31d4289860d1eb9058e006836502c63cfc0d3807303323c0c7928f511dbe013c1ad80b104d60a247a682b904e10a2602a8e631dbe3d440d380730d7e1b0436380a11a2631e4379815d102e294438f873927b206fa135cf251dbe0d6c02a8e631ea20d9435e86c11e2a1594190803518ea31e40b38639087619cc63b4199801a0d940b1826b05120664138828f06ae3b94302943c851f3cfc1ad828f1e161a3c343843b088a19cc78285dd0e690a3e058835b034e01cc14782b9809e1af4360843b04fe0a1414a93c126f2087c779428f86b6069c039804f0d7a1b04773827f050a0a549bd821f1ded0666006836502c619245098981057200d451b80b106ca06641ad8a490872013c0d380731ea6197c3be828e94931a3c34386bd0bba3d1c2d786051a4d28de0cc8f5c9427015435f8e6b1ca650ac733835b0d8e344a324c3650d86065c324898183323b8a324c6bd06b619240cc8e850e7f05f43028a4e8c931afc7ae8e870a2605f452442899e7e069c03980551cb63bec79581991e5209c401a804f00aa396c76c86bd0d8210ec22282831e4e3c8c0e580b30b5e1df49c142718d7a1b049d3827e84d700341b281631e7e069c039868f0d0e1b4c4c08acd051210ec222867327c2177450983210c92503c37a88190e7e09ac0e894851e1509ae01a86c104d609c4143860d1dee3b941ad92f118ee198c7af4a139e3e3b5c78b835b0e6b197c9e44289801a058c1b286d30d861b0414e8197142628dc4c0843b001a058c1b286d30d86065c509898103a2013c1908f3f034e01cc222828910321bd439a86498c923d12144c32100e61cfca42826b05123a1a509c29d0d7a3b5c73c835b02fa284c3138a4e959b015435e86c11cd63964729860d06423bfa4c0c00d13011b4e35e86c11d665184697416382c61b0435e828303aa09fc142800d1e7e069c03986d31e063c947788edf009e087c1ad80b126f11b4e006844906ca1b0c35f8a5d087a15fc17f8f051daa1b4c7844a5d8d861afc3608ed91e52144c21e857f1e4e15bc6848ca10682383a51bced529fe39da4c0c2ff05711c362fc806882c7058ca8441678d7e1b046368c7900aa398c3618f4d0aae153c6358c6f02ce15f22b2cf151e4a1b04a804163887a058a281c6c30d820a740cb85030642159438685131dc653fc742470d8d7e1b046368b7106b60a2473945658d7e1b0476c8e7b1e5205f42898a3a8a071afc7868e791dae3c6c0be835b0a2629221a3c0550d7e1b0472c8e5b1ca650ac190834685730664784416382c63be4190800d1df61afc36083651daa0d6c636851308923c220ccc5130571058e00685651e7e0d940cc844902c5059e281806682c7013c0d380730e0e0c840e889810dea2064386873f04d60a149f893ff02f2059c0b180bd29a5260639a8f271dc202c40504735814202d49ee47078d8615fc35f8f0d1dae3c6c78b86d386b6144c2b78d08833300341b286c30862065c224829d0d861afc360857f0da60c840cc8513147632246508c6d16e201ec0dc8e728da71b0c2bf8f0d1cf23b5c78d8f1708220d6c2b78ce28acb015472c8321089205922b0cf331e621b0c35e8e7d0862065c208817d14c5103e00b8068838b183469741998d823a147718f5302fa104451c41658d8615fc02a86bf0d8250ac7338e651ca6049e2b78ca0801b0d2420786c1001a1af4141801700aa049c72e8f3b02ca0e8422284390ac20714a6794c70cde3ce432d842082cb0034132812702ca517c776802f1dfa013c2078f3100e6527436086bd0506072c797836f03323aac05e81a500261b4c40c86f50142029476d41999dfa103c79d8f2f0b5e1a1c34785dd00aa3974006826502ca3cc436086bd0506006ca3486c3130210ec08c84311e66051c20881991d1229822b0c0170df5071634786870ac1049e093844506c60712093c1a700e6103c0068565024e10ec70c94690d7a) (ReplayFast.packedGroup 6 0x28de17982069427041c08780c505e126062b8845891f7030409048b5a80e1c8244ec03900d11c0e021849d06ef0ddc1cd46f1842200441d440e380fa038c38186f0903f0644362481b85b20c8a40cc6570bfd205e2a184a2902b42cc2d590c4838315c40e0481386e20e5a408c1d70409121e9ba94fa81cb121c072480f893a0e6a406c4d70241202e00d8208900f1b9402e480586d60ea2400c0c102311d26151874904d91ffe3c586f4804f06740bd802704151ff6213808e8ff30dc41cd428980ea0a1c0e7828886ef0ddc1ba869a8feb1e542b947ef8072019a3f6d3e307510a261518288835700640d5472b80e21caa3f3c04f27051f9602292fe8fc300dc03346d980a21b623eec0f725dd1f562a594808fa70a9ca3d47cb80ee3d023e4c5df261d1f160cf94be8f770f6c98547b980aa4bb202ec04b00b90166025805880bf012c02f405b8096016a030c04b00c10206038808084db01d4136416980e605a21d4c051075101f6038807c87e701dc1f943a780a20e9a1d6c05107590eae02883aa8423013c1084115809a04521f8c07707e10fd603b83f480ff01c403f43f780ee0fda137c07504dd1ed640a880a8f5b20543f247a3902a1ed23adc8150eb51c5e40d87168027204c009479990261fb23b1c8130ec51c0e40987028d9f205c367478d902e1fe23bcc8170f1902fe3bc80be8ee71de43b947598ef21d6238ec7790e391e563ea87d28f1f1f543e2478b8faa1ee23c0c7d50f591c6e3ea871a8efb20143fa4777900a1f9a3b3c8050f311d96402878a8e7f20143ee46d5903e1b5239ec81f0fc11ce63bb88008e6b1ddc3d1472f8f961ffa396c7cb0fdd1c963e587668e1b1f2c397470b8ffa1f22383c7fd0f751bfe3fe87648df31ff439246f790321cb2342c8110d091bd640786848de7203434246d5900e1a1205fc6ff017d004e36a80128d9f1b3c009420b8156012c10546ed8d5a4d8230cc6bd0c310cd636083348a5b1afc296461d8d7a1872297c6bf0a5d14c635f85308a571afc295461b8d7a186a30fc6bd0c3d185e35e861686771b0419d43378d820cda199c6c1066514ce35f853283330fa40cc46d380aa504a359c6ab0d651b4602a8e6a8cb30154733464980aa3992303c0551cc5181602a8e608acb015472f456180aa396a281c0551cb110d602a8e5688430154729440f80aa393a1cec0551c990d6e02a8e4a86930154728434780aa3972190c0551cd10ae601a806685131cf4136420ba8ba01620e2c595004106ae00f820883334e1400641678eee1e52093c0392629028601b86d080df205c385400d801a4e0403794791d5d01be03b800d02b201bc0cc81ab043a02849a68edb1e4201340cf94471dfa4ed41238cc51e1e3bb414393c6814306ac10e800d00de06641b080a1276a091c662830100ee4e047508ea902ce0d6c09340a1801a01bc0d58199014209549b441ab801a06640e2800c83334e0402a8e5d0602393a050c077043a4e040cc8f3f02ce02841838ed481431afc360817701864e440bc81ab1e7e4e040cc828901620d6c05093790de60a1440b820b0e3e06fc0928e8d050e3a42144d4711df5059e9c08ea11d523a8c0d080b106b64de4142828704163a9a093d3b50d7a014445a8ead088e39fa037c00d02b201540b3812725f2092c0378e5c824f003402a8127038a3972093c167001a05644f98215081e01be0b393b5001a01547318e5900de1834735406f80aa394c0d08077276a1afc3608447087a049c03785a5043609ae00d817684d3007400a839a82cf00340b38159269a0c0c77e4167801a1a1c0b3826904ae1ad2134c00d02ce071603480370d861afc360943a834f00e49794199809a013c7524167a70219620b0c28300cb006c9b1400d801a4ed4032843482b7007c1ce41278d7a170c9d24065801a4ed402a86bd00ca049c72e8f311e423c3c0ad8f3b0c1a05840348037007200d439c829b281a3a2450f41619e764ed47878f2100aa397435e824f048e19c479c8eed053619741438bca82b710f49da8f0f08923cdc289860902b5049e0328365001a4ed402a86bd0d82049c7318f251dbe3c542b2835b064200d463c8c7502ce11247a886390c8631dc639870d0ce1049e0328365001a4ed43608199024e069c190816100d2091c14d86d3038a3b9477b828716dd099e0e98204834f069c1b293b5198a4eec7868f1f1dae02c41ad8267006a01a410e824f048e19c478e865d11725292133ced70d861af40cb873f1cf1049e21e812682c31b0c35f86bd0d8200dc01a873900763a242198a3b14820fb451c4127801a01941b28199276a33149dd84490a061c1c52e80350d8615fc9da844704ce069c034821d048e058413581270a2602d414393c526f106669da80551cb60d1c2248acc80cb019421d82691e6200349da8f0f03323cec30680551cba092c76d93930ac109a6032843b04d20154731800d03320a22134c065087609a2147c40f042d09a6006819904d20a26144866f04960864386801704290a26125836305a509a602a8e6b00aa4ed472c836303890666224806482cb092c207821480df015472c86071cca398473482ad00a20dbc1e193e880cb00349da93bb00aa1afc35e86ed00ca39747988f0f1db63cdc125851300de3ceca65860d11f61e047978f410f1e206437a80a1014a))))) (q (q (q (ReplayFast.packedGroup 6 0x8523c9c3f30c8e1cbc3c94f298a2605a2793c04d035a5092792c47b1e470e0434d4f218c4a188c6ce4f1f8c4a368a78ecf1d1e3e24ac06e8a649e3f036406f89bc9e3b25d451680db18491ef63de81849e331b043624f178a8215fa789c4790a5610fc2704f11832e065401e808e9e1f10042194f0d8a9e145214cc1f905313c2e28586b69e131a641784f078602479a782c0db1dd13c0e7819059081a414a781c41108264572780d1550606487277fd05b0606424277ec5fb04353bee1a983629df3113c1c392a09def14043e14ef58dea1e042444ef38f021bd2778c6350d951d5639f87549ddb43a40be90329dd713cc99d4ee988d613a42454ee78d52044c27480db097a4c9c24547598eb21eba772c02500b11c9639286e89dc7069c1b34ee18a9e145a76fc7b510453b760bf90869db7076c10b4ed983a6091410b4ed7962e2c0c1c48af09dab19e433f84ba83c307840f1869a9da71f3c2ba4ecf83a6092410b4ecd86de0eb479e83f69d97013c0e686ce9d870dbc2d783ac817b02f47514ec18a721e5a0f7c223039a07ba75dc0f705ed3ae6149808e9d6f1a7c3654eb58522075413d4eb39d663fac11592129d6708fc112823d1fb53ac602383769d5f1044206903c994b32941d34eada2d245ac2d49140998f0f1466383aa8e9318343a44eab87b60f448af47458e721d12754c043021503962e8821a80fb516403e403380660392752c0cf02ed3a8e02693b8839f0a8c0e7828704d93a862d383a89d3f197c1604e9d819204821a5c32f06953a6e197827a9d33151c044819a9d2f143435d4e938876160a742d30d11d5245e1809144922b11ac272848a91d711ac475490d89ca1544a1b89058aea23e63ca882691d71394a1b848b11c31ea441148c58a8215f2459c0f305e5218634682f2908314f436247d78a7a12823cbc4790a59043e061816e8213043c00a8108873f1f5c1cf871b00e21e5c4308073030a061c3ca878b0f02245c27188b3120a06d4420850b0a0a231447048b38f2e2184283850d11c2036c42047d791f22384413839f0f2e2184039807109c61f5c482850d0a02210447580db08d6061c99a848a8faf1e5c430891700e601c43eb8e4b030e22cc06d88410a0a3a123ebc4e30f2e218448b87190e3a1ea43d187d7122a06d44208505118b2314475855108d64c7c4868572922b1c743eb87190f52138c3cb8861122e15d42a888eb0a0a210446280db1d2e123a47cc79710c2245c0398071073e138c28384fd0a16241447588410aa206d49ad818511a71c5c3e74797873e1d9c47c891700e601dc3cb88b311a62414735878f104e245447084fd1d0b23ac72dd30d286d245648b84e300ee01cc73587c10f5211b42448e971189243627189170d4212ec1dc88c491a71d9c47c87971166245c03980770a02141c47588e10d42155c70c878f104e4c34366479789c6245c03980770f2e241428685010a0e210447588e10d4211ac2ab8e190f821e8c9914797922e138c03980770a9e39ac3e087bf0f521e8c3e785750ae606f4420850b0a0a238446288eb08da4c7c35083b909751d9e35f853b0d89105e23984a0873f1e5c06a88c5122e01cc03b807111a624141cf841711c2151429b886111f239ac3e3871d030d0e7e3b38915073e2312469c90d118a234c29e841711c124564708e9509411d9e3b388e1121a1e5c24f88d38d8a1af448a4767918a105c1cfce8500e601dc3b38e18872b0e5400c839e883b10742334797918a3a4c470841700e601dc3cb8e191d091e5e74988e10ecf3a5c74d87c0882f105c4828e5b0a7e1f0446987a9070e3a6220bc07300ee01c43b38e1911f214e4469844f070e105c3cb8e9b8f523a6698f88eb0f871ab435b476780ee01c43e187671d3223e429c88d3089e0e1c20b4e998f821ea4278846d09123a5e1c5890c9d273a4c2518e958d161ada749c90d0a8618bc4694e918a9e15d2746c53708e6128a28ec5570a393a2e23587a709113a2623984a69d0f0d041934e8591f23a0e35f86c49cff1af43624e7d85ba0bd273dc2cb0ce111c623884a49cf309dc19c476d8f521db273bc539080214aa739c7a70aa239be3e785729cd7153c28c4e6980e601dc70c8e6788da39969a887c086531a0c1944e6385960d9a07fc0ff094d39862268572922b188c48a4e5f81be061a72dc07300ee14d429e8e5a9cbb0b241b34e5b91f23864470436585920d9272cc2770c31395e13b83329cab0b741994e53859219ca728c2d90651393e08082f69c9b0b141b04e4b80e601c4722c1b903093866236851a9c1f0cbc1a94009809e1e149f3938927da00241084e0b80ee4dd2100c0150401363e29c85308de71ddc37948b5837e22d403e4d2f815e028c056909e9a4f0dbc1e58ce38752331e73a805c998b163c30b4cab8a82066a654c02b077e0ea4652ce7500b53286650926907aa4992650c3bf0792499a64cd0c70b5e42ca01ac03501193246064816e991b14949704c898cb6169c3234c7b80761bea2b1c4790a6a158c2954c7982320484264815698ef080c10282df05e531d60b7817301a214aa3a4c287039e1d225d8c6e100b9203e022880e96e3111c1c14b6f8b2e0712566c5450d8929761be837b0d35293e01283d1082a016ca2c807e94931bac39a845e947b15043624a3b8cd20b3a51cc5430d89) (ReplayFast.packedGroup 6 0x51d4a044b298d821b1429f8c61083e51a42fd940328122ca49e48f21286a51c497891ad81be51b2594d409261651d406a8109269e0d8c19e88eb165237d48d68d4ca8eb50d4a3680df28e318a46b18e1308aa153c88c546d94fa2a1c52c854f08aa0e2c95054698bfe519e1628366a8cb38043148df4a8c30984148825ea87f1aac2ea54359c7a35bc6eb8e1f286a50faa2fc351066951761d292c0a88b1f0c2828f0ca86b2a4c06f8dd6a3af0c2c1868aea9ad718e43218d6a9b5b153c2a88dac9267037c06e8932934313cc4d04f0d86fe0074356811909c1346631c864318b90126741943508c60fe42218f190a7e108c20f8673009219ba2ccc46d1e1901261638291088609cc21f85f70b3201248eb8d1906165112a27c48909760ee42b94d198616346467a8d2115d246b466b51d7a5de1f24a24944f0c4630fc62c8a2d189230cc629854f03720e948eb40498d821ab43e18505021201b4024802105ca11f623e869a8f932fac5f98bef17da2f8c5fb8bf10a9e0e2c32192ac8f771f243dd545988da516470c545b9e1a51669968488a89f188c6014deb8aae37aaa24cc431462313462a8c63180e473e2a781b90716473aa23c04707355116311830d15c946b61c581eb23fa46b42b791f8890f02d4243544381be3992a1ed43b287950fe2a7838b221550f62fe8676a877106c3625435859250d2a1cc4230d8950d6231942d888619caa15c317168d330e6618629196d46268c48154a80b50143075427874a16ca307c5890c86183a64ec3411939507e311940aa83715442ba541381be2452a08c38b263d35a66b48d6ea6df139406f81b926de2452a07c6230c4237daa06c8250d95502e3108e40a81338fc3148e48a80b1ed43f94eb78c7a3adaa01ce270c5238c2a00ca7f0c522a0a9ffcc4927f718a462753f9950e18a454953f7836a264a9fac4f109ca2ff29f4c0c30219268627884e513413a0e29c8e82a7bb18843118e28a7af31243118c4ca777514c36553b58c42188c6e6530b9bae4bc63148dcaa5df30943118c2898c3318462a862118ad3186314862318c1461634f930a9e8b02bc7a24f43854e3d0a74fc0b51d3d331e0578cc6810702bc0414f29889a4612040c02f0101176e1e585da9e1f4bbc9784ee783523ca2527c5391e1d07be01481ee8a3b11ac773413588de1472054c0a9149d009e09a80269da302cca3a47d582221f523e9c0b10fa53b2602893d69d8f011c9dd4ebf86864d2a75ec07300ee3b2421f8ec700ea3afc9da8ebd08863b44347868727b94e6e2df939aa7cb00fc10453e38b5e3d029f0c16d0a5a1a6419c53df80e601d472853dd8b5e17741cf53db88a615ca9ecc6a10d914f4e2fd9330a7a3177c35a53c98036005410353c783a6085a9e2c2dd06694f0e122936aa313047c837c8fb02ad3d066718f409e43010c0864da79e42369c31586291b35369e7908e3d0c5e369a790c6211e413b768378edd23113e0e7ae8f9b02523e0a09ec53d094504ce7ae8133027a3dda8c2c3c526a11dd66b487751ad935a631e86391ad11f268c287c8a5db0ce414893188f77461480f87bb204546169769184a783037c47553bf871a0e2c57753bda162401403ec02500f914960688524a777094c14893b983aa0812395c0a90e554ec62c9802087e30db420683f0a75f0ce41a953a783b609f203ec0a300fa01629d2c0d10a5205da9cfc13f015601624fbc59507fe185a0f3c9f703ce28440f58a1a83cf079c0f48a2c93ef27dc50381ed13f14e760e9821aa7371a243478695049a4e2e9af8216a70701040454f378b5e3cda9bec543094d4dee1dc901ca6e311b4244536f8f4e1f3c2bb45278a4e05c29b6c5790d8922d605288b4a0df06040bd906ea6c706b425c8114a6c30e2c2739292a6a34d441e883d7256d4d4694883dd252d4d3629c8430a4b70acc155925aa62b3ed47dc83b91f6d4c3e1dc8f988bb70f0c2ed4081851a020222ec6db08b94c2e31e85b2a5ff18f41a18eb6a5f30e9491852f3878e0f4c7fd52f1a5e24a4c1ef9296a5e30f541eb92baa5df0efc1e583c9254d4bb61e483c507964b22969c1d10fcd487615593fa8c0f40441dd9004833306643034413a02a104c7b84ed59daa16ca8f3d1c9078a472a8c2d18507b60f7495d5185a5660f7c95b506b8f064f9c98493ed000e04522edc3bd1ffd17662ed86890bb13dee818819f20593de67bc918502fe42027bcc18102f641aa7b3c4010c2d02f60d280bc9ecb3d947bd8f6102fa3de27b2cf651ece05fc7d14f65830205ec7b24ce38022000c671515f867a23aa8a2c46b26a9433e7c990c5825a3ed284fc3c50786409a843c6ad0d69416e06e848e99530dac654505382663e227f5c12d1eed3d7e7c481291ef53d7609f813b0262433a7adc49b0d893d667ab92472466169c9244f579eae4afc2d492c09eaf16ac2d792d29eab1b343fac7f5104d3d4e29d816d03293d4614882cc9e9f12f499384889e9b14dc3624f4b874a48d23ffc6a50ffe4d527a4c46b26aa15cc3d887cc9e8f095c0364f458dce1e0c1e283a7000a016a7a1c357044a0b027a0c6d904213cfe266814b02353cf629d819a9e770dac1dd83a69e73073479bc2b304213cd608581051e6715142504807900e1e7a798c03b00d53cbe2e48ece9e5b06841ac939a8a4b14940bb4f2ba6be)) (q (ReplayFast.packedGroup 6 0xb1ca2f832d27c2339c1c6910f22161b1c8814ce78616339a9f0d42b1a4136a671f862f1b5136561328d94a7bb0b2ca1e4cbd8a7e3c623dac1790f6a108c65e80490d824f7497280df0c460fa43138bb3177216645c353dd82f21ed421186230c4e2f123dac757009210241c0801d088610dc0bc843f07d2394c19b82650c46360c6cf86251b0e1ed46cc4d9f8c4618946cf53d78d5a1a6a9eac0db12f93bfe03d8efe8af714fc2bd4d9582b20b5419c433782e20cda65ec179197a108c6ca433786a20cda9e4c5510d914ed616b86a70da94d5e2c48643284d2e7e3118b9ea6a74d4c31386311b950d861658360a6a72e7c3118ba28f031e543c587810d4211ac2a8944ea65b1a2c35a530b8f620c0425e52f18a0a1ab435c4c9581ba249250dc6271435012664a8048a5df189c5bf51cf9b2a46b65b4863118a915ee232857aa2bf11943374d958c463652791c44d0c6a19ba790c03f0125394634686b49c430dfc7914dc58bfa1ad26cac62716c901260248cc38eae2e5666186310c5e2e52661cbc10c66366a497c5350d891f7e21b84430ea61df69ab866e8eaf189431186271721012636080490d8a148c19b875706a11d563aa82ec8eaf0b243a9c437285901263a987df1b8a0b240248623125e17f4317830d16191d4e3ef8dc5059201243a986c10efa372c6cd8a8701be1b14999853525b6389c6ca87570f022454661941f1be9365616b82ed03ca0c341508b47006a17f4a304cc3891e0e1c6b1477d8fbe0b2402483e9266618946cf8d990d460994321860f0efa2094365833d06c124be21b86768fbf01247108cc308f23714024843f0ea6394431186ad0fbe136c1ca8505021224bc3178a6319ce34dc6ca838b1e41394666184791b8a012421f87530d5a1f7c26d83950a0a042478e8e510c4a34845438d631c4e0e1c790c1b921dd394667283191365330e0248cc31c433884311862f1af538866bb86251b95360e2fb943e9987371402487530d821b1429a8cc31c42188c3178d8309ca3652710ce210c4a37d42728e269c4336442728d80998738843118ed319863942769c62f14c5330e311862f1985399e16386769987360c6ca8cc31b5138867108d211bea38fc7138a87198711ac0dc855119863b4a710ce2114be037c3128d911b02367c0dc855126a539463178ce69c4318946724e1f871a4c726e2c049197a36f662a8d0f8c5e3062661c7a70916122406f8a5f150e0e345314a5f8c46189452f4cbd8c4a188c60a47538a763c62024c53900924f84211c049192a32f478c8423053a0a7c163835106660cdc1718753040d32f636082c928720a7265cc623111532d606f8e68994f24643118910992b14e478c4c938d561772641c1b90366277263fc4370af52a4e2a18f1894fb190c9784a79a7ee2932534c5511bbd1d4e00a817081ff150c1c980fe80933a0c024854701121d4c9ea8177032d29663df8e6e9483007400c810a947f190c708481b8032081a3f9c2c505411f266b786291ac51d4e1b280488ea31a8c1a186ca86cb151c78c40499d06012413283e90f920d943a887530c4618846e68a89103632e23a9c6230c4238523a8ce8300921f241b2875127f20d943a947df8a021dbe35684da8ea709941f48cc302ba39443b8878f1c324c2a3a8ce8300921f241b291cf1c3d0d9622193b3087e09941f483650c461d443a98c931b9e29940ae8e510ede1df430787f31b911d4e1b283e904ca188c3a88443276610fc2368753151628fc16c87df150a1fce2fb85d88fbf162434f94048ea70fa4132862301be206c2368cbb04ca0fa43ef85df0bee32d463f85890d3e190c9e4860e8ea336ec53c8e1701be328c16c826507d21f7c2ef85fd0bee2cc470885890d3e190c30787f30ea61eb417682210b690d9613283e906ca1d4464a8dd914d2057472887710f1e39ac6e2857f8a7e11942bf47518ea20d923ecd32f1c311d46236826507d21f7c2ef85fd0bee1d445058a59150e2a545208a8d03d60e2c16c85870d3e1f642d1475188da037c3a8881b82ba38649978e508ea31d4465b47df888610dc33747518bbe17f42fb8ad5197a320c0f585870716168c24687810fbd0d969d98265194e29f46de8e131c42037c16c8a930ea21da440d833d06820d946874a9385da07940f58b35058e17f412d47c980923a0c3e4441f883e1b123e4cc6125de0a0c00b801f08c6110c33786730bee0a4c164839b069e4bec3e493d72892188c7908bdd187e314c1a0854f0c864a323dac69f0c86183c3da877d067a50323dac46d0b121a7c30787f30fee1ed43c782d515263862594d2d9265a2452549c1590669012621b8e8300921b041f486c50a7e107c5948a928b3313c4733859895272a4c9da8c6127ba188c8af940a95274c2c630940928062a4c8d691cf0b3211b43e087a9091618a42788d62a39f18a47094a93952634b471e8d6f239e387aa0fc4e30f852ca622184371d06012459453c98fe61ea43d6848d09160eec2d952f18aae51727abc69f0c7a1b22594c6c10d8a14fc1f48b291eae507c9da93dd22bf18843118e151aca2a242cc846d09e2510a7abc6210c46315a790c62318b12ca636086c5083e14fc139843f16524cc4630821b280650247908dd71b7a35046e8854f08aa3d5c91f4f21a8123c8406a8109269e0d8c8af94649e43) (q (ReplayFast.packedGroup 6 0x51226dccf9f09724042564c343068a2b226d6cdad1b710c9e1a086cd28a60c9a9f0d3f527c2307aa56c46f0aae4d52a55c14d032552a607982f6a7770d049dd8326a3730d5c1ac91b8a83f0d041914985867e26126dccdaf0aae36e269dd41f13a6155c4e449a1934234eaa53c9db294b15344e854a18aa2153c590549f9b8e37bc2738d5ea93b0d14634549b9ae6113c6d5475b8eb6208a759ceb3048608fc1168fcaa9333c345588313126d525e06280c70d35512629d852aa6472b1c1858aec9b6f1af49744d458686512227acd45264613d427389d09a8b36dc4e284ef1a895256a4b949509ea139c4c6549799d6332c277898aa92b261c2748ccca647354427489aca6071104981496f861625ba7c9c30b183d2e268ae8f93078a45621f6c6a908de0fb42ab932317121452a49c11909bd524674e8194a91b1a3435b548b86e20eda12dc2610fde096a991c55726453796236846b1bc9516ea2d82f09e4b11ec7928382a90b11b42358cfaa64711bc99154278c6e509aa41ccf9061630b298dd31b23f51b2635086830d9152063bb87b69de711bc779547f8a1a1adaa3ec5411e3151ee2a284a2a8f318c45ae547586024d2aa38c6af0d364ec62c893b0a8db1e9424554698722129aa32c0470732518600f82048d0750cc25e45178d06145a394c7350e5151763d38a5ea27347c41819138a8b707d40fe8020a89f04dc2ba54498a9e3b84701934a970318c42cc8b809de71aa47794df18d461aa46f84ef382263bcaa04c38d071634e2779d4090a2d1236779848ca88b13f435c5443861e2792a20c6a108de155ca2086cca87f155c09a943d9c063afaa1cc30f13d950d69998c40920b24143664e1f89ca387a53eca7d0c42189c3118bc2a85b153c2a88de4a85703d428584a29dfb096477e8262a83f153c2a889c69b53153c6d44f0d86163c32a06c3651985502e18a8968a8132e2425e540586162b8a9f0c4eb17f534ee9f08d3b09da267a9fbd3f71a9213a44d154038d5212f29fcc1250ae9297e3e7882114bd4fde27384f513914f8627584f713714f762788e73263d4f6635a86bb0d5a143a9add34526e1297e350855114bd3bae2a88f568ef70e1c98f46cf81ba3baa1c7c6cf0ef60e3a977c01702b53b862368ee09f070b8c199413382663e0a967cf2306654b062a280f50a16128c3458f0aa55b114c22a8bf8a3ff0b7408082f2a3fb47f4623854d187547f62a8854f185d47a6a1b8c64a38f3a740a751c39e460cd2887d10f250a15c48e3510f8ada15ac8e15103a38a4a0c2b7928a9e470b8c17280209e1b0c3c186893a9df30c345714ed386160c3c4c84e538a161aea3b7c5450edd29662a68a5925b137b63fa86c89b53154467d4d9f8aae4f623b7c50b0edd366e2828d378bf64c02673c46d28b52f2e2a8935a97830dcc2044b9589762e263d187c094fb29f43168629178129f671e863117950e0629e8f188093012469b8dbd1a6e110c21b80490702394c3a982c719ce18bc9f04a63a5424ad41df901c8edf03d42544183836a060a1c0c0491a6e2e52024c049070214f42838c7e87030124531843f15261024221837f07020dcc6c1876f086e110c3118b8914fa29a46cd8643255a4b049678625077234ca6cdc6251b312e266fc8d67171238ac2758d9a94fb356c6f48e2514fa381a6cdce171bf238ec6b38e2b0a9a11bc2c482d70ffd29a62a78a689b2b0d0ca1b4d7b861634723b7c4fd0edd35de2a28f189a6f2a4c0244ba387b20f4c1e39290973f155c6f44a958d2e0cca531c0490a6e3c62211c7ad0b650cb629b8473008e010c253404980920cb42118c290d82298c9ee830d1635012619684231af62e7c5d18c29009210241b983810032007c221843f1b9608240f68d831ba2086c1858cf5197a350458d838915292e7e1968423088610dc6148e5314c70c2c67a442388460cb43138b9e8847108c5314cbd8bfa0b2c12d4a95841e47a2531c32d0c4a188c6bb4a1f870e51623efc37f1da5108e36084230d891d5e0c7829e865b012454a84370eae0cb421f8d370fbe32f478b84091462287c5438a6308861d4c00f801907020dcc0f6838d059608541048d8323ee47fc8f485af151934de54a8757065a3c6421185411b292a560248757065a3be454a8d8b06ca10dc69b4d8b943e18c45434d37887e10243ef8753003e00641b982cb041201a46c58dbd1b3634dc6cf85570a9e51146f64a95952a0d946d44ef980921d5c21f8f190846102421b8753003e00641bf8373058e081c0348da91b1636f46cd8d371b3e155c2a78ded0d5a3b4e786850509b5367e8fe92a1252a400c0f583c515f934de1c6838b1a6d366e7138d9b1ac6153c77c4d8b9c2618bc6c54d959da62a1a52fc6c91e4615ca3f8c4f1071612223abc32d0fe21d5c1b28a1b8c46286a3f8c32d00923c6421187f10a82297a211c54708451fc621f83e90812110c1c08d831b3e188c3128d871b2236642a7869f0fe220843da4b8998b218bc60e47f18b1211b43df87f1101238646ca860e8f6b190c34f86c88b33188c977432d865a1ed402491ad01be440c5ca8cbd0b3218c41f48b888b33389c70983e90b32358a5c4cbb5177616645c451039c7e18c45e643378c622da2196c04902f2108c204801d086e110c72983370f6a0064086817106e636a46de80df0ea6) (ReplayFast.packedGroup 6 0x87405a824f04aa40d481985af1e7250643a5958785820d748185585ab0a047c08c84c9002a41141e480671ec15616ac28f61029641141e09582ab0b0f14ac1c43b208556060d3957f844240caabec439208555ee2d7836b075955e6abc9001078a4a7aabcc3b9077e406aabbc043020d44ae4b18cc18c6626ca5ccc6310c5e2e624adc62f12b531ce639833f1981414e692833f19753eee1a1834518e1285e1a18c7289ab132c262869a89a3134426a935e930b26144cd4145828a3eec098912a828b05148294a11868a31ba4aec9331389254e4a9895d142e0374508495d81b2036c5ae495392ba248406f8952aaeb04fc0989124900f02bc403956caae708e457c55718ae20f0422f479d881a55b4306879d1d1e0fcaab7c045021955b6206845aaad724dc4a080df123d4f5676d8ed9053d451e1b9839a9ccb39948f982431f81399611b82391fb5299e8a38f00925b24b453380dd145d24ce49993d514692816502956a8a2b11b47328514940b28140de81b513f5281657181b3140955ae4a3893b0372247aab4c63116ed3fae21d9564992f325c19f8cf8993f327c19f8d069ebf11bc25d4b858c5e2e12470c8e126e13d767ae8feb1ebd5176235945d0911559e1e283b920095596328866eaac70f3c95955618a1a14142b353518a720e52872c017003e0e6a76ecedd21c945f6997851aa1d31a3434b85d4a1bb177c1e593509ddb3bb486e5077a0ee45f40bf90e8aabf16ac80950e382fe41e27bccf7921c5218643086b48b3f40cc2cf903caabb0ef47e74fc99f9218347ee555b83f252a26c7c01d08fe05bc6c753a981120b249d492e8aab3023414f5557a60e4d1c0219544aaab37dc3188baeaaa718a46fc405980b20722aa8c6311531553e3148c64aa9b18c44a9554b8ade068c0e35549987211545fe496d92ea18bc4b641e78302079a73ac25706cd017e73a805eaa0f109ca8354a7843609626c0c6290c5636024dcc0df14e924a64b8892901be26e269dcd3b294e27929bbc0b526ed551e2c78618aa8b09dc13c8204aa87150c73f55419e561772a9fc21503ba0bc2087c10f1b1d54f616f82f0a84f179ca13553b809601340288f94aa7306940ce8f88857754ac11982ba9e9b1afc7a6468388d61a84a1b855109ca1a0aa9bc509095154d602284a0a6534c742359328a98b163ca6255338186031c29652138a8a129a8fac18102f6418a8c1c5ab2a2d31ce695834518e543ce879823f047208b48f250f3a1e608841189212a1e747d411291f2a1e317f435d50eb8a0e1ae264ecd05193a381283fd0eb02fe05ec83f50eba0d206048c150e3a1c640fa86fd0df2069439682290e502fa43ca870d0e102fa43ba871d0f102fa438a86fd0df02fa43aaa98d03d206a40fc0e687ed86d60eec3f650f5803a0482873d0f5209205f4873518b830205fc8c5552b805254aaa97c12d027e050c7cd552d80360412a43c5c3042d50560f0827a8577521c15d4059a82a0162a95c23300b10d269c88348970f18b43148b86aa5303340905523802a548aa93c2db06493fae09b8f5d1fd5549603a807320c94dde15493771d3d548e00e8398a6f301d4151828726f1548615182c0a2630bfc898551f805e01faa70c30329c1010602086490d89295e52b85eb151d54764b989710aa225f2887c311061a2fb20e0c0b30381440e8879102aa37076c10a551985d604dc0c08922821700dc085551780120ea4a8ac00b00221f9a4c0c3c11301544e31686270c8d544615c8258aa1f10046c7550d8182047263fcc7f0a55542e07d82f6aa1315342ba415b808e056c1044e519ca20bc2a81c7fd004203a41794edf9dbe1b32a80c6990d1a1372a00c68d05e1292e5258a048de71bcc2d94a4b9496398ca0047538ea6194430b54ff8ca21862a7ec777104953ee203852a8847108c4114e4585b6391419f87150ed20c92a7cc047297d4c8e991830d06222fda384c0b50e1153d60c58170a9c7012ca7154f3848e4daaa78c36f074d078e13f827b03c6185a8ddd1bb236e12e489054ef8b0e53b63528ef4a9d7083c2dc47898f4e1e22a73c58f1cb1539623584baa9c30c0490b54df877e4a8a8a3c30105fe451a765c0df091d2ec60148ecb176153761648670a9b3396413b8a94a8573c641a94e9f85523a7a835c6ad29b13d162a2942a8103029c04044178a6e105a652c04d20d51fb62d787ed1e6d000e39b86e700b2000c10847c582563d141e293090f8a003c0008ca4a9b70b1c0fc8262a9b3140435c54d783f20bc21cbc045072d535617082f2a9a7142409e54d183f24c1aa67c46d01b6122c99a9358a99b14242be54cb837215d2a64c283053d531e2a7934aa96b186497385dca4c33c3c80094b520454716345868d01a546e68dc926106ba47128e3d1c70325173e2e7869a9d53066c0cb80c31d51470e010816b238550a623d83828ac350a42b054c58c9e186233ec67d0d9911f6357847c84d709ac13d54c386820c92140c1d50501530606481188403006c10054bf86e6008208ac115000e4dd2a5ec60d04d952ee34c82f2a973063c36240bd897202f2a5bc2ff248552d61de900ca9672bc44758af6a96319dc21e8670a95f0dc43fe4ad995b20cfc57652bf819a1a6a84fd2bf213e4b32a29c27b0c39512607680208ffb0b7c1708020808301043fe53f588f2)))) (q (q (ReplayFast.packedGroup 6 0x4e629e5c077273310fc8205309833e40c2330c21d049a198482443c7852217c2007d035039a40fc79b87370e7650649c493090f0e003c1e39047096212e4adb43c7a06a10ec82195a50757579c81a903f039a3cdc39d8735206254c4ab8865f0cb640e463d9048801f0acc2d7804f206255ec1d683ab207a002c007803b078e411c21d90432bce0f04a12898120890f1e091903103464d8c9f6902d0162052c0349039208a095c1e390488f97095c036843d209631ec81e93cf2066059481a81cd0f961fb621c903e8f9710ec82393cb0fda3cdc822873b02961e1c81684b92af51cb612b824b0bb1016eace83c52bce0144157807526ea1b843e5805b0b5e40d476c903300521cb402e405b80ea0abc02895e70dfa1e1c9ba86e1078a016a3e5c0512bce1bf43c393750dc20f142d2805baa0a57641d58005205a12aca25805a84df579c0288c7b206240f40d183b927d5057e1aa95e72062068c9cc954a8107093416782850c6a4e6c1d08e6d088209b482094e90efe4ff474794bd0b8e570481b82af0c1a1f2c041826f063e057c81785252a815706220904129d21e1c37583c52bce0a4481980292be552f676d8217039740dc0e58741855e52f2136d5e70b4a57c47b083c52b8240d41268ed91db6085c1679033206e112422081cb050a00a48259041055e183413687410dca57ce11b805cab8316bcae055f1a06257be13395ed88824102af5c11102a157a6266902cabcf02cc818427d83aa0a4413e55e58032019aaf1c0ab206157860f082828c970aa432555dfa73e40c2aeec5c9042d050682281412061576e09f9030abb312e41d555d785220b3a325c65d05811556159822f088a10e421f864b208e410c82083dd015e15742aa845e80bf169c1e5805f075557562249046812f575481b8097087210f421b903f209641042d395d71ec2546c9e1821d2b5e40caaebc24b2a3557561579395887a412a396ced90be308dc819445b80520f74ac486eb0e6a1ba439680af0cc2412c32d85a708b618bc2f8466180520f74ac486eb0e6a02bc22190410cc24e52aa5c0af027e552a697c21d089a093c12682491ec240e469790330052111c81f83c52b121b9c37c84492062411c09f81a306ba15bc0e355d38496093c81c9591209157461108231206a573e0b29038ab9b0c0481655cb913a40caae4c4e30d75571e2d585a9207e5716223904a890f197c24352bf8242032c95f55c3824604ac08c902cab5b12ac25c95acab731804141557f879a2bba9e5c21d113a55fa3cdc0392afd04563cf879b27960452ab6c21d279e40cc384822120691c262e4828e8c7715bc6a4452783420a9c9ba42bf8a4e40ba133c05100ee02cc31d83b9078256fc81e9045208e00ec63d9039290e26049ba871f0e8e1c24ade845506ba0b0415f822504620a1481a8267206526060cf819d205a40bc0a584c90192046a31dc0b300a201dc31d9039290e56e43cf93ed0346067c0ce9047205a40bc06489812ae251be822814b28dd260632f95c08c7702cc63d8eaf1e8e18ec0cf819d205a40bc0a5904513021e7c9f394f109563a7231dd5c3208e31ec757903d01660dbc02880772b8a0ea43bf93e71d1e1e7c9f683f32ada18ecae055c5889a0fa463d842f1d5e095c2d293cf00d22bbc81980170442085c81a55c398f63abc059856f08b21e7c9f394f1097212c4816904502963d1aadcd3e70166014403b94872b86411c0d1856f26ea1e6cadc55c3a7ce53c425595c3033e06748168e9d205d570eae193cf2065570e028807706ba08c49bb95c08e13111481f806d0e125706224904aab7f01dc1e19049077240f463d9039290e40c40598051034615bc9ba871f2b7d521e15182a5055240dc81a904b03b6093ca4340b5854a014405a84490886411c82080772062068c2b7937527da1c7c3cd93e72b720ee481e95bf82c656f609195bb86ba071aadcc45929e23abc25c84b102c656de81695b582964112ad9c3a90b564122ad8d039046602d4154958b0cbe3b6c15e8287206d3a86750845eab5f00a469355ad824240b2acac4432081087e10f957b0b5e1e149c48f38ab1302bc02e4ecd816a198c22f4709ab121c247b04ea1878a5414a7483ab2b2a41042a9958e8f23169c1b7860d0f963b343c884b909624f9c81690451d420ef41e5903d1ec2052c0b14745855e09b43a28646ab5704b481852d380ea4b4aad4c1a32b4710ec823551380ee10dc82042298452087c113904920664f3c7b047fb844a197c05a82b30b5e568cad3874b0ff6544c15e55a78b5e4f9ca0c83a900223cdaad1d5912092568c7b0825500720f0403595a5a08a052cacd55a3816a0acc11393e3878a4f8aad0c0b12061567e823959d834640c22aec0770ab9566e181902cab3339b43625597833a40c2acac36f2082002c15480b500a21bf439a958f0cbe564e7689030ab2308fc32f82a9016a564415e85a72b261feca8955938cbe0aa405a9591057a169c1e187990c6217c2133c24704cd56462d383c30552197c05a874b0e8e1d3c9f3878d0e6a3a841d5864b08be0dbc2a890412b1f1104823558ba072197c10e80b5078a1c24824958b2b1b1e143748ea1000a0172ac5c5a70be71cb42f94709855202d410e83c527c640d432f8249206600a402e86e90dd61d3439a82bd0c661c22ac4c2a90cbe) (q (ReplayFast.packedGroup 6 0x1441b783ad26ea12ac95f8f7a80bf505c306805f039e40cc124936a80bf1de41b7860d07e61e3481c93a10b4a18ac32340138346382a008c011205a059c05e902f01a2033c00d8e6d0136004c066805f208e02dc037903f002240b40728f610f8a40c2009c011205a044c06680bd205e0344067801b1cda004c7b080e50137412c04d821a81cb01bc81f801b2ba60852009c06f207e004481680cd00be411c05b80130036050498480e48283017c82380772bd9039602686fd0c9a1e1c002821b0b4a5412066c05f2b06411a05bd5e72b05017e05e902f01a2033c037903f002240b400d8e6d09720fd481a821b042a026c10e904b016e568481c93c3049a092c81990491ec200a4098805e816f02f481780cd1c1e40dc03a8011205a06b4037903f0972004c05b95ab1d4500262d78229001254541d640bd802240b405e816681a753a482040bd817a006c10d40bd8036085405e903902b20394008902d034a01cc037903f009a004c0b480d3028209247b0937520661b84098952a82d3135410e80bd2072056406680e5002240b40d2807300de40fc026801308b65094825874d0b86412433182c106aa0d4205ec15901ca004481681a500e601bc81f8013003602f482182152786116c1259033209619847b040bd82b20394039806f207e00448168013087610f482380d3017a1f2c7ae40e580de004400d95a10aaa40e437780d3a38a43a42ea869501a501be03780cd819a40ea037c011205a013473681b107ea40d4072902f034a004c03985cb28c64eac05b8353063e01bc0b445cbabce55f2072c0cf01a203922b1ce0f205d0fd6008959a83630044816801b0436059e1819034819b0044ae6406f888a10fc8238513208100460379035012e01bc81a80cd002240dc02780c9205e01cc00981b1207e111421f8447208e410482581a90a26183437e816707e906c60d8904300de40d40668011206e013c064902f00e6004c2b1904b0892110c82390410352144c1b786fd02ce18241fb456383a203248178013002a3cdc2d7873b25a61e1c0d485cb208e0dbcaf641b1819a004481b806f206a03248178013087210f421d903f2096411c2d781a925a50336037903501920334af38555208610ec21b8533012e06c420fd5e31ec106c681795e7208610dc820843b208e144c21c904b2062064c058903903621f2c2ec41b1a06202c481c90352bce410c21c903f0b5e29ec59981b104a2275c0079032812f08a481c822b2b023d82008c0c9205e565c0379035009e0324817807300260054736941d284a4fb437e871127121cbc9f38167012e412c2b1843f088210dc81f9047208616bc2e5801106d63cdc81e821d045240e420f86011912191c824865718f60b4c0af8f60883f02dc00e801b05060c7c0b48511083e10222e5c3a92a0a0f047b095b500cd158e064902f00e6004c0379035009e507438886fd02ce025c82593ed27ce02dc00d90410ac60a0c18f8ee7208e111481f85af06de56141d44563a082412c0398013009e1bf40b393ed27ce5094397860107ea144c8238445087640fc82185af06de191c1d4845107e50fd600e801507ee0fd41b6840b073240f204bc0b70036111c2248443207e411c82085131dce0dbc04b4555abce135621e904288b70874ae98f612b160f1412686d70b4e4122037c0cd0196006c736821b00de40fc072c5cd0ba61a6a037ce6d019a032c00d821b0136412c2d28215019240bc00983a102823d8422d806f0352411c220843b2082410c072958a88b702dc00d95e7015a410c81c843708760934820904720920dbc28983cb07521e443bf903727563a3c773809787ee0c7cadc406f9cda026c0a08f6100a208742d2807300de025a0a0d04b00a20e8410e80730e5a093c8189039209206741ae80b1284a1d3432540978dae4edc1e5802920920924819406f9cda16940398123023e1abc34d85bf20920f2c36b81a9208e13240a0401380de025c825801b0026194c10d40e5a07e086c10a93c30b4a0874396824d20663d84ad79048812f0aa481c863501ca40fc009801b043608549e1821d0e5a09348198f612092025c156c45b208503969cc83e900de004c00d821b01ca3312037c013016e006c156904b056a0abc154903b206e40e49d993a7065e0c7c148902f2066085410e824d049641247b080970052410c1ee845b2b1240fc3708445087e01bc8238ee720810ab6009801b055a086a1f8c3c52b7e3d82156c447207e110c820836f0892411c21e9043002602dc00e80151cda16942e1904907860ea43bf93ab055a0c7c7918ee70136034481742ad80360a0c81b82ad06a640ea04ed3c32065026e2e585ce802740d4158903b06a60acc82584432082111c81f836f0892411c2689043055640dc1529039056240ec04e809b016e007400a831f1e460cbc81785131dce1c3c38993e702ce0fdc1f88601207a4bb481981cd002600a47b08c7b2b7e56ca268c2b32729077e2aa8e6d09a2411c0ee81df09aa41140ed8017209640dc15780752bce10fc820861f0c1a15647b0824f00d115662b5804b07b635742b187751ae2355422f85590db5155600f83b6842316a4159822f04221cec39a87390aa94fae00d93eb205a0ed409053ebabce16940269309060640d40ed85c9206e412403a82af0cb6509439786470c1a) (ReplayFast.packedGroup 6 0x13c81c81a726ca40f42178eaf0b3e0f3c699404f887e410403b9031088a411c0d18439208615bc00590490cb6579c31a800f056e0aa433a804f10de11749b28eae809f003c0059049046a572a007c04f2bce410c21c800e813f3cf40bb400fa07e087408a903904a240cc12590350016412402795e7208610f482585a91e721cec3c38011086e10ec82090471d863b24255902d001e046a027c1152072092c81a800b209240c4008804f013e134415982b10556410c825903b206e111c22184492b8e40fc820904707860dbc2b783a90f061c2cad6855b0a26158a027c00b2092045481c824b206a0874818804f209610f42238449208640fc82383c30b56068ca8b404f8016412408a9039049640d402782512066087481885a91e72506409793ed0346411c21d8981088a410c1d59044825f412481a85a90c6a01dc1cf9041087e176208ac115208610e481f81152086087402895a1001641248189513087a412c32e82a902861d1cad49374822b0874818812f206a0d740a0902d033e04b408a81b1207d045600590490cc656848188115038e1c9c3a695210c9640dc971904a822b40c42b78114836340c40a0902d025a067c1ae95a100164124ac8904b036215bcaea41b18786071c3948ecc8283004408c81db206204bc81a835d048e40cc00590490cc6568410e8123029641141ec8141207e55c43cf87a10ec61e643a6831d0bea07b416141418016412482283d9089a40c422290470b02068c22388c311824ddc825412f80164124331821d20620044152812f205a076c0a0903f02861d3c39a8f3f208a0f64768880d208d059e266811a82875684ac34141854a0f0c2d58ecd0f3e4f9ca0c86f0825f0a94ad0821d00164124818819f025e40fc1e19182825f40c40cf82a5009e002c82486632b4208749e594a2822b1114823400b801640b408a824f02cd045608a904b025e111c81f412f822a412c0a190432062099caca4115836240e4a4381432086579c818800b205a067c026865f03ba40fc0a09045025e55c425a8114828340fc0a19043028202d681a8229016907760a19043036240e4a4395e72062002c816819f009a04b41ae8445208e15bc0f087270e3e1d349ba8e9f00ea089481b951b206906c6005902d0362412c0d3806d206605440ee903f0e12059a0eec14320860e840a095d1001d06c60a190432062111c221903f04ce41020a1c1430f9640e20a1c439290e568421e904b001640b4818812d0876411c0cf903f03ba12e400b803b194a40f4abd836b206a0eb41279476801706c4255800b20864f3c21e90332096050c822814b099a3d1c0368163207e40e4127903d043e40d20a1c00b208610e481881b10016410c21d90470ada050c255903f03ba00ec81e8f3b07761e0c38384f883c35684add41dd887a412c9e7903300ce01a410e824f001d0696ad49030801706c4818800b0346411c26b95ef207d002e0d2800b2b1d06960d890312082099c81f84cd034a4112005c54b001640e463d903d04ae076c22681b10886412c0ee84cd0df641142c08709079a2bdc3cd903483bb152c005903918f640f412b81db2bce11340d884ab207e0ee41b583a70f064f9c385879f0abe117c31e864100da09bc0a58581118506c60088120834b4104226800b2072095c63d903d085e3abcab6957e8017076ca4390312bce1134008800b207e0d740d2814b088a160409090311cda0d7409181c70e3e521c15b84d909a606c49ba804f206a093c79541b180ea01cc4579037205e383c1af41a5a062579c22680110236133426b90450b02050c41f883d272d002e8188267208200440d2903d007652fc02895e71cda0d7400583c1208a052c9898f31023640cc10e84cf098e4de40f09036801740c41ae805103b6521caf380110362002c9ba871f1ce2071a0edd031002215bc2b8946f208d06c6818835d04ce410400881a5207a00ec1b98051290e06c49f383a7039f12ac09041b1abce0044391879f27da071c22c88c30246050c205811b169e41120d2c011034a052c08c41a5877240c413390412bce41142b8814306ba06940e390350e460894ad38443209506961dc903106ba0adc12781a5046253cc81941a586ce2b6a0a0d5d302824f9c9b2903d034a169414741a5877220120a0c1412062099c82095cf0e4640c40a5902d033e048c02895e700220aa41ae95bd27da06fc2b7807302f20afc8234141aba601b205ad03f206a050481981cd016a412c79b94190e9640c41ae8e9e82830a9402895e700221fec825844308924104823807706de0fc40a040b5854a110c8208449208e0fc403b95e7016a3d84014959d29c505a682584432082112482383f106de01dc02895e70022076c81b82a3028356749f693e72b5a0e9a072d0390cc65684223843f2096410410d81d303b640cc81b82350e9103361ee804b00ee0aa424394e31d5e008c1b88020817b111482395e71cda3b648198029088e10fc8259041017a41241ee823b0cb6017440386eb207a1cd41b8845f0ad641141db84c509964d7c10d40bd849a077caee40b7848608dc82490330b863b6204dc1dd043501be1be861680bf505c31a806f206e183402f903f0b923cbc81981cf2072093410b81df2af901be0379039049a546a037d5a125b64e8c03b8e6d0b4a17242df85c7207e))) (q (ReplayFast.packedGroup 6 0x1b8409180608047003cad0800b1ec210f482585a70cba17ccac64005801e0adc00290490046039481f959102d2086a011c00b1ec241241ee800f0cc6090422695a1056e0044011903f0ba2111421f83b5209619d4823904115fe084c09080830199008e2d2800b1ec20f7400786632b22412c2248443208e4104a7493e70f3e564a002c00f056e002c7b0804f207e016c2d285c32096562c154865f00ba08f4ad0800b1ec202dc011800500525414819878503a61d3410282850579017632f800b1ec20f14ad086e10dd64e8c39a8ea080b7013c81f800f056e002c7b08ecf206600a411980b70dd21d34ad8805b02d2085a02dc04f207e003c15b8ecf2066002c7b08233005202dc374874d2b6234bc825404f8b92111c0ef821a801f002c7b09039009e412402d805d2086003c81a85c90179020e0d6902c801f002c7b0822b2072003c0419033013a40dc90e873327fa07441558075012e0174821903900b6002c7b0804b088a10fc22390472082412c3a0815f28e5027604b805d208640e402d804f2092002c7b095d71d8e10fc32b903d208200ac1e8880681070174821903900b6003c041409780ba410c81c805b001e013c824821d04a6093481990350107020c37093ad1e725712041c00b1ec200a4af380112b1252241ed812302620504822405da07210e402dd03f001e013c824805d2b32025c0418143291e0b4c82590430cae016c81a939b1b064f5202dc28500163d8415980d3044640cc148903700b607440b34083801e002c7b08355010640d4818812f208606a48258449013a411c08a87828353002c7b082b30456034a097c00b1ec240c4055804b002210f421d843709a2412c8239041034601dc9f693e72b5a3b0a069c00b1ec2579c9f1409d80163d8421e844301a6410a041c0970592013c007805d20924f542e1904b013a020c821903100163d84055813f195240f42128467017f14f41ca4083812e013c824800b1ec2020c823805b078e40da04ec04f2092170c825809705920a14007805d00163d8404e90430106411c02d812e813b10dc820809d017d025e027800f00ba41240058f6114760b3c82586570cda410caf383c5012e1b646718f37206a4f0c8198029016e1b8437593a30e6a53a422f90410882411c2b79030812f002c7b08097206a4f0c2f841678e8a411c30695ec822b1be4aa540bf817e1b84a0b82152a36072a05fc00b2bbe3d8202ed04900163d8410e8253049a40cc81a802900ba412c79c93ad0dc2577a05bc3c52b1101760058f610052004421e84492086411cad68cc6801f017481a80bf016e410c007903f00163d840258445087e111c8239041209601dc159815e801f013c02e9035001e02dc82182cb06aa002c7b0904904a640cc014821d078a09b4ac490470dce1be4aa59030817f002c7b0804f2092003c12990330052087402e9035016e410caf3816705a20a140d4903f0b5e16c42d683c504da412cac48115208e110c37086e320824e8c3bc86f700ee0dbca7881ef176212dc25c82e90d0a02fc311851307ed06a682195e700163d840148445088e411c82582b3035e41140d4959a835f00a41ed81af0c5204520d4c43f208201dc222904700163d8402580112b3a1334a7b93b682cf579c0058f6104a640cc014821d0096004432b866920960acc2d7903f087e1114820904700ee06bc822959d276e0c0c091814182ce40b2007c05d206a013c82481410286412c2d7903f2afa013c82481410286412c02e90350b5e40fc21f904100ee0acc0058f6100960044af381a9059a111414890472066088c014959d001e4eda0d7c3db0ad62924ac441a9abce013c82481410286412c02e90350b5e40fc2d2843f208201dc159800b1ec240dc0e8860d035240f41b883b7088a0b3482382850c361d042ac8743208a3c9caf441a987a20db440c879c828719a4169414180ba40d40279049028219a4336904b20860acc2d7903f00163d84025843f088a4104823807702bd050602785a50bfe412208ac223039a00a4ac481f10e1a1ba205bc43d209616bc3f6405d8b4a013c824824d00ba06ec821405d8b4a013c824824d1db640dc02e904b022a40fc0058f6127360f1402d904708821874820860d00163d8476c9033049a08dc57e405d849a4f5451d404f80163d8402785a500ba02dc81a8ed92066045481f85a7209610f41564115801606a47b040b7ab8e013e0058f610486013c82580b7022a40d205bc0b7009e412c0058f61028240fc9e190332bc6050a0a0c01108720ec4821814100464fac010414180163d8421c904307ba196cac485f30dd102de0058f61028240d476c9033016e050c81f81a9887202f4821414380163d840148d27208210dc1564141809e412c08ac2b300163d8405b8115207e10e4222843f2086411c820865b07ba157410881a9035e0744817903b206e0cbc75a81cd206504561e58f40816f002c20f405d80163d84117823b206a3b64819404f887a410c0058f6108864104223903f29d21e1c37583dd2bce013c81a809d016e017204ec00b1ec200a404e404f80163d84008822f00c2003eae190308017013c81f800f00160454824412faa3640da027d5c500164124027903f001e04569b2903d077a003c9b2800b20922274819859f2ae5013e007800b209210e421f90432082) (q (ReplayFast.packedGroup 6 0x27c0c946479e7a4dfa320c07500e2425a304c0ab014642022fac53f08ca10c22f9c4b109664542218c431270610b22f8c4e7263e1e241f045d58f9a15ca2e9c4eb08de15343ff45d1a65e39aa040c081279a4fca2e7c343190d17368c5908902f641ca2e5c3d507763dfa2d8c7c70f1e1dcc41385b08b9324cc4ae8a6d01b230b22e3c15d08da50bca9341fb8b861cc20f9c1f303f600822e1c33f068a29422dfc0a31dc916c633e94c28b5b0cfca93459f8c52306a2c6cb0b0c522c3a2b8c1b9151515b6232867688bb117475f456b861631622b1c9b30c5226da176c75905d9157e7dd90528abb2f741a08bee8ab7032c09045598d1a1a4c34c95e082df05bc29840cf819e05d22aac46f0aae12ea28bc345286d13e607580f900410e8634f83a086df17841b744df89ce1e02151c30d0545099e2fe826689b31a849e444d78786559a1fec3fd1b1d107e29e841e839714fc0e544d58a8651a2269c6bd14791346164829a828f051c40044cf80e25492265c3790fbd131e1b8837b094d13166a38d590aa2354a25bc4470c2d12ae0828109008a105a243c53f0b05008e061818d004502d605a957907920f041dd8ffe816b02d424383d5079a402a243d29107b63fea05ac0b525250ea634486970d1e077219bc5511ea90c6e356944482d336f419b8c29063631849758acd1e8a1a1c0b48978866f301c62a831b0a8e0cdc1d48c4d071618c45b480890ece310c631937119ce153c3d383e90f9e398421844598bd2116218dc487095625e20b4c16917e60c6c35a85fd158512ae0b4831317e5121e5188337075231340b48bf3269e30dc63185511b2a117647c94ca88b717b435483a50b0e083c2db438f8b0e16341c7416998c205a462a43ad82ba3b820b4c169066f117422d8c3682d30eb419b8ac31b8a17f43568169186d0eb69998c5b075a0ea4626934f186e301c3528c63074a15443178c19152630a422fc38b26510cde18a897882d30ea46268c630aa205a419b43ada666316c1d6869f18c50eb662d8d0f180e2f7c1d48c4d075a30a41c5848712f24d3c61b83a52652154463143ad88be0eb451c44878752313422f8a31036a0eb4a6793371885116e22d8c0682d30ea462686a302d1117e8d693a91b79116e1d48c4d09ee116a22ec3a9189a13ac6034169a9ba05a431a844d1bd9116e9a7897888b31aa41d294ea883f141c25143fbaa5223ec25143f58a823a4a1f8c12f07310ea61d48c60878f4c9c25f43a99b7a0ea4232853f1e2e0eb436243b58a7a53321d6ca310d821afc4f98bdf02ba310a1d4cef7266630dc1d48507185211ac60384e30a96316c9aa87b30f4e504462a43a9875231521d5c5e9041e48d21d4c62f18320e9e29f84650b0502d605a92b2865b1afc239832d10210e862c486430b690df62c785930505043e200810f0902041c022803d149d0dbe2c38f5706db53f48c2432593424fdc69e89bb09de36ba174c4df0182524a161d48d05e10b0628386ba857f0b6c40442bd88f239da156c5850cf23bc430c42ab80c21a54a8742a9868250da0e9d46b0405073e0e981ce85470c44a05428fa812350c1c48d7c84df065c0cd94210d8904ae095819f041509b6264811e84cf0b1c33842478b860862120c6a50f621cf476a423b90421dac3df8517064908d67ff84111ff908ce781915a83e307c41088b0a84530c541888986844f005c00d8106843f300c109cbf9071a2fea108ced703e20e1c57c41f1a77e3b5a0f7c92d03de036c06f897683df26fc06c8c2683830cfc1a28cda806704e40e08701006507860618170811b00f404641df85c204720eeca5d076d076eaa48c3083a307442f085e715f1074e1168e6483a32bec2f58b44839f399411582211f8d072e34386c48377007c13d41b1829a1f820d7c01b002a0812035c03900d506b613b829e8353385c51f8e12828b03f40a241a58c9e539a0b4c2c90ced059e3fe82f482bf0e4c9be414583fe39f20a0c53d0b0504be00e80190209045608a80db01ba28ca08aca6b01b230aa072c0e521ae04ec7cc40e5825204c47c040d38a9a3812066cde10aa23822062ce0d285a388a05ec0bd225a04c47de40bd827e04b47ce40b7874a16e205ad57907a2403204ed52f0289025ea48814e810709dc30e40618802187202fc1ff02060bd202ec2f105ee031401e8191011a150c083405b818653d2027c98506860d144bf4011887e10ba007c6550017110c30e400987f63312002c009207e0014222959e800b002c7b0804b001e56840029035054a002481f843f2082089c70587470022410c223904b0cbe0b041aa804f06a240ea027c00f000a40d415295a100163d840258009207e10fc8208e0b0e8e004482184472096197c7a140118fda00260279043034a004402d81cf009e410c0078005206a0a94ad080092729016e002959b2069013e1d0800f000a02d2011c51f02e10016007800b1ec2001482184372082013c81f823d0045013e002957c8047001482195a3000a410c007800b1ec2008c1e59049087a412cace82a906de01dcad0800b1ec2012c00893ed27ce013cad683ac809f0aa4ad0800b1ec2012c70586e10b4a3b3c81995db2a55008e03b80052086003cad0800b1ec2008c824843d20960aa402786d729c616940148ecf2065013e0058f61002206b4816805f0232) (ReplayFast.packedGroup 6 0x1194981857a9d870d1475b42bba72631ec1504287850e0aea75fc62919ed1c2ea42870a82cf07dc0b34eaf83c20ce2751cded05e53a865a3862916a53a7e3fe82f09907113c60d41158572508c0cd40e381c604544e14b33858e0a6a536ca6d1666288a53fc0cb05e50a6e14d82a125b6544253cca7f190629e468a4e93876e0dec2504ded8d3237b241ec2dd1079155635085548f8b02ac3e249818a822602744c46525f51bf601486fc8e5301cc39444d588ea1352005c00b0c3139f602593b680b302ac02c421188160842293c0b10a4d0aee05682ba89971ab426547fb8d4a1fea53fca4d125606f453f4e7182020bcc3498acc9cdb01145094e61aa1a535408e4259a9a20b1412c495da9ae53440fc82c50ab20a6a357d27f1fee0efc93a43b38d5e1a5c1d987fc810f07e434294d705be0a64509808729910a66141895c84b307e414d93b329ae07e412c82b90ab20a62697c6970d1a1a641c184430bb9164e2c98d2e87670ecc2ee4ded85be12a40af87fc8e171c2c6754de18ffa378204bc47528b5023e04b8547011d37ae31c84d8811f023c8e34de1aa06006ca2d4ca9995236f614b808e9b7328e46d3483d907a4d1a6d7c1fd1d75368698e8a749b1f06d42bb4d8b8c7238ea639ca690cf12ec616e8bb1268d285e50b8c729afb437c8fa90e322fd0336066854f1bd512ae98382dd095535be165826384c64e741304d559aa607f40fa880c9aa70bc417b80fd0ff920363fe880d05e52e061a882dd260e4c5c1994599970216626a8c2f105e635260d795769437286c6c5422785be089a2edd0dd0bb63fec1e7900a9a8f030ca2f4d3d9c2e15346fc4d338ffa34be25482f29a4f4dc46224d0f95921b2a56acb55167e2b54505823b1669338e3498a3c8baf4ec42eb4cc7a92e041a654c03f0086066a64acc951e3e390a652c62d0c562e4a64ac6210c563682644ce930af9321e2ab932898eb24f41198aee98c715347174c5ba7ba2c9a62ac92b136601ec4b149ef8c4627ba2fad15f088617d2626ce771c7d310e00f8019040919e633c8e0683c7078c30d4c3d82a251440aa4c3788c6330a0a0c509028130a6239853702de030c2984c19837228025efcc07004113e674588208953040c5ef43938a860e4c25184a1072213e21c9c54308ea4b7c27c839309511ef614d87bd0539027e00a8085013d301ea9a84a28b3316646904175818605d25f9c1110d052f7e0778020978718b45df42ed88d6037c176848a97631f741784b9f88f651c2527c4070105051616e81451cf205ac527423b868a531c2a7815d04752a763188a9c97171afc4974a319d0628c25c3c4c50a9e155c6a449318112151c0cb48c58d7a4b921fac3f51189173e52189308383173c0e08c668b9f0cfc2e74ac389360bca3dec03f040d12ae561931888271ef428d440daa6612aa119c233026208d611a8413081a10547b74b6996d22aca5c2c62315f925ae185831312d52da60f68a9c969f019c12f4b3394da3252113c22705e92b0e0b881e1035e39f254ac62f133929b606f80db12d524ce4998cd2949f2dbc72c4a498c52353a521c6230c5235ba51fc46b29dd28ee21f85dc946318c45c249a18c52334a297cc750a5d26161868c04930314342c1497f8c622d624bcc58f296925de4bb86290c622e2a4bbcb871ac92576044829e926718a466c49319aca18846b1490d921a34e43148d32925b4aac94e851323492436315862f1ac921bea878e7708020cbc43748c184ee2a54041486f8892186a240c48129f6008241ec0e928b518ee25c863a90335304789481187221d720b9c32f02e5203607e9448846b08d47b54807a6e617fa402c3bf24491fee2c494268fdb00a409547df9f3e04fc89746618cc244c489941c9826204b47df41c3a60e3bea04ac1c9012a070a3e5c3bf23a504f634c813c8f4314dc744479fa51e48842d592808e1f1c3c8aa479b868624323ccc1012976484a3c8c2251f851e36aba90ce8f0f0c0417f91488c9b193490f478588d63bd22c5d4e122a20bfc8a0438f8b160e3a3c1c4b922f11e0638791528eff09e419c477988e64b823adcbc30c66367226bc4d7203e537c95b4759a31a0c0c88d474f834e053a3a6d20f04563f9a3a5d33d0d1a3c2a3a4d4150c39135e79484d72021088e2c385ed04451d063a08eec8e8b18a46154743a3a246940bd910c843f087c612838718291d0683b818102f6418239dc6171b4d19f68fe867d18791ce636392828e6b01ec0024731877a558a397d2a725760ee4964472d9d96037c176472980e201dc8364727860249fa389d2b30cbe49a2388c07500e201dc84c470f8e1e12e4259927a8e1f49f425a928a8e1b13e4252470b88de33b2384c35906ba452a383c6bf0d361206240847f004102ee01680ba84673c0c1199057082a45b2380c75b06111bf611b939e8def39e497642238e7e1d943bb85a307ca088c2db46f18106110c72c46ef9c5237dc2a88e408dd70e947bc46e99b72409a36dd5391f46067c7c346d9a5b6186236bc27705391a160fc82f68b8734d46bc838b1b3107ee0fd85c3148519f66288557186119e65cf8e2a8cc7153c2a68d508cc30c0c783465da55e4954306929c8c9b0c0c8ab464b81ce064a0bfd347069900e601c8c7681c7045449880df12f502ee05d817f01c5191e3238192813f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1476b909f20ba4d8c85d400383c21444226866b087610e423184372a7601ec1c2839706d2000c051822f045a0fdc2dfc5a92abd0fde59e8b1918b62d42117c3031f3d028e7ed8fd91fa23f747c68f1f0b4e37ea001c0a307ee0f2c117925b0c12000c37f831c800708bc37380030b7e16a485e43f784560c7437f86e70b7e0c0c82e40a38e22028c1e59141236248dc916920b0c12067c1fb40a38e22424c92391b32476483c92580a303460fde30683f7055e3bba03dc65d0bb61f246a685c30e9e07c45868a0b155a01ec7b545c3a00a404481583870b851f267ed955d1fa119763e4822b03e219741e5830322b1197632e9297255e16bc5a647c98f920f2c1eb92228f9348ac1df92348f7300441b18e5d262e0bbc9d7429d853a135a3a7c5ed0bd238da1bbc01106ee1d3677182f7006e398c0344377802217f41bb46638cc63f5a374c4250729198e91383d124790dde1bb81c28b8716bc2e1437786ee4622290c74d1fad12ae255830305fe454a255c91724350dde1b38377095606bc3a744ab8d620ddc02182ef06c608140ec83530d823c6498c84ab0a421a6a1bbce5d0023004433183770d6a1a343f782f086ef198c008837704aa3c22331c70700210dde00887251dc600420e4c1c90fbd0046718801125ee1aea008c3630022198a119c6b50d1a3542008c011046635441b8c80506c508ce1b1801103fe0d4c16e9347020e030c7664031929a08cc586401180220bdc06a803106e214341b1833d1a810dc61b1833d0062143406a84e31c0218a46e58e26853b51841cd401180621f240088eed07360dc41ca829d0062143435a8e8326d65584343868d0d8a0bcc21280d502920d8c19e8e010c523a846fa85ef1ba21ba214ec0111dda00c42ff83950736007c00e820512ba3a0c1bb869305de0a0c3a7829c86ef0e6c1b9850d0d560ddc4f995610f72378c32c40119ac200c428686b50d1a0bcc06a836306ce0cf44e08c851a82135c0088da69ac329f42ff8efb12bb1aac0ff86c1268e0b740748bb127621a6c1b3847f25c24bb23a7c1210e9d1d3691383bf24611c96a2882f687d72974010403192ba2e1c01883eb06ce1ad434682f105e6010c08380c325da3bea32dc74d1d450fae1aa895d170e00c435a868d05e20bcc02180d526624f1c32a81231c920d8c1b3833d138232143928d611ae2522c8a3827d1d463b5476d83c32026196c1f54ea39daa08b478f4d7189ae10fcaeb8ed51db60f3c7814d618caa1dd46b5902b045a3f72392c33d0086035432a82e71ac235c498b87249ba3090c1159235078a49026b8c2e705221c96392948b07360dcc751874d004a3b42392c4d7087e1d34773872506391d36121822b0e9a492c306923a9ac319543ba8d6b0486324e115924a990b119c1a98f1325d92e1e03587079dc63b9211ec23d046e08ac8f243ed96022bcc57a8aef07da24f2018c0310385198e9838352898b2e1c26286631ac100c601883668d1f0bcc2ddc6930d8900c61b1895d1e521c1c01882cf0b761aac0ff868f100b0b741a9468f85e6041c9c2949680630d8c16780310d1e0bcc2ad8f5d0c4226aa347c1ff05de041c06192ed06a500c635586b70a1e00c417986930ab64b947ae8621136e16f631789ea80630a440ff82850d564dac4e082ef020e357400e80c3073600c421f85bd0332525a018c6ab0d6e143c649868f0d8a4db49728535081200c44028a3a8e0f1c1c1b1472b9abe321452d47079e521aac1b3842b05de2574aeb82cf03ee07fc39585bb270a1a6c38392e1275d1cae1b3895d085603a479482ef0e5528ee3108d708e570b3c0ff81f70d564dac395868f14760662395c6ab1ba100c6a9d8f270db63c0c78f8edb046a0ee4018925b0e55374601093b114ba3742215c2f30ab6053a14ec3950d8a10ac14e4f2992ba17fa402c22b100a0f441e29222900b20149174f279ed63dc41dc8f6c9ad72c04a598af28eeb1dd46b54f1f9f923f4a78bc21b04c13c4e74181e09e130bdc01b8a128bb73b5478183bd1e11135e2ed84d69d9304b47644f039fbe401c3068ffc971304c47818b889e134024809860d1fc13c1e8628b889e070f441df91649da30c7437f86e7273e16fc76841c78db63b3c77080a5038d3bb6022804705ed3b9e2df8ee707a20f748584ee7a1960f5c8564ee58586053417b4ee19ec60c0c7b44edba04240543068fe49d473a8c76bc3dd079642d2751cea3078a432a76ad0191fce1834815495d92ba29f2768d085078a4202767cf891d930c0c7d846079e1e181a751d2c32562183492c46058c9215941dc86049bdb1fbc033810305ed164e24e83911d4516466f6945a80d7508c03582f681a70b749a385911d91031606980c48b231a5c2c885929d9b4bb41b3473d8e7a1e926b5cd6b1ae539261b3850d0586069c8c44e3581aa4d1a6abc551152d03166f78e350aae0312642cc851ae608ec6ab40d3a85a034c0624dd18bba55049e18f089ae3188c5a44d5d85e20bcc02192fc9a9b2c6c1078dd09a8335346a08d7111d63572718d46714f938067188e011bae23ac7244e6f8242053a6e5d34f08aa18a46d38dcb1bea3a0c48a8e130f4e1534737441b88ce10e420d8382901f0114407801d020d3b2624a869a9cdb39b417b4d699ad235c22f8c4510be13b1e0e586b48be30e1c1d285f08af7) (ReplayFast.packedGroup 6 0xe520ebc1d728560d8a0ebc001040a15142a0850f03ad0816079842a83af1aec87880cf058600042a085470a76151436180ed01fa0d9c72e86690cda310c9dc820509060a740eb8409093a17141db42158c9e25e2054c9ab133a114c4d140039fde0ee47f8400180021d2c6f680030429011e05489e308a226c2001c0030d7a0004023825905ed05ce21f8172808f4dcc023800300020bdc35e82599eb60b0a023c003000239fc023849f0932033ea4682f2808f00040018e7f008e017635a80cf0d75011e000874b00061af40238a39108210cc7a69333278e398472e8c43076e096435b80b5065a4c1426280bd00b9096635e8e7f0d62124424d934705e61a5ca0a94fe808f011c10ac00300021af435a82150d75034e2a88b00808f000400180470bfd01764ac899d1dfe2492023c6bd0d564bd40698efa8063126c73f4003800200c429e80030b760bc2001c03100020964001836105960daa001c00304b20004018836900ba011ca32808b0af50da612c803100060004196836886d71584420436998863a241b48f4d08110da60cc8840865b27041b3403180620bc434980011472000c661431d85e20bdc3498f5a815f4c54783812d261e3e52018c259266600c4049c5fd1add00c612c93330cae000c000874b00621aec35b86870d1a39849e38c4314720bcc1db81030732024c9dc8417260a102421980b5098a02bc63a4031800200c41f9428183920c741b4403184b24ccc0018c43076e0964001843300020174358832d09c615942b384c50cb2125462186591472102499986570e960814081803f1cc24f1c9a38281006202be057866906cd02be0578fd9046a403c81485af1a6902be11580ae80630fb401840afa46648a491f9239249248341b580af0f39125600b81d7092a31da2b2c6b1065a310c02e8605147210241b38669093b159c22544338cda0d9a12cc00314f90176023849d18ed000e000800305e20b7c98394c905e21a4c3a5805d0d89000e72e800300021d2c12c85ff08661aea254c7751ad110ce00083f3a6d21ad410ac6c5019f1a3456140038002000c06781ff03ee34cc1b992df0a0e1f5a067c003000207dc0ff8d3306e60d9c16481f703fe4b7c21f874b04b2033c3d082f326fa08546978408819f07dc21f874b04b212a422183f908ce033c97b93c30bb1033e1f4849b0d8a3d3436985650c9211041dc84c50cb102a62278455136d000e1b380010d561adc001849d09321a3a001c9c100020b243a582590d561adc28380031e9a07dc10a81990d8a034c24d82f3019e00043a58e610ace3d7469d83f3015210cc1158ad50c462522219c42f046a3eb47de8f8502f6249a054cd7d1fb248a4054909087e748fc18191708007119c2a185930865000600186bd00020fcc17882f70d1a1a5c01b8707198d0fce771800086ef0ffc6f04227887a27dc6f0406b87360dcc00e859500d618720e3cfd107763f3a035c27b020e4d1a000c36700d6000400182cb058a071c11382f1260e1a5c13d93d308c5071e03593d303fa000412986b50d1a0bcc083801d076e000c9ec88c5072a0b1416581c706ed0da62df8fd10b4e3f7218ec1c9027e04c489385ab223d071e03582530002000c35e865c8003070c03581f500020b2c2fe81c6800301ac0fa85c30002071e9e98f16837f10fc25b4173888e187a000c06b03f225dc0018e4900d636bc2e18de10c1a1aec35a868d05e605241b183690d124f4c12289c103f207d4091821d0c020d5417381bf072a451ca45840b13ee3a0c30e844902e6000418e87610ec63a3c39183f31d9e071c80b856f202906fe30084d7087e111c18e861f0ec21d8c37f8e9b1d1e1c8c3738ee71d9e08d477086db014a0fcc0df817d1f511836233843d13ed170e9b9806a83c307847ea83d5244907861ed83cd1f9d01ae0f0806b0e0e0782119d231244e0ee491e41e186ce0784164860d0b8608ca32ed3d90c774db435d460d8b8618ec11381e1000639741b382f1260e19a413d860c8c77170c0f080031cba0d9c3348d49268e0bcc75a860d8d2e18622e1c1e10b86000c35a86890ca21772304d0270456491a2eec66f086e185a2e1c0030b8607822edc4070a91170e2e182f1260e1a5c16f83671cba19a413d86188b870d9c2158e5d0cd2010c07493b9053917064d28629135507860f082f10d1a1ad42ff81e105e21a3435a86970006170c21f85c10c2d170e0f082f105be085434686970006194c2ee41e183c2000c77d82dd268e010c08380c32a8a0ce20f0cefb00064d1c02180e916de0784998955708c7003c30c43978c5a25620f0cefb05ba000c35e85ff0b1e1aac9a395570d36010c66381e1059e0d9a1bfd00326f6403a1bbc4d712ed0a765b78618845f18741ff87fc83c3163c3ee837f0c39028e953929f07ba4002001c0030385004654a89a48007000c1b1934706a5000e0088e6300060bbc72e8d50800700443a683771ca200441bb88611cc60ddc35d8e49029200441b1833d06ce397498b80d506ee4cc476c80031ad63504051866f088e11240f08243045a3ec47e88f8d1faa18ec7ec41e180f608ac9209235248e46cc8a484b90f89028e33584370cb5000e008836706ee4cc476c89c11cba4c5c021812306aa0b9c3dc8003053a111c337407b845e3f6a000cdd11da20c7400080250ebe)) (q (ReplayFast.packedGroup 6 0x4d4c13d862717662f145dc8b730a9e171a13dccb71c7e389c11d8e12842b286c311863116ea2eec5da823b1799078e26284a9251906fe0578a7c827b02bc66140f78436097a057c011027a025e05786bd05ee0bc407b86990d1a1a5c04b417d837e352c6ad84e51a7d04f6008813d02fa07d40fe9502837f13146ad8d6719a6117452a413d810e04f20bec2f705e203a407b82df004104f62ca801f28a6176c73f410787fa540a057c1fd03ea0ddca2985952a05025e1bb8748810f1d2c008406b8c623302018c9ed0c5227d2008c1af0062000400882dd260e4d1c0fe83811a8e041a02ec2dd29ae15ea008c01100ba07e4161405d802200c487886b70d0e02ba008c08700221a140fc8a13003239b4a6b869300d600040188ef727a654341db805d012d043e2b181038c5616f2077c55f0c5218bc6d58345191d0046018801105e61a346e28693015f4b942bd4011810e203c0188011015e17f42fa40af8062004429f8e7f14f9004601893d31dee54340008087069a15ec6e285fd0d1a0bc40fe8f21020e00741db80af038206ec00840af869a043c05786af037615e473f80ef13ce31544e583a5214503be2f189ee812f0d3417440878062021c04b813d05e5025e04380310a7a00041a680ef0206025c250817d07320dcc00686c4812f1a6404b417d87221642043c507006101769b680ae806301740be94d705ba06bc0358031010e369a0bec05d29ae1a3435b805d0d0a126c2dd94d680bb00c402e90f114f9017602e8031018e29f202ec03100ba00045c0405d80ba43c4018831d03ea07f4699817d09aa330a0bec31d03fa022c24d80010fc21b141a68347069210841ad817d03f5043e02781e30391017653e803180020174a6b81f90d0a1a64346869705c20b740d7806b0062284c7368019007a06fc400809d0b820274027834d0d1a1a6469b8215292602bc192827b021e119a10ac3b7088a54020dfc001069a143c40081bf05360854174c1c10376170214dc43b0872138210ac42f087e02ba0dfc467042a06fc057421588ce0d340e081bb133a267c05489a5071a49ba0ddc1bb027e04b47c841bba24604c47d9406b83f22ccc2fc94da80630174a6b82dd0d320b7c34281031a6615840fc868d035e00041a682e1006201ac08e8567013a34dc35c8d3b05360934533406b875e0ba2018c05d00621a1202ec05d090201aa063c50f0d5a3712035c21503fa17140dd82f300ba041c06380c32a1e35740fa806b0002181ca2f81fd020e031c000834d0386183419287e10c3d183635682e88c0f041c06380c30a1e1ab4a2f81c309c210ec3f780af12ed06ee16e87fd037608ba2e2c05d0af612062fe93d883c7285c2f1855e815f0d3400180af009d070e223843f03c5017635e81c30d8a17f402e41c3842a07d40fe8d3325be000430381c305ba00742e28537090211244fb857a8b8b007430e41c3835e070c3064561803a14dc203816e8387007408e85950d7a0bbc2e2869b03861aac2b380bd013a158435881c88c3f0274027827a8c0f08540fa81fd0c0d18760b8945e8c0f34cc303860d89aa15ea303cd330b2a4b7c35e82ef27ad0856178868d1b8a08522eccff3077e49ea13dc5671a764a2a10ac21505ee284c01b800105e20b7c1688efc842b0bc417b930705be040c34b868d0d321af413d8749087e085410d85fd169d09ee17882f7260e0b7c081827b045e15ea0e1c0fd038517162038c288b87371c28a8e0c845f1a5c11745bfa8aa385a2b0c56101890ffe1ff861c8b2718dc6c5457b8af618b43158629172115ee3ad862f0c622e5a2b0c5610aca17845348d3c8acb033470e854d1bfd158624e85e10cf112760668e2e86e303f44b241c3924225544b0895f0476259a07ec62d0c6227aa000c0fd000106be3f78067006e0bda07ec69301fa3b8c178400181fa00045c380fd035e3b8ca5441af9aaa006403380fc800303f477180fd00020bdc17880370d1a1a5c9a786ed198d03f6a2680fd1cba06bc00080fd210e12740e1801d003211ec2ff837128e112766a981f703fe20320e1c1af1aaa07e4162801f1df903f61b381c3093a0b2c0d7856105e603f49dc83630d8a06349d745618002421c24e81af05ba1a6434694150d2e19a49748619198512760e182cf0002094c84340af971202ba24ac9d9092318a44ea44838c5236fa23ecdc70c52370a219c15d0eb10fce51d8ea0835f070c1f9836700021bb49a78efb05ba4d1c021810701861bdc0d743f38386000435693730d690f7e270814909b507860f0866287b339fc66143d3a81a0cd40c68e7e86d727ac1c589c286d3144c80c41d7a3be0f148ec40a383ae028c1ef83d307b23ffa137d2611e1e4bcc303400384de000c1df83d124f109be9378fed078a49b2102c47d173e00820ebc0a303ae0f541e6901e83af40141ed92a2800300040eb8ee305ed00060eb800101e603f403341d78002075c1b4836b040a0fcc28783ed06ce09bc14b82cf04a610ae35a8687147909be000836b0a8e09ba1f9c5930f310dae000836b07e60d9c2a082f7195232aa1f9c00101fa0dac1b3854107da36f413743ed99c60bc21b5c001040a0da4738850e86d31aec16181d725ea201a196d16f1d563e6a069c0d315ed0a761c593dc8147028c14e83cf07a2408a14ed01b07ae4b2212cc5450a8e) (q (ReplayFast.packedGroup 6 0x112e23a8810866f1a8419b440d8a6e103474644338c5e306a217c62f0b3d108631a94d887632d943198c1484eb0ec413a406ba25601ac4ad412d825a108220dc2c526cd101e6938c2a8807100c5b586331835100e315862d16b50ff673a815687f310047b385390106112429743ed80ba07041d28a1687bf10047b3843d08610f4e1668672819b033431e80c4876318bc3188a9e875f14d4296439189da2f2a13acaa90c662c2a005c27500150e3627f84708707000caab416782ce008201fc03f1b790de6054862b1b210dde315862919c90dce316862915510dc60018217278e54f21adc35b169218ac585435b8c5e16321a4c3a507550a66188898e825304a414c43258c622e9218ec2771d5d0ba699a8f0484bb058c12e42df8d421a7c6f942d58eda4b72155d07f21c20012054ce290c5e365a023c04701510a7e2c385b48537113499042518b5a094496e42999c5218b45dc42818c6a27da07ec0fd06e109ee13d862d0c62348a13dcb830c522dfa083c1070686284212dc62f0c622e3a128c26502b20aaa102c62f0c622de20fed31523ce0f443e541f9a982517a011c02328bd07d698b81c586a20cca0b9c3a902e506a622384390cdd062628590f0827704ec7be813f21d904ee09d81371f6504a63188629177904060808137025a4342080d0ed0252448a05ec101017a1762080d26d1fda0f2493840fd81fa18a44b140ed823a04ca05ec3d507763fba043d1c106ba497a008c1fb038201743758a168007000c0438011038a4b92008c0030022150473f80bd03f2330a05ec01107da000a04bd123060646ba043c087012e535c53e40978006338c00840878006134c00840038022000c36082dd23fe4c1c9a38d5529ae22cc0fa80d5281a20042ca808703fa025c30b83e906f23884220869d0202086c07685fd21e20f4c338866f09c60cf4128844d017a34ec0c48f5513a2271459489da831326ec28a89d2817b0a040c480bc82030de46c140978022000c16e94d7260e07d44598001012e06a410d810083fb05b429d847f080e14c20d4cd3701da000c00882dd116647fc287410185a2096a076c00305ba1b040088d5529ae50342ca80ec812f000c00882dd29ae50346aa8595268e22cc98391ff0d82000412480ed0a1e0c941a8809681db11ec9eb4097900212aa043c0110006355416e94d7281a165498381fd03ea22cc8ff86c1000203b40438101035e025a080cd37040a143a043c011000600041a883650022000c8ff80ed260e0e542fd82491aaa0b74a6b940d0b2a4d1c45988010d82110c223808728520c942554003802235540088101000503b68788dc500de031a001c01101da000c4fb801f14fa07e414c406f8d1a22ca001c01101da000c0d4806f1b4d089e2d485a7242d03be34586890705000e6d380ed0b2a185c233800300220dcc077857b2ab606ba077c4d71219000e233837300020d3411380ef00062432113c01104aa52a40d740ed888e03b20d4c3791aa903b6000834d0352003400892e901d906a60d480ec83c74ba40e2c6871b8906a600883f91aa903b600880ed020343c46e2868d11660bcc08080c6820f32cc19f8d1c81db110c008857b29ae07e40838e4f0729021e3cc850f020e0bc417981f503fa03b40d480871aa906a60e28654820f1a6434b83831aa9025e168826280bb017464f4079816a095404b405d868a0d0c6354011820e017403c8011107a5344000801d05ba187429c847f0a5611244fb8b808313159424e417d9bb618b45d34175aad2334a083c05d00f20044a688daf00020ddc5c0405d802205d40df805c812f041c5d1809725460f0494b417580f2004441e933f29a2000402e8dc50bfa1a2c3448395170239fc2a485dd080e2dc2083c72f0e624a7c1e19292812f0f341dd92b6810f1ab4792405d80ba01e604381f90586021ca6b868d1b8a025c03c8655002236bc13d8de10d0a0b7c0fc829b020e542c16a869300020d342718505029a0524ab086c5063a078c16a84e3063a195416f86970d320d340ba94af08720ba410d817d0c52164c0d48e27196e38fc11d8a8682fb0314780417582ea0dcc212844a82eb106c0014079812e00446d7808704f6378434294d705be07e414d81072a1600043468dc501aa1a5c34c85fb1a6e366c1fc855909c60534ab0829f00f20ec48748383087a0e140ba81891a82188c0be4189869a0d2406281890bd631cc5458d25197638ac70b815d1c8906267fb9287078a49fa0bac1fb0abe04f424787af0e3a18a4311818906b234b204bc0111b5e021c13d8de10d0a535c16f81f90536041ca8580010d1a371434b82d50d320d341ff822713ee4f4c04b92db0ff211241ef88fb02ea0d6c88184ab293e0e042f98f00870318a46f4435b8abe04f40e0831d09e218a4a4f417582ea138c0a6831d06b61cac314817c86b70d341a480c50c5231cc5458cbb0866385a1a4cff524fa0f14942431d8abe04f40e08a170b0e18a40628c9d1bca1ffa13dc08729ae1a346e2827b1b4d0ba67fc927707a24a2214dc50d058509ee0088daf010e07e4aac94d70d2e542c6f08395012e100c30b421584ae0a8204bc6970d32184c5b840878022021c04b81bf8a1a43c204bc0110af6025c53e413d992e02be1a1949c810f000404380af027a06fc6e286870d8a14e410a855f1436) (ReplayFast.packedGroup 6 0xbc80990091c160acc1578fd11fc2093496d93a709ae00241ca402f86aa05e409184410f7a10ec1b18449029e01640cf93870e42501c059815509c603d406a953b270a0b141e1881f005e025403f402f805e067203fc7bd0a9605e416581970a8214ec0ce807f08a2113c20885c2833b3dcc181824d1ed102560bc93870e3e02cc0c580951ede3dcc7ba824d1c160acc7b44095a70e1c84a0380b300fe22d42058411046a0a2c9778e9b1fc501660bc821d00b23e847cb8f991f2a01dc05983c31f3e094c1268f8b1f1a07341598f370b5e1f9c39987370db6501c37c818b012a3d8c227951e80b305e410e80ab101a0f1440580290dfa082c02c86e3033a113ca03911d00fe062c82a480d843a45d48b283cb22e6094c126913722861bf40e6938f1e6d202e1e283dd226a094c8b4472384160f2c01492068dcb4e1c39186e507ba1bf4901480589921ff609088fb002a023a3dec2cb072d18162888566868f147c2b34321803201a4190801d003e066421f94bf086e1812190c3970d0e4f4400c8069064217dc360801900d2007c10b84350f7a1ff457d8d6d068a0d1c1a6800113091ff636087bd041e2c041a28353068d1ef6565820f19010e5e3de83970ff91d661878804872f181c1cb93d3061a1d62402c30d12790e5e3de880b0c0e201440683971042209c3ca830f0d6a1ab4268869d0d0e1aec2719331134e26b416b880f0582268c2a893db14722672407c99f08d620242c389a4872f203440287bd2662181c18789a7135a0c3475b893d067a39341cb480d8f7a1ff600087fd0c0d201e2a08ea8900b1ef435a86ad09a21a7435d84e3266200043038e531d2e20146058c0517f6300431e846b0aa23bac364882105fa20242c38c02900b25dc3de86070d6a1a24314830d15f218847268d630de20d4a3dec6070f7a1ff418589a08ffb18a460147f98a1a51fc3fe86ba8f7b24cc188860700061d663148af88c0f20146b987f91abe1d646b2860714b64d3c268943710421e9c3de8d391c3e4b046a147bd8c0e296c6b28db71485181e30387bd1811181e0bc87f91abe1d6417388071a864d3c30348078a16359435b86870c5e28e469c47f98ff2336440392f50d76202e2ff946712ed20163fc8cd90002201460448078ff233640008c090a1a201618789aa8ffb1aac2ff475992ee35cc1a18cd9067a393457f80010ff913ce27987588ffb0c3460447f98f7a0c2c60447bd8006000457f831119b1134626887f917f913466a5830d15e60c2c6668e6314910b2613b82c909a21ef40ec86f08ff3000c5798001062233323efc4b1097245da3e5c22d04863f323dcc30b1571042e91884b32281030e0cd81970186042a340d40d04fd07a60f48b688b7f16fc6398df889474aac93a86c7255d09be051843904dd0fe63dc83bd07ae3eda104c1d50412000c9dc43df8a720fe41ef42ad8d02128c156474f89ca154423584d90d92208441387a70f2a4fe4774470f887e10e43a7400d869a0032207c5870b6d04b6096840e8b7f31cc2df45f38be61c3a3e4cac915b11f16001951b03891ee68e483cb1f691a3e3478b4a8cdf19bc572479d9386139c4e7479982262b7a3c8d5e5076d05ae0b583b68eeb26b44f883a513a11db612a82a08ec7006c00a82088ec3038c2e4863d03dd0f4e21c844707a50c5e5a2831718a51d7e1558edd07763de21bfca6306fe0f141e892948eb7153c9a2933a862f0c5c68f47599d224d0c99d47318aa21cc23a7d48b08591d362a8874988aa1bfa1bdc445087e0edc1bd852a82df14e4200816e8e631a843da94fd26ad1cbe34f89048e5718b45b246458c5a2f122bac4f10aa2137c2e38f49104e1ecc3d1845709b250dc3d387d10c8a24542ba80df1e591c462a886fe8e0f30cc67f831716491c163168baa8dff15cc47c8f568def137c41346eb92a618b407146e781be3a12369c44f1b3916565458c5901be373a18ec595063916c6112926a863b293c18e43ad8682153c1d6815d0b6107ae3118b5283d307ac0f48b588d8713942788af28d5f137c4138e5a8d274c34a20468f8c462d52342c62f156919e61ad954307e5088ea0882230f5519be56e838b15b5198e3188aa6898f2d7c2ed8b66847b188c59f42378c5218c455742318c5e24fa0f9c1f3047a1e447e041f38462088411b8fca82d704bc26340858b2a05ac5b781f3010a06b232ec6290189193e71084088c9318bc1c58c0c8c3f0e2c2ed461d8c522762306c62918b9181e6a78c091ae64f0452d45f988aa0cda27cc4f909b117d623594ec8bb713c434f83a50aa24ca22ecc44f27b90a5e14b825e8b8f13c4235855126a917162858d368acb39dc200856485370a6c0b445c182f6515a2dec623129916ee31889568b6b18c449a45ad958a18b454c459f8c5a2d7a2c9cd1902d116461398f828b1b1a4c974457985d6123a2b2c4490c2d158e00f881a8a5f14bc8e142e585ca0cd22b0c63116d9156693f85af243d15262c393b48a6309dc0e2452f84f24b3a28ac1ed05ae0bb227fc4551b1d13b631a8cc48107100404188c10d2a21ba26ad34707060b7475744c58c4605a2254c04310160412251c265283d12863188b5e815318a4054449d8c5e305a23fc42f08fd1206318862f16b511fe62b847b8c563052238c22103e10fc62518c0707e212821ffc59507fd)))) (q (q (ReplayFast.packedGroup 6 0x1ff63148c488feb0c5415147ef96c618c46244379a21e501455e40a981520de23f3c89d260d1f4e06f847c8f7b1fbc5ed87e70ffa1fd43de86bb0fa64bda3fec7fd0fdf000c3f743ab84320eaa3e9c5fd0fa51fd63fa8bdb100a1fbe3f78ace8feb1fd4402c00317b617f440286bb0f7a1f9a402c0030ffb2f6c1858c6e8ff7048c0ac47ef80020c4463747bda69e1fbc35887bd1b8a1f4a3f7cc9b0a1611f40008bdb18fa4cc465787fb0f4a1fba3fdcc9b08fa11ac9da858719591fd61868ace8fdf504465647e7861e260a3e9ccb10c5232b23decacf00020c345ed47b58f6a295c54247b58bc6179c5444799862a52623a9d1d923a20efc7df47358c72075a365c6ab0bf643aa151c9750c520a8c4b6464d8c9a3edc0588fe88c9b02b405591b68b7319340f783a51251167e774905b09af0e1c26843f787ee2bea1d0c7b529fa0e82246c44b17bd0d86350846b0919056603581591da60c3c18693310d6a27944a389df0d1a268c26b833d068a260c199833506c24b6ca6089e30bce00ba26bc06b02b23b4c18789e52662277c4d186b50d5a272426b89e10b3e278c72e862712c1167e75b94fd0ff5135e0ac830f00d63b4c35a86ad13924cc44ef86bb13460e9427186890d160c344a389e50582278c75b88230f46155431589d30aca26c2160c6b50d120b2c3a94159820601ac4b9831317da4cc418a8abd02b235bc35a86ad1862044c6258c01023e1e441d291690bc631220acc06b020631444b993311896313c31e86b50d5a30c40898397074a179c08f9169088e45ea081c06b0006040c4a3831100022642081c00300d60c4c18a800115c501ae0ac8ec700d6056416081031d8e26744d983950c52135c4db442b8c52272a081c42b0816056416083950206135c31789a489af06a42cf867709ae0b1c036459f8d6a1a1c31d410382b2040a215c1590c6618bc4b14159a0d605621e3c2cb0ad9056621582c1078e00040849331061e0c540ac83970c9a2acc51182cb1cba35bc2b68b5905721cd45fc4159861e10ac16083c700021ad434e86bb09c64cc43cc81591452307c06d85b91872519c2cf45b9800210ac51482c102124cc41658e5d1ade15b45af82b90e6a303a1bdc7a5103a1eac3bb85e70c7a1b2c17f85b882b310ac16083c72662000435d84e30d6a1a743cc830f0d1a044c3de8c2d184e289c1d2837b1842155ca568ef30f1605640ae882717ae3d5c19c8c2b25b635bc3f78cbc86f70f1c00093310582309c21581090a6a0dec08f90d522d2178c78e47bd822610ac16083c70002042499887bd074a07bc08f90db077a0f2c86981631eed1ef6235811308560b041e3933100021aec27186b50d3a0c3c08484bf0f661e9c782877b144a14fc3de837b023e435409b91268f7b28ac99d94111e391e6618a830f13f22b040ce87bd156d0f1e21586bb05821ad435584e30d3a1f4c0018313062a27ec56f8ae715ba1e643c38f05074a11ac1e347d3861e0c4c5108be317ce2fa45f887bd88d63c1408983a5078d1e1e56d83131279030e15c80c2814f029405391bc8def1bdc6ca478186a25362151c97b0f020a8c49b8dc50d0e4b943c082a3126e37144be86ad21e2138c343896912e6547422e92e912451e0672e954d12e91d1e3a383510e3e12aa3a3c7c311f50c765d8831d07e51cde7a881c48e671f0c034806d002a00dc391c12102a11c86560830b15cd1c7e97a821888fb11f4390871f1cc633ba390cb150e421c7c0008cee8e430c34611471f86160c44611800316291b962b794e48c270cbc14145278fa6149c3a3427f8c2609fa371c0b11d891b6e346947e8837106c726467986162ada326ca6d133e294c06c8bfa8be727fc55b80d91281170e273914489e7115452c44938a7a54da231ce5704ee1a5c2314411836a13ca1cdc8e1298d0a2e1cd8b3b16922c942a8828b104e1e542b9845515f10e6e59d8b2509ca19e458b428b9bd613647758b470c6a2d14a73851715a1092e4e58629139d071616e81c4848b0c2c56d42358be61e020fec4ef26a9075e2a887f509b107364bd830b133106760ce830d062a25c20cecab9061e250a0ccc79129160edc21c801d023a0cb207ac53910323b0204ac4930735010600b952c8057010412b802b00b34d3c8c4402b8082095c1628805029e03d43de843b088a00ac0fe844103324ba41ca404180b21ef421d802b088a4c44020809507960f0c7dc4095a3a60f747db40598f7a10ec015844523b2477c0eb83c11f7e478c125814b23660c0c897402b80b200ac03fc2570d750166015804186c605341a98f532ac100be3c3864c805711141b187bd08760b1401587fd100a4d0405a835306ca0e52015c4490f7a10ec220812302f20b1410e8355029e01640cf802f025600a4012802b060601fc02083dd012a1b949e19234812b094c12691ea808342d49488191008101fe1e283cb00fe4f0c129924080ff0f1410e8723049a47b2017c355024611043de843b0892053c02c80f5005e01fc1818fd5049a135c87293d301ed01fe9e183031fa900be1aa812308821ef421d8449029e01640cf953b02f202cc9c3871f005e01fc1e18303012a09141268fc6812b3f041298fda80ff404c8048fc51c160acc9e18fd0805f0d540bc812308821ef421d8449029e01640cf93870e3e02cc07a953b058a) (q (ReplayFast.packedGroup 6 0x11ac02683f5090a1adc34680d505e61aec2ef869d25ea1f0c16b80df01ba0c3436c90f107fa24ac3b085b90b0e1bca1fec3fd0d751b663c38230848b01341fa87c30db2037c12287c321e20c7236cc04d07ea1adc34680d505e61aec3e18a2901b60a8c0ab80e11cea2ae2070c21d0f0d013624286b70d1a035417986bb0bbe1a2434592f50f860134070825d0e9e2ae410793e109a230cc1c58759074205a440282470db120169139243072a15942b347599866152c8fe86230c5e05a473b8c0e8e9f1f0c878874d98720e3e3148c3281c3013406a87c301be037407090f10496192c18eca710c5229d2070c0dd01c109161868a0081c31b5c18e404d81aa013407080df01ba09141c786d78f861b5a364c30d02b90e3e878864b0c0e2a0c30f8a88848b1214114831d21e2278c1b585da81c311ac35b868d01aa0bcc12e84e50aa2038415193250f461f44a2740e181aa1d3206bc55101ad013623586b70d1a0354179863d009a0974272874f0aa20a8c06bd5eb0d91013632b80d50d6e1a7406f80d701c20374026864b048a18a42de89dc809b0b5c1aa804d061a292a026c63d08d613942a88eeb0b7a13e438886c91042114c026880910a20e3a3a9c6b70d16205c25295230f861c8a111c38b0445192e35b868d0d761f0c1b1918906ce054439182571d3a005432582cf12623ae49d7474d86c60cf45f981508bc317842f186068e5f2ba450581b9167d1bd631489928dcf0c54188899884fb3ad41c1827c882b105404046778bfa399a301c657072e11542e0c4eb068a0cda2dec4eb0e9916d600d839304d116860018251041e0dc4923835304da00ba2cdc5c12a1115b627284f888bf0e1c11443f985460fce0018230875b03f41adc06b0bfa0c761868230858317f4163856c84530914303831d135208a44c3800105461d642fe82c0845325ac1aa80030452094218ec62307fd0b862f980db01ba27e2118c23104a252644a889490b6a25242de8e83128a0b8448f825112921af49728947047624e4164826484a308c412882e19292151c73f85bc846308c44a442518002254449d894904a2250448f862f0c4624fc318894d126a1af41d592e51d0624e44a383ad128909464a48265000224ec06989490dda4ccc4a1894b12a20d0c1288947140a1544275872e85b3000415142658c520572128c23104a20e9433b42518d4a119429f85830afe034c27185070a96117c4a041b587f21d4a0aec1eb141a166c5a08251036a253c0ae934f165505765ab835b0b362d040f58a0d04ca08bc5628e8306c62cdc19e94412782057458e8a9315ad09461178ac5061e253c1288f0b0d0e28e41ad42d585fe16da128d34f1656166c5a0825101aa2c7448a84e50f4e1f3ca0d8b5684a308bc5628251061e253c2858f0b0d16205c1ad4265845e475c562425184a22cac58e859b168208bc56282d5141a099457586e716ad0b5658e8251165611ac303859b045e2b145a08b570d42176426f8b0f104e36dc1b284d916a62b5c16c86030de90996117830b158909469a782378b42253a117c00115d620140f5822f15ae0b749a38b49063a08da117c22f01aa03ec58e86070b362d04278800115d607ac50681b916920e2c247835b07e61e943d787690e3a09449ac8b36845f0c7c2cd8b4100022bac0f5860705ee0bcc34c868d05c23c2c58e84f106b62d241c5823707e607fc0b7822f166e099416a937083d70d6c2a38e7f03d52016189894e8dc70b74a2f465383421b8a208c0db08210dd60a5806c812b0dd404a45d9870e1762004c65300111fee0018ade8f9704c4764459b8f0e253c2cd831315d507ae0f58b488b37166c4a78787a69e1dae28686d7a31201a461e801502411b0e28683f4830703640c1459b861e166a2d0c313061e2bac2cdc0011589034e06983ff0c5e2bbc2a38e7f17090bb676f88210b363a2a122c657072d034e17686c313fa168457b8b0105da2b6c12280d308ba0c2c27182c315651b0e268934f0f0d16861768adb0b420c2c55945a18b4224f428682450585168617681230f0d0bb60008ab305da168428687588b43000455982ed0b42134428287588b432c0457b89fd00022acc2d086e715e1168617680011566142c3ac42ed8cee1b5c97a8afb07fe4d3c268800115660b5c4fe8af705da2bc4311862f15fa550c57742ed8b0e1b0c2fa85a105d91b5e0008759156519de1ff86230c5e2bf44628aee848b0e5c33b820315663974122467787fe2a74580800107fe1e1c0ff81f72a060c84317867715de28e4578467780022b6c4fe83ff0c5e188c5778afd0d7a4b947418af715ea13541d68aca855b0d0415645a58f963fdc115921e87ff14c41ff8c028a63000c0008af90622334a1ffc39706160c346698e6315f10eae16e853086371a1c51c425d8fde09743fe8e5d189d0a7e0ae917d1d0d097662493fb041b08349998c4a841b083462485e3180108369ff87fb041a0de43f78f19058e19dc624862f0c46304c0b484290dad08363fd831b08fa2fb4628834318021fbc34f87bd069a0eac55e8267058e18d43a8882110461dac3d387ad189218bc31192dd28220a7c1c58c1302d20994618820d24ea0ffc978944704b90eae2d2821d041e086490f431b8ff60c6c1d547fb8bfa0de21d5cc0118620e942d281a90ff625cc0c483ab1579) (ReplayFast.packedGroup 6 0x99459685c9141e139c4024287861e08c415c82550fe60eb2124c03704ca01a20f0c6291c55054e3eb836704ae2d0a056c657072e035c01886b70d121a2c97a86bb0f8616e428e863f0c7a18dc0568445087e0edc21c83af003a00640f0812106060cb40a9849d1e69054e252815309e902b61cb851d050e02b40e385af0242030488285cb222102b61aa92db0bfe092412680ad07aa3f147f48fe10c9a0a221ead06f0ee902b6126824907aa32841e483bf015a494c14491fa87ab09241268ca1015a14841ea9251051247da290d25705124802143c39706aa14840e392db0c9618e42fc92570432092412682872401192e0aa87748c733dfc10d80170036055479a45f9a5b60f541e492510432092412691f7050f0a1c6504521860616bc8b38f9507aa45620e3c521038e0f541e492228b730e5c223843d0169147628e85b9257a4aa41df90248b7316e494c83c9200d16e61dd83d5202514761db8439075e00740f081210606458c8bc83cd22e912760ce86171c650ebe1db801f0435099673a86ba81af4bd406b90f104ca38ec3148e4684cb1f0c97a83af01ae43c4132849d0a3a18a45df8df307fe393419e84e88a3b519c5e344e989d617e224ec49d1c49099631884e881af035c97a82650c620c345a24265a5ea14745558b451cba099228ec30d01ad13a63168e38893b18a4716416d82da3bea20fc53d19110fbe35d85fd0f861daa1d7c3af25ea07bc1f7841f172618c46cc441f8c5e18cc5df43ef87de18bc72e8e3887df39746d143afa5ea18ac31481ef1b310c6e1868b5083df072c35b40d7a5ea0004629800125ea127400092f501ae309c18d86b681b318c45b340d7a5ea1f0c06b80011869035e00087c325ea1adc345803118be035c06c91890d760d9c12b8732833b4bd435d87c30b020d9c1f7918881b328bc24282a30212044c28e84e921b2152c2a885571d3a09741d78c4081af00c41fa8e8504b900c601886b70d1a035417992f501ae036462e80ed8c52314a06cc0310d6e1a3406a82f325ea035c62986311cba2d9a06bc0d701da00c497a80d91af206743158dd2833b03b406c92f500621aec2fe85b881b307bc35d804d01be035c0f7803101aa4bd4325819c81af03b401886b725ea107c06b81cb01b1035e97a803101da107c31c856901ad18e654880df1ba903663e98a8081af03b406a81ef083e036401886b70d121a2c97a86bb0f8615443a9880f01be11ac2728a8f01ae18d431c8a8d0aca1864af5856725b652dc341480f8d764bd401880ed083e1d4c6e986291b911d4e2fe85b901be0c3450445b9861a2c6220fc6b70d0e4ba20f7c0ed00621adc34680d505e61a1c97a81ef25d203b401892f5083e35e406e89b4883f03b401886b70d1a035417992f503de0fd406c830f137e27c44ef85d9134d03b601886b70d1a0354179868b25ea1aec3e18817094a03b42fe87531016548c08e813305460c344a540ed8d6e1a2c06a881728f600c497a80ed033b29843158a8e81db035435b868b00624bd440b80ed1c8e18ac6d240ed81aa1adc345803125ea107c74688170d1203b46d18e2d1c3608ec65f86251c861bc43198bc681db1adc34580d5102e107c06c80310d124bd46528c950c561bc46c986031915036601886b70d1a0354179868b25ea1f0c61a80ed1b6651ec53980d90ea62732076c6b70d1a035417987c325ea00c461a86bb01be037453985b9139900c635b868d01aa0bcc35d87c3006203b440785fd033a2c441868c1e833b1aec40785fd01da1adc34680d505e61f0c3a9819c901f1f0c07680310d6e1a3406a82f30d761a2c97a83fd28f6205c2ff874d101e095401a87f30af5203e06a8157061e092a405cc7b06cd0ff66da86291b6103b601880d501da43c41fe83970d6e1a34179868b25ea1f0c1d285f3083e3a34252825d0ace19f4a4584eb257117ce615862918490ff635d80ed21e200c406a85df0d6e1a2434582d70be60ff440b847d072e1d663ac8ddb1b9e18842c38dd90ba615946e047598b7a1cc46eb8dcd0aca161c2e98dbe8be71adc0e583fd861e03b487880d507fa043a076c0310d6e1a3406a82f30d121a2c35d87c30eb205e407685c9101617cc55b82d70ed6034c406c47d0bbe1cc458d8b170b0e18bc2e98b030aca2c4a405c6b70d1a0354179803101da1d643e1830d062a0a8c070847d27c220160ab939302a23a7476e47618b7a0e5a076c0d5100a1adc34584a5102e1f0c3a995231e6203b411847598eb200c435b868d01aa0bcc3b0880513f20c3c3a98230900b035435b868d05e60c3418a875305451d86513830d13fd1d6601886b70d1a0354179868b28f61b5c3ac87f5156d1d66187830d1281172658f830d185916e6325804d8bfa1b5a018c5b901ba013435d80310bfa0c3436b8950806316e406e80df009a1adc34680d505e6172432580308b93121454b86290b2916e602686b70d1a035417987c31876172412e85b9158e1b662358c0b18b2116c39e87f08b93013435b868d01aa0bcc24283f50b92038456385b9a1e23194122c62918b1013635b868d01aa0bcc02685b9048a1b643c387f48db30fd435b868d01aa0bcc4fc80db0db109162dc8245009a0fd435b868d01aa0bcc3e190f10e9e036c151815702a2519c74e93f11dba139c1cb474f946618a451645b9848a))) (q (ReplayFast.packedGroup 6 0x178c31783a50e62306c26081690f4636dc3e883911465045618780f927a603d462e807901ae315c2c386a7003a138c3768397185618bc1c58c1b1d0630ac6228407073611b43d282f90da903d6187801d09c603e49e980d7024618a46298c59022a30cc35683970e92152c2a78c3f01ea11ea08ac76101ad03e618a8115061e2afc31780f915690456187831513f2045455f830f062a1a1418a830f01ae150c29c8ab7157610445634115861e0c5455f830f020b39fc26240d7861e0c54091816d01ae2b0499982370c522afa06bc30f04ba3bdc18a816d1572035c00e8507156e11ac06984e30d52044c09183a5097e1ecc3d38f0513f2150408a811f020905b60918159061e0c4c2fe816d03332fd43148bee82db06640b6830f118a09720b6c30f04ba0074283812302b205b42fe83970bbe3bdc0ce8c57186630942f88c14833b0c3c09181590bfa10ba0ccc30f024605642fe8c6082db048c0ac830f0bf6314c2fe860c825b161c1b04105825a1b1207ccdb70989035e0918798818b392c425400d8d820032056c53d09f615f2005c5970015028e10381d9001501662c8940c809b13dc27f40318f76522c051401d8062000400e87c3009a30cc72e84a0809b1aec01880010bfa00740268abf1cba5542026c001003a1fd402686bb006200042fe801d01ae4bd41f7825d0aa23974101821900b225fc275820f248647bc22292f903d101661ff820f074a13ac9188445248501360188001003a31643188e5d16d900c600087c3006200741c7804c806302b41cb804d01ae18f400e8031054616f43fe8059033a107c2a58f5710461e8c3d682650b86116455b40b7a57210e496340ad803a3164314804c806301343148123003a035c01892f50f8630cc1ff8113074a13bc0cc91672a1a4442026c001003a315c262801d009a000462b404d8002013400e803118ca02b412e84332a863a1461540ad803a07bc219407980023192026c01d0f86000461c401d815a007436486bb009a39d402c404d815a013400e82e70d6e1a2c97a86bb0f86181c03c87d7094a1d7420b8f3301f2119c0628567025e0edc1bf4079803a02b430387c300f20c3c3ce4079803a02b4303804d05ce00c403c83f50212041203cc01d015a1aec05b8607009a0b9c01886b70d161f0c0e5807902da0416082910880f3181c10e8445087601e405a8257049e0ae43f090ff04660014884911721ee0a9420a416d821214ec0b6852c8397181c0628567254a0416187836a816f02b400e86c8815b02b435d85fd061a0782056c6bb015a0ffc35b868b009a0fbc2fe812301ae1a243e18e5d061a2d2c436886b164a2aa459d82d70c662c2c3ae8575101902b635b868b07de1aec06b86890f8602b418685fd1cba198c2fe82d70c6202dc72e8aa2816f17f406985871cba18bc2e98a9f0aca2a92056c6bb0bfa0c34347830d0d76035c2fe83ef015a1f0c11e85fd0bbe18c472e8aa30e622ab2056c30d01a5013605b80ad009a1aea056c6bb016e02b42fe830f061a252205bc0ad003a0b9c06b80310d76177c35b86890d164bd43e1948b07fe37dc72083a5061e27ac0e580b72222041471486ef0e624ae471e93050876159436992b2820b0fd420f956e816f1f0c6fb84eb09ce38a420f8dcc815b1aec187830d015a17f436b8230815b0b5c06b8587070a00c435d85df015a1d542d140ad803a0c340ae860705ae035c2c3838500621adc34487c303da519c5d78bcf06c22e9420f8bbd0aa213ac3ff857b14fa2ebc6db83df08de2eda00ec629020a1f0c12087c305ce007408280b70492152c05686b70d1615442ab830f13ba31fc4ea42498a9609242df853f017d092612c840d26a102de05b81050f86090618789ca816f035c0568f5710461eb43d1863d0cae1aec2ef86b70d3a0e5c05b83a5049646120f0c30f046102b6056810528861f0c97a8657003a522c0568105072e035c35b868b08aa078418789d083c30e9427592b308ce106421d830f084a14ac69d92b8820b1f0c0829188839716d4a9141058d76202c00e40ad803a1aec40580ad07ea1f0c97a801d29160b9c018805903c20114a8681050036072c8b38303043648c20f0d11103970c3c3ba40ad87ea007417387c3015a107c8c482690076043439140ad8d6e1a2c17383f50f8613d429e81cb07e1007632b80d700621aec35b86890d161f0c056801d0c7a0e5c0f084550b7a03e41fe84f10eb618a46ef940f1b0215946fa401d8d761adc34580ad05ae035c2ef868925ea1f0caa98657072e115427583a50c42090495983b7075e007491e8121060645ba120c3a509d615a421c8467252610ec3ae92b90eb215341c58c4d1c2d078697a87c30b7214720a9c28b169502b632b82e701ae00c435d86b70d3a1a2c3e1830d072e0c3c056824902a6078407c847d07020e941bd824081f30d9c7a384a506ce03e437d424189ce4ce20f0c2e70d764bd435b80d7061a0c3c05680310d161f0c1fa87d704820782125c3030cfe130a120c2650f0d07861878657072e0b9c0848231023e1e4412781e1074a092a0f0d0f9060643520a9c0ad0cae0e5c35b868b0d76054c0f0826501ae00c435d85df0f8608c459685c9033a0e94273846b0a960904a36424985ce1aec35b80d70cae0c3418780ad072e1a2c3e1863d02a6078412483f5050e) (q (ReplayFast.packedGroup 6 0x7f401940dd800e0014044807300e241c483a906701471b1c04cc8bd067e228a042c24100e200cc85e84b920bd012603890a72146414425c88e911e2153c47340338d8e0904485854d1201001e3b3800501121104982807700e23a043948ea50a4a1a6c038807700ea4264224844506fa07641cf400586ca022402480850ece028c03880770e521b040bc86c51aee06340029083000e026403b80712ac210ec86090bf072a00cc85540a3809201dc0388089218601d484c827304ee1ca430990a5047a04948414049810a4d241a88139088201240e5408586a202243b380a3088210fc0388085000a1b0409c8bc1081205b4221823d0996064c0a283310c9e1aac1cf92db01b634ec6d680dd268e19f20a2c07100ea427484d86c7212904e622194d8814702240388085000a01dc03a90990e520cbc13b90a50336420c11e81252186028c1a3412580ee01c436390c7087a42fc2b788cf0c4a241a051c0a3106a189442140a380ee01c4092813920ae13248604085810a1b0404480a30e51021636087670112021420483510146065c9e285451481028e0c686c4810b110c0d682770de2051402184cf010a028a120c8a911e20d0444c41d999324b6c846419d8c5e2332044c19d1d7a02240398077159a1d9c11e81d9119e22944668e6b0a9e50f20ecc62f12060764458423d91b218bc489423780e601dc03a88af11e61ef423e87d91d0d08ce039807700ea22ec48e88a111fe1744743420780e601d43b48207115a2404743889a840f1da4995807300ee01d4735851b0652228a0fed37f087e1ab49d284e083b301cc46f8d4511ed072e0e5862b0c4a24620e5c8d70c4223520cec18f00cb39fc03286c482db484c3d084750811058626980651479036e84890cd0b5e42e2032cebd00ca1b0414180c39d7a4e0403b80751d4e3c543ea84411e35024603c82a2809b013400e850d0a0e00040488541018601d42698a3d0d823af40b085028123013400e80010a1a138c04881c302da0a8c42586c501b614d4734888882db070c00e85010a1a138c972819d02d9070e9c88ebc833b2e2c0ce882b196a20ea0cec07300e20374734859f10b61ebc38e8e5e82db01cc0388853106a232c1748e5e8123013400e850d0a0e000403c8836809b01340488001003a138c039816d038606740e58079106e13f441c822908de1534a2b87c10f464d541cf93d3061a20b20e5c01d09c601cc03b82a3110a13f4443888108de1534a2b87c10f4607f41cf933309e622320cec01d09c639a40e582a301b6212c0ec88831b6e06720ecc01d09c601dc0399459070e22020e5c07700e638643e387730f821ea400e84e328b239a436780df27be20c441583650395070e0b68079107505b60b6801d0a16237445f934f11ce1abc480416d803a142c9a7812309c601cc03b807102da1f1c38e877303d24f7c0ec820711b6516472f81c306ca215a103c01d0a1601cc103869311c9081e2a6846f269e0074285816d0f8e1dcc9ef81d90e3a1f043d187a909c601cc0388e5f040e0e7c9aa8693118d081e99983970fe21dec42f836511a107a60b687c10f52221c440888508de1fc444541d982da1f043d48897112611b43f8889e82db01cc03b8e1925b2236a048c04d11e6242c00e84e30002097404888e909fa4d3c23e883f01ba39a2048c01d09c601cc03b8557026a3bcc3e0883f0f52142c461847d2822240a026c07300e200740268001012205b412e883f269e142c47488c308fa3c643b3853910ba233c72f93350ef505b6048804d000205b478c87670a720764415886510a64d3c42b85d910a1076629d853710a905b678c8f4d0a7205b40ec88c90c5e237a0ecc01d09c601cc03880df1cbe1c643d4848f122a070e0e1934f0397117c41a41c389ae232a0b6c88f110a220c151934f110e17644404091800201e2026c001012201343158e8311290136048807300e2072c3b3816d04ba070c425934f0546220406d804d11a6061a0b6c07300e24f7c3b8871b1cbe18ac0b641cb8122072c31581d90a6e39fa0ecce831191072e00e81cb03b207a431088e283d34f7c3b9882909fa07a40f7c91b0c46244a0f4c6210a2e23b20ecc01d110a13f40e141cb8c42241a0e1c88f0c06221a048c1cb0122247448488a100e601d416d834506561dcc414943711de00049a7888d061e2112048c0010ece39740ec8feb03d24ccc048839f0386081c20281ee840f086416594b083df01dc0388815211907a69968e7683b339743b3801d0bee17f4358839f0386076429c840103d207bc333843083df3d9c0458695002a05ba0f4c07700e201d484c934d25ce199c64c908c83b3080c3b386bf00e601c404881d925ce5054239839503d241a4831847120c107a634a8e0f0a52185c334835e83b31afc039807700e201d48329099192214a4827938b0606422a0e5c1d9039507864838623120507667418e5d1985072e48c86251d06235a0ceccb902d105b67418852822b22b45c588ae8227309c0018b1881f30b743e240d787461e4a03cc07901f2398c07c830f00f217f4ae48dc50d5a1a7499980d706262fc45f48bf7022615445f183a509821edc3c58777104e2fbc36685e30b0e0b5207ad54302d101e6187831303320e5c06b830f01f24f4c07a8c5d00f2045461c855102261a9c62b801d09c6) (ReplayFast.packedGroup 6 0x1340398077010a00cc45788f300ca11f40058715265604d447486ad06263c2c41f400b810600cc042804d115e01cc038805b030a06cc41f806508fa142c48186230c5e241c00588ce80cb23cc026807300ee01c42428e19046e1f1c38e8e5f030e38d412e403380b600cc47b805b000a070c972819c806700cc042807300ee01c403a808900ca18bc73f853d11be386423687c7053e1c7444f8e5f030e38d44454065809a0192044c0050386013404492e511490226039807100ea02643e3871d0ee6061c74380d5000a070c039807125ca022444a8e5f268e220a04cc07300ee3864044c005038639fc972853d119100ce02d807300ee00cc3fb878f0112026428c854b0c46189431089110afe234204cc05b0c4623da044c07300ee23f470c81350a32238c476854b015900ce03b8075011218843078033194d022600281c3121e18bc97288d4810b001406880890f1e0212044c05b000a216c03980771c3204d442a86ed10ad0216002804d109e1dc441380850ea218d43c0408380b600140268083109e2194044885a810701340518083018622f2041c05b014601cc03b80831c961c549958e6b0131020e02d804d00e601dc038887f115a39ac3e3871d1cbe060c45388330a16036c45b80830017002c1c940db800a070c026862514722292051c05b009a01cc03b80710146036c4568e6b0f8e1c740c380d5268e08ec44840db8146013402d800500e601dc72587152656081c73588f709aa188c47e40a380b60134039807700e2240445e8e4b03721c54209932b040e11a4236846f0a320b7447288f10a961ab427e8f0b03f2137202dc05b0146223c0018871009a0c4445e40a3809a01cc03880a301b60c3c18588331e9a229c72f80df0e321ea448a934f1151036e288804d06160452051c05b000a219202dc05b009a3a0c041c8a500cb18bc458405b81460194039807501b6392c38a881d0ed23a1c041805b024a18bc48880dd113d049644a88d701bb09dc78c81a5073e1a7c06e86971cf2395c291833d1de2186a06ece590c6a1d42041c07300ea028c06d8e4b0e2a1da474380650c5618a44688083113d036e032800501ba020c06d40dd800a037442580030622212206ec00501462134042877310520aa442b8319269e20aa051c00503860134051892f115d028e0518005038624bc3148902814700140e1804d061603745c580a304190376497890881b7217c317885281a3218c311885e810b0014026807300ea2134743884e80cb016c03288d50c5e243a032c6250c46234202dc53900c9001e29e81410a12124ca699507086e15f46468728800b01340b0805b0ece021404c80050f86016c04280070112030e185888e81130d0c044400780e601dc485943f11d1001600386c1159a001204cc30b1111022603980771cd6380ca63400589c6016c3b38085000e001404480990a0a0d9406180d110f218cc46640d1861607a2061c07300ee23cc23e88c3143e233a04cc82f06ca18cc41a408980f2016e00382dd05e6001c04c934905ba07e43e28767010a016c001807100ea028c04481bd20f641e4826832f060e41f2051c003062221a204cc6e3000d0226188882c810b0014024c8750c6222c2003c007000a01cc03b8071001a0d34024808511460d0c8cf90a5031e4ba41ec4085800e01241a6807300ee01c4042833f233e42940c78e7f03dd02160038049069a0034039807700e20d048cf94b9214901260398077112222f4457834528621dc43b9878f105239ac9a58517115a152c9fa88a8800f11040034033a6660e7a003c0750112001c02480990065012603a8089000e0124448834d0686493a024c075000e02241a68345249d00ce1a6924e800f01241cf8089000a001c01994c503c1001e0448049073e001c038807526660d3484a841d236a15bc92640078112001c05180848093022400380850146001c06180490316022403a834d236a43f409b934f10660c2c18883f88187001c044808500e201d406880a386860d1444840858186228c45e807100ea0d3c19f9094809302240038005087e021402480a311e2030c06d86408187063c06186c481b70e9446340a380e601d42a8869f11324eec454408581120d340518075236a10dc926856f010903461a790948113001c002876704d5001e002800704fe00140038681000a01cc03a80892356021421b91a701b60b448cd865f123a08cc45d88a10a761e5c19386a111dd022621b800500e6022406d82d12332461c039835d069a224445e83452341021600280848113001c30a8005010a022406880db8efa19ca068c91d0466154429d879711dd0226229862d10ee21f47b3854f10f1001e0398075232a110c0034033806621ea042c87b0c62240a003c07500e6465c003890b0d8e0d348c8400780e601d421b8007232501260398075115e242c3de887b27761a7c1cf9333006718b448440078ade4602002c767000a0224019800700ee01c474092e900e201dc03a90990e5205dc00d828301a23a949bf905721863a041a790a50092111c30890b30d3612e43568240809301dc03890c3218e1b1c11e4033800e00143b3808900e2110c21f834f006603749bf88031d4a4e9435e86150d3607f43558049073e4b6c04280da806700141a78071011201d484e80072136133c0028767212a))))) (q (q (q (ReplayFast.packedGroup 6 0x16c10e82d30133016c1869331072e00042f485ef18b9016e06c800100b502561a282db0d4611ac2a8943709ca0bb202dc31501320c444c980d90c46265c05780d901320c4418a8993266626544cd8229041e06bc1b8843501a21bb44c5838b0c46265c73f80c50d6e14044c884e3069a013c90a839b04d20e5412c8eed012a05bc02d40d1932a263422d87e30f4e1b1431794111312150c4c540c586220c549998099132a083c06280d9035e0dc421a8229043a1a3435686b105e626343a3949509d621044c840c5862a0c4404c8993266626542f2820f01b2266c08186bb0d6a1ab44c68551074216844cb80af8706071204cc0d9018a1a3408a86bb01a24ccc06286ad022a06a406c874b013202bc1b88eb2815f0364188821d0432073c06d80dd0186169405781c081bb1cdc1a640af843a086406c80c30b4a017450b80dd015d045606280d9043a1a34178889d018a1ac43569188817b071c17f80bc8133036429883112666347c06286ad19fe03643a58cf10d1a22cc344868b043a139c08a850d013104562f480d90622349467f8d150e62154426f85d91a42209c672934b0aca13542af40c581b21d2c99983110d6a51fc35b85df09c6141408a853119e233fc6928d151a3e17642ed85c70e62154467283850f661e8c6908f49018a1e9c3df87d1089a293448a93210b36016a08ac6b70a0a138c06c874b28fe4ccc18881151a2e34ac6808cf319aa154426f86a308d6504441387a526164d2a08ac6b70a0a138c06c874b28fe1ad42ef8311022a13446838ceb19fa04dc6d486231a0604d418880d919d613441c5820f266618c45bd8e8307560dc41ca834d242904de18880d91a0e0e2c353820f0742340c09a8f550736113c02d8e8319bd04d619e805d024b0e0c72a41158d4e1adc271947f01b21d2c188811519f2332c23e845b074a15443f487770f162094a3a84c0822b083c06c947f0d6a177c188862f01ba334466d8cc90aa20e840628cd7148a18c45bb8e830756016c11d8c6681bb116c39e941081b30c5418682a3062203645f78be317ee4ccc9a786a317e22fa41078587074a116c3f187eb0f4e1b7c3178be528222f9c28585431e321c3c1a68bd105b60d1415f8309095e49ea06cc0d90bbe0c5418682a300164ccc00e934f0112138c286825d1cba037408a81250c6228c42638b5c824b317c61d86d91859045618680d90bbe0c54151800b26664d3c044801d09c6143412e80dd1cba25fc1c5947881f7192410940dd87fe31646298c25186615442ed85d90e623d241c2829b18290366999821d04320c5418682a306220374005821d1cba080c0e78069006e4e4c3b380fb01b2314a07dc21d041e03ec2f285e907fd03ee10191f3212643ec0f391b281bb2fbc5f88be30bda4bc41078be903523d2a06dccdb1a560d2468340d1829a0bca062c58d1165030e983827d1ca902663a382f28113142c00e400b803a14342858089269e177c271805b043a0c3404c9333001613446198c35183e0e2c31185870d4e11b477a816905b62f6416484a080174ccc186825d043a15340058c0b07fe3014107862f07422fe40b48db7144625fc11d82c917a5002e354854d08de0c3406180c518a6083c1d2800b26aa0fa43db877708b216dc31a85850b12185c0b440c58d520c343f8838b0f4a4ca440e87b1074a12f4180943718bd030e6128c2708b652049aa4099861a142c2f9934f061a143412e83970e9a1aa402d854d08de138c04c8c570fe21e9440e87b1097a0c048f440998d52153423784550c5215cc3e887a3097a0c042748c5881134d3c28693312ac2026410e821901110266186867c81130224116822101324822044d2470472090c11f91f11fb2069c908405b861a016c61f80010111016e18a830d01120b64186808900022ffc00e934f00b6142c2868c2f18420974314838b188a176ca1a40a3800a15d2044c31101860c4466780a3061a2faca00808881470c44667831101460224061cd11015b18a46854089862a0a64188947f1e1633b4684807126661adc04485051a16187c67d40a38622342c1888ccf0d5602242f28587062a0a64356868d03ca0c441868cfb17d6116c3f187db0b460bcc1c580fb19d902663049247034e16c2044c3111a1902163188aa4810718bc58340778a0e007203ac30f135d01c602d8d58809b0e943528071167201341118dc080b701c459c805b061a311a02dc0711672000402d40719c2e01c43148e2280e301c40018c47009a06242fe92f1266637046f38e1d07160b5c51f4071800601e44ed404d809a2ce4271801d00b70c44689404d8006311c271801d0616344a024c2d70e5900ce1888198800f163c0304005809a001c0248005000e0c2c43980030622219a002c62d00e2016c0198003000a0c2c12e888d018a17f48788717269e138c4478a5f110d01c6019800300e201ce18582a280b70c2c02d407180660196001807880b700cc001809100061434878862d111900ce188863110d9002e2a692d908de1a941d284eb1729001e02d8005009a01cc03b80710106002c4808865117a242c00388e51c3211b43e384130e3a06cc72f8187108e223c06a86db05e5001e041800b12160014432804d117a016c480807300ee01c437688f108de146c20987c703661c74423818701aa001a005c08300b6) (ReplayFast.packedGroup 6 0x1cb42ce86d506c2379472e8ba8825b05ec044934f007205c412e8a7708fa377416b80df000e2cbc9e98e091c0e0e2c096804c82f705c403c801d02f613f40038231018e12520bdc17b02fe01c20bdc17102f505fe0bf8551007200742718183000e08c49e989d70e92276472e89d50c62257a0c1c17100f105fe0b8807913a505ee03c89c682ef001c570417182ee000c0b88175000200e4038800302de001c570934f1642188c31786f7166a2c1c4628b2e82df000c0b741778e9605d60008003000e2b84189825082e3001c589416f800e2cc2068c007157501862cb801b04f20344030817081030a94040416d879a00e20b0c3c9007105661ed8038828b0f4401c4143800e057209cc3c5007104de1ee8038826b0f2c01c4117871600e2070c3012805034e2a781168073034c07080391cba173a070c3ff026a00e431180e102d104d601c83ff0c460c2c66b4039872e00e4069865104cd045e2368ede81a700e41ff81170616034a092ce9700d5045e001897e81a7001c0ba80d31cc60e5a08ac0a504b9040e21f84b70b1e0ea2070c0030071036e03c896e81b30c3c4de40d185c61dfa064cba50c623732062c5fd021d00ae01583668183001c03c8230817b001c11840bb89621e0a050c235015e02843cf4087810e0d5c1ac91b6817313ac19b40af815e02e46808003061630d205cc0b9175a18c46f940b99cba37f43148df2815f001c59340a1844e156202dccf11d7e33c402d847d266633cc2c3800715ba000c8788dc517ce138c34586890d5a0b5c67c8ceb0aa2332c3ff85e30e6218bc3858cf50aca337202dc05b000e01e456e81bf1315016e001800715b9013e523830b145100b60d082a70ca61be40164039800e034a002c0050a4d00ce0028e7c805b0014a0e4007800e00b410e800ba6d654fa003c30d000e0c54151802d043a142c38f4007843a00b410c8033062a0c34151800b00b60e5c10e802d2a3600e46328c2b003a02642868c3918ae09742ec86231836001c0b44039861a091418a830d054608743c3805b072e00cc18a830d043a00b4a8d825d08aa007404c933109c61d3412387352a8e05a2016c315061a00e404c8315061a028415180e1005a0c5418680a1054600e4741800a805b0c34050825d00b600e4016833d003a138c057874d066e013c63240af80b60c34052c397255a320a050c00100730d44016c05b043a00b405080390a164bda01cc0a100b60e5c1b18039043a0c443fc8033014a34c46918cf71a360e2c27884ab0a0a341413d85d90c4613e40538ce9050234b2052c36300b60e5c050821d0ff200cc01685ff0622029467c847d08aa4bd4271850519d6180c39a8c69024a33d2052c36300b6028410e87f906220294055c6291a2902961b1805b072e02840198039062218a422a84f11a4a12ac2828cff0c061cd463881251a4102861b1805b0dce0c5418886f481334d3c16c404f861a091201cc0990002013c08c821d013200e402d802d0bfe013c05580390132029c01c809900b60e5c016821d0bfe1aac19080af014a013c03480a0815f02643a58147029203cc3f282ef14ba02f2055c21d014a00b417b82f1028e07cc0a183b30241029e0528e9f03ee540a052c1ff1d7500e601c8149005a016c10e92f68073013c01c80a182ae14140904039843a026401c82f681330d8c019c05b061a00ca027c111062a0c4418680cb0182028417a82a3022e0294027836317ee2f445f4947f1e160d1404c825c809f0c34016805b0622013a052c0c905c9028606080cb002a006c10e8a36809f1a7435886ab003a2fd45f88bf717a2083c76182db068a1c02016c05b005a08b402780a10606089410e80a51d6645340a380a714fe0802053c0a5005a08b41128303229a04649788120814b016c027821d059d028610e82cf21e5013e0168303044208b402d8315061a087402790f3039e44ec0a382d305ee0a8c0a5801c80df0cbc323404f850a00b418182ff044a08b418a830d009e0a4414a8eb324c645348508147014e440405d919d06ce0d2a027c02d06060bfc107831506220c34027806f05462fc49788e9726022fdc5f4825d0a1602663418be680df013c0168303044a08b410e806f01ba05fc7598147229901be01682ff044a08b401785a524c6051c09382f302961a3435c404f800200b4181822b044a08b4027914d034e3e7a027c363062a0c3415186b525e20d4c3468e9d067100b60168363009d00b6002802d0486016c0298eb3009e087473286b5061a01bc04c9241087a324caeb920f055e0b3c14291b30156012c77d843b086e0c7c923865b034609c204cc5690d1a46cc2b78353248e575c19c93050a3e3c62037c1591d2e000412e404f805a014c10e8eb300b60b4a016c31506220c3404c8fdb005a013c15192f11d2e2fdc5f4825d0aa2491c2b38351005e051c0a592451d1a13945f3404f805a02647ed821d0142013ca6092f11d39013e01680991fb60c548c780a5028e46cc9a390fb069a05ec90f804f03f6052c03786b8814b00b404c8fdb043a028601787e7069900b600080991fb60c54188830d043a0a8c9c99093003a0dd40a69149236643ec0cf80b9014a0604016938c813302bc02d8311061a02640628099047208740689307069a198405082f681a3087444e40c597ea17bc5f140af9d66)) (q (ReplayFast.packedGroup 6 0x19b49e7806d00d2005c01b80b9042e4e4c08580070072195c0c383a5010213ac2738aa108fa11940f8816e81034804949923124d242dc1088080830f2d145558b190716139c98d410b814e001c036934f01ad02e627183750a1614142868007042e00e41b380b903d6042c1d280d6821748dc181916a81af2a8c3188b24817300e405c9347069a1f2406b810b00ea2c440c38b2482170e940f740d7810e19bc93640b98cae4c8c1bc80b90d8e042c15a857304ea071c3e787d108163a0c30087bf0f46035c00641e7814e11340f481e7000e1ad435d868d09c601b40a6850d0072227417a932306f202e408581d70c6a07ca085c07506862cb205dc0bb03ee042c75641f78b4e1f7a05dc0bb1d5a12cc95e41f3859a19c20f7cad316a2170459e41eb815e2d440eb8b3c83d31ad434480a706ce19ac2ee8c36814f39740f480a703cf4bc403640a7814e1b040f3806d029a4db49a3837926ca07a40f3806d06ea4ccc21c8219113a029c9c982a10cd61134360936d029a4d1c0f58e8308760d44533850b0072001c99181f10aa2128c1fb85e30e0d07ae285800d2ac2001c9918379294207ac7ac80ae83d700e42a68f59000e4c8c18b829d1631079e0f486ba8217042c25985a92575029e0f4844d007201b403492f100321aec28680a703cd07a633693cf27260a8209ec03900ba0fb409e93610abd02e600380b906f1079e003932306f21f2405cc0b90f7201d20f1c00704e906d60da8038806300c401c41e18bfa03020ecc50b0181072e6e280c0838f166418591ce82df05bc93241c586860cda058c5e3007100b6058802c8387368453541c184de00e20dec2bd001906ce2108168835b1e8400641a984ba0aa460741a58a56003206bc46f0aaa4d5406b92d6833f31640018b4a833b30940018b16832f0e1c01c418ba8ce1b0c0664187871602520b3c4e70071017e02f8166830b113c01c4183a5aa00e20bdc5fd0af505de185899282eb2dac06f8ba482df47dc14690a882373e942898ffc817f0b84ab540b5816a00e2056c7b50071025692e835d237d021624380bf0b0501d603a8d050c5233fa03ac075131a001c56f818900b633fc99980af0b0e43c42718dc50d3a000c5f482d700720e2c77a870b0d121a2c317862319be15946814075800e1fec03c4071aa1a046c23b84a680cb14e4006404d800e1f22006c075007200340268065089a02b44c08d0908aa3444038805b031205bc570407180ea00346858071009a00e4032844d015a2604684844f19c20d9463680950305019603a800d1a160214688800d00ea01940bb416f801a01d43a5830d17d501960388075007200342fe8065037e4bc40c48d0919f60a7402d4065801a01d4032898e815b05d4006807502f5021603a800d015901d603a808502de18ac70a416f810a001c7318b30810b0614003808500ea00e40b78e63165e113c0c34185800201e402692c1030905be0b7803900ea102c04284670712000403c83950c3a00749a795610cba4a820c3c071000e000401c80c116264d3c14e8b2082df021403a816f0071061603a862f13a905be22784511c190216000804d0d8603040008079009a398c36180750c56276203ac001009a02143618075009a03fe1b28efa810b021477d40cd80020302042c0cd007201341b28d851aea03fc6c3838b00e202146bf85db2666362207fc04d06ca363407f8085a69e021207fc04d06ca361401c8d7f06c60cf42748070819b007427e804d258215140b78db7030a4f4c0f186c5009a1a4407f80710ace19540338659019a1b420c2c001009a4b04060416f809a4b04042c00100eb01d460840838006001c128400d801a05bc006830b187d0036185800d0106000c3148c44810718a4006804d000e07aa006c04d000e00349748083009a0034974830b000618bc608400d810a0d540068185086e19da0c2c6bd000e188c59a4085861602140bfc00706260fe2042c07102fe001c042417f8616000c0df8189269e1fbc01c8c210dee30ba0b8c50b0a8a3222096c5e7007103462f580388147114401c404d81a218c4096862f0c52013400380a302e20c2c6708d1105822b820b8c171000e028c6228c1105822aea096c04d02e22d841858b7c81a301340b8817f187d028e0b88079007204b40b881850546028c610818901a1028e0b88185054601c412e80a30dee4d3c61741858616028a0c1d34f19f5028e026812d02e22fac0518183131e06241868ae08147013402d8185009a04b49998d0d00e23424455817117d6048c9a78039014633ea0c2c04d02e205ee03c898e825b05c40bd812d188905ee026817b02ff0c2c685417b861601343148d10809b05c400e804d0a1a02440bd801d009a14340c1835b13b105ee00e804d0a1a05ec187849082f705c4096c629187d013601c817102f602249a7812d02fe3084617804d188a115461f829d00e101366109333187e31041c585db009905fe0c3803902f604b40bf8185269e048c6ef88f51c2a4ccc70880a300e1061e01c817b025a05fc9a7801d09c611540388ddf09d21cd40eb86030c5a0cf47098635194653645d94185811236ea0bfc17b011205fc24186311cba2e720bfc07102f604b401c862907164d3c091800702fe21645378a0301464f4c53d417f8c6200742718ecb0f4a037c03882d70d46) (q (ReplayFast.packedGroup 6 0x143401d834d000e1a1c3a5800325ca0e540f892711fda05840ac926d087249ba03dc07b00760d3203dcef7010601ec17981df020101ee0418ef72a1a01860dd804d80062274392404380760004001804c8077000c16e82f1113a00ec02180e880774d1c01d82dd00021aec061807a80870234067803b0d8202f435a943b01de4b9416e82f1268e010c04680dd000e00040018a052a061f7403081f4817b02f404640e9811a033c01d81b5047202f62128f18811b00ec04692f10076023483580bd01ba001c0678124811b02f401d9347021604bc046807b029a1aea046d3470292023203dc0cf0076000407c80e900f604c4181813fa2d204e48b94131a48204e491a407b8076000407c807a81d3000407c813101d2085c099cfd506063e62074c0cf000203e40744131819e000407c8135026e48bc1819164825f037400380cf0076049616e8001000607e40d783f3140a072411b8fb9026a474a085c03b024902f601d86c10c7600ec23380bd29610376003934907e606bc16e800103f2033c01d80f9039203743c68207040203a67e883031f29037616e82f101ba1ab48ff86c11d610376003934907e606bc16e800103f247fc01d809d00d6143a067c03b210e0b741789347008600ec00080f90006033c355844708720d4444e873711f63acc33a816f03a200ba067c6c103ba111c6a385d6818705240fc4045a8fa0d94233403b808a00ec9a38801269e02369a3814723122002022c04505ba00ec04682f0817b0b74178800101ba030a046d3cf02a9011601d8007035e02741f9403b8d820b7417893470d621c0c0038001000601140fc81af07e60c4c3c6803b011a141c337408d800e0fcc09f800101f206bc3e582dd03f20bc40018a0523fe02f2022c00101f21b0416e82f1268e1ac438181490a160114046913f06020d4490a408d80020c0c17f8351229d01169a38149029a03a435882dd05e2001c00080f90006033c1818301008a083c7d88fcd01ba02347e540458d624d1c074814d0292000407c8045019e0c0418183510b1610e490c40cf85ba0bc49a38043000203e436080bd041e03142c58e5503aa0faa062c00106a102f6003800100063e247c682ff1f2203747c7808d86ba19ba022c145008a3e3417f83511f210116181830106a23f3201dc00101f200ec3e58f88807705141078131224e10e4894401980321aea01bc54f1391006601d85430e96011404685fd0d6e1a2c00c80370732127c2b182bb02ad023697b80450d6e1a2c01b849f0a8a150c0ab803518f61db2022c74b03ce14f4376801d008a023430280cf018a0074376807503ce14f42a1854d03f602f435983d31a3e07f495c40bd803a119c05e92c6819f1d2c1858007157d031677c825c817b06140408ce8811b079c2a2853d0a861bb400e863104b62e64102862f171a28542a7805f83f61172022c54302f500f604381ff237100ee2a1803b02f600f435b868b094a1bb4a869423008900f624f803b0d6e1a3417981e10a8615ea01dc03d093e033c01d403d9d2a00da01dc543092e00643768283093e019c09980c5018100de37687d71e6612943ae803b007a000c35d8d37006e00d412a8214807b43c4233403b8eba1294799801900760234376801d0d7601a4a4782a103a61d2ca86804480771294799803d0075011604e80bc807b1bb401e874b035e543404e8082807b1adc35586ed0d764f3c01b403b8586129479980190dda1adc3558069006f02d41db9189025d0066603853d002e005408580190dda007401d84a5006e010c01e8045054210e41db81c10d6617ec169403b980e00ec24f8017002a042c00c86b70dda0074346805f02ae047409982a31e1a43c408741c18d721aac0184045808a010c01e80b50542119c33681c08507150ca91811c850307f47af427f83ee0e6a13ec3e919ce07aa13cc0e1286d09de2a5854f037904b698e8789025909c60fe84ba825b07f4096822484df17ec044426b815e155c63142678dda016a08cc1f901960462132c06503d610b2128c0650019092e8d492cd0a264b12124d0150a264072123cabf06162b92122c1fd2651034e34f858701a507ce0f9844103d2003211ec00300f208f4a3380fc8487444c8858221223108f62fe806a819b033411e8077047e000ca338e630dd509062fe8fea819b033411fc50d003902fe0008007017d08f61b19385147908ee81383691f5d08e611b91d323be04d47dc4237846e04e410b8fbe846f3edc09b91d884673d9409a8f78845f07ec0eb408981120332116cd290162348a115c30b18bd08a62a881fb299500e61f18038844f0f9401c422587c200e2111c3e7007108861dc8038842f0f0c01c421388ae00e2108c3c10071083e1df803880af015c01c420d879e00e2103c3bd007108061eb803883ff0eec01c41fd874a00e20fdc4eb007107de278803883e71444204400d8a5a00320f7c533001907ae200800c83d314ec00641e78a6e00320e6c5350019071e23c800c830f1afc006407380f201ca06ec00301b905fe185817e82df000c117410b8a86123205cc0790399020622a8038809f11349b280a7266610e40f386670cda01a403680392726005c00c803701720074040874b0ede1c341c6843b0d3254a43bc835128be1d7c0fd8235009d02062269365014e4ccc21c81e70cce) (ReplayFast.packedGroup 6 0x400e835527a60b14129802b011e1ad407381490d161a240078f1106a6383ca06817302b606d404b80251ffe02f480f4025811201ba007c179001607a40c680250412028c0078619035607ca012c00106aa4bbca7c88130472019c044806f026e04fc85d8025025501be03790b4811304e409a90cb00df009404640678476019c10b80ce80cf019c807406d80160004060825327b101a60058001047e201a030c3670016029416280c100c202941b3944d269e01a414986c5031e06440a7855b06723bea034c01d06c6029403080690292013c07f818b06ce0b140bc800700020e542338355011101a60cd8193029e01bc3ab406186ce02941628363003a01b40d8939300d201840cd809f065e1d5a044c15d03e2013404440a5809e03fc2bd408d841604ac0d1917081133ffc8e5915d0fda47e200ac015269e03c4737407b8b5609aa033d0090a263e9a027c0ff1cba013a030d3932955013e02785fd03c5013e72e8e63266608640058203009e073c13a404f9cc639740278efb2aca503201bc06100160224731874d001601ec11f825d006e022473180a527a6000400e84e300ce023460d8c0d025a305a046c00b00f608fc12e806701124f4c000801d09c618ac6158c5d0d4a07f4994855118c90226003803700162ad43178abe80cf00dc005800101f6087a02bc00b018100de07f8067001600dc9998c5700ce015c005872a80af195c01b93d300ce018400e84e3001630cc62c808d04ba020404483370e6a075c19e81b2806f02fc02b806700c20074271800b1866314c62c80c304ba08fca338036817f015c033800b1cba315a046c23f006d01de0038ab880af019c0058001184a019c030800b000201dc1c280bf186628b46298b6518b20b7c0fe8e63011a097411f80cd0a7e042402b408d88d60074271800b0aa2539431387b30f4605a43d387bf0fa2023424540bf80ce018400e84e3001602fc04c825d1866315c6298c590187020438840bf8016001c2d6408d8ae6166c226826480ef002c03b808d04ba024e11f80c080af0a8c6198abf18a601b4387805703fa3dfa046c06700c20074271800b1866314c62c82df00e101de0338061003a138c005807701320974049808d00ca4dc42a786a30f4a4d6c3d8808103b60a0462e4099847e08f2046c06700ee024c78c808c8127018400e84e3001630ec6328c5f010204b2046c06700c2002c044cc3318ae180c5ee407780c2002c2fe83c71866316473d825d0c6a15b2033c0671cc6002c082800b00f608fc12e8077022e0194030800b000e2ae42a6801d09c64dc43d287b108da002c0038ac701c209fa03dc00b012101de03b8066806f14fc01b40778002002c72e947880cf18a4005803b054608fc12e800100c200742718c39185611ac08b84890c461e940b4881d00ce39fc0328c651b3e09f4276406780160a8c11f825d000230ac08b8077003a138c0308c3908d612243d587770eca1cfc03385ff18ba087435281fd0b0e4ca411282270b6616dc2d18553042600a4159803280ef00040058c2b00c230e400e84e326621ad46328c5d0d3a01c62a8824480cf002c2ef85e101a24cc462e40378016000408486c500da00da030c00b00f20262020c0810dfd00de00080bf0739000600e80370932010473f8e5d1b720074000850b08360302020c01d006e0004285816300f2030402080fc808f006c3b180f680834f4c0494037803a142c01b80411e8e0d9a020c037003a142c03b86ed008e02242fe804108ce150c9be80710d223d7400e850b1472043a020c037011217f402381ad04de007403d80010a1601dc376804102d610fc22383a90a861cea023c363003a126ca1540418c0a018201bc36701121ad434593d300f60074000850b00ee1bb416580410572019c3c881270fc2057c0d680790c0a119c02380370486477486495192409010604482cb0d6a1a2c00e850b00ee1bb408f8041035a4df47ae860508ce011c04640418112519c9e9807b003a00042858041095203da046c0e5006e023205ec2072015025e04b8137041a085c7fd4097812e401411090108147028c05e80c3018a0804067c2491f55031694d85132345030e09b820d023502f605e8137041a400a05ed01d04024a82051c23b125a05141254097828a04e494b406180c2020a046d2a1259a080480e407b80f62b32041c08320064074110900e8107020c0a281392529020e950820f256901ee0418545003a000428580770dda1a440c384a70c0a1f8403d40838a8a0074000850b00ee1bb436281870c0a058c03dc65900c301e401b404d8102028c584404380ca1b1201dc0790017001c001800b00764d3c118403b800200ec1a680430246013409d88010375002e062800b024223eca6a400b8016000c003806104621d2c000804300f6030c89e8083017a01340a780d501e602346f882fb012d02f6001800700c202f411840c38106000c003806104620c1417e8097017b138c0268154812f01ec001800700c208c43a58001008600ec026814f01aa03cc0468b2315c62d0c3de847d08d6122c3d2881d0ed21b546878323055a182c397408d8006023404b88eb183201d204bc05b037227fa046c00315da06e450740838086025a030c04300c1002e001800a806f00dca5289e4806f155c01b407b80860134000807b28fe)))) (q (q (ReplayFast.packedGroup 6 0x13c2a881fb03ae0cdc9638593067a111495983ed08c6100a027cc0f0c5630e2025d33308fd004e009800308fa0094000855100be016a024c30b022500e61858c2a800700940158003000e002c55b40038026000c01c81bf0a1a3a5c69b85df0087000402d830b1856309c61281fd25fe161c1b640398002000c06d805a8027001c000801300b600de185819c80570004185805a804b000400594828027002c009800100b60c2c3a2401d80023e4c02d40138002016c0058f93001f002c356934f03950006007804301320004009801d018e002c012807913d500960008043003a026400980c7001e18c401d946712c9003e3148013009e0094007803b13cd009600980430132002c0408024801f003c0098043013200040058f1d006e00ac00e850f018e1884012801d09c61d6c020854b007627a40de810e806f004c01b8629287100ae31480010026036401b401b85ae1a9c08b85870f09004e034934f00de004c00d8117005639040078037003a138c5448df7011a504a015c0130036045c037804328ce4d3c3228705009e007427180c31785006e037804328ce4d3c000802b00362e9c3188dce8037000400d803880570004021806928ce0322009c04328ce01a4000801301920004021946700264d3c01580398c5a2e6a015c06f00260004021946700d205f400dc001009e007427180c30c5a2e82009c06f0086519c034934f009e003c00e84e30026006c35a869d005600e45478a7500e22a5a01cc00f010200e43168a188073013c007801d09c604b43168a1c8057004c01b801d09c6012200dc037003a138c02485df00d24d3c000804f001e0074271801b151e00ac0e1401b809e003c00e84e3010218a45428a8b0e2229c2009c06f0086519c034934f009e003c01b801d09c6002c009801b0bbe4fbc2bc802b8f561e943b287b1063a11ac35281fd044a12ec0408d568037004c0f28069009e003c01b801d09c60bac247806d0f5602f43b2805300ce02b41114013806e00742718ecb0f561d943d280df00de010ca338069269e013c01c807d0cf61a7400a86b5002602040158e408027177c0f2806f00d2010c04c804f001e0074271822300a6012c02a8093013e053c892915d003606dc37e8467294e1b8421d824d087a50ec8b0913f22c6456c1598012813f01a49a78043013200740a48e9d220e0aac77d846708523c62049d34f001e002c00082692ade39ba01cc01d09c600dc76587ab0eca1e9440e81110126079405180bd00a600e4037804328ce01a49a7804f013e029205ec043009e003c0a7801b01ed029605795550c520c0475b8df88147044401b801d09c63b2c3d586dd0eca0794037804328ce01a49a7804f001e177c111822500a6053c00d94a7056e027c05795550c52199431e8df8813f1e9c3e7801d09c612e42b94093806e01bc021946700d24d3c040955506c60cf4a1b8bcf03da390203ec037003a138c76587a50f6201bc021946700d24d3c049846b00fa12fa049d5550c521c1203ec04f006e0074271846b097a07f42a88bc903da38ea036c01d0292052c036406f8086519c021809900d204a2036c14f0086519c9a7804f0016011c09040699cc6010a033c01d029605349a7804300ce01a473186b50d3a010ca3380010132013c00e84e300da01f40378385291655540498dcd1c721bbc1224093801e00dc00e84e30002024c5e78ddb152e07b402440938d6a1a74000804f003a138c2a880930162085c9948dd28127445431881fd178d01f6021946700da01bcaaa801d09c6000403e8dcd1c822454046c46b011e1e9203ec6b50d3a010ca338001003a138c1928915022e1e9488690ef0f62085c372406f8086026410e800f006e0074271800106aa11f45258e291bde14545de406d80860264040812880d339d40214067808639d41b38043043a01b4040803705d6003ca3393f10002026400582cb034e0594037807d0aa2019c06f81750e82189c89c8dd7068e39fa033c043043a01b4007808100de01f42a886b50d3a00dc1758001009e00742718a8f14d607f489c9329088a08349014043801603040078037003a138c000934f047e001c0338b2314022cb458880df00d20574040875b0c56061c0218b0480d3001c9a780671cba035a033c0070002013c00e84e3011a01a458c8b1f0186057472e806680d30234003800f00d21e943d887ab0eee11ac04686a9000e013c01b801d09c6023c18d81fd097e0c0c5a580b1081d023e3d8881d0aa209e2046c007000208fc0278037003a138c59e806d08fa11ac24587a50a922cea034c037003a138c03440898aa209c2027d3d32666050c314800727a6002c02780931675013e9e98007266615a4027934f02a60dca03ec00f006e00046ed80df152d01be005800101c64d3c01b8a7501be36d2036c0cd001e00dc000835508fa037c5254069a63a504c08b8a0680cf2a843188b1680c31734873404fa7a6015a026c2ab1ef2083c7b2401b8016000400b801b021900ae0f68549178d009603c89dc802b1a7c35080ae801f013c1b380ff00c200fc034846700c20d9c07f803f00d2069c027800700da4d3c007815d009a471c00e800b0292080c9e1800b00f2001c0bc8285026601f4847830320b1003e1b38061034e03fc01f806900da00549a7800b00f2001c1b1804f02f2) (q (ReplayFast.packedGroup 6 0x37493d413383fa049a098c1fd0aa24ae2097c25d01023172049c093018904b60fd812b84ba04a4185862901bd04a618580a28087059c0218024824f012c314812580ea0c2c619404b809601d2090c30b1875028607180a0822b001c08a411b8242046c0ac82111fdd04867f8927902c24a0a08dcff3027249ea025c30b1871007e00f8017009503c60b381fb08f9014608580ba805b44249499267239a42bc0288181005902ee05d927b2506088493840bb817649e40ff926e817705b4108926c81430284078805d01763d6208cc0190d8904560ae80810209044e2a6855700bd0296052807481cf016c08b819701cd00060008246821f0004390410d800208b2085c001027900460008010820f000408c410580020de205cc0010171040600082d281ff00041e940fd80021f2207dc00106ed03e6000810680bb000402e40238002008a07ac00114f103ce000855e81e3000450b40ef8002345a076c00114a101d6000807480b7000402d40e9800222e2073c00119c903960008a4c81c700041a640e18002348a06fc0011a290376000835081b700044c940d98002266206bc001133503560008bf0819f00045fa40cd80022fba064c00117ed031e0008994818b000468f40bf800234a205ec0011535028e0008d1a813f0004698408f8002349203ec0011a55016600082d08027004c535405580262992025c52f00b1002600083431561000e005808f013e0c2c00480250686012c020800304b9012e0478009013e0c2c003800b001e30ac314819c8083307c9f083368013023c020807d017a0624185800b009609744c080090e9d012e000808f00820d0c005830b00fa02f40c4850b01461bb40fd80551871010603e80bd0b8a142c02786ed011e0c2c00580411876317c0b881fd0096017a05ec00100fa023c005809f0156142c00c80bd0b060de205ec0010016023c04f80ab0dda029403e850b264607ec19b835923b5029600387b8813f01f49a78001011e001c005830b013e2b1c1a1807d1572059c19b83790a1a51fc3558ac1014a02f204fc08f0616002c05f93d3013e315c62e80b1018a30e40b380ac818b000403e800b011e0c2c06283431dee141412e81f70145027e047830b017e002c06286a3068618840b4809f1dee09740fb8f5504ee11fa04fc08f0616002c04f8167071d027e03e800b011e0c2c062834327a618a4619833704ba143404f40c5811e0c2c003819f001602fc047830b2a9d02fe03e808f0616001c005800f0bfa1aec33b81bf09c6097405f8561033d02fe1a18337094230ca05ec1fd2565027e0b3808f0016029495981fd013d02b662b8c5d1872045c0fe931d0f120892055c0070cf1027e31480938616314a047c001011e01f40498505012201d2047c00100fa024c285805b0a0a1434271800b0d56023c9ae8378811f000403a86ab08d6002c047935d2645026e0008d250d063452049d2f50f860004049809f00ea029495981fd00020d449418a1706020bfc8b7923d1d3a026c96d833a814b0004223844525964b1c1a88738812700040498d310c523492051c3512505027e000807d0016027c3558d3728fe0de40fd81f704ce01d204fc0010126027c3768ef700b607dc0558d1a813f027c000807502ce016c0fd807d03fa050468b409f800201d40b3805b0032024c0058583013300040fd825d1a36345402f8d1701a20dbc351863d05ae161c25686f28127000403e800700164ccc0078075012243c404981fb02ce0de40a0805a8127000403a8ae703fa4acca45804f0cde4a7a048c00109c6142c286805b08d602446928d15011f023c2a885d4812311ac08b931d0f561e943b280910162060a048c0011a56023c68b407d800200ec00580c1054601c433b806f00e616ea03bc2a30c5201ba038c0010076002c151806f0c5202e2037c00102ed01b6040949a8083010451a40699e4609cc19940678002002c991405f801600046bd825c809f0064376948b1d25012e0fd92b28083002462c80410012553a020c0010012024428590f12645002602580090a0e0e9c020804f02850106376874d0002066400486cb0dda00540278c5d18ae07f405885870082108c3a840418082164a027c00900961884462816880830024462804a8013012c12e804f00ce1a842a881fb00d2017c0dc8229120a1f3419e8341103a136431a80090b26010462b8be10c6253645b54041808203b202fc00103f615445fa8081008208bc2b9873517e218d43e78169198a1efc02f406983120242033c0010dda01d4033818900e5019e376874c80ab1bb41c7404f8dda01dc027825d0aa207ec22e805480bf0fa496b81ea801300246304055800209740fd85510d422fd404086030e6a08bc7aa8bd102d218d419e94d904f5013e9998001009e001c558404f84ba012c02782290f9a207426c80f50c86001c560404f8dda01da025c6ed0096013c02a805f181e18bc619405f8002097402f8635045e13640c2882717ca1e54114405f80be097400a806902d2019c1178643182e18bc6294069800209740fd855100ce3d542b9833d0f9a536440e80690c5e1572034c00117ca06a45ea4067830a001c55a405f89020ec202ac04f00a71e1c060404f809e141c29e80530d6e1a2c1f84053809e06fc23f404f80961bb4048850b21e2000408a846704ba) (ReplayFast.packedGroup 6 0x4271803700ea00f402080ef0036037a020c5fd0aa2010408b80e7018a07f452f94e50f4e1e2ca09882701ca50dc1b280f2808317f4a2e403d800a138c005825d01aa03342a881fd0073045c994403780023714345801d00ae001401d85050012138c0058037022e0c2c12e8039068609fc3178623181e05a4032824104fa069201cc5fd000a138ca2e4037803a014402b80050076141400a800909c6002c185825d18a630cc0fe855100573654a1994e4803b001401d85050012008c02b8001043a11f402d801d006e008602d800b068600ac020844d0cee51e200ec0570046002402d847d00a2001401d85050016000410e84e3003a00840618038807700ec00080430d5a37140bf803c8087001400480230a1d00be31480428047002c002850b00760a8c3768051000201bc02f85fd004601cc058807503fa018c1d780dd005d018e8b480dd0e4d017e002850b00e1000e02f846700da000a02bc0570616018c0008009000a138c0058c590d4e00ec151850b0a0a30b461d81170c5e07f43118629183a4ca40b48c650a96044c0f58dc500ca1a2c0d2406380ae0144005822a80af000402b80750d5a37140028505007600f202bc051000a138c005803b00fa032404780d705ae161c285805b022e17d201ec03d01b1014e235800509c6002c2c381170c524c7406793b50f490146355935d0001013e739931c80932a5c04f8c6526de3812022c055000a138c00585770f9e1e9c48a879b0b29010e03c807301b500d662b830b01c1006608480e301e63c7407a90ec800f0014005850501710006002800b03b2002400284e30016001c0608105008a00042828117014a4c7423587a50f6218a40ae933300ce0124354808880130014286806b001217f4002850d00e10026002850d00ad001600492f50f86001400580c1003200143c34019814a01240fe8439020a07ec38f80dd01d249ea004d2f5000600643e18035000a002c00380a5008601240fe804f022a04140fd82030002037407f920124f607b4004404f801600140294049800e043a00cc04f01ba002c3e18005014a012478c86b700321a34022833502ce3a74255404f81ba002c3e18005014a001c97a80fd00a2040435d80010cda018c027948b008a059c08b927080c7046c9b280ba80a3001c00280fd001603743e180a5006a014421e84470892110c00182351d3a54a40f785572516084493e4051800a002c06087c300a219cc053918880a3001c00280fd01ba002c06087f900161f0c00280a5006a041408a81fb0aa2000c21d928a8093001438f40458156016a000c0070001010e05e830b153100d600280668043012402d40058f8600d40108005000634dc00580750086037421d804501de01f406281fb0aa20344968928b00f20bfc0639243049e4622022c005000643c4021803500ea34dc21c8021001607f4022863d087a026495e40458086001400190f10876119c01a80750872017c0fd80b70272044c74e952904a1010e0028003006a008423080fa807b18a406d403581ba1f0c002800321e2002c21c8035007a46e40438043008a047c0b1809500c612d40934045800a000c022843b00a1018e3848357224101160218063000a000c69b8439006a00f4878800b00321adc34686e9012a042c19a80451d3a4fa40a84051800a000c8788439006a021c8dc805100b212d4258870922590166005812680a343c42be800b07f603c40934043a31200d4010811f237200140018439010e058404e842b096a1c247c4403580fe00840059189023e027403b40219a6e43c400580350172008435d8ef70bbe012c028804301ba46e412b918880a3002c87880b9004251fc34381188043002c87880b9006a00140018d3701ba119c02886ed0032013c1fd844b009610ec8c48151046a018c075835906ae00848dd843d00b2095c0b2806901410146185825d18ae31946158c5d0162045c1a181f7015a0e6c35681c7087210ec26d4035a1e2027c351800b019e0b5c0708d37017e0014001803500a2028c04286ed0d5a016c0fb80d31eaa071c2a5843909b5021605180dd013e02fc21c804b087607f42a8927c80a3002c8788d371dee012c02880bf03fa02e404f86a3021a03842be83b50a7e073402d8043051e321a028c0050876000a01ac00b21e2027c69b80bf01c2161c35180cf05ae043417f80351dee012c0fe85b70fc6202423781cd191100d6878809f1a6e02fc00280030016028c3e18439009610ec0fd8130800b1f0c002403380660972018c00b005b04a412e402380f201cc0634005889a34dc878800b00f2001401885810b061aec24386b7088a00642a085df0d1a02d401a812704ae010c06e80bb00a246e401180e7005900c6018812a80670c2c06f4031806204ec00a844d0102012c0fe81fb0aa2021406e803306b2038408682ff0602161c2db9481098102168ea844523c100ce05d8445220500162268d3721e2002c0428005026600c6097830b005302fc04080ee800b002c878844d010a34dc096948b00f208748ea80b3000a037493d81a1026e00c48068253049a48049188029056200ca09bc16501d30bfc9184005a4d20d7400292bd08924ae42b780df0c52028a002d269089a1c4c0748005026d04b609681268133026403a413b80be0204632830b013d04e68b38301026f))) (q (ReplayFast.packedGroup 5 0x141474e8193000600042fe814b0a164ccc00590e5072a03dc74c93e48023000c00085fd0012001400785051d3a05240a5850b2666004c00580110e8643941ca842701ee19dc9f2401598be0c2c03e401184660182006c0ed061628d2003c117000600042fe821d0012001400785051d3a05240a5850d0a164ccc009800b002a0974003800d04c2097c16389c10356511c026830b1495003600380030002371434685fd000a0024007814902961434282850b2666004c1318e9d058e004410d80b1002e4394540808b0099001e00180010bfa0024002800f0296143428593330026001c10d80dd21ca007c07c926d1fda04d493a40078012001400781490a0a3a740c980030002371434585fd0296143428593330026002c130825f000e00fc02381ab01ba0d942a38c79288e03e4006927324da485403d9274802b045c00180010bfa0024002800f0a0a3a74285814902964ccc08884e3001600a405780b1002a064c00d826104be001c01f81ab01ba0d94a238018803700140078505000600042fe850b2666086c06e90e5003e006602e9274802b000c0008dc50d1a17f40048005001e141474e850b0292052c0919333002600541318011a5b617f474e82c70436037400b90e50676022c0089274802b17f410e800b04c2097c16381ab1382511c03086312779003e00193330012001400580c1001e17f400a811d008e0b1c1314013899a006a003c29704c1000e00480050016000c0a58013005e001a009c00500120054001c009000a000c2868ef7023d000e0048005003214140a48e9d002606542a381e904b2000c0548da708ce18142a781030105004e00480050032141474e81490a160444005801d1cde03740658335002618a402a80f3024a026c015800509c60cdc2b8804480270014271800b002600d408b80310092013c025401d800a0064285800b003a004c01a81170066008c0164033801604ea011c0050a16004c28280090222138c0058023005226e40ed40298d4211ac2a88f4e8047001428284e30016123c046804a803b18a404080328033002400c86ed023d00660048801000a143c00484cd298209b4005801d000e18a40838018803b06542a381e904b2000c05484670a9e020a00dd0f5076d00560a5811e8013001401d85050036016400480570036007402880050076141400a800b004600a4015c30b04b900a6011800509c6154401481fd005500a600284e3005238e404081c480530014271800b022e013c185812e804700142718023006e00a40628117009d00de2a880c303fa00e4070402381de014c06f401b803a014402b80050076141400a80090046) (q (ReplayFast.packedGroup 2 0x17f4002800f0a1a00240a585052666004c08884e30016001c092809308d607f425f87b30f4e4c741c28097036a02441ac856b0d0600aa003c003000217f410e8009000a003c2828e9d0292052c99980130016045c0038015016200440068017036a443494b91a5200a07f40908026802f0024002800f0292) (ReplayFast.packedGroup 1 0xc0008005001e143428585050016001c02d802508fa0c2c0108c24800f000c0008dc50d3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38813 : (runProg 6 (evenMask 217) (s38813,get4 s38813 0) p38813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h124 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s38813 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,Z6859,(R u1 Z5 1)⟩,⟨Z911,Z4912,Z7548,Z911⟩,⟨Z1905,(R Z5356 u100 100),Z1905,Z1905⟩,⟨Z2719,Z5811,Z2719,Z2719⟩⟩,⟨⟨Z270,(R Z4267 u100 100),(R Z6939 u80 80),Z270⟩,⟨(R Z1074 u69 69),Z5037,Z7781,(R Z1074 u69 69)⟩,⟨(R u121 Z2128 121),(R Z5527 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z6080,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z485,(R Z4647 u127 127),Z7126,Z485⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R Z5137 u100 100) u127 127),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨(R u124 Z2274 124),Z5620,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3413,Z6424,Z3413,Z3413⟩⟩,⟨⟨Z663,Z4818,(R Z7295 u80 80),Z663⟩,⟨(R u65 Z1704 65),Z5243,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z5719 u114 114),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3645,Z6743,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3882,Z6877,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z972 28),Z4939,Z7604,(R u28 Z972 28)⟩,⟨Z1957,Z5374,Z1957,Z1957⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z5834 u127 127),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4411,Z6990,(R (R u7 Z317 7) u39 39)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5063,Z7809,(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2183 u122 122),Z5559,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3030 57),(R Z6176 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),Z4734,(R Z7191 u80 80),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z1461,Z5157,Z1461,Z1461⟩,⟨Z2328,(R Z5639 u114 114),Z2328,Z2328⟩,⟨Z3470,Z6500,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z713 7),(R Z4840 u100 100),Z7365,(R u7 Z713 7)⟩,⟨Z1765,Z5272,Z1765,Z1765⟩,⟨(R u54 Z2579 54),Z5743,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3694,Z6763,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4031,Z6895,(R u65 Z68 65)⟩,⟨Z989,Z4975,Z7625,Z989⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5392,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z2834,(R (R Z5861 u114 114) u127 127),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z415 65),(R Z4485 u100 100),Z7023,(R u65 Z415 65)⟩,⟨Z1207,Z5083,Z7831,Z1207⟩,⟨Z2214,(R Z5580 u127 127),Z2214,Z2214⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6252,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z564,Z4758,Z7220,Z564⟩,⟨Z1557,Z5175,Z1557,Z1557⟩,⟨(R u126 Z2390 126),(R Z5668 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3521,Z6628,Z3521,Z3521⟩⟩,⟨⟨Z780,Z4864,(R Z7454 u80 80),Z780⟩,⟨Z1823,(R Z5299 u114 114),Z1823,Z1823⟩,⟨Z2645,(R Z5767 u127 127),Z2645,Z2645⟩,⟨Z3737,Z6793,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z166,Z4103,Z6918,Z166⟩,⟨(R Z1021 u92 92),Z5007,Z7701,(R Z1021 u92 92)⟩,⟨(R u103 Z2058 103),Z5412,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u54 Z2890 54),Z6004,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z460,Z4571,Z7060,Z460⟩,⟨(R u121 Z1271 121),Z5119,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z5600,Z2241,Z2241⟩,⟨Z3351,(R Z6332 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z618,Z4777,Z7269,Z618⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5200,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2427 u39 39),(R (R Z5692 u100 100) u127 127),(R Z2427 u39 39),(R Z2427 u39 39)⟩,⟨Z3582,Z6713,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z854 65),Z4885,(R Z7483 u80 80),(R u65 Z854 65)⟩,⟨Z1839,Z5337,Z1839,Z1839⟩,⟨Z2667,Z5791,Z2667,Z2667⟩,⟨Z3784,Z6822,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,Z6863,(R u1 Z13 1)⟩,⟨(R Z915 u114 114),Z4916,Z7564,(R Z915 u114 114)⟩,⟨(R Z1922 u69 69),(R Z5360 u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u54 Z2729 54),Z5818,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z293,Z4283,(R Z6944 u80 80),Z293⟩,⟨Z1079,(R Z5044 u114 114),Z7790,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),Z5534,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z6108,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z489,Z4663,Z7148,Z489⟩,⟨(R u27 Z1367 27),Z5141,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2281,Z5625,Z2281,Z2281⟩,⟨Z3427,Z6440,Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4827,(R Z7303 u80 80),(R (R Z678 u30 30) u46 46)⟩,⟨Z1724,(R Z5254 u100 100),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z5727,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,(R Z6749 u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,Z6882,(R u1 Z38 1)⟩,⟨Z977,Z4943,Z7609,Z977⟩,⟨Z1965,Z5378,Z1965,Z1965⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z5840 u114 114),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4435,Z7009,(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5067 u114 114),Z7814,(R u7 Z1139 7)⟩,⟨(R Z2188 u122 122),Z5563,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6192,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4742,(R Z7197 u80 80),(R u28 Z549 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5161,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,Z5644,Z2339,Z2339⟩,⟨Z3475,Z6524,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z720 7),(R Z4845 u100 100),Z7390,(R u7 Z720 7)⟩,⟨(R Z1788 u39 39),Z5277,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2620,(R Z5749 u127 127),Z2620,Z2620⟩,⟨Z3710,Z6773,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,Z4051,Z6899,Z87⟩,⟨Z1000,Z4983,Z7631,Z1000⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5397 u114 114),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R Z2849 u39 39),(R Z5870 u127 127),(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨(R u65 Z424 65),Z4515,Z7028,(R u65 Z424 65)⟩,⟨Z1223,Z5102,Z7844,Z1223⟩,⟨Z2222,(R Z5587 u100 100),Z2222,Z2222⟩,⟨(R (R Z3232 u61 61) u64 64),Z6272,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z576,(R Z4762 u114 114),Z7225,Z576⟩,⟨Z1577,(R Z5180 u114 114),Z1577,Z1577⟩,⟨Z2396,(R Z5673 u100 100),Z2396,Z2396⟩,⟨Z3546,Z6652,Z3546,Z3546⟩⟩,⟨⟨Z784,Z4869,(R Z7461 u80 80),Z784⟩,⟨Z1827,(R Z5306 u127 127),Z1827,Z1827⟩,⟨Z2649,(R Z5774 u114 114),Z2649,Z2649⟩,⟨Z3754,Z6806,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4163,Z6924,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1038,Z5017,Z7714,Z1038⟩,⟨Z2083,Z5511,Z2083,Z2083⟩,⟨Z2911,Z6024,Z2911,Z2911⟩⟩,⟨⟨Z469,Z4595,(R Z7068 u80 80),Z469⟩,⟨(R u28 Z1290 28),Z5123,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2246,Z5605,Z2246,Z2246⟩,⟨Z3357,Z6356,Z3357,Z3357⟩⟩,⟨⟨Z625,Z4786,Z7276,Z625⟩,⟨Z1659,Z5204,Z1659,Z1659⟩,⟨Z2454,(R Z5698 u100 100),Z2454,Z2454⟩,⟨Z3589,Z6718,Z3589,Z3589⟩⟩,⟨⟨Z877,(R Z4890 u114 114),Z7493,Z877⟩,⟨Z1871,Z5343,Z1871,Z1871⟩,⟨Z2676,(R Z5796 u114 114),Z2676,Z2676⟩,⟨Z3791,Z6832,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,Z6867,(R u1 Z17 1)⟩,⟨Z940,Z4921,Z7585,Z940⟩,⟨Z1928,Z5365,Z1928,Z1928⟩,⟨Z2758,(R Z5823 u114 114),Z2758,Z2758⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4371,Z6968,(R (R Z297 u69 69) u72 72)⟩,⟨Z1103,(R Z5050 u127 127),Z7798,Z1103⟩,⟨Z2163,(R Z5541 u127 127),Z2163,Z2163⟩,⟨(R u121 Z2959 121),Z6124,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z493,(R Z4683 u114 114),Z7154,Z493⟩,⟨(R u28 (R u27 Z1399 27) 28),Z5148,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2295,Z5629,Z2295,Z2295⟩,⟨Z3446,Z6464,Z3446,Z3446⟩⟩,⟨⟨Z696,Z4831,Z7334,Z696⟩,⟨Z1743,(R Z5262 u114 114),Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z5732 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,Z6755,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3995,(R Z6886 u80 80),(R u1 Z42 1)⟩,⟨(R u28 Z981 28),Z4948,Z7614,(R u28 Z981 28)⟩,⟨(R Z1974 u118 118),Z5383,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5847,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4447 u114 114),Z7014,(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z5075,Z7821,(R u7 Z1146 7)⟩,⟨Z2194,Z5569,Z2194,Z2194⟩,⟨(R u124 Z3105 124),Z6216,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u28 Z554 28),Z4748,Z7202,(R u28 Z554 28)⟩,⟨Z1490,(R Z5166 u114 114),Z1490,Z1490⟩,⟨Z2346,(R Z5651 u127 127),Z2346,Z2346⟩,⟨Z3498,Z6580,Z3498,Z3498⟩⟩,⟨⟨Z769,Z4852,(R Z7416 u80 80),Z769⟩,⟨(R u103 Z1803 103),(R Z5284 u127 127),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2633,(R Z5755 u114 114),Z2633,Z2633⟩,⟨Z3716,(R Z6780 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4075 u100 100),Z6908,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1008,(R Z4990 u127 127),Z7660,Z1008⟩,⟨Z2042,(R Z5402 u127 127),Z2042,Z2042⟩,⟨(R u103 Z2854 103),Z5968,(R u103 Z2854 103),(R u103 Z2854 103)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4531 u114 114),Z7044,(R u65 Z431 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5109 u114 114),Z7849,(R (R Z1232 u72 72) u87 87)⟩,⟨Z2226,(R Z5591 u100 100),Z2226,Z2226⟩,⟨Z3318,Z6292,Z3318,Z3318⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z4767 u127 127),Z7258,(R (R Z595 u80 80) u92 92)⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R Z5186 u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2407,(R (R Z5679 u100 100) u127 127),Z2407,Z2407⟩,⟨Z3563,Z6672,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R Z4875 u127 127),(R Z7466 u80 80),(R u1 Z823 1)⟩,⟨Z1831,Z5327,Z1831,Z1831⟩,⟨Z2658,Z5779,Z2658,Z2658⟩,⟨Z3760,Z6811,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4187 u127 127),Z6929,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R Z5023 u114 114),Z7772,Z1049⟩,⟨(R u121 Z2112 121),(R Z5515 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6040,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z477,(R Z4619 u127 127),(R Z7075 u80 80),Z477⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5128 u100 100),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2253,(R Z5611 u114 114),Z2253,Z2253⟩,⟨Z3375,Z6380,Z3375,Z3375⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4790,Z7284,(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1689 65),Z5227,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R (R Z5704 u100 100) u127 127),Z2472,Z2472⟩,⟨Z3595,Z6726,Z3595,Z3595⟩⟩,⟨⟨Z887,(R Z4897 u127 127),Z7498,Z887⟩,⟨(R Z1893 u39 39),Z5347,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z2689,(R Z5801 u127 127),Z2689,Z2689⟩,⟨Z3803,Z6851,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z6872,(R u65 Z23 65)⟩,⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z4928,Z7600,(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z1951,Z5369,Z1951,Z1951⟩,⟨(R Z2767 u118 118),Z5828,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),Z4387,Z6976,(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),Z5057,Z7802,(R Z1123 u94 94)⟩,⟨Z2173,Z5551,Z2173,Z2173⟩,⟨(R u121 Z2963 121),Z6148,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u79 79) u91 91),Z4711,Z7164,(R (R (R Z540 u67 67) u79 79) u91 91)⟩,⟨(R u28 Z1406 28),Z5152,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5634,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,Z6480,Z3454,Z3454⟩⟩,⟨⟨(R Z703 u94 94),Z4835,Z7348,(R Z703 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5267 u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2556 u114 114),(R Z5738 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3675,Z6759,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,Z6890,(R u65 Z64 65)⟩,⟨(R u28 Z985 28),Z4968,Z7620,(R u28 Z985 28)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5387,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2827,(R Z5854 u114 114),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),Z4457,Z7019,(R u1 Z389 1)⟩,⟨Z1195,Z5079,Z7827,Z1195⟩,⟨Z2207,(R Z5574 u114 114),Z2207,Z2207⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),(R Z6236 u80 80),(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z559,Z4754,Z7212,Z559⟩,⟨(R Z1498 u94 94),(R Z5171 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2382 126),(R Z5660 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,Z6596,Z3505,Z3505⟩⟩,⟨⟨Z774,Z4859,(R Z7440 u80 80),Z774⟩,⟨Z1819,(R Z5292 u114 114),Z1819,Z1819⟩,⟨Z2638,Z5761,Z2638,Z2638⟩,⟨Z3722,(R Z6788 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z162,Z4089,Z6912,Z162⟩,⟨(R Z1017 u92 92),(R Z4998 u100 100),Z7671,(R Z1017 u92 92)⟩,⟨(R Z2052 u39 39),(R (R Z5407 u114 114) u127 127),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u54 Z2882 54),Z5984,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z452,(R Z4551 u127 127),Z7049,Z452⟩,⟨(R u57 Z1242 57),(R Z5114 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z5595 u100 100),Z2235,Z2235⟩,⟨Z3326,(R Z6308 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4772 u100 100),Z7265,Z599⟩,⟨(R u28 Z1612 28),(R Z5196 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2417,(R (R Z5686 u100 100) u127 127),Z2417,Z2417⟩,⟨Z3570,Z6692,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),Z4880,(R Z7472 u80 80),(R u65 Z847 65)⟩,⟨Z1835,Z5331,Z1835,Z1835⟩,⟨Z2662,(R Z5785 u127 127),Z2662,Z2662⟩,⟨Z3775,Z6815,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z247,Z4223,(R Z6933 u80 80),Z247⟩,⟨Z1067,(R Z5030 u114 114),Z7777,Z1067⟩,⟨(R u121 Z2121 121),(R Z5520 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),Z6056,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z481,Z4631,Z7100,Z481⟩,⟨(R u28 (R u27 Z1342 27) 28),(R (R Z5132 u100 100) u114 114),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨(R Z2267 u60 60),(R Z5616 u127 127),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3386,Z6404,Z3386,Z3386⟩⟩,⟨⟨Z652,Z4795,Z7289,Z652⟩,⟨(R u65 Z1698 65),Z5236,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2491,Z5712,Z2491,Z2491⟩,⟨Z3620,Z6732,Z3620,Z3620⟩⟩,⟨⟨Z901,Z4905,Z7541,Z901⟩,⟨(R u103 Z1898 103),(R Z5352 u100 100),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2699,(R (R Z5806 u114 114) u127 127),Z2699,Z2699⟩,⟨Z3818,Z6855,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,Z6860,(R u1 Z6 1)⟩,⟨(R Z912 u114 114),Z4913,Z7550,(R Z912 u114 114)⟩,⟨(R u103 Z1909 103),(R (R Z5357 u100 100) u114 114),(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨(R u54 Z2720 54),(R Z5813 u127 127),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z271,Z4271,(R Z6940 u80 80),Z271⟩,⟨(R (R Z1075 u69 69) u87 87),Z5039,Z7787,(R (R Z1075 u69 69) u87 87)⟩,⟨Z2131,(R Z5528 u100 100),Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z6084,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z486,(R Z4651 u114 114),Z7137,Z486⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5138,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2275,Z5621,Z2275,Z2275⟩,⟨Z3415,Z6428,Z3415,Z3415⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4819,(R Z7299 u80 80),(R (R Z675 u30 30) u46 46)⟩,⟨Z1706,Z5244,Z1706,Z1706⟩,⟨(R (R Z2506 u80 80) u128 128),Z5721,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3647,Z6744,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z6879,Z35⟩,⟨Z973,(R Z4940 u100 100),Z7605,Z973⟩,⟨Z1959,Z5375,Z1959,Z1959⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5836 u127 127),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4419 u127 127),Z7002,(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z5064,Z7810,(R u7 Z1132 7)⟩,⟨(R Z2185 u122 122),(R Z5560 u114 114),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6180,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z546,Z4735,(R Z7193 u80 80),Z546⟩,⟨(R (R Z1469 u30 30) u61 61),Z5158,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2330,(R Z5640 u114 114),Z2330,Z2330⟩,⟨Z3471,Z6508,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4842 u100 100),Z7372,(R u7 Z714 7)⟩,⟨Z1767,Z5273,Z1767,Z1767⟩,⟨(R Z2584 u58 58),Z5744,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3696,(R Z6764 u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,Z6896,(R u65 Z69 65)⟩,⟨(R u28 Z990 28),(R Z4978 u127 127),Z7627,(R u28 Z990 28)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5393,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z2836,Z5863,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z418 65),(R Z4487 u100 100),Z7024,(R u65 Z418 65)⟩,⟨Z1208,Z5084,Z7832,Z1208⟩,⟨Z2215,Z5581,Z2215,Z2215⟩,⟨(R u126 Z3198 126),Z6260,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u28 Z565 28),Z4759,Z7222,(R u28 Z565 28)⟩,⟨(R u27 Z1560 27),(R Z5177 u127 127),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u126 Z2391 126),(R Z5669 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z6632,Z3524,Z3524⟩⟩,⟨⟨Z781,Z4865,(R Z7456 u80 80),Z781⟩,⟨Z1824,(R Z5300 u114 114),Z1824,Z1824⟩,⟨Z2646,(R Z5768 u114 114),Z2646,Z2646⟩,⟨Z3738,Z6795,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z181,Z4107,Z6919,Z181⟩,⟨(R Z1022 u92 92),Z5008,Z7703,(R Z1022 u92 92)⟩,⟨(R u103 Z2059 103),(R Z5414 u127 127),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2897,Z6008,Z2897,Z2897⟩⟩,⟨⟨Z461,Z4575,Z7061,Z461⟩,⟨(R u121 Z1279 121),Z5120,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,Z5601,Z2242,Z2242⟩,⟨Z3352,(R Z6340 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z620,(R Z4778 u114 114),Z7271,Z620⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5201,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2428,(R (R Z5694 u100 100) u114 114),Z2428,Z2428⟩,⟨Z3583,Z6714,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z856 65),Z4886,(R Z7484 u80 80),(R u65 Z856 65)⟩,⟨Z1840,(R Z5340 u100 100),Z1840,Z1840⟩,⟨Z2669,Z5792,Z2669,Z2669⟩,⟨Z3786,Z6823,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,Z6864,(R u1 Z14 1)⟩,⟨(R Z916 u114 114),Z4917,Z7571,(R Z916 u114 114)⟩,⟨Z1924,(R (R Z5362 u100 100) u127 127),Z1924,Z1924⟩,⟨Z2732,Z5819,Z2732,Z2732⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4291 u114 114),Z6959,(R (R Z294 u69 69) u72 72)⟩,⟨Z1082,(R (R Z5046 u114 114) u127 127),Z7791,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),Z5537,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),(R Z6112 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z490,(R Z4671 u127 127),Z7149,Z490⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5142 u114 114),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u124 Z2284 124),(R Z5626 u114 114),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3441,Z6448,Z3441,Z3441⟩⟩,⟨⟨Z683,Z4828,(R Z7305 u80 80),Z683⟩,⟨Z1726,(R Z5255 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2521 57),Z5728,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,Z6750,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3975,Z6883,(R u1 Z39 1)⟩,⟨(R u28 Z978 28),Z4944,Z7610,(R u28 Z978 28)⟩,⟨Z1968,Z5379,Z1968,Z1968⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z5842 u114 114) u127 127),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4437,Z7010,(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z5068,Z7815,(R u7 Z1141 7)⟩,⟨Z2189,(R Z5565 u127 127),Z2189,Z2189⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6200,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z551,(R Z4745 u114 114),(R Z7198 u80 80),Z551⟩,⟨(R Z1473 u61 61),Z5162,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2342,(R Z5646 u127 127),Z2342,Z2342⟩,⟨Z3488,Z6532,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z722 7),(R Z4846 u100 100),Z7396,(R u7 Z722 7)⟩,⟨(R Z1790 u39 39),(R Z5279 u114 114),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2623,(R Z5751 u127 127),Z2623,Z2623⟩,⟨Z3712,Z6774,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4059,Z6900,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z4984,Z7632,Z1002⟩,⟨(R u103 Z2024 103),Z5398,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2850 u39 39),Z5956,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u65 Z427 65),Z4519,Z7029,(R u65 Z427 65)⟩,⟨Z1226,(R Z5103 u100 100),Z7845,Z1226⟩,⟨Z2223,(R Z5588 u100 100),Z2223,Z2223⟩,⟨(R (R Z3233 u61 61) u64 64),Z6276,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4763,Z7239,Z581⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R Z5182 u114 114) u127 127),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨Z2401,(R (R Z5674 u100 100) u114 114),Z2401,Z2401⟩,⟨Z3547,Z6656,Z3547,Z3547⟩⟩,⟨⟨Z811,(R Z4870 u114 114),(R Z7463 u80 80),Z811⟩,⟨Z1828,Z5307,Z1828,Z1828⟩,⟨Z2652,(R Z5775 u114 114),Z2652,Z2652⟩,⟨Z3756,Z6807,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R Z4165 u114 114),Z6925,(R (R Z191 u67 67) u100 100)⟩,⟨Z1044,Z5018,Z7730,Z1044⟩,⟨(R u57 Z2086 57),Z5512,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2914,Z6028,Z2914,Z2914⟩⟩,⟨⟨Z470,Z4603,(R Z7069 u80 80),Z470⟩,⟨(R u28 Z1302 28),Z5124,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2247,Z5608,Z2247,Z2247⟩,⟨Z3359,Z6360,Z3359,Z3359⟩⟩,⟨⟨Z631,(R Z4787 u100 100),Z7277,Z631⟩,⟨(R u1 Z1663 1),Z5205,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z5699 u100 100),Z2459,Z2459⟩,⟨Z3591,Z6723,Z3591,Z3591⟩⟩,⟨⟨Z879,(R Z4891 u114 114),Z7494,Z879⟩,⟨Z1876,Z5344,Z1876,Z1876⟩,⟨Z2678,Z5797,Z2678,Z2678⟩,⟨Z3792,Z6837,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z6868,(R u1 Z18 1)⟩,⟨Z947,Z4924,Z7586,Z947⟩,⟨Z1931,Z5366,Z1931,Z1931⟩,⟨Z2761,(R Z5824 u114 114),Z2761,Z2761⟩⟩,⟨⟨(R Z298 u69 69),(R Z4375 u100 100),Z6969,(R Z298 u69 69)⟩,⟨Z1105,Z5051,Z7799,Z1105⟩,⟨Z2164,(R Z5545 u114 114),Z2164,Z2164⟩,⟨(R u121 Z2960 121),Z6128,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4691 u114 114) u127 127),Z7155,(R u27 Z503 27)⟩,⟨(R u28 (R u27 Z1400 27) 28),Z5149,(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨Z2310,(R Z5631 u127 127),Z2310,Z2310⟩,⟨Z3449,Z6468,Z3449,Z3449⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4832 u114 114),Z7338,(R (R Z699 u80 80) u94 94)⟩,⟨Z1756,Z5263,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z5733,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,Z6756,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,Z6887,(R u1 Z44 1)⟩,⟨Z982,Z4949,Z7615,Z982⟩,⟨(R Z1975 u118 118),(R Z5384 u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5849 u127 127),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4451,Z7016,(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5076 u100 100),Z7823,(R u7 Z1148 7)⟩,⟨Z2196,(R Z5571 u127 127),Z2196,Z2196⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6224,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4750 u127 127),Z7206,(R u28 Z556 28)⟩,⟨(R Z1495 u94 94),Z5167,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2347,(R (R Z5657 u100 100) u114 114),Z2347,Z2347⟩,⟨Z3500,Z6584,Z3500,Z3500⟩⟩,⟨⟨Z770,(R Z4853 u114 114),(R Z7421 u80 80),Z770⟩,⟨Z1805,(R Z5286 u114 114),Z1805,Z1805⟩,⟨Z2634,Z5756,Z2634,Z2634⟩,⟨Z3718,(R Z6784 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z4079,Z6909,Z141⟩,⟨Z1009,(R Z4992 u100 100),Z7663,Z1009⟩,⟨Z2044,(R Z5403 u114 114),Z2044,Z2044⟩,⟨(R u103 Z2863 103),(R Z5972 u80 80),(R u103 Z2863 103),(R u103 Z2863 103)⟩⟩,⟨⟨Z436,Z4535,Z7045,Z436⟩,⟨(R (R Z1233 u72 72) u87 87),Z5110,Z7852,(R (R Z1233 u72 72) u87 87)⟩,⟨Z2230,(R (R Z5592 u100 100) u114 114),Z2230,Z2230⟩,⟨Z3319,(R Z6296 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z596 u92 92),Z4768,Z7261,(R Z596 u92 92)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),Z5187,(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2408,(R Z5680 u100 100),Z2408,Z2408⟩,⟨Z3566,Z6680,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),Z4876,(R Z7469 u80 80),(R u65 Z840 65)⟩,⟨Z1832,(R Z5328 u100 100),Z1832,Z1832⟩,⟨Z2659,Z5780,Z2659,Z2659⟩,⟨Z3762,Z6812,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4191,Z6930,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1054,Z5024,Z7773,Z1054⟩,⟨(R u121 Z2115 121),Z5516,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z6044 u80 80),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z478,Z4623,(R Z7078 u80 80),Z478⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5129 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2255,Z5612,Z2255,Z2255⟩,⟨Z3382,Z6384,Z3382,Z3382⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4792,Z7285,(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5229 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5706 u100 100) u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3596,Z6729,Z3596,Z3596⟩⟩,⟨⟨Z891,(R Z4900 u127 127),Z7499,Z891⟩,⟨(R Z1894 u39 39),Z5348,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2691 u60 60),(R Z5802 u114 114),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3805,Z6852,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3875,Z6874,(R u65 Z31 65)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),(R Z4931 u114 114),Z7601,(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1952,Z5370,Z1952,Z1952⟩,⟨(R Z2769 u118 118),Z5829,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 Z309 7),Z4391,Z6979,(R u7 Z309 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5060,Z7803,(R (R Z1124 u94 94) u118 118)⟩,⟨Z2175,Z5552,Z2175,Z2175⟩,⟨(R (R u121 Z2964 121) u122 122),Z6152,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z4719 u127 127),Z7179,(R (R Z541 u67 67) u79 79)⟩,⟨(R u28 Z1411 28),Z5153,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5635,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z6484,Z3456,Z3456⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4837 u127 127),Z7350,(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5268,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u54 Z2566 54),(R Z5739 u114 114),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3689,Z6760,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,Z6892,(R u65 Z65 65)⟩,⟨Z986,Z4971,Z7621,Z986⟩,⟨(R u103 (R u71 Z2012 71) 103),(R Z5389 u127 127),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2829,(R (R Z5856 u114 114) u127 127),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z392 1),Z4459,Z7020,(R u1 Z392 1)⟩,⟨Z1203,Z5080,Z7828,Z1203⟩,⟨Z2210,(R (R Z5576 u114 114) u127 127),Z2210,Z2210⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6240,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u28 Z560 28),Z4755,Z7213,(R u28 Z560 28)⟩,⟨Z1499,(R Z5172 u114 114),Z1499,Z1499⟩,⟨(R u126 Z2384 126),(R Z5663 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3506,Z6600,Z3506,Z3506⟩⟩,⟨⟨Z776,Z4861,(R Z7441 u80 80),Z776⟩,⟨Z1820,Z5294,Z1820,Z1820⟩,⟨Z2640,(R Z5762 u114 114),Z2640,Z2640⟩,⟨Z3729,(R Z6789 u80 80),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z163,Z4091,Z6914,Z163⟩,⟨(R Z1018 u92 92),(R Z4999 u100 100),Z7672,(R Z1018 u92 92)⟩,⟨(R Z2053 u39 39),Z5408,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2884,Z5988,Z2884,Z2884⟩⟩,⟨⟨Z453,Z4555,Z7051,Z453⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5115 u100 100),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2236,(R (R Z5597 u100 100) u127 127),Z2236,Z2236⟩,⟨Z3328,(R Z6316 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z606,Z4773,Z7266,Z606⟩,⟨Z1614,Z5197,Z1614,Z1614⟩,⟨(R Z2423 u39 39),(R (R Z5687 u100 100) u114 114),(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3575,Z6704,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z849 65),(R Z4882 u127 127),(R Z7479 u80 80),(R u65 Z849 65)⟩,⟨Z1836,Z5333,Z1836,Z1836⟩,⟨Z2664,(R Z5787 u127 127),Z2664,Z2664⟩,⟨Z3776,Z6816,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z267,Z4227,(R Z6934 u80 80),Z267⟩,⟨(R (R Z1070 u69 69) u87 87),Z5031,Z7778,(R (R Z1070 u69 69) u87 87)⟩,⟨(R u121 Z2123 121),(R Z5524 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),Z6060,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z482,Z4633,Z7105,Z482⟩,⟨(R u28 (R u27 Z1343 27) 28),(R Z5133 u100 100),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2269,Z5617,Z2269,Z2269⟩,⟨Z3388,Z6408,Z3388,Z3388⟩⟩,⟨⟨Z653,Z4796,Z7292,Z653⟩,⟨(R u65 Z1700 65),Z5238,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u128 128),Z5713,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3632,(R Z6733 u80 80),Z3632,Z3632⟩⟩,⟨⟨Z902,Z4908,Z7542,Z902⟩,⟨(R u103 Z1900 103),(R Z5353 u100 100),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u124 Z2701 124),Z5807,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3821,Z6856,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,Z6861,(R u1 Z7 1)⟩,⟨(R Z913 u114 114),Z4914,Z7558,(R Z913 u114 114)⟩,⟨(R u103 Z1911 103),(R Z5358 u100 100),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u54 Z2722 54),(R Z5815 u127 127),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z290,Z4275,(R Z6941 u80 80),Z290⟩,⟨Z1076,(R Z5042 u114 114),Z7788,Z1076⟩,⟨Z2136,(R Z5529 u100 100),Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6092,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z487,Z4655,Z7145,Z487⟩,⟨(R u28 (R u27 Z1351 27) 28),Z5139,(R u28 (R u27 Z1351 27) 28),(R u28 (R u27 Z1351 27) 28)⟩,⟨(R u124 Z2278 124),Z5622,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3422,Z6432,Z3422,Z3422⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4825 u127 127),(R Z7300 u80 80),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,(R Z5247 u100 100),Z1712,Z1712⟩,⟨Z2507,Z5725,Z2507,Z2507⟩,⟨Z3649,Z6745,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,Z6880,(R u1 Z36 1)⟩,⟨(R u28 Z975 28),Z4941,Z7607,(R u28 Z975 28)⟩,⟨Z1961,(R Z5376 u114 114),Z1961,Z1961⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5838 u114 114),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4427,Z7003,(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z5065,Z7812,(R u7 Z1135 7)⟩,⟨(R Z2186 u122 122),Z5561,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3032 57),Z6184,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,(R Z4739 u100 100),(R Z7194 u80 80),Z547⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5159 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2334,(R (R Z5642 u114 114) u127 127),Z2334,Z2334⟩,⟨Z3472,Z6512,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4843 u100 100) u114 114),Z7375,(R u7 Z716 7)⟩,⟨Z1773,Z5274,Z1773,Z1773⟩,⟨Z2613,(R Z5746 u127 127),Z2613,Z2613⟩,⟨Z3707,Z6771,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,Z6897,(R u65 Z70 65)⟩,⟨Z997,(R Z4979 u100 100),Z7628,Z997⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5394,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z2843,(R Z5865 u127 127),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z421 65),(R Z4495 u100 100),Z7025,(R u65 Z421 65)⟩,⟨Z1219,Z5085,Z7835,Z1219⟩,⟨Z2217,(R Z5583 u127 127),Z2217,Z2217⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6264,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u28 Z566 28),Z4760,Z7223,(R u28 Z566 28)⟩,⟨(R u27 Z1566 27),(R Z5178 u114 114),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u126 Z2393 126),(R (R Z5671 u100 100) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3525,Z6636,Z3525,Z3525⟩⟩,⟨⟨Z782,(R Z4867 u127 127),(R Z7457 u80 80),Z782⟩,⟨Z1825,(R (R Z5302 u114 114) u127 127),Z1825,Z1825⟩,⟨Z2647,Z5770,Z2647,Z2647⟩,⟨Z3739,Z6799,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R Z4119 u127 127),Z6920,(R (R Z188 u67 67) u72 72)⟩,⟨Z1023,(R Z5015 u114 114),Z7705,Z1023⟩,⟨Z2070,(R Z5416 u127 127),Z2070,Z2070⟩,⟨(R Z2903 u64 64),Z6012,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z462,(R Z4587 u127 127),Z7064,Z462⟩,⟨(R u121 Z1280 121),(R Z5121 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z5602 u114 114),Z2243,Z2243⟩,⟨Z3353,(R Z6348 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z621,Z4781,Z7273,Z621⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5202 u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u103 Z2432 103),(R (R Z5695 u100 100) u114 114),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3585,Z6715,Z3585,Z3585⟩⟩,⟨⟨Z864,(R Z4888 u127 127),Z7490,Z864⟩,⟨Z1842,Z5341,Z1842,Z1842⟩,⟨Z2670,Z5793,Z2670,Z2670⟩,⟨Z3787,Z6824,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,Z6865,(R u1 Z15 1)⟩,⟨Z917,Z4918,Z7575,Z917⟩,⟨Z1925,Z5363,Z1925,Z1925⟩,⟨Z2735,Z5820,Z2735,Z2735⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4303,Z6965,(R (R Z295 u69 69) u72 72)⟩,⟨Z1088,Z5047,Z7795,Z1088⟩,⟨(R (R Z2161 u46 46) u58 58),Z5538,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z6116,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z491,(R Z4675 u114 114),Z7150,Z491⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5144,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u124 Z2287 124),Z5627,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3443,Z6452,Z3443,Z3443⟩⟩,⟨⟨Z685,Z4829,Z7323,Z685⟩,⟨Z1729,Z5259,Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z5729,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3661,Z6751,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3979,Z6884,(R u1 Z40 1)⟩,⟨(R u28 Z979 28),(R Z4946 u114 114),Z7612,(R u28 Z979 28)⟩,⟨(R Z1971 u118 118),(R Z5381 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z5844,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4439,Z7011,(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z5069,Z7816,(R u7 Z1143 7)⟩,⟨Z2190,(R Z5566 u114 114),Z2190,Z2190⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6208,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u28 Z552 28),Z4746,(R Z7199 u80 80),(R u28 Z552 28)⟩,⟨Z1484,(R Z5164 u127 127),Z1484,Z1484⟩,⟨Z2344,Z5647,Z2344,Z2344⟩,⟨Z3489,Z6572,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4848 u100 100) u127 127),(R Z7403 u80 80),(R u7 Z723 7)⟩,⟨(R Z1791 u39 39),Z5280,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2629,Z5753,Z2629,Z2629⟩,⟨Z3713,Z6776,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4067,(R Z6902 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,(R Z4985 u114 114),Z7655,Z1003⟩,⟨Z2030,Z5399,Z2030,Z2030⟩,⟨(R Z2851 u39 39),Z5960,(R Z2851 u39 39),(R Z2851 u39 39)⟩⟩,⟨⟨(R u65 Z428 65),Z4523,Z7035,(R u65 Z428 65)⟩,⟨(R (R Z1229 u72 72) u87 87),Z5107,Z7846,(R (R Z1229 u72 72) u87 87)⟩,⟨Z2224,(R Z5589 u100 100),Z2224,Z2224⟩,⟨(R (R Z3234 u61 61) u64 64),Z6284,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z587,Z4764,Z7246,Z587⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),Z5183,(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2402,(R Z5676 u100 100),Z2402,Z2402⟩,⟨Z3550,Z6664,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z4871,(R Z7464 u80 80),(R u1 Z814 1)⟩,⟨Z1829,(R Z5309 u127 127),Z1829,Z1829⟩,⟨Z2655,(R Z5776 u114 114),Z2655,Z2655⟩,⟨Z3758,Z6809,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u72 72) u100 100),(R Z4167 u114 114),Z6926,(R (R (R Z192 u67 67) u72 72) u100 100)⟩,⟨Z1046,(R Z5020 u127 127),Z7769,Z1046⟩,⟨(R u57 Z2089 57),Z5513,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2923,Z6032,Z2923,Z2923⟩⟩,⟨⟨Z472,Z4607,(R Z7073 u80 80),Z472⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5126 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2249,Z5609,Z2249,Z2249⟩,⟨Z3372,Z6368,Z3372,Z3372⟩⟩,⟨⟨Z635,Z4788,Z7278,Z635⟩,⟨(R u1 Z1666 1),(R Z5207 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R (R Z5701 u100 100) u127 127),Z2461,Z2461⟩,⟨Z3593,Z6724,Z3593,Z3593⟩⟩,⟨⟨Z882,(R (R Z4893 u114 114) u127 127),Z7496,Z882⟩,⟨Z1879,Z5345,Z1879,Z1879⟩,⟨Z2682,Z5798,Z2682,Z2682⟩,⟨Z3795,Z6848,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,Z6869,(R u65 Z21 65)⟩,⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z4926,Z7597,(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z1937,(R Z5367 u114 114),Z1937,Z1937⟩,⟨Z2764,(R Z5825 u114 114),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z304 7),Z4379,Z6973,(R u7 Z304 7)⟩,⟨Z1108,(R Z5053 u127 127),Z7800,Z1108⟩,⟨Z2166,Z5547,Z2166,Z2166⟩,⟨(R u121 Z2961 121),Z6136,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z515,Z4695,Z7156,Z515⟩,⟨(R u28 (R u27 Z1402 27) 28),Z5150,(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5632 u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3451,Z6472,Z3451,Z3451⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4833,Z7340,(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5264,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2550 121),Z5734,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,Z6757,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4007,Z6888,(R u65 Z62 65)⟩,⟨Z983,(R Z4951 u127 127),Z7616,Z983⟩,⟨(R Z1976 u118 118),Z5385,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2825,(R Z5851 u127 127),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),Z4453,Z7017,(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5077,Z7824,(R u7 Z1149 7)⟩,⟨Z2198,(R Z5572 u114 114),Z2198,Z2198⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6228,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z557,Z4751,Z7208,Z557⟩,⟨(R Z1496 u94 94),Z5168,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2377 126),(R Z5658 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,Z6588,Z3501,Z3501⟩⟩,⟨⟨Z771,Z4854,(R Z7425 u80 80),Z771⟩,⟨(R u103 Z1808 103),Z5288,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2635,Z5758,Z2635,Z2635⟩,⟨Z3719,(R Z6785 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z160,Z4083,Z6910,Z160⟩,⟨Z1012,(R (R Z4996 u100 100) u114 114),Z7665,Z1012⟩,⟨Z2047,(R Z5404 u114 114),Z2047,Z2047⟩,⟨(R (R Z2873 u87 87) u127 127),Z5976,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z440,Z4539,Z7046,Z440⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨Z2232,(R Z5593 u100 100),Z2232,Z2232⟩,⟨Z3321,(R Z6300 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z4770,Z7262,(R (R Z597 u80 80) u92 92)⟩,⟨Z1606,(R Z5189 u127 127),Z1606,Z1606⟩,⟨Z2411,(R Z5683 u100 100),Z2411,Z2411⟩,⟨Z3568,Z6684,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),(R Z4877 u114 114),(R Z7470 u80 80),(R u65 Z843 65)⟩,⟨Z1833,Z5329,Z1833,Z1833⟩,⟨Z2660,(R Z5782 u127 127),Z2660,Z2660⟩,⟨Z3763,Z6813,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4203,Z6931,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,Z5026,Z7774,Z1056⟩,⟨(R u121 Z2117 121),Z5517,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2929 u128 128),Z6048,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z479,(R Z4625 u114 114),(R Z7080 u80 80),Z479⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5130 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2257,Z5613,Z2257,Z2257⟩,⟨Z3384,Z6392,Z3384,Z3384⟩⟩,⟨⟨(R Z650 u69 69),(R Z4793 u114 114),Z7286,(R Z650 u69 69)⟩,⟨(R u65 Z1694 65),Z5231,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5709,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3610,Z6730,Z3610,Z3610⟩⟩,⟨⟨Z892,(R Z4902 u127 127),Z7520,Z892⟩,⟨(R Z1895 u39 39),Z5349,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R Z2692 u60 60),(R Z5803 u114 114),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3806,Z6853,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,Z6875,(R u65 Z32 65)⟩,⟨Z970,Z4932,Z7602,Z970⟩,⟨Z1954,(R Z5372 u127 127),Z1954,Z1954⟩,⟨(R Z2770 u118 118),(R Z5831 u127 127),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z312 7),Z4393,Z6981,(R u7 Z312 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5061 u100 100),Z7806,(R (R Z1126 u94 94) u118 118)⟩,⟨Z2177,Z5556,Z2177,Z2177⟩,⟨Z3018,Z6168,Z3018,Z3018⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z4727 u127 127),Z7181,(R (R Z543 u67 67) u91 91)⟩,⟨(R (R u28 Z1420 28) u60 60),Z5154,(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R Z2321 u61 61),(R Z5637 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,Z6488,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z707 7),(R Z4838 u100 100),Z7351,(R u7 Z707 7)⟩,⟨(R Z1763 u114 114),Z5269,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u54 Z2567 54),(R Z5740 u114 114),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3690,Z6761,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,Z6893,(R u65 Z66 65)⟩,⟨(R u28 Z987 28),Z4972,Z7623,(R u28 Z987 28)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5390,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2830,(R Z5857 u114 114),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),(R Z4467 u127 127),Z7021,(R u1 Z398 1)⟩,⟨Z1205,Z5081,Z7829,Z1205⟩,⟨Z2212,Z5577,Z2212,Z2212⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6244,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4756 u100 100),Z7218,(R u28 Z562 28)⟩,⟨Z1553,Z5173,Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z5665 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,Z6604,Z3517,Z3517⟩⟩,⟨⟨Z777,(R Z4862 u114 114),(R Z7442 u80 80),Z777⟩,⟨Z1821,Z5295,Z1821,Z1821⟩,⟨Z2642,Z5764,Z2642,Z2642⟩,⟨Z3733,(R Z6790 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z164,Z4095,Z6915,Z164⟩,⟨Z1019,Z5005,Z7697,Z1019⟩,⟨(R Z2054 u39 39),Z5409,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2885,Z5996,Z2885,Z2885⟩⟩,⟨⟨Z456,Z4559,Z7054,Z456⟩,⟨(R u121 Z1268 121),Z5117,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2238,Z5598,Z2238,Z2238⟩,⟨Z3335,(R Z6324 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z609,Z4774,Z7267,Z609⟩,⟨(R u28 Z1623 28),Z5198,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2425 u39 39),(R Z5689 u100 100),(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3579,Z6708,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z4883 u114 114),(R Z7480 u80 80),(R u65 Z851 65)⟩,⟨Z1837,(R Z5334 u114 114),Z1837,Z1837⟩,⟨Z2665,Z5789,Z2665,Z2665⟩,⟨Z3780,Z6817,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z268,(R Z4251 u127 127),(R Z6937 u80 80),Z268⟩,⟨(R (R Z1072 u69 69) u87 87),Z5032,Z7779,(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2125 121),(R Z5525 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z6068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z483,Z4635,Z7109,Z483⟩,⟨(R u28 (R u27 Z1344 27) 28),(R Z5134 u100 100),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R u124 Z2271 124),Z5618,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3390,Z6416,Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z4798 u127 127),(R Z7293 u80 80),Z654⟩,⟨(R u65 Z1701 65),Z5239,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5714,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3642,Z6739,Z3642,Z3642⟩⟩,⟨⟨Z904,(R Z4909 u100 100),Z7543,Z904⟩,⟨Z1902,(R Z5354 u100 100),Z1902,Z1902⟩,⟨(R u124 Z2710 124),Z5808,(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3823,Z6857,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,Z6862,(R u1 Z12 1)⟩,⟨(R Z914 u114 114),(R Z4915 u114 114),Z7559,(R Z914 u114 114)⟩,⟨Z1914,(R Z5359 u100 100),Z1914,Z1914⟩,⟨(R u54 Z2723 54),(R Z5817 u114 114),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z292,Z4279,(R Z6942 u80 80),Z292⟩,⟨Z1077,(R Z5043 u114 114),Z7789,Z1077⟩,⟨Z2151,(R (R Z5531 u100 100) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2954 121),Z6100,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z488,Z4659,Z7147,Z488⟩,⟨(R u27 Z1358 27),Z5140,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u124 Z2280 124),(R Z5624 u127 127),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3425,Z6436,Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4826 u100 100),(R Z7302 u80 80),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,(R (R Z5252 u100 100) u114 114),Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z5726 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3651,Z6748,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z6881,(R u1 Z37 1)⟩,⟨Z976,Z4942,Z7608,Z976⟩,⟨Z1963,Z5377,Z1963,Z1963⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5839 u114 114),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4431,Z7006,(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),Z5066,Z7813,(R u7 Z1137 7)⟩,⟨(R Z2187 u122 122),Z5562,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6188,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z548,Z4740,(R Z7195 u80 80),Z548⟩,⟨(R (R Z1471 u30 30) u61 61),Z5160,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2336,Z5643,Z2336,Z2336⟩,⟨Z3473,Z6516,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z719 7),(R Z4844 u100 100),Z7389,(R u7 Z719 7)⟩,⟨(R Z1787 u39 39),(R Z5276 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2619,Z5747,Z2619,Z2619⟩,⟨Z3708,Z6772,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4047 u127 127),Z6898,(R u65 Z71 65)⟩,⟨Z999,Z4982,Z7630,Z999⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5396 u127 127),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R Z2848 u39 39),(R Z5867 u127 127),(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4511 u100 100) u127 127),Z7026,(R u65 Z422 65)⟩,⟨Z1221,(R Z5087 u127 127),Z7843,Z1221⟩,⟨Z2219,(R Z5585 u127 127),Z2219,Z2219⟩,⟨Z3231,Z6268,Z3231,Z3231⟩⟩,⟨⟨Z574,Z4761,Z7224,Z574⟩,⟨Z1568,(R Z5179 u114 114),Z1568,Z1568⟩,⟨(R u126 Z2394 126),(R Z5672 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3545,Z6644,Z3545,Z3545⟩⟩,⟨⟨Z783,Z4868,(R Z7458 u80 80),Z783⟩,⟨Z1826,Z5304,Z1826,Z1826⟩,⟨Z2648,Z5771,Z2648,Z2648⟩,⟨Z3741,Z6804,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z4123,Z6923,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1032,Z5016,Z7708,Z1032⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5509 u100 100),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2910,Z6020,Z2910,Z2910⟩⟩,⟨⟨Z467,Z4591,Z7066,Z467⟩,⟨Z1288,Z5122,Z1288,Z1288⟩,⟨Z2244,Z5604,Z2244,Z2244⟩,⟨Z3355,Z6352,Z3355,Z3355⟩⟩,⟨⟨Z623,(R Z4783 u127 127),Z7274,Z623⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5203,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R (R Z5697 u100 100) u114 114) u127 127),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3586,(R Z6716 u80 80),Z3586,Z3586⟩⟩,⟨⟨Z875,(R Z4889 u114 114),Z7492,Z875⟩,⟨Z1844,Z5342,Z1844,Z1844⟩,⟨Z2672,(R Z5795 u127 127),Z2672,Z2672⟩,⟨Z3789,Z6827,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z6866,(R u1 Z16 1)⟩,⟨(R u27 Z926 27),(R Z4920 u127 127),Z7576,(R u27 Z926 27)⟩,⟨(R u54 Z1927 54),Z5364,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2745 u61 61),(R Z5822 u127 127),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4311 u127 127),Z6966,(R (R Z296 u69 69) u72 72)⟩,⟨(R u54 Z1089 54),Z5048,Z7796,(R u54 Z1089 54)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5539,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z6120,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z492,(R Z4679 u114 114),Z7151,Z492⟩,⟨(R u28 (R u27 Z1397 27) 28),Z5145,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨(R Z2290 u100 100),Z5628,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3445,Z6460,Z3445,Z3445⟩⟩,⟨⟨Z687,Z4830,Z7330,Z687⟩,⟨Z1735,Z5261,Z1735,Z1735⟩,⟨(R u121 Z2544 121),(R Z5731 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3663,Z6753,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3983,Z6885,(R u1 Z41 1)⟩,⟨Z980,Z4947,Z7613,Z980⟩,⟨(R Z1973 u118 118),Z5382,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5846 u127 127),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,Z7012,(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5070,Z7817,(R u7 Z1145 7)⟩,⟨Z2193,Z5567,Z2193,Z2193⟩,⟨(R u121 Z3058 121),Z6212,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z553,Z4747,(R Z7200 u80 80),Z553⟩,⟨Z1487,Z5165,Z1487,Z1487⟩,⟨Z2345,(R Z5649 u127 127),Z2345,Z2345⟩,⟨Z3495,Z6576,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z725 7),Z4851,(R Z7414 u80 80),(R u7 Z725 7)⟩,⟨(R u103 Z1802 103),Z5282,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2632,Z5754,Z2632,Z2632⟩,⟨Z3715,Z6777,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4071,Z6905,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1006,Z4987,Z7657,Z1006⟩,⟨Z2041,Z5400,Z2041,Z2041⟩,⟨Z2852,Z5964,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z430 65),Z4527,(R Z7038 u80 80),(R u65 Z430 65)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5108,Z7847,(R (R Z1231 u72 72) u87 87)⟩,⟨Z2225,(R Z5590 u100 100),Z2225,Z2225⟩,⟨Z3317,Z6288,Z3317,Z3317⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4765,Z7257,(R (R Z593 u80 80) u92 92)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5184,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2404,(R Z5677 u100 100),Z2404,Z2404⟩,⟨Z3551,Z6668,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z817 1),Z4873,(R Z7465 u80 80),(R u1 Z817 1)⟩,⟨Z1830,(R Z5311 u127 127),Z1830,Z1830⟩,⟨Z2657,(R (R Z5778 u114 114) u127 127),Z2657,Z2657⟩,⟨Z3759,Z6810,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z4177,Z6928,(R (R Z193 u72 72) u100 100)⟩,⟨Z1047,Z5021,Z7771,Z1047⟩,⟨(R u57 Z2095 57),Z5514,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6036,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z476,Z4611,(R Z7074 u80 80),Z476⟩,⟨Z1322,(R Z5127 u100 100),Z1322,Z1322⟩,⟨Z2251,Z5610,Z2251,Z2251⟩,⟨Z3373,Z6376,Z3373,Z3373⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4789,Z7283,(R (R Z646 u69 69) u79 79)⟩,⟨(R u1 Z1672 1),Z5222,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z5702 u100 100),Z2463,Z2463⟩,⟨Z3594,Z6725,Z3594,Z3594⟩⟩,⟨⟨Z885,Z4894,Z7497,Z885⟩,⟨Z1888,(R Z5346 u114 114),Z1888,Z1888⟩,⟨Z2685,Z5799,Z2685,Z2685⟩,⟨Z3799,Z6849,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,Z6871,(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u87 87),Z4927,Z7598,(R (R Z966 u67 67) u87 87)⟩,⟨(R Z1946 u46 46),Z5368,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2766 u118 118),(R (R Z5827 u114 114) u127 127),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z4383,Z6975,(R u7 Z305 7)⟩,⟨Z1114,(R Z5055 u127 127),Z7801,Z1114⟩,⟨Z2167,(R Z5550 u127 127),Z2167,Z2167⟩,⟨(R u121 Z2962 121),Z6144,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z523,(R Z4707 u127 127),Z7163,Z523⟩,⟨(R u28 Z1405 28),(R Z5151 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5633,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3452,Z6476,Z3452,Z3452⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4834,Z7342,(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),Z5265,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),Z5735,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3674,Z6758,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,Z6889,(R u65 Z63 65)⟩,⟨(R u28 Z984 28),Z4966,Z7617,(R u28 Z984 28)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5386,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨Z2826,(R Z5853 u114 114),Z2826,Z2826⟩⟩,⟨⟨Z387,Z4455,Z7018,Z387⟩,⟨Z1182,Z5078,Z7825,Z1182⟩,⟨Z2200,(R Z5573 u114 114),Z2200,Z2200⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6232,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u28 Z558 28),Z4752,Z7210,(R u28 Z558 28)⟩,⟨(R Z1497 u94 94),Z5169,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2380 126),(R Z5659 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6592,Z3503,Z3503⟩⟩,⟨⟨Z773,Z4856,(R Z7437 u80 80),Z773⟩,⟨(R (R Z1815 u67 67) u100 100),Z5289,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2637,(R Z5760 u127 127),Z2637,Z2637⟩,⟨Z3721,(R Z6786 u80 80),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z161,Z4087,Z6911,Z161⟩,⟨Z1015,(R Z4997 u100 100),Z7669,Z1015⟩,⟨Z2048,(R Z5405 u114 114),Z2048,Z2048⟩,⟨Z2878,Z5980,Z2878,Z2878⟩⟩,⟨⟨Z450,Z4543,Z7048,Z450⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5112,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2233,(R Z5594 u100 100),Z2233,Z2233⟩,⟨Z3322,(R Z6304 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z4771,Z7263,(R (R Z598 u80 80) u92 92)⟩,⟨(R u28 Z1611 28),(R Z5191 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2413,(R Z5684 u100 100),Z2413,Z2413⟩,⟨Z3569,Z6688,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z845 65),Z4878,(R Z7471 u80 80),(R u65 Z845 65)⟩,⟨Z1834,Z5330,Z1834,Z1834⟩,⟨Z2661,Z5783,Z2661,Z2661⟩,⟨Z3764,Z6814,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R Z6932 u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,Z5029,Z7775,Z1058⟩,⟨(R u121 Z2119 121),Z5518,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2930 u118 118) u128 128),Z6052,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨Z480,(R Z4627 u114 114),Z7091,Z480⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5131 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2260,Z5614,Z2260,Z2260⟩,⟨Z3385,Z6400,Z3385,Z3385⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4794,Z7288,(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5235 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5711 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3613,Z6731,Z3613,Z3613⟩⟩,⟨⟨Z895,Z4904,Z7539,Z895⟩,⟨(R Z1897 u39 39),(R Z5351 u127 127),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u124 Z2697 124),(R Z5804 u114 114),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3808,Z6854,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3881,Z6876,(R u65 Z33 65)⟩,⟨Z971,Z4933,Z7603,Z971⟩,⟨Z1955,Z5373,Z1955,Z1955⟩,⟨Z2771,Z5832,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z314 7),(R Z4399 u114 114),Z6987,(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5062,Z7808,(R (R Z1127 u94 94) u118 118)⟩,⟨Z2180,(R Z5558 u127 127),Z2180,Z2180⟩,⟨(R u57 Z3029 57),Z6172,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u79 79) u91 91),Z4733,(R Z7189 u80 80),(R (R (R Z544 u67 67) u79 79) u91 91)⟩,⟨Z1447,(R Z5156 u127 127),Z1447,Z1447⟩,⟨Z2325,(R Z5638 u114 114),Z2325,Z2325⟩,⟨Z3469,Z6492,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z710 7),(R Z4839 u100 100),Z7364,(R u7 Z710 7)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5271 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2576,(R (R Z5742 u114 114) u127 127),Z2576,Z2576⟩,⟨Z3691,Z6762,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,Z6894,(R u65 Z67 65)⟩,⟨(R u28 Z988 28),(R Z4973 u114 114),Z7624,(R u28 Z988 28)⟩,⟨(R u103 (R u71 Z2016 71) 103),(R Z5391 u114 114),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2832,(R (R Z5859 u114 114) u127 127),Z2832,Z2832⟩⟩,⟨⟨Z410,(R Z4483 u100 100),Z7022,Z410⟩,⟨Z1206,(R Z5082 u114 114),Z7830,Z1206⟩,⟨Z2213,Z5578,Z2213,Z2213⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6248,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u28 Z563 28),Z4757,Z7219,(R u28 Z563 28)⟩,⟨(R u27 Z1554 27),Z5174,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 Z2388 126),(R (R Z5666 u100 100) u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,Z6620,Z3519,Z3519⟩⟩,⟨⟨Z779,Z4863,(R Z7453 u80 80),Z779⟩,⟨Z1822,(R Z5298 u114 114),Z1822,Z1822⟩,⟨Z2643,Z5765,Z2643,Z2643⟩,⟨Z3735,(R Z6791 u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z165,(R Z4099 u114 114),Z6916,Z165⟩,⟨(R Z1020 u92 92),(R Z5006 u114 114),Z7698,(R Z1020 u92 92)⟩,⟨(R Z2055 u39 39),(R Z5411 u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2888,Z6000,Z2888,Z2888⟩⟩,⟨⟨Z459,(R Z4567 u114 114),Z7055,Z459⟩,⟨(R u121 Z1270 121),Z5118,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z5599,Z2239,Z2239⟩,⟨Z3339,(R Z6328 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z615,Z4776,Z7268,Z615⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5199,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2426 u39 39),(R Z5690 u100 100),(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3581,Z6712,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z853 65),Z4884,(R Z7481 u80 80),(R u65 Z853 65)⟩,⟨Z1838,Z5336,Z1838,Z1838⟩,⟨Z2666,(R Z5790 u114 114),Z2666,Z2666⟩,⟨Z3782,Z6821,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z269,Z4263,(R Z6938 u80 80),Z269⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5036 u114 114),Z7780,(R (R Z1073 u69 69) u87 87)⟩,⟨(R u121 Z2126 121),(R (R Z5526 u100 100) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z6076,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,Z4639,Z7124,Z484⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5135 u100 100),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2272,(R Z5619 u114 114),Z2272,Z2272⟩,⟨Z3410,Z6420,Z3410,Z3410⟩⟩,⟨⟨Z657,Z4813,(R Z7294 u80 80),Z657⟩,⟨(R u65 Z1703 65),(R Z5241 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5717,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3644,Z6741,Z3644,Z3644⟩⟩,⟨⟨Z907,Z4911,Z7545,Z907⟩,⟨Z1903,(R Z5355 u100 100),Z1903,Z1903⟩,⟨(R (R Z2715 u100 100) u114 114),(R Z5810 u127 127),(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3824,Z6858,Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38813 ok38813)
